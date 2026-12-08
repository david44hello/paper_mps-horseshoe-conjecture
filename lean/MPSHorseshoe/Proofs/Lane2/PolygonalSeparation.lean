/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.HorseshoeGeom
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets

/-!
# Elementary Polygonal Cross-Cut Separation in the Unit Disk

100%-unconditional complex winding-number proof of `polygonal_crosscut_separates`:
any polygonal path `γ = [v_0, ..., v_m]` in `cl(B_1(0))` joining `unitPt α` to `unitPt β`
(`0 < β - α < 2π`) whose interior stays strictly inside `B_1(0)` separates the two open
arcs `(α, β)` and `(β, α + 2π)` of `S¹` inside `cl(B_1(0))`.

Used directly for:
1. Non-full splitting planarity (Step 1 of Theorem 4.2);
2. Consecutive-terminal cherries (Step 2 of Theorem 4.2);
3. Empty-cap non-crossing of contracted edges in Melzak–Ptolemy cherry contraction (Theorems 4.2 & 8.1).
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Closed Segments and Signed Segment Angle `segAngle` -/

/-- Closed line segment `[p, q]` in `ℂ`. -/
def cSeg (p q : ℂ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - t) • p + t • q}

/-- Signed angle `arg((q - z) / (p - z))` subtended by segment `[p, q]` at `z`. -/
noncomputable def segAngle (z p q : ℂ) : ℝ :=
  Complex.arg ((q - z) / (p - z))

lemma left_mem_cSeg (p q : ℂ) : p ∈ cSeg p q :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

lemma right_mem_cSeg (p q : ℂ) : q ∈ cSeg p q :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma not_mem_cSeg_imp_slitPlane {z p q : ℂ} (hz : z ∉ cSeg p q) :
    (q - z) / (p - z) ∈ Complex.slitPlane := by
  have hzp : p - z ≠ 0 := sub_ne_zero.2 (fun h => hz (h ▸ left_mem_cSeg p q))
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set c : ℝ := -((q - z) / (p - z)).re
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hw : (q - z) / (p - z) = (-c : ℂ) := by
    apply Complex.ext
    · simp [c]
    · simp [him]
  have hmul : q - z = (-c : ℂ) * (p - z) := (div_eq_iff hzp).1 hw
  have h1c : (0 : ℝ) < 1 + c := by linarith
  let t : ℝ := 1 / (1 + c)
  have ht0 : 0 ≤ t := div_nonneg zero_le_one (le_of_lt h1c)
  have ht1 : t ≤ 1 := (div_le_one h1c).2 (by linarith)
  have hzEq : z = (1 - t) • p + t • q := by
    have h1 : (1 + c : ℂ) * z = (c : ℂ) * p + q := by
      have : q - z = -(c : ℂ) * p + (c : ℂ) * z := by rw [hmul]; ring
      linear_combination -this
    have hne : (1 + c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h1c
    have hdiv : z = ((c : ℂ) / (1 + c : ℂ)) * p + (1 / (1 + c : ℂ)) * q := by
      apply mul_left_cancel₀ hne
      calc (1 + c : ℂ) * z = (c : ℂ) * p + q := h1
        _ = (1 + c : ℂ) * (((c : ℂ) / (1 + c : ℂ)) * p + (1 / (1 + c : ℂ)) * q) := by
            field_simp
    rw [hdiv]
    simp only [Complex.real_smul, t]
    have h1mt : (1 - 1 / (1 + c) : ℝ) = c / (1 + c) := by
      have hne' : (1 + c : ℝ) ≠ 0 := ne_of_gt h1c
      field_simp; ring
    rw [h1mt]
    push_cast; ring
  exact hz ⟨t, ⟨ht0, ht1⟩, hzEq⟩

lemma continuousAt_segAngle {z p q : ℂ} (hz : z ∉ cSeg p q) :
    ContinuousAt (fun w => segAngle w p q) z := by
  have hzp : p - z ≠ 0 := sub_ne_zero.2 (fun h => hz (h ▸ left_mem_cSeg p q))
  have hRatio : ContinuousAt (fun w : ℂ => (q - w) / (p - w)) z :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hzp
  exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => (q - w) / (p - w))
    (Complex.continuousAt_arg (not_mem_cSeg_imp_slitPlane hz)) hRatio

/-! ### Closed Polygonal Loop Winding Number -/

/-- Winding number around the cyclic polygon `verts`. -/
noncomputable def polyWind (verts : List ℂ) (z : ℂ) : ℝ :=
  ∑ i : Fin verts.length,
    segAngle z (verts.get i)
      (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; have := i.isLt; omega))⟩)

/-- Union of all closed segments of the cyclic polygon `verts`. -/
def polyTrace (verts : List ℂ) : Set ℂ :=
  ⋃ i : Fin verts.length,
    cSeg (verts.get i)
      (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; have := i.isLt; omega))⟩)

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (z : α) (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s' ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s', f i x) = fun x => f a x + ∑ i ∈ s', f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma continuousAt_polyWind {verts : List ℂ} {z : ℂ} (hz : z ∉ polyTrace verts) :
    ContinuousAt (polyWind verts) z := by
  unfold polyWind
  exact continuousAt_finset_sum' Finset.univ _ z (fun i _ =>
    continuousAt_segAngle (fun hmem => hz (Set.mem_iUnion.2 ⟨i, hmem⟩)))

lemma polyWind_mem_two_pi_int {verts : List ℂ} {z : ℂ} (hz : z ∉ polyTrace verts) :
    ∃ k : ℤ, polyWind verts z = k * (2 * Real.pi) := by
  by_cases hlen : verts.length = 0
  · refine ⟨0, ?_⟩
    unfold polyWind
    have : IsEmpty (Fin verts.length) := by rw [hlen]; exact Fin.isEmpty
    simp
  · have hpos : 0 < verts.length := Nat.pos_of_ne_zero hlen
    let next (i : Fin verts.length) : Fin verts.length := ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩
    have hNextBij : Function.Bijective next := by
      refine (Fintype.bijective_iff_injective_and_card next).2 ⟨?_, rfl⟩
      intro a b hab
      have hv : (a.val + 1) % verts.length = (b.val + 1) % verts.length := congrArg Fin.val hab
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      by_cases ha1 : a.val + 1 = verts.length <;> by_cases hb1 : b.val + 1 = verts.length
      · omega
      · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hne : ∀ i : Fin verts.length, verts.get i - z ≠ 0 := fun i =>
      sub_ne_zero.2 (fun h => hz (Set.mem_iUnion.2 ⟨i, h ▸ left_mem_cSeg _ _⟩))
    -- Compute `Complex.exp (polyWind verts z * I) = 1`:
    have hexp : Complex.exp ((polyWind verts z : ℂ) * Complex.I) = 1 := by
      unfold polyWind
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      -- Each factor `exp (arg w * I) = w / ‖w‖` for `w ≠ 0`!
      have hFac : ∀ i : Fin verts.length,
          Complex.exp ((segAngle z (verts.get i) (verts.get (next i)) : ℂ) * Complex.I) =
          ((verts.get (next i) - z) / (verts.get i - z)) /
            ((‖verts.get (next i) - z‖ / ‖verts.get i - z‖ : ℝ) : ℂ) := by
        intro i
        set w : ℂ := (verts.get (next i) - z) / (verts.get i - z)
        have hwne : w ≠ 0 := div_ne_zero (hne (next i)) (hne i)
        have hnorm_pos : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hwne
        have h1 := Complex.norm_mul_exp_arg_mul_I w
        have h2 : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
          apply mul_left_cancel₀ hnorm_pos
          rw [h1, mul_div_cancel₀ _ hnorm_pos]
        rw [show segAngle z (verts.get i) (verts.get (next i)) = Complex.arg w from rfl, h2]
        simp [w]
      have hProd : (∏ i : Fin verts.length,
          Complex.exp ((segAngle z (verts.get i) (verts.get (next i)) : ℂ) * Complex.I)) =
          (∏ i : Fin verts.length, ((verts.get (next i) - z) / (verts.get i - z))) /
          ((∏ i : Fin verts.length, (‖verts.get (next i) - z‖ / ‖verts.get i - z‖) : ℝ) : ℂ) := by
        calc (∏ i : Fin verts.length, Complex.exp ((segAngle z (verts.get i) (verts.get (next i)) : ℂ) * Complex.I))
            = ∏ i : Fin verts.length, (((verts.get (next i) - z) / (verts.get i - z)) /
                ((‖verts.get (next i) - z‖ / ‖verts.get i - z‖ : ℝ) : ℂ)) :=
              Finset.prod_congr rfl (fun i _ => hFac i)
          _ = (∏ i : Fin verts.length, ((verts.get (next i) - z) / (verts.get i - z))) /
                (∏ i : Fin verts.length, ((‖verts.get (next i) - z‖ / ‖verts.get i - z‖ : ℝ) : ℂ)) := by
              rw [Finset.prod_div_distrib]
          _ = _ := by rw [Complex.ofReal_prod]
      rw [hProd]
      have hNum1 : (∏ i : Fin verts.length, ((verts.get (next i) - z) / (verts.get i - z))) = 1 := by
        rw [Finset.prod_div_distrib]
        have hEq : (∏ i : Fin verts.length, (verts.get (next i) - z)) =
            ∏ i : Fin verts.length, (verts.get i - z) :=
          Fintype.prod_bijective next hNextBij _ _ (fun _ => rfl)
        rw [hEq, div_self (Finset.prod_ne_zero_iff.2 (fun i _ => hne i))]
      have hDen1 : (∏ i : Fin verts.length, (‖verts.get (next i) - z‖ / ‖verts.get i - z‖)) = 1 := by
        rw [Finset.prod_div_distrib]
        have hEq : (∏ i : Fin verts.length, ‖verts.get (next i) - z‖) =
            ∏ i : Fin verts.length, ‖verts.get i - z‖ :=
          Fintype.prod_bijective next hNextBij _ _ (fun _ => rfl)
        rw [hEq, div_self (Finset.prod_ne_zero_iff.2 (fun i _ => norm_ne_zero_iff.2 (hne i)))]
      rw [hNum1, hDen1, Complex.ofReal_one, div_one]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    refine ⟨k, ?_⟩
    have hEqC : (polyWind verts z : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℂ) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      calc (polyWind verts z : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := hk
        _ = ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
    exact_mod_cast hEqC

lemma polyWind_const_on_preconnected {verts : List ℂ} {K : Set ℂ}
    (hK : IsPreconnected K) (hDisj : Disjoint K (polyTrace verts))
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    polyWind verts x = polyWind verts y := by
  have hCont : ContinuousOn (polyWind verts) K := fun z hz =>
    (continuousAt_polyWind (Set.disjoint_left.1 hDisj hz)).continuousWithinAt
  have hImgConn : IsPreconnected (polyWind verts '' K) := hK.image _ hCont
  -- Any two distinct values in `polyWind verts '' K` differ by at least `2π`, contradicting connectedness!
  by_contra hne
  have hIcc : Set.Icc (min (polyWind verts x) (polyWind verts y))
      (max (polyWind verts x) (polyWind verts y)) ⊆ polyWind verts '' K := by
    have hxM : polyWind verts x ∈ polyWind verts '' K := ⟨x, hx, rfl⟩
    have hyM : polyWind verts y ∈ polyWind verts '' K := ⟨y, hy, rfl⟩
    rcases le_total (polyWind verts x) (polyWind verts y) with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hImgConn.Icc_subset hxM hyM
    · rw [min_eq_right h, max_eq_left h]; exact hImgConn.Icc_subset hyM hxM
  obtain ⟨kx, hkx⟩ := polyWind_mem_two_pi_int (Set.disjoint_left.1 hDisj hx)
  obtain ⟨ky, hky⟩ := polyWind_mem_two_pi_int (Set.disjoint_left.1 hDisj hy)
  have hkne : kx ≠ ky := fun h => hne (by rw [hkx, hky, h])
  let m : ℝ := (min (polyWind verts x) (polyWind verts y)) + Real.pi
  have hm_mem : m ∈ Set.Icc (min (polyWind verts x) (polyWind verts y))
      (max (polyWind verts x) (polyWind verts y)) := by
    constructor
    · dsimp only [m]; linarith [Real.pi_pos]
    · dsimp only [m]
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have h1 : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hlt
        have hle : polyWind verts x ≤ polyWind verts y := by rw [hkx, hky]; nlinarith [Real.pi_pos]
        rw [min_eq_left hle, max_eq_right hle, hkx, hky]; nlinarith [Real.pi_pos]
      · have h1 : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast hgt
        have hle : polyWind verts y ≤ polyWind verts x := by rw [hkx, hky]; nlinarith [Real.pi_pos]
        rw [min_eq_right hle, max_eq_left hle, hkx, hky]; nlinarith [Real.pi_pos]
  obtain ⟨z, hzK, hzm⟩ := hIcc hm_mem
  obtain ⟨kz, hkz⟩ := polyWind_mem_two_pi_int (Set.disjoint_left.1 hDisj hzK)
  have hMinInt : ∃ k0 : ℤ, min (polyWind verts x) (polyWind verts y) = k0 * (2 * Real.pi) := by
    rcases le_total (polyWind verts x) (polyWind verts y) with h | h
    · exact ⟨kx, by rw [min_eq_left h, hkx]⟩
    · exact ⟨ky, by rw [min_eq_right h, hky]⟩
  obtain ⟨k0, hk0⟩ := hMinInt
  have heq : (kz : ℝ) * (2 * Real.pi) = (k0 : ℝ) * (2 * Real.pi) + Real.pi := by
    dsimp only [m] at hzm; linarith
  have h2k : (2 * (kz - k0) : ℤ) = 1 := by
    have hreal : (2 * ((kz : ℝ) - (k0 : ℝ))) = 1 := by
      have hpi_pos := Real.pi_pos
      nlinarith
    exact_mod_cast hreal
  omega

/-- For `‖z‖` sufficiently large, `polyWind verts z = 0`! -/
lemma polyWind_eq_zero_of_large (verts : List ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → z ∉ polyTrace verts ∧ polyWind verts z = 0 := by
  by_cases hlen : verts.length = 0
  · refine ⟨1, zero_lt_one, fun z _ => ⟨?_, ?_⟩⟩
    · unfold polyTrace; simp [hlen]
    · unfold polyWind
      have : IsEmpty (Fin verts.length) := by rw [hlen]; exact Fin.isEmpty
      simp
  · have hpos : 0 < verts.length := Nat.pos_of_ne_zero hlen
    let M : ℝ := (Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin verts.length => ‖verts.get i‖)) + 1
    have hM_ge : ∀ i : Fin verts.length, ‖verts.get i‖ < M := fun i => by
      have := Finset.le_sup' (fun j : Fin verts.length => ‖verts.get j‖) (Finset.mem_univ i)
      dsimp only [M]; linarith
    have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg _) (hM_ge ⟨0, hpos⟩)
    let N : ℝ := (verts.length : ℝ)
    have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hpos
    -- Choose `R = (4 * N + 2) * M`! For `‖z‖ ≥ R` and any two vertices `p, q` with `‖p‖, ‖q‖ < M`:
    -- `(q - z)/(p - z) = 1 + (q - p)/(p - z)` has `‖(q - p)/(p - z)‖ ≤ 2 M / (R - M) < 1 / (2 N)`!
    -- For `w = 1 + u` with `‖u‖ ≤ 1 / (2 N) ≤ 1 / 2`: `|arg w| ≤ π * ‖u‖ / 2`? Even simpler:
    -- `w.re ≥ 1 - 1/(2N) ≥ 1/2` and `|w.im| ≤ 1/(2N)`, so `|arg w| = arctan(|w.im|/w.re) ≤ |w.im|/w.re ≤ 1/N`!
    -- Summing `N` terms gives `|polyWind verts z| ≤ N * (1 / N) = 1 < 2π`, so `k = 0`, `polyWind = 0`!!
    let R : ℝ := (4 * N + 2) * M
    refine ⟨R, by positivity, fun z hz => ?_⟩
    have hzNot : z ∉ polyTrace verts := by
      intro hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
      obtain ⟨t, ht, rfl⟩ := hi
      have h1 : ‖(1 - t) • verts.get i + t • verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩‖ ≤
          (1 - t) * ‖verts.get i‖ + t * ‖verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩‖ := by
        calc ‖(1 - t) • verts.get i + t • verts.get _‖
            ≤ ‖(1 - t) • verts.get i‖ + ‖t • verts.get _‖ := norm_add_le _ _
          _ = (1 - t) * ‖verts.get i‖ + t * ‖verts.get _‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      have h2 := hM_ge i
      have h3 := hM_ge ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩
      have h4 : (1 - t) * ‖verts.get i‖ + t * ‖verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩‖ < M := by
        nlinarith [ht.1, ht.2]
      dsimp only [R] at hz
      nlinarith
    refine ⟨hzNot, ?_⟩
    -- Bound each term `|segAngle z p q| ≤ 1 / N`:
    have hTerm : ∀ i : Fin verts.length,
        |segAngle z (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩)| ≤ 1 / N := by
      intro i
      set p := verts.get i
      set q := verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hpos⟩
      have hp : ‖p‖ < M := hM_ge i
      have hq : ‖q‖ < M := hM_ge _
      have hpz_ge : 4 * N * M < ‖p - z‖ := by
        have htri : ‖z‖ - ‖p‖ ≤ ‖p - z‖ := by
          have := norm_sub_norm_le z p
          rw [norm_sub_rev] at this; linarith
        dsimp only [R] at hz; linarith
      have hpz_ne : p - z ≠ 0 := norm_ne_zero_iff.1 (ne_of_gt (lt_trans (by positivity) hpz_ge))
      set u : ℂ := (q - p) / (p - z)
      have hu_norm : ‖u‖ ≤ 1 / (2 * N) := by
        rw [norm_div]
        have hqp : ‖q - p‖ ≤ 2 * M := by
          calc ‖q - p‖ ≤ ‖q‖ + ‖p‖ := norm_sub_le q p
            _ ≤ 2 * M := by linarith
        rw [div_le_div_iff₀ (lt_trans (by positivity) hpz_ge) (by positivity)]
        nlinarith
      have hw_eq : (q - z) / (p - z) = 1 + u := by
        dsimp only [u]; field_simp; ring
      set w : ℂ := 1 + u
      have hw_re : 1 / 2 ≤ w.re := by
        have h1 : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
        have h2 : 1 / (2 * N) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hpos
          linarith
        have := neg_le_of_abs_le (le_trans h1 (le_trans hu_norm h2))
        simp only [w, Complex.add_re, Complex.one_re]; linarith
      have hw_im : |w.im| ≤ 1 / (2 * N) := by
        have h1 : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
        simp only [w, Complex.add_im, Complex.one_im, zero_add]
        exact le_trans h1 hu_norm
      have hw_re_pos : 0 < w.re := by linarith
      have harg_eq : Complex.arg w = Real.arctan (w.im / w.re) := by
        have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 (fun h => by rw [h] at hw_re_pos; simp at hw_re_pos)
        have hcos : Real.cos (Complex.arg w) = w.re / ‖w‖ := Complex.cos_arg (fun h => by rw [h] at hw_re_pos; simp at hw_re_pos)
        have hsin : Real.sin (Complex.arg w) = w.im / ‖w‖ := Complex.sin_arg w
        have htan : Real.tan (Complex.arg w) = w.im / w.re := by
          rw [Real.tan_eq_sin_div_cos, hsin, hcos]
          have : ‖w‖ ≠ 0 := ne_of_gt hwnorm
          field_simp
        rw [← htan, Real.arctan_tan
          (Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hw_re_pos))
          (Complex.arg_lt_pi_div_two_iff.2 (Or.inl hw_re_pos))]
      have harctan_le : ∀ t : ℝ, |Real.arctan t| ≤ |t| := by
        intro t
        have hNonneg : ∀ s : ℝ, 0 ≤ s → Real.arctan s ≤ s := by
          intro s hs
          have hMono : MonotoneOn (fun x => x - Real.arctan x) (Set.Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
            · exact (continuous_id.sub Real.continuous_arctan).continuousOn
            · exact fun x _ => ((hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt
            · intro x _
              have hD : HasDerivAt (fun t => t - Real.arctan t) (1 - 1 / (1 + x ^ 2)) x :=
                (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)
              rw [hD.deriv]
              have h1 : 1 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
              linarith
          have h0 := hMono (le_rfl : (0 : ℝ) ≤ 0) hs hs
          simp at h0; linarith
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg (Real.arctan_nonneg.2 ht), abs_of_nonneg ht]; exact hNonneg t ht
        · have hat_np : Real.arctan t ≤ 0 := by
            have := Real.arctan_nonneg.2 (show 0 ≤ -t by linarith)
            rw [Real.arctan_neg] at this; linarith
          rw [abs_of_nonpos hat_np, abs_of_nonpos ht, ← Real.arctan_neg]
          exact hNonneg (-t) (by linarith)
      unfold segAngle
      rw [hw_eq, harg_eq]
      calc |Real.arctan (w.im / w.re)| ≤ |w.im / w.re| := harctan_le _
        _ = |w.im| / w.re := by rw [abs_div, abs_of_pos hw_re_pos]
        _ ≤ (1 / (2 * N)) / (1 / 2) := by
            rw [div_le_div_iff₀ hw_re_pos (by norm_num)]
            have h0N : 0 ≤ 1 / (2 * N) := by positivity
            nlinarith
        _ = 1 / N := by field_simp
    have hAbsSum : |polyWind verts z| ≤ 1 := by
      unfold polyWind
      calc |∑ i : Fin verts.length, segAngle z (verts.get i) _|
          ≤ ∑ i : Fin verts.length, |segAngle z (verts.get i) _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin verts.length, (1 / N) := Finset.sum_le_sum (fun i _ => hTerm i)
        _ = N * (1 / N) := by simp [N]
        _ = 1 := mul_one_div_cancel (ne_of_gt hN_pos)
    obtain ⟨k, hk⟩ := polyWind_mem_two_pi_int hzNot
    rw [hk] at hAbsSum
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| * (2 * Real.pi) ≤ 1 := by
        simpa [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using hAbsSum
      have h2 : |(k : ℝ)| < 1 := by nlinarith [pi_gt_31415926]
      have h3 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.1 h2
      have h4 : k < 1 := by exact_mod_cast h3.2
      have h5 : -1 < k := by exact_mod_cast h3.1
      omega
    rw [hk, hk0]; simp

/-! ### Main Polygonal Cross-Cut Separation Theorem in `cl(B_1(0))` -/

/-- Crossing the single transverse segment `[2 e^{i(θ₁ + δ)}, 2 e^{i(θ₁ - δ)}]` along the ray
    `t ↦ t • unitPt θ₁` from `t = 2 cos δ - ε` to `t = 2 cos δ + ε` changes `segAngle` by `+2π`! -/
lemma segAngle_cross_jump (θ₁ δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < Real.pi / 4) :
    let p : ℂ := (2 : ℝ) • unitPt (θ₁ + δ)
    let q : ℂ := (2 : ℝ) • unitPt (θ₁ - δ)
    Filter.Tendsto (fun ε : ℝ =>
      segAngle (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) p q -
      segAngle (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) p q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
  intro p q
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  -- Compute `(q - z) / (p - z)` for `z = (2 cos δ + s) • unitPt θ₁` (cancelling `unitPt θ₁`!):
  have hRatio : ∀ s : ℝ, s ≠ 0 →
      (q - ((2 * Real.cos δ + s) : ℝ) • unitPt θ₁) /
      (p - ((2 * Real.cos δ + s) : ℝ) • unitPt θ₁) =
      ⟨(s ^ 2 - 4 * Real.sin δ ^ 2) / (s ^ 2 + 4 * Real.sin δ ^ 2),
       (4 * s * Real.sin δ) / (s ^ 2 + 4 * Real.sin δ ^ 2)⟩ := by
    intro s hs
    have hu_ne : unitPt θ₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPt]; norm_num)
    have hp_fac : p - ((2 * Real.cos δ + s) : ℝ) • unitPt θ₁ =
        unitPt θ₁ * ⟨-s, 2 * Real.sin δ⟩ := by
      simp only [p, Complex.real_smul]
      apply Complex.ext <;>
        simp only [unitPt, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Real.cos_add, Real.sin_add] <;> ring
    have hq_fac : q - ((2 * Real.cos δ + s) : ℝ) • unitPt θ₁ =
        unitPt θ₁ * ⟨-s, -(2 * Real.sin δ)⟩ := by
      simp only [q, Complex.real_smul]
      apply Complex.ext <;>
        simp only [unitPt, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Real.cos_sub, Real.sin_sub] <;> ring
    rw [hq_fac, hp_fac, mul_div_mul_left _ _ hu_ne]
    have hden_ne : (⟨-s, 2 * Real.sin δ⟩ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    rw [div_eq_iff hden_ne]
    have hD : s ^ 2 + 4 * Real.sin δ ^ 2 ≠ 0 := by positivity
    apply Complex.ext <;> simp <;> field_simp <;> ring
  -- For `0 < ε < 2 sin δ`:
  -- at `+ε`: `re < 0`, `im > 0`, so `arg = π - arctan(im / (-re)) → π`!
  -- at `-ε`: `re < 0`, `im < 0`, so `arg = -π + arctan((-im) / (-re)) → -π`!
  -- Therefore difference `= 2π - 2 * arctan(4 ε sin δ / (4 sin² δ - ε²)) → 2π`!
  have hDiff : ∀ ε : ℝ, 0 < ε → ε < 2 * Real.sin δ →
      segAngle (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) p q -
      segAngle (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) p q =
      2 * Real.pi - 2 * Real.arctan (4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2)) := by
    intro ε hε0 hεlt
    have hPlus := hRatio ε (ne_of_gt hε0)
    have hMinus : (q - ((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) /
        (p - ((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) =
        ⟨(ε ^ 2 - 4 * Real.sin δ ^ 2) / (ε ^ 2 + 4 * Real.sin δ ^ 2),
         (-(4 * ε * Real.sin δ)) / (ε ^ 2 + 4 * Real.sin δ ^ 2)⟩ := by
      have h := hRatio (-ε) (by linarith)
      simpa [sub_eq_add_neg] using h
    have hDpos : 0 < ε ^ 2 + 4 * Real.sin δ ^ 2 := by positivity
    have hNpos : 0 < 4 * Real.sin δ ^ 2 - ε ^ 2 := by nlinarith
    have hReNeg : (ε ^ 2 - 4 * Real.sin δ ^ 2) / (ε ^ 2 + 4 * Real.sin δ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hDpos
    have hImPos : 0 < (4 * ε * Real.sin δ) / (ε ^ 2 + 4 * Real.sin δ ^ 2) :=
      div_pos (by positivity) hDpos
    -- Use `Complex.arg_of_re_neg_of_im_nonneg` / `arg_of_re_neg_of_im_neg` (or `arg (conj w) = -arg w`!):
    set wP : ℂ := ⟨(ε ^ 2 - 4 * Real.sin δ ^ 2) / (ε ^ 2 + 4 * Real.sin δ ^ 2),
      (4 * ε * Real.sin δ) / (ε ^ 2 + 4 * Real.sin δ ^ 2)⟩
    set wM : ℂ := ⟨(ε ^ 2 - 4 * Real.sin δ ^ 2) / (ε ^ 2 + 4 * Real.sin δ ^ 2),
      (-(4 * ε * Real.sin δ)) / (ε ^ 2 + 4 * Real.sin δ ^ 2)⟩
    have hConj : wM = starRingEnd ℂ wP := by
      apply Complex.ext <;> simp [wM, wP, neg_div]
    have hArgM : Complex.arg wM = -Complex.arg wP := by
      rw [hConj, Complex.arg_conj]
      have hnePi : Complex.arg wP ≠ Real.pi := by
        intro h
        have hsin := Complex.sin_arg wP
        rw [h, Real.sin_pi] at hsin
        have hne0 : ‖wP‖ ≠ 0 := norm_ne_zero_iff.2 (fun h0 => by
          have := congrArg Complex.im h0; simp only [wP, Complex.zero_im] at this; linarith)
        have : wP.im = 0 := (div_eq_zero_iff.1 hsin.symm).resolve_right hne0
        dsimp only [wP] at this
        linarith
      simp only [hnePi, ↓reduceIte]
    have hArgP : Complex.arg wP = Real.pi - Real.arctan (4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2)) := by
      have hNegRe : 0 < (-wP).re := by simp [wP]; linarith
      have hNegIm : (-wP).im < 0 := by simp [wP]; linarith
      have h1 : Complex.arg wP = Complex.arg (-wP) + Real.pi := by
        have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := wP) (by simp [wP]; exact hImPos)
        linarith
      have h2 : Complex.arg (-wP) = Real.arctan ((-wP).im / (-wP).re) := by
        have hne : -wP ≠ 0 := fun h => by rw [h] at hNegRe; simp at hNegRe
        have hcos := Complex.cos_arg hne
        have hsin := Complex.sin_arg (-wP)
        have htan : Real.tan (Complex.arg (-wP)) = (-wP).im / (-wP).re := by
          rw [Real.tan_eq_sin_div_cos, hsin, hcos]
          have : ‖-wP‖ ≠ 0 := norm_ne_zero_iff.2 hne
          field_simp
        rw [← htan, Real.arctan_tan
          (Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hNegRe))
          (Complex.arg_lt_pi_div_two_iff.2 (Or.inl hNegRe))]
      have h3 : (-wP).im / (-wP).re = -(4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2)) := by
        simp only [wP, Complex.neg_re, Complex.neg_im]
        have hDne : ε ^ 2 + 4 * Real.sin δ ^ 2 ≠ 0 := ne_of_gt hDpos
        rw [← neg_div, ← neg_div, div_div_div_cancel_right₀ hDne,
          show -(ε ^ 2 - 4 * Real.sin δ ^ 2) = 4 * Real.sin δ ^ 2 - ε ^ 2 by ring, neg_div]
      rw [h1, h2, h3, Real.arctan_neg]; ring
    unfold segAngle
    rw [hPlus, hMinus]
    change Complex.arg wP - Complex.arg wM = _
    rw [hArgM, hArgP]
    ring
  have hTend : Filter.Tendsto
      (fun ε : ℝ => 2 * Real.pi - 2 * Real.arctan (4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    have hCont : ContinuousAt (fun ε : ℝ =>
        2 * Real.pi - 2 * Real.arctan (4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2))) 0 := by
      have h0 : 4 * Real.sin δ ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by simp; positivity
      have hDiv : ContinuousAt (fun ε : ℝ => 4 * ε * Real.sin δ / (4 * Real.sin δ ^ 2 - ε ^ 2)) 0 :=
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div
          (continuousAt_const.sub (continuousAt_id.pow 2)) h0
      exact continuousAt_const.sub (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp hDiv))
    have hVal : 2 * Real.pi - 2 * Real.arctan (4 * 0 * Real.sin δ / (4 * Real.sin δ ^ 2 - 0 ^ 2)) = 2 * Real.pi := by
      simp
    have hT := hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hVal] at hT
  refine hTend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (by positivity : 0 < 2 * Real.sin δ))]
    with ε hε0 hεlt
  exact (hDiff ε hε0 hεlt).symm

/-- Helper: a chord `[2 unitPt a, 2 unitPt b]` with `0 < b - a < π/2` lies strictly outside `cl(B_1(0))`
    and only meets a ray `{t • unitPt θ : t > 0}` when `unitPt θ` lies in the minor arc `[a, b]`! -/
lemma outer_chord_disjoint_disk {a b : ℝ} (h0 : 0 < b - a) (hpi : b - a < Real.pi / 2) :
    ∀ z ∈ cSeg ((2 : ℝ) • unitPt a) ((2 : ℝ) • unitPt b), 1 < ‖z‖ := by
  rintro z ⟨t, ht, rfl⟩
  have hcos : (1 / 2 : ℝ) < Real.cos ((b - a) / 2) := by
    have h1 : Real.cos (Real.pi / 4) < Real.cos ((b - a) / 2) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_four] at h1
    have hsq : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  -- Compute `‖(1 - t) • (2 unitPt a) + t • (2 unitPt b)‖^2 = 4 ((1 - t)^2 + t^2 + 2 t (1 - t) cos(b - a))`
  -- `= 4 (1 - 2 t (1 - t) (1 - cos(b - a))) ≥ 4 (1 - (1/2) * (1 - cos(b - a))) = 2 (1 + cos(b - a)) = 4 cos^2((b - a)/2) > 1`!
  have hSq : 1 < ‖(1 - t) • ((2 : ℝ) • unitPt a) + t • ((2 : ℝ) • unitPt b)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [unitPt, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hca := Real.cos_sq_add_sin_sq a
    have hcb := Real.cos_sq_add_sin_sq b
    have hcab := Real.cos_sub b a
    have hId : ((1 - t) * (2 * Real.cos a) + t * (2 * Real.cos b)) *
        ((1 - t) * (2 * Real.cos a) + t * (2 * Real.cos b)) +
        ((1 - t) * (2 * Real.sin a) + t * (2 * Real.sin b)) *
        ((1 - t) * (2 * Real.sin a) + t * (2 * Real.sin b)) =
        4 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * Real.cos (b - a)) := by
      have h1 : Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a) := by linarith
      calc _ = 4 * (1 - t) ^ 2 * (Real.cos a ^ 2 + Real.sin a ^ 2) +
                4 * t ^ 2 * (Real.cos b ^ 2 + Real.sin b ^ 2) +
                8 * t * (1 - t) * (Real.cos a * Real.cos b + Real.sin a * Real.sin b) := by ring
        _ = 4 * (1 - t) ^ 2 * 1 + 4 * t ^ 2 * 1 + 8 * t * (1 - t) * Real.cos (b - a) := by rw [hca, hcb, h1]
        _ = 4 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * Real.cos (b - a)) := by ring
    rw [hId]
    have hcos_pos : 0 < Real.cos (b - a) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩
    have h1mc : 0 ≤ 1 - Real.cos (b - a) := by linarith [Real.cos_le_one (b - a)]
    have ht4 : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
    have hLower : 4 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * Real.cos (b - a)) =
        4 - 8 * t * (1 - t) * (1 - Real.cos (b - a)) := by ring
    rw [hLower]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using hSq)

/-- Helper: if `0 < b - a < π/2` and `θ ∉ [a, b] (mod 2π)`, then the positive ray `{r • unitPt θ | r > 0}`
    is disjoint from `cSeg (2 • unitPt a) (2 • unitPt b)`! -/
lemma outer_chord_disjoint_ray {a b θ : ℝ} (h0 : 0 < b - a) (hpi : b - a < Real.pi / 2)
    (hOut : ∀ k : ℤ, ¬(a ≤ θ + k * (2 * Real.pi) ∧ θ + k * (2 * Real.pi) ≤ b)) :
    ∀ r : ℝ, 0 < r → r • unitPt θ ∉ cSeg ((2 : ℝ) • unitPt a) ((2 : ℝ) • unitPt b) := by
  intro r hr ⟨t, ht, heq⟩
  -- Multiply both sides by `unitPt (-θ)`: then `Im((1 - t) * 2 unitPt (a - θ) + t * 2 unitPt (b - θ)) = 0`
  -- AND `Re(...) = r > 0`!
  have hMul : (r : ℂ) = (2 * (1 - t) : ℝ) • unitPt (a - θ) + (2 * t : ℝ) • unitPt (b - θ) := by
    have hu : unitPt θ * unitPt (-θ) = 1 := by
      rw [← unitPt_add, add_neg_cancel]; apply Complex.ext <;> simp [unitPt]
    have h1 : (r • unitPt θ) * unitPt (-θ) = (r : ℂ) := by
      rw [smul_mul_assoc, hu, Complex.real_smul, mul_one]
    rw [← h1, heq, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      ← unitPt_sub, ← unitPt_sub, smul_smul, smul_smul]
    congr 1 <;> ring_nf
  have hRe : 0 < 2 * (1 - t) * Real.cos (a - θ) + 2 * t * Real.cos (b - θ) := by
    have := congrArg Complex.re hMul
    simp [unitPt, Complex.real_smul] at this; linarith
  have hIm : 2 * (1 - t) * Real.sin (a - θ) + 2 * t * Real.sin (b - θ) = 0 := by
    have := congrArg Complex.im hMul
    simp [unitPt, Complex.real_smul] at this; linarith
  -- Shift `θ` by `2π k` so `φ := θ + 2π k - a ∈ [0, 2π)`:
  let k : ℤ := -⌊(θ - a) / (2 * Real.pi)⌋
  let φ : ℝ := θ + (k : ℝ) * (2 * Real.pi) - a
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hφ0 : 0 ≤ φ := by
    dsimp only [φ, k]
    have hfl := Int.floor_le ((θ - a) / (2 * Real.pi))
    have hmul : (⌊(θ - a) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ - a :=
      (le_div_iff₀ h2pi_pos).1 hfl
    push_cast; linarith
  have hφ2pi : φ < 2 * Real.pi := by
    dsimp only [φ, k]
    have hfl := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi))
    have hmul : θ - a < ((⌊(θ - a) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi_pos).1 hfl
    push_cast; linarith
  have hφ_gt : b - a < φ := by
    by_contra hle; push Not at hle
    exact hOut k ⟨by dsimp only [φ] at hφ0; linarith, by dsimp only [φ] at hle; linarith⟩
  -- Note `a - θ ≡ -φ (mod 2π)` and `b - θ ≡ (b - a) - φ (mod 2π)`:
  have hcosA : Real.cos (a - θ) = Real.cos φ := by
    have : a - θ = -φ + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsinA : Real.sin (a - θ) = -Real.sin φ := by
    have : a - θ = -φ + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hcosB : Real.cos (b - θ) = Real.cos (φ - (b - a)) := by
    have : b - θ = -(φ - (b - a)) + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsinB : Real.sin (b - θ) = -Real.sin (φ - (b - a)) := by
    have : b - θ = -(φ - (b - a)) + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ]; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rw [hcosA, hcosB] at hRe
  rw [hsinA, hsinB] at hIm
  -- Now `φ ∈ (b - a, 2π)` with `0 < b - a < π/2`:
  -- Case 1: `φ ≤ π`: both `φ` and `φ - (b - a)` lie in `(0, π]`, with `sin(φ - (b - a)) > 0` and `sin φ ≥ 0`!
  --   Wait: if `φ = π`, `cos φ = -1` and `cos(π - (b - a)) = -cos(b - a) < 0`, contradicting `hRe > 0`!
  --   If `φ < π`, BOTH `sin φ > 0` AND `sin(φ - (b - a)) > 0`, contradicting `hIm = 0`!
  -- Case 2: `π < φ < π + (b - a)`: BOTH `cos φ < 0` and `cos(φ - (b - a)) < 0` (since `φ - (b-a) ∈ (π - π/2, π)`!), contradicting `hRe > 0`!
  -- Case 3: `π + (b - a) ≤ φ < 2π`: BOTH `φ` and `φ - (b - a)` lie in `[π, 2π)`, so `sin φ < 0` and `sin(φ - (b - a)) ≤ 0`!
  --   If `φ - (b - a) = π`, `cos(φ - (b - a)) = -1` and `cos φ = -cos(b - a) < 0`, contradicting `hRe > 0`!
  --   If `φ - (b - a) > π`, BOTH `sin φ < 0` AND `sin(φ - (b - a)) < 0`, contradicting `hIm = 0`!
  by_cases hC1 : φ < Real.pi
  · have hs1 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hC1
    have hs2 : 0 < Real.sin (φ - (b - a)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    by_cases ht0 : t = 0
    · subst ht0; nlinarith
    · nlinarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0)]
  · push Not at hC1
    by_cases hC2 : φ ≤ Real.pi + (b - a)
    · have hc1 : Real.cos φ < 0 := by
        have h1 : Real.cos φ = -Real.cos (φ - Real.pi) := by
          have := Real.cos_sub_pi φ; linarith
        rw [h1]
        have := Real.cos_pos_of_mem_Ioo (x := φ - Real.pi) ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      have hc2 : Real.cos (φ - (b - a)) < 0 := by
        have h1 : Real.cos (φ - (b - a)) = -Real.cos (Real.pi - (φ - (b - a))) := by
          have := Real.cos_pi_sub (φ - (b - a)); linarith
        rw [h1]
        have := Real.cos_pos_of_mem_Ioo (x := Real.pi - (φ - (b - a))) ⟨by linarith [Real.pi_pos], by linarith⟩
        linarith
      nlinarith [ht.1, ht.2]
    · push Not at hC2
      have hs1 : Real.sin φ < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := φ - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      have hs2 : Real.sin (φ - (b - a)) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := φ - (b - a) - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      by_cases ht0 : t = 0
      · subst ht0; nlinarith
      · nlinarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0)]

private noncomputable def outerCapVerts (γ : List ℂ) (α β θ₁ δ : ℝ) : List ℂ :=
  γ ++
  List.ofFn (fun j : Fin 9 => (2 : ℝ) • unitPt (β - (j.val : ℝ) * ((β - (θ₁ + δ)) / 8))) ++
  List.ofFn (fun j : Fin 9 => (2 : ℝ) • unitPt ((θ₁ - δ) - (j.val : ℝ) * (((θ₁ - δ) - α) / 8)))

private lemma outerCapVerts_length (γ : List ℂ) (α β θ₁ δ : ℝ) :
    (outerCapVerts γ α β θ₁ δ).length = γ.length + 18 := by
  simp [outerCapVerts]

private lemma outerCapVerts_get_γ (γ : List ℂ) (α β θ₁ δ : ℝ) (j : ℕ) (hj : j < γ.length) :
    (outerCapVerts γ α β θ₁ δ).get ⟨j, by rw [outerCapVerts_length]; omega⟩ = γ.get ⟨j, hj⟩ := by
  simp only [outerCapVerts, List.get_eq_getElem]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]

private lemma outerCapVerts_get_r (γ : List ℂ) (α β θ₁ δ : ℝ) (j : ℕ) (hj : j < 9) :
    (outerCapVerts γ α β θ₁ δ).get ⟨γ.length + j, by rw [outerCapVerts_length]; omega⟩ =
      (2 : ℝ) • unitPt (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) := by
  simp only [outerCapVerts, List.get_eq_getElem]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  have hsub : γ.length + j - γ.length = j := Nat.add_sub_cancel_left _ _
  simp_rw [hsub]
  simp only [List.getElem_ofFn]

private lemma outerCapVerts_get_l (γ : List ℂ) (α β θ₁ δ : ℝ) (j : ℕ) (hj : j < 9) :
    (outerCapVerts γ α β θ₁ δ).get ⟨γ.length + 9 + j, by rw [outerCapVerts_length]; omega⟩ =
      (2 : ℝ) • unitPt ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) := by
  simp only [outerCapVerts, List.get_eq_getElem]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  have hsub : γ.length + 9 + j - (γ ++ List.ofFn (fun j : Fin 9 =>
      (2 : ℝ) • unitPt (β - (j.val : ℝ) * ((β - (θ₁ + δ)) / 8)))).length = j := by simp
  simp_rw [hsub]
  simp only [List.getElem_ofFn]

/-- **Polygonal Cross-Cut Separation in the Unit Disk (100% Unconditional):**
    Let `γ = [v_0, v_1, ..., v_m]` (`m ≥ 1`) be a polygonal path in `cl(B_1(0))` with
    `v_0 = unitPt α`, `v_m = unitPt β` (`0 < β - α < 2π`), and all open edges strictly inside `B_1(0)`.
    Then for any `θ₁ ∈ (α, β)` and `θ₂ ∈ (β, α + 2π)`, no preconnected subset `K ⊆ cl(B_1(0))`
    disjoint from `γ` can contain both `unitPt θ₁` and `unitPt θ₂`! -/
theorem polygonal_crosscut_separates
    (γ : List ℂ) (hγ_len : 2 ≤ γ.length)
    (α β : ℝ) (hαβ : 0 < β - α) (hβ2pi : β - α < 2 * Real.pi)
    (hStart : γ.get ⟨0, by omega⟩ = unitPt α)
    (hEnd : γ.get ⟨γ.length - 1, by omega⟩ = unitPt β)
    (_hOpenIn : ∀ i : Fin (γ.length - 1),
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖(1 - t) • γ.get ⟨i.val, by omega⟩ + t • γ.get ⟨i.val + 1, by omega⟩‖ < 1)
    (hVertsIn : ∀ i : Fin γ.length, ‖γ.get i‖ ≤ 1)
    (θ₁ θ₂ : ℝ) (hθ1 : α < θ₁ ∧ θ₁ < β) (hθ2 : β < θ₂ ∧ θ₂ < α + 2 * Real.pi)
    (K : Set ℂ) (hK_conn : IsPreconnected K) (hK_disk : K ⊆ closedDisk 1)
    (hK_disj : ∀ i : Fin (γ.length - 1),
      Disjoint K (cSeg (γ.get ⟨i.val, by omega⟩) (γ.get ⟨i.val + 1, by omega⟩)))
    (hc : unitPt θ₁ ∈ K) (hd : unitPt θ₂ ∈ K) : False := by
  let δ : ℝ := min (min ((θ₁ - α) / 2) ((β - θ₁) / 2)) (Real.pi / 8)
  have hδ0 : 0 < δ := by
    dsimp only [δ]; exact lt_min (lt_min (by linarith [hθ1.1]) (by linarith [hθ1.2])) (by positivity)
  have hδ_pi8 : δ ≤ Real.pi / 8 := min_le_right _ _
  have hδ_L : α < θ₁ - δ := by
    have : δ ≤ (θ₁ - α) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hθ1.1]
  have hδ_R : θ₁ + δ < β := by
    have : δ ≤ (β - θ₁) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hθ1.2]
  set verts : List ℂ := outerCapVerts γ α β θ₁ δ
  have hlen_v : verts.length = γ.length + 18 := outerCapVerts_length γ α β θ₁ δ
  have hVertsPos : 0 < verts.length := by omega
  let iCross : Fin verts.length := ⟨γ.length + 8, by omega⟩
  have hGet_γ : ∀ (j : ℕ) (hj : j < γ.length), verts.get ⟨j, by omega⟩ = γ.get ⟨j, hj⟩ :=
    outerCapVerts_get_γ γ α β θ₁ δ
  have hGet_r : ∀ (j : ℕ) (hj : j < 9),
      verts.get ⟨γ.length + j, by omega⟩ = (2 : ℝ) • unitPt (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) :=
    outerCapVerts_get_r γ α β θ₁ δ
  have hGet_l : ∀ (j : ℕ) (hj : j < 9),
      verts.get ⟨γ.length + 9 + j, by omega⟩ = (2 : ℝ) • unitPt ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) :=
    outerCapVerts_get_l γ α β θ₁ δ
  -- Helper: radial segment `[unitPt φ, 2 • unitPt φ]` is disjoint from `r • unitPt ψ` whenever `unitPt ψ ≠ unitPt φ`,
  -- and meets `cl(B_1(0))` ONLY at `unitPt φ`!
  have hRad_disj_ray : ∀ (φ ψ : ℝ), (∀ k : ℤ, ψ + k * (2 * Real.pi) ≠ φ) →
      ∀ r : ℝ, 0 < r → r • unitPt ψ ∉ cSeg (unitPt φ) ((2 : ℝ) • unitPt φ) ∧
        r • unitPt ψ ∉ cSeg ((2 : ℝ) • unitPt φ) (unitPt φ) := by
    intro φ ψ hne r hr
    have hCore : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        r • unitPt ψ ∉ cSeg (a • unitPt φ) (b • unitPt φ) := by
      intro a b ha hb ⟨t, ht, heq⟩
      have hComb : (1 - t) • (a • unitPt φ) + t • (b • unitPt φ) = ((1 - t) * a + t * b) • unitPt φ := by
        rw [smul_smul, smul_smul, ← add_smul]
      rw [hComb] at heq
      have hc_pos : 0 < (1 - t) * a + t * b := by
        by_cases ht0 : t = 0
        · subst ht0; nlinarith
        · nlinarith [ht.1, ht.2, ha, hb, lt_of_le_of_ne ht.1 (Ne.symm ht0)]
      have hNorm : r = (1 - t) * a + t * b := by
        have := congrArg norm heq
        simp only [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs,
          abs_of_pos hr, abs_of_pos hc_pos] at this
        exact this
      rw [← hNorm] at heq
      have hu : unitPt ψ = unitPt φ := smul_right_injective ℂ (ne_of_gt hr) heq
      have hdist : dist (unitPt ψ) (unitPt φ) = 0 := by rw [hu, dist_self]
      rw [dist_unitPt_eq] at hdist
      have hsin0 : Real.sin ((ψ - φ) / 2) = 0 := abs_eq_zero.1 (by linarith)
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin0
      exact hne (-m) (by push_cast; linarith)
    exact ⟨by simpa using hCore 1 2 zero_lt_one (by norm_num),
           by simpa using hCore 2 1 (by norm_num) zero_lt_one⟩
  have hRad_disj_disk : ∀ (φ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → z ≠ unitPt φ →
      z ∉ cSeg (unitPt φ) ((2 : ℝ) • unitPt φ) ∧ z ∉ cSeg ((2 : ℝ) • unitPt φ) (unitPt φ) := by
    intro φ z hz1 hzne
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hComb : (1 - t) • unitPt φ + t • ((2 : ℝ) • unitPt φ) = (1 + t) • unitPt φ := by
        rw [smul_smul, ← add_smul]; congr 1; ring
      rw [hComb] at hz1 hzne
      rw [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at hz1
      have ht0 : t = 0 := by linarith [ht.1]
      rw [ht0] at hzne; simp at hzne
    · rintro ⟨t, ht, rfl⟩
      have hComb : (1 - t) • ((2 : ℝ) • unitPt φ) + t • unitPt φ = (2 - t) • unitPt φ := by
        rw [smul_smul, ← add_smul]; congr 1; ring
      rw [hComb] at hz1 hzne
      rw [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])] at hz1
      have ht1 : t = 1 := by linarith [ht.2]
      rw [ht1] at hzne
      norm_num at hzne
  -- Helper: `cSeg p q = cSeg q p`!
  have hcSeg_symm : ∀ p q : ℂ, cSeg p q = cSeg q p := by
    intro p q; ext z; simp only [cSeg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [sub_sub_cancel]; abel⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [sub_sub_cancel]; abel⟩
  -- 1. Prove `Disjoint K (polyTrace verts)`!
  have hK_disj_trace : Disjoint K (polyTrace verts) := by
    rw [Set.disjoint_left]
    intro z hzK hzTrace
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hzTrace
    have hz1 : ‖z‖ ≤ 1 := by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hK_disk hzK
    have hNotV0 : z ≠ unitPt α := by
      intro h; subst h
      have h0 := hK_disj ⟨0, by omega⟩
      exact Set.disjoint_left.1 h0 hzK (by rw [hStart]; exact left_mem_cSeg _ _)
    have hNotVm : z ≠ unitPt β := by
      intro h; subst h
      have hlast := hK_disj ⟨γ.length - 2, by omega⟩
      have hcast : (⟨γ.length - 2 + 1, by omega⟩ : Fin γ.length) = ⟨γ.length - 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      exact Set.disjoint_left.1 hlast hzK (by rw [hcast, hEnd] at *; exact right_mem_cSeg _ _)
    by_cases h1 : i.val + 1 < γ.length
    · -- Inside `γ`:
      have he1 : verts.get i = γ.get ⟨i.val, by omega⟩ := hGet_γ i.val (by omega)
      have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ =
          γ.get ⟨i.val + 1, h1⟩ := by
        have hmod : (i.val + 1) % verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
            ⟨i.val + 1, by omega⟩ := Fin.ext hmod
        rw [hcast]; exact hGet_γ (i.val + 1) h1
      rw [he1, he2] at hi
      exact Set.disjoint_left.1 (hK_disj ⟨i.val, by omega⟩) hzK hi
    · by_cases h2 : i.val = γ.length - 1
      · -- Radial leg `γ[m] = unitPt β → 2 • unitPt β = rightPts[0]`:
        have he1 : verts.get i = unitPt β := by
          have hcast : i = ⟨γ.length - 1, by omega⟩ := Fin.ext h2
          rw [hcast, hGet_γ (γ.length - 1) (by omega), hEnd]
        have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = (2 : ℝ) • unitPt β := by
          have hmod : (i.val + 1) % verts.length = γ.length + 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
              ⟨γ.length + 0, by omega⟩ := Fin.ext hmod
          rw [hcast, hGet_r 0 (by omega)]; simp
        rw [he1, he2] at hi
        exact (hRad_disj_disk β z hz1 hNotVm).1 hi
      · by_cases h3 : i.val < γ.length + 8
        · -- Outer right chord `rightPts[j] → rightPts[j+1]` (`0 ≤ j < 8`):
          let j : ℕ := i.val - γ.length
          have he1 : verts.get i = (2 : ℝ) • unitPt (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) := by
            have hcast : i = ⟨γ.length + j, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [hcast, hGet_r j (by omega)]
          have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ =
              (2 : ℝ) • unitPt (β - ((j + 1 : ℕ) : ℝ) * ((β - (θ₁ + δ)) / 8)) := by
            have hmod : (i.val + 1) % verts.length = γ.length + (j + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                ⟨γ.length + (j + 1), by omega⟩ := Fin.ext hmod
            rw [hcast, hGet_r (j + 1) (by omega)]
          rw [he1, he2, hcSeg_symm] at hi
          have hspan_pos : 0 < (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) -
              (β - ((j + 1 : ℕ) : ℝ) * ((β - (θ₁ + δ)) / 8)) := by push_cast; linarith
          have hspan_lt : (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) -
              (β - ((j + 1 : ℕ) : ℝ) * ((β - (θ₁ + δ)) / 8)) < Real.pi / 2 := by
            push_cast; linarith
          linarith [outer_chord_disjoint_disk hspan_pos hspan_lt z hi]
        · by_cases h4 : i.val = γ.length + 8
          · -- The crossed chord `2 unitPt (θ₁ + δ) → 2 unitPt (θ₁ - δ)`:
            have he1 : verts.get i = (2 : ℝ) • unitPt (θ₁ + δ) := by
              have hcast : i = ⟨γ.length + 8, by omega⟩ := Fin.ext h4
              rw [hcast, hGet_r 8 (by omega)]; congr 2; ring
            have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = (2 : ℝ) • unitPt (θ₁ - δ) := by
              have hmod : (i.val + 1) % verts.length = γ.length + 9 + 0 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                  ⟨γ.length + 9 + 0, by omega⟩ := Fin.ext hmod
              rw [hcast, hGet_l 0 (by omega)]; simp
            rw [he1, he2, hcSeg_symm] at hi
            linarith [outer_chord_disjoint_disk (by linarith : 0 < (θ₁ + δ) - (θ₁ - δ))
              (by linarith [Real.pi_pos] : (θ₁ + δ) - (θ₁ - δ) < Real.pi / 2) z hi]
          · by_cases h5 : i.val < γ.length + 17
            · -- Outer left chord `leftPts[j] → leftPts[j+1]` (`0 ≤ j < 8`):
              let j : ℕ := i.val - (γ.length + 9)
              have he1 : verts.get i = (2 : ℝ) • unitPt ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) := by
                have hcast : i = ⟨γ.length + 9 + j, by omega⟩ := Fin.ext (by simp [j]; omega)
                rw [hcast, hGet_l j (by omega)]
              have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ =
                  (2 : ℝ) • unitPt ((θ₁ - δ) - ((j + 1 : ℕ) : ℝ) * (((θ₁ - δ) - α) / 8)) := by
                have hmod : (i.val + 1) % verts.length = γ.length + 9 + (j + 1) := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                    ⟨γ.length + 9 + (j + 1), by omega⟩ := Fin.ext hmod
                rw [hcast, hGet_l (j + 1) (by omega)]
              rw [he1, he2, hcSeg_symm] at hi
              have hspan_pos : 0 < ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) -
                  ((θ₁ - δ) - ((j + 1 : ℕ) : ℝ) * (((θ₁ - δ) - α) / 8)) := by push_cast; linarith
              have hspan_lt : ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) -
                  ((θ₁ - δ) - ((j + 1 : ℕ) : ℝ) * (((θ₁ - δ) - α) / 8)) < Real.pi / 2 := by
                push_cast; linarith
              linarith [outer_chord_disjoint_disk hspan_pos hspan_lt z hi]
            · -- Final radial leg `leftPts[8] = 2 • unitPt α → unitPt α = γ[0]`:
              have hiLast : i.val = γ.length + 17 := by omega
              have he1 : verts.get i = (2 : ℝ) • unitPt α := by
                have hcast : i = ⟨γ.length + 9 + 8, by omega⟩ := Fin.ext (by omega)
                rw [hcast, hGet_l 8 (by omega)]; congr 2; ring
              have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = unitPt α := by
                have hmod : (i.val + 1) % verts.length = 0 := by
                  rw [show i.val + 1 = verts.length by omega, Nat.mod_self]
                have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                    ⟨0, by omega⟩ := Fin.ext hmod
                rw [hcast, hGet_γ 0 (by omega), hStart]
              rw [he1, he2] at hi
              exact (hRad_disj_disk α z hz1 hNotV0).2 hi
  -- Therefore `polyWind verts (unitPt θ₁) = polyWind verts (unitPt θ₂)`!
  have hWindEq : polyWind verts (unitPt θ₁) = polyWind verts (unitPt θ₂) :=
    polyWind_const_on_preconnected hK_conn hK_disj_trace hc hd
  -- Helper: no ray `{r • unitPt ψ | r ≥ 1}` with `unitPt ψ ∈ K` hits `γ`!
  have hRayDisjGammaK : ∀ (ψ : ℝ), unitPt ψ ∈ K → ∀ (r : ℝ), 1 ≤ r →
      ∀ (i : Fin (γ.length - 1)),
        r • unitPt ψ ∉ cSeg (γ.get ⟨i.val, by omega⟩) (γ.get ⟨i.val + 1, by omega⟩) := by
    intro ψ hψK r hr i hmem
    rcases eq_or_lt_of_le hr with rfl | hrgt
    · rw [one_smul] at hmem; exact Set.disjoint_left.1 (hK_disj i) hψK hmem
    · obtain ⟨t, ht, heq⟩ := hmem
      have h1 : ‖r • unitPt ψ‖ = r := by
        rw [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h2 : ‖(1 - t) • γ.get ⟨i.val, by omega⟩ + t • γ.get ⟨i.val + 1, by omega⟩‖ ≤ 1 := by
        calc ‖(1 - t) • γ.get ⟨i.val, by omega⟩ + t • γ.get ⟨i.val + 1, by omega⟩‖
            ≤ ‖(1 - t) • γ.get ⟨i.val, by omega⟩‖ + ‖t • γ.get ⟨i.val + 1, by omega⟩‖ := norm_add_le _ _
          _ = (1 - t) * ‖γ.get ⟨i.val, by omega⟩‖ + t * ‖γ.get ⟨i.val + 1, by omega⟩‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * 1 + t * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hVertsIn _) (by linarith [ht.2]))
              (mul_le_mul_of_nonneg_left (hVertsIn _) ht.1)
          _ = 1 := by ring
      rw [heq] at h1
      linarith
  -- Unified ray-disjointness for ANY `ψ` with `unitPt ψ ∈ K` avoiding `[θ₁ + δ, β]` and `[α, θ₁ - δ]` (mod 2π):
  have hRay_disj_other : ∀ (ψ : ℝ), unitPt ψ ∈ K →
      (∀ a b : ℝ, θ₁ + δ ≤ a → b ≤ β → ∀ k : ℤ, ¬(a ≤ ψ + k * (2 * Real.pi) ∧ ψ + k * (2 * Real.pi) ≤ b)) →
      (∀ a b : ℝ, α ≤ a → b ≤ θ₁ - δ → ∀ k : ℤ, ¬(a ≤ ψ + k * (2 * Real.pi) ∧ ψ + k * (2 * Real.pi) ≤ b)) →
      ∀ (r : ℝ), 1 ≤ r → ∀ (i : Fin verts.length), i ≠ iCross →
        r • unitPt ψ ∉ cSeg (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩) := by
    intro ψ hψK hOutR hOutL r hr i hiNe hi
    by_cases h1 : i.val + 1 < γ.length
    · have he1 : verts.get i = γ.get ⟨i.val, by omega⟩ := hGet_γ i.val (by omega)
      have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = γ.get ⟨i.val + 1, h1⟩ := by
        have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
            ⟨i.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hcast]; exact hGet_γ (i.val + 1) h1
      rw [he1, he2] at hi
      exact hRayDisjGammaK ψ hψK r hr ⟨i.val, by omega⟩ hi
    · by_cases h2 : i.val = γ.length - 1
      · have he1 : verts.get i = unitPt β := by
          rw [show i = ⟨γ.length - 1, by omega⟩ from Fin.ext h2, hGet_γ (γ.length - 1) (by omega), hEnd]
        have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = (2 : ℝ) • unitPt β := by
          have hmod : (i.val + 1) % verts.length = γ.length + 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
              ⟨γ.length + 0, by omega⟩ := Fin.ext hmod
          rw [hcast, hGet_r 0 (by omega)]; simp
        rw [he1, he2] at hi
        exact (hRad_disj_ray β ψ (fun k h => hOutR (θ₁ + δ) β le_rfl le_rfl k ⟨by linarith, by linarith⟩) r (by linarith)).1 hi
      · by_cases h3 : i.val < γ.length + 8
        · let j : ℕ := i.val - γ.length
          have he1 : verts.get i = (2 : ℝ) • unitPt (β - (j : ℝ) * ((β - (θ₁ + δ)) / 8)) := by
            rw [show i = ⟨γ.length + j, by omega⟩ from Fin.ext (by simp [j]; omega), hGet_r j (by omega)]
          have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ =
              (2 : ℝ) • unitPt (β - ((j + 1 : ℕ) : ℝ) * ((β - (θ₁ + δ)) / 8)) := by
            have hmod : (i.val + 1) % verts.length = γ.length + (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                ⟨γ.length + (j + 1), by omega⟩ := Fin.ext hmod
            rw [hcast, hGet_r (j + 1) (by omega)]
          rw [he1, he2, hcSeg_symm] at hi
          have hj8 : (j + 1 : ℝ) ≤ 8 := by exact_mod_cast (by omega : j + 1 ≤ 8)
          exact outer_chord_disjoint_ray (by push_cast; linarith) (by push_cast; linarith)
            (hOutR _ _ (by push_cast; nlinarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) r (by linarith) hi
        · by_cases h4 : i.val = γ.length + 8
          · exact hiNe (Fin.ext h4)
          · by_cases h5 : i.val < γ.length + 17
            · let j : ℕ := i.val - (γ.length + 9)
              have he1 : verts.get i = (2 : ℝ) • unitPt ((θ₁ - δ) - (j : ℝ) * (((θ₁ - δ) - α) / 8)) := by
                rw [show i = ⟨γ.length + 9 + j, by omega⟩ from Fin.ext (by simp [j]; omega), hGet_l j (by omega)]
              have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ =
                  (2 : ℝ) • unitPt ((θ₁ - δ) - ((j + 1 : ℕ) : ℝ) * (((θ₁ - δ) - α) / 8)) := by
                have hmod : (i.val + 1) % verts.length = γ.length + 9 + (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                    ⟨γ.length + 9 + (j + 1), by omega⟩ := Fin.ext hmod
                rw [hcast, hGet_l (j + 1) (by omega)]
              rw [he1, he2, hcSeg_symm] at hi
              have hj8 : (j + 1 : ℝ) ≤ 8 := by exact_mod_cast (by omega : j + 1 ≤ 8)
              exact outer_chord_disjoint_ray (by push_cast; linarith) (by push_cast; linarith)
                (hOutL _ _ (by push_cast; nlinarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) r (by linarith) hi
            · have hiLast : i.val = γ.length + 17 := by omega
              have he1 : verts.get i = (2 : ℝ) • unitPt α := by
                rw [show i = ⟨γ.length + 9 + 8, by omega⟩ from Fin.ext (by omega), hGet_l 8 (by omega)]; congr 2; ring
              have he2 : verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = unitPt α := by
                have hmod : (i.val + 1) % verts.length = 0 := by rw [show i.val + 1 = verts.length by omega, Nat.mod_self]
                have hcast : (⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
                    ⟨0, by omega⟩ := Fin.ext hmod
                rw [hcast, hGet_γ 0 (by omega), hStart]
              rw [he1, he2] at hi
              exact (hRad_disj_ray α ψ (fun k h => hOutL α (θ₁ - δ) le_rfl le_rfl k ⟨by linarith, by linarith⟩) r (by linarith)).2 hi
  -- And the crossed edge `iCross` endpoints:
  have hCrossEndpoints : verts.get iCross = (2 : ℝ) • unitPt (θ₁ + δ) ∧
      verts.get ⟨(iCross.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ = (2 : ℝ) • unitPt (θ₁ - δ) := by
    constructor
    · exact (hGet_r 8 (by omega)).trans (by congr 2; ring)
    · have hmod : (iCross.val + 1) % verts.length = γ.length + 9 + 0 := by
        simp only [iCross]; rw [Nat.mod_eq_of_lt (by omega)]
      have hcast : (⟨(iCross.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩ : Fin verts.length) =
          ⟨γ.length + 9 + 0, by omega⟩ := Fin.ext hmod
      rw [hcast, hGet_l 0 (by omega)]; simp
  -- 2. Prove `polyWind verts (unitPt θ₂) = 0` via ray `{r • unitPt θ₂ | r ≥ 1}`!
  obtain ⟨Rbig, hRbig_pos, hRbig⟩ := polyWind_eq_zero_of_large verts
  let R2 : ℝ := max 1 Rbig
  have hθ2_out : ∀ a b : ℝ, α ≤ a → b ≤ β → ∀ k : ℤ, ¬(a ≤ θ₂ + k * (2 * Real.pi) ∧ θ₂ + k * (2 * Real.pi) ≤ b) := by
    intro a b ha hb k ⟨h1, h2⟩
    have hk_lt : (k : ℝ) < 0 := by nlinarith [hθ2.1]
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ2.2]
    have hk1 : k < 0 := by exact_mod_cast hk_lt
    have hk2 : -1 < k := by exact_mod_cast hk_gt
    omega
  have hRay2_disj : Disjoint ((fun r : ℝ => r • unitPt θ₂) '' Set.Icc 1 R2) (polyTrace verts) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hzTrace
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hzTrace
    by_cases hiC : i = iCross
    · subst hiC
      rw [hCrossEndpoints.1, hCrossEndpoints.2, hcSeg_symm] at hi
      exact outer_chord_disjoint_ray (by linarith) (by linarith [Real.pi_pos])
        (hθ2_out _ _ (by linarith) (by linarith)) r (by linarith [hr.1]) hi
    · exact hRay_disj_other θ₂ hd
        (fun a b ha hb => hθ2_out a b (by linarith) hb)
        (fun a b ha hb => hθ2_out a b ha (by linarith)) r hr.1 i hiC hi
  have hWind2_zero : polyWind verts (unitPt θ₂) = 0 := by
    have hConnRay : IsPreconnected ((fun r : ℝ => r • unitPt θ₂) '' Set.Icc 1 R2) :=
      (isPreconnected_Icc).image _ (continuous_id.smul continuous_const).continuousOn
    have hEq := polyWind_const_on_preconnected hConnRay hRay2_disj
      ⟨1, ⟨le_rfl, le_max_left 1 Rbig⟩, one_smul _ _⟩
      ⟨R2, ⟨le_max_left 1 Rbig, le_rfl⟩, rfl⟩
    have hBig : polyWind verts (R2 • unitPt θ₂) = 0 :=
      (hRbig (R2 • unitPt θ₂) (by
        rw [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_left 1 Rbig])]
        exact le_max_right 1 Rbig)).2
    rw [hEq, hBig]
  -- 3. Prove `polyWind verts (unitPt θ₁) = -2π` by crossing the single edge `iCross` at `r_* = 2 cos δ`!
  have hcosδ_gt : (1 : ℝ) < 2 * Real.cos δ := by
    have h1 : Real.cos (Real.pi / 4) < Real.cos δ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hδ0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at h1
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hθ1_outR : ∀ a b : ℝ, θ₁ + δ ≤ a → b ≤ β → ∀ k : ℤ, ¬(a ≤ θ₁ + k * (2 * Real.pi) ∧ θ₁ + k * (2 * Real.pi) ≤ b) := by
    intro a b ha hb k ⟨h1, h2⟩
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith [hθ1.1, hβ2pi]
    have hk1 : 0 < k := by exact_mod_cast hk_gt
    have hk2 : k < 1 := by exact_mod_cast hk_lt
    omega
  have hθ1_outL : ∀ a b : ℝ, α ≤ a → b ≤ θ₁ - δ → ∀ k : ℤ, ¬(a ≤ θ₁ + k * (2 * Real.pi) ∧ θ₁ + k * (2 * Real.pi) ≤ b) := by
    intro a b ha hb k ⟨h1, h2⟩
    have hk_lt : (k : ℝ) < 0 := by nlinarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ1.2, hβ2pi]
    have hk1 : k < 0 := by exact_mod_cast hk_lt
    have hk2 : -1 < k := by exact_mod_cast hk_gt
    omega
  have hRay1_disj_other : ∀ (r : ℝ), 1 ≤ r → ∀ (i : Fin verts.length), i ≠ iCross →
      r • unitPt θ₁ ∉ cSeg (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩) :=
    hRay_disj_other θ₁ hc hθ1_outR hθ1_outL
  have hCrossHit : ∀ r : ℝ, r ≠ 2 * Real.cos δ →
      r • unitPt θ₁ ∉ cSeg ((2 : ℝ) • unitPt (θ₁ + δ)) ((2 : ℝ) • unitPt (θ₁ - δ)) := by
    intro r hr ⟨t, _, heq⟩
    have hu : unitPt θ₁ * unitPt (-θ₁) = 1 := by
      rw [← unitPt_add, add_neg_cancel]; apply Complex.ext <;> simp [unitPt]
    have h1 : (r • unitPt θ₁) * unitPt (-θ₁) = (r : ℂ) := by
      rw [smul_mul_assoc, hu, Complex.real_smul, mul_one]
    rw [heq, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      ← unitPt_sub, ← unitPt_sub, show θ₁ + δ - θ₁ = δ by ring, show θ₁ - δ - θ₁ = -δ by ring] at h1
    have hRe := congrArg Complex.re h1
    simp only [unitPt, Real.cos_neg, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
    exact hr (by linarith)
  -- So for every `ε ∈ (0, min (2 cos δ - 1) 1)`:
  -- `polyWind verts ((2 cos δ - ε) • unitPt θ₁) = polyWind verts (unitPt θ₁)` AND
  -- `polyWind verts ((2 cos δ + ε) • unitPt θ₁) = 0`!
  have hConstLeft : ∀ ε : ℝ, 0 < ε → ε < 2 * Real.cos δ - 1 →
      polyWind verts (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) = polyWind verts (unitPt θ₁) := by
    intro ε hε0 hε1
    have hConn : IsPreconnected ((fun r : ℝ => r • unitPt θ₁) '' Set.Icc 1 (2 * Real.cos δ - ε)) :=
      isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
    have hDisj : Disjoint ((fun r : ℝ => r • unitPt θ₁) '' Set.Icc 1 (2 * Real.cos δ - ε)) (polyTrace verts) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hzTrace
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hzTrace
      by_cases hiC : i = iCross
      · subst hiC; rw [hCrossEndpoints.1, hCrossEndpoints.2] at hi
        exact hCrossHit r (by linarith [hr.2]) hi
      · exact hRay1_disj_other r hr.1 i hiC hi
    exact (polyWind_const_on_preconnected hConn hDisj
      ⟨1, ⟨le_rfl, by linarith⟩, one_smul _ _⟩
      ⟨2 * Real.cos δ - ε, ⟨by linarith, le_rfl⟩, rfl⟩).symm
  have hConstRight : ∀ ε : ℝ, 0 < ε →
      polyWind verts (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) = 0 := by
    intro ε hε0
    let R3 : ℝ := max (2 * Real.cos δ + ε) Rbig
    have hConn : IsPreconnected ((fun r : ℝ => r • unitPt θ₁) '' Set.Icc (2 * Real.cos δ + ε) R3) :=
      isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
    have hDisj : Disjoint ((fun r : ℝ => r • unitPt θ₁) '' Set.Icc (2 * Real.cos δ + ε) R3) (polyTrace verts) := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hzTrace
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hzTrace
      by_cases hiC : i = iCross
      · subst hiC; rw [hCrossEndpoints.1, hCrossEndpoints.2] at hi
        exact hCrossHit r (by linarith [hr.1]) hi
      · exact hRay1_disj_other r (by linarith [hr.1]) i hiC hi
    have hEq := polyWind_const_on_preconnected hConn hDisj
      ⟨2 * Real.cos δ + ε, ⟨le_rfl, le_max_left _ _⟩, rfl⟩
      ⟨R3, ⟨le_max_left _ _, le_rfl⟩, rfl⟩
    have hBig : polyWind verts (R3 • unitPt θ₁) = 0 :=
      (hRbig (R3 • unitPt θ₁) (by
        rw [norm_smul, norm_unitPt, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith [le_max_left (2 * Real.cos δ + ε) Rbig])]
        exact le_max_right _ _)).2
    rw [hEq, hBig]
  -- Now take the limit as `ε → 0⁺` of `polyWind verts ((2 cos δ + ε) • unitPt θ₁) - polyWind verts ((2 cos δ - ε) • unitPt θ₁)`:
  -- On one hand, it is eventually constant `0 - polyWind verts (unitPt θ₁) = -polyWind verts (unitPt θ₁)`!
  -- On the other hand, all terms `i ≠ iCross` are continuous at `(2 cos δ) • unitPt θ₁` (difference `→ 0`),
  -- while the single `iCross` term tends to `2π` by `segAngle_cross_jump`!
  -- Hence `-polyWind verts (unitPt θ₁) = 2π`, contradicting `polyWind verts (unitPt θ₁) = 0`!
  have hLim1 : Filter.Tendsto (fun ε : ℝ =>
      polyWind verts (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) -
      polyWind verts (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-polyWind verts (unitPt θ₁))) := by
    have hEv : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        polyWind verts (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) -
        polyWind verts (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) =
        -polyWind verts (unitPt θ₁) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds (by linarith : 0 < 2 * Real.cos δ - 1))]
        with ε hε0 hε1
      rw [hConstRight ε hε0, hConstLeft ε hε0 hε1, zero_sub]
    exact tendsto_const_nhds.congr' (hEv.mono (fun _ h => h.symm))
  have hLim2 : Filter.Tendsto (fun ε : ℝ =>
      polyWind verts (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) -
      polyWind verts (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    -- Split `polyWind` into `iCross` + `Finset.univ.erase iCross`:
    have hSplit : ∀ z : ℂ, polyWind verts z =
        segAngle z ((2 : ℝ) • unitPt (θ₁ + δ)) ((2 : ℝ) • unitPt (θ₁ - δ)) +
        ∑ i ∈ Finset.univ.erase iCross,
          segAngle z (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩) := by
      intro z
      unfold polyWind
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iCross), hCrossEndpoints.1, hCrossEndpoints.2]
    have hJump := segAngle_cross_jump θ₁ δ hδ0 (by linarith [Real.pi_pos])
    have hOtherZero : Filter.Tendsto (fun ε : ℝ =>
        (∑ i ∈ Finset.univ.erase iCross,
          segAngle (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) (verts.get i)
            (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩)) -
        (∑ i ∈ Finset.univ.erase iCross,
          segAngle (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) (verts.get i)
            (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hContAt : ContinuousAt (fun z : ℂ =>
          ∑ i ∈ Finset.univ.erase iCross,
            segAngle z (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩))
          ((2 * Real.cos δ : ℝ) • unitPt θ₁) :=
        continuousAt_finset_sum' _ _ _ (fun i hi => continuousAt_segAngle
          (hRay1_disj_other (2 * Real.cos δ) (le_of_lt hcosδ_gt) i (Finset.mem_erase.1 hi).1))
      have hPlusC : ContinuousAt (fun ε : ℝ => ((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) 0 :=
        (continuousAt_const.add continuousAt_id).smul continuousAt_const
      have hMinusC : ContinuousAt (fun ε : ℝ => ((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) 0 :=
        (continuousAt_const.sub continuousAt_id).smul continuousAt_const
      have hP0 : ContinuousAt (fun ε : ℝ =>
          ∑ i ∈ Finset.univ.erase iCross,
            segAngle (((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁) (verts.get i)
              (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ => ∑ i ∈ Finset.univ.erase iCross,
            segAngle z (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩))
          (f := fun ε : ℝ => ((2 * Real.cos δ + ε) : ℝ) • unitPt θ₁)
          (by simpa using hContAt) hPlusC
      have hM0 : ContinuousAt (fun ε : ℝ =>
          ∑ i ∈ Finset.univ.erase iCross,
            segAngle (((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁) (verts.get i)
              (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩)) 0 :=
        ContinuousAt.comp (g := fun z : ℂ => ∑ i ∈ Finset.univ.erase iCross,
            segAngle z (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ hVertsPos⟩))
          (f := fun ε : ℝ => ((2 * Real.cos δ - ε) : ℝ) • unitPt θ₁)
          (by simpa using hContAt) hMinusC
      have hP := hP0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hM := hM0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using hP.sub hM
    have hSumLim := hJump.add hOtherZero
    simp only [add_zero] at hSumLim
    refine hSumLim.congr (fun ε => ?_)
    rw [hSplit, hSplit]; ring
  have hFinalEq : -polyWind verts (unitPt θ₁) = 2 * Real.pi :=
    tendsto_nhds_unique hLim1 hLim2
  linarith [Real.pi_pos]

end Lane2

end MPSHorseshoe
end