/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Forest.Cyclic
public import MPSHorseshoe.Cover.Bounds
public import MPSHorseshoe.Forest.Gaps

/-!
# The outer parts in cyclic order (Theorem 6.4)
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Planar MPSHorseshoe.Proofs MPSHorseshoe.Cover

/-- What the length bounds need from the order of the outer parts: arcs, reaches, and the bounds of Theorems 5.1, 5.5 and Lemma 5.6 for
    the lifted parts, with the gap after the last part a largest one. -/
structure OrderedForest {R : ℝ} (F : FiniteForest R) (hm : 2 ≤ F.m) where
  P : PlanarArcForest F.m F.r
  perm : Fin F.m ≃ Fin F.m
  θm : Fin F.m → ℝ
  θp : Fin F.m → ℝ
  gap_le : ∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen
  reach_nonneg : ∀ j : Fin F.m, 0 ≤ θm j ∧ 0 ≤ θp j
  omitted_eq : θm ⟨0, by omega⟩ + θp ⟨F.m - 1, by omega⟩ = P.omittedGapLen
  gap_eq : ∀ j : Fin (F.m - 1),
    θp ⟨j.val, by omega⟩ ≤ Real.pi ∧ θm ⟨j.val + 1, by omega⟩ ≤ Real.pi ∧
      θp ⟨j.val, by omega⟩ + θm ⟨j.val + 1, by omega⟩ = P.gapLen j
  terms_match : ∀ i : Fin F.r, ∃ (hkEq : P.k i = F.k i) (σ : Fin (F.k i) ≃ Fin (F.k i)),
    ∀ ℓ : Fin (F.k i),
      (if h : (Fin.cast hkEq.symm ℓ).val + 1 < P.k i then
         P.compGapLen i ⟨(Fin.cast hkEq.symm ℓ).val, Nat.lt_sub_of_add_lt h⟩
       else P.compRootGapLen i) = 2 * halfGap (F.terms i) (σ ℓ)
  end_first : Lend (θm ⟨0, by omega⟩ + (P.arcR ⟨0, by omega⟩ - P.arcL ⟨0, by omega⟩)) (θp ⟨0, by omega⟩) R ≤
    H1Real (F.extComp (perm ⟨0, by omega⟩)) / (R - 1)
  end_last : Lend (θp ⟨F.m - 1, by omega⟩ + (P.arcR ⟨F.m - 1, by omega⟩ - P.arcL ⟨F.m - 1, by omega⟩))
      (θm ⟨F.m - 1, by omega⟩) R ≤ H1Real (F.extComp (perm ⟨F.m - 1, by omega⟩)) / (R - 1)
  middle_c064 : ∀ j : Fin F.m, 0 < j.val → j.val + 1 < F.m →
    c064 (θm j) + c064 (θp j) ≤ H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j)
  middle_loose : ∀ j : Fin F.m, 0 < j.val → j.val + 1 < F.m →
    LambdaLoose (θm j) + LambdaLoose (θp j) ≤
      H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j) ∧
    ∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max (θm j) (θp j) → max (θm j) (θp j) ≤ (22 / 10 : ℝ) →
      etaMid θs ≤ H1Real (F.extComp (perm j)) / (R - 1) - (P.arcR j - P.arcL j) -
        LambdaLoose (θm j) - LambdaLoose (θp j)

/-- Points of the unit circle with the same position have angles that differ by a multiple of `2π`. -/
private theorem exists_int_of_unitPt_eq {a b : ℝ} (h : unitPt a = unitPt b) : ∃ z : ℤ, a = b + 2 * Real.pi * z := by
  have hc : Real.cos a = Real.cos b := by rw [← unitPt_re, ← unitPt_re, h]
  have hs : Real.sin a = Real.sin b := by rw [← unitPt_im, ← unitPt_im, h]
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨z, by linarith⟩

private theorem norm_unitPt_one (θ : ℝ) : ‖unitPt θ‖ = 1 := MPSHorseshoe.Proofs.norm_unitPt θ

/-- If there are at least two outer parts, none goes around: it would cover the outer circle alone. -/
theorem exists_missed_ray {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) (j : Fin F.m) :
    ∃ φ₀ : ℝ, ∀ z ∈ F.extComp j, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀ := by
  by_contra hcon
  push Not at hcon
  have hρ : 0 < R - 1 := by linarith
  -- another part
  obtain ⟨j', hj'⟩ : ∃ j' : Fin F.m, j' ≠ j := by
    have : Nontrivial (Fin F.m) := Fin.nontrivial_iff_two_le.2 hm
    exact exists_ne j
  refine F.ext_essential j' ?_
  intro Q hQ
  have hQn : ‖Q‖ = R := by simpa [circleSet] using hQ
  have hQe : Q = R • unitPt (Complex.arg Q) := by
    apply Complex.ext
    · rw [Complex.smul_re, unitPt_re, smul_eq_mul, ← hQn, Complex.norm_mul_cos_arg]
    · rw [Complex.smul_im, unitPt_im, smul_eq_mul, ← hQn, Complex.norm_mul_sin_arg]
  obtain ⟨z, hz, hzp⟩ := hcon (Complex.arg Q)
  have hzann := F.ext_in_annulus j hz
  have hz1 : ‖z‖ ≤ R := by simpa [closedDisk] using hzann.1
  have hz2 : R - 1 ≤ ‖z‖ := by simpa [omegaExt, openDisk] using hzann.2
  have hzpos : 0 < ‖z‖ := by linarith
  have hze : z = ‖z‖ • unitPt (Complex.arg Q) := by
    have h1 : ((R - 1) / ‖z‖) • z = (R - 1) • unitPt (Complex.arg Q) := hzp
    have h2 := congrArg (fun w : ℂ => (‖z‖ / (R - 1)) • w) h1
    simp only [smul_smul] at h2
    rw [div_mul_div_cancel₀ hρ.ne', div_self hzpos.ne', one_smul, div_mul_cancel₀ _ hρ.ne'] at h2
    exact h2
  refine ⟨z, Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hj'.symm, Finset.mem_univ _⟩, hz⟩, ?_⟩
  have hd : z - Q = (‖z‖ - R) • unitPt (Complex.arg Q) := by
    rw [sub_smul, ← hze, ← hQe]
  rw [dist_eq_norm, hd, norm_smul, norm_unitPt_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- With at least two outer parts, every part owns a terminal. -/
private theorem exists_owned {R : ℝ} (F : FiniteForest R) (hm : 2 ≤ F.m) (j : Fin F.m) :
    ∃ (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = j := by
  have : Nontrivial (Fin F.m) := Fin.nontrivial_iff_two_le.2 hm
  have : Nontrivial (Fin F.m ⊕ Fin F.r) := Sum.inl_injective.nontrivial
  obtain ⟨b, hb⟩ := F.isTree.connected.preconnected.exists_adj_of_nontrivial (Sum.inl j)
  rcases hb with ⟨i, ℓ, h1, _⟩ | ⟨i, ℓ, h1, _⟩
  · exact ⟨i, ℓ, (Sum.inl.inj h1).symm⟩
  · cases h1

/-- With at least two outer parts, every part touches the inner circle. -/
private theorem exists_touch {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) (j : Fin F.m) :
    ∃ z ∈ F.extComp j, ‖z‖ = R - 1 := by
  obtain ⟨i, ℓ, rfl⟩ := exists_owned F hm j
  refine ⟨_, F.attached i ℓ, ?_⟩
  rw [norm_smul, norm_unitPt_one, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- The least and the greatest attachment angle of a compact subset of the cover. -/
private theorem exists_extreme_attachments {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hne : ∃ p : ℝ, ((1 : ℝ), p) ∈ K) :
    ∃ u v : ℝ, ((1 : ℝ), u) ∈ K ∧ ((1 : ℝ), v) ∈ K ∧ ∀ p : ℝ, ((1 : ℝ), p) ∈ K → u ≤ p ∧ p ≤ v := by
  have hc : IsCompact {p : ℝ | ((1 : ℝ), p) ∈ K} := by
    have h1 : {p : ℝ | ((1 : ℝ), p) ∈ K} = Prod.snd '' (K ∩ {X : ℝ × ℝ | X.1 = 1}) := by
      ext p
      constructor
      · intro hp
        exact ⟨(1, p), ⟨hp, rfl⟩, rfl⟩
      · rintro ⟨⟨s, q⟩, ⟨hX, hs⟩, rfl⟩
        have hs' : s = 1 := hs
        subst hs'
        exact hX
    rw [h1]
    exact (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨u, hu⟩ := hc.exists_isLeast hne
  obtain ⟨v, hv⟩ := hc.exists_isGreatest hne
  exact ⟨u, v, hu.1, hv.1, fun p hp => ⟨hu.2 hp, hv.2 hp⟩⟩

/-- A periodic function on the integers has a greatest value. -/
private theorem exists_max_of_periodic {g : ℤ → ℝ} {m : ℕ} (hm : 0 < m) (hg : ∀ i, g (i + m) = g i) :
    ∃ i₀ : ℤ, ∀ i, g i ≤ g i₀ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j : Fin m => g j
  refine ⟨j₀, fun i => ?_⟩
  have hper : Function.Periodic g (m : ℤ) := hg
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 : g (i % m) = g i := by
    have h2 := hper.sub_zsmul_eq (x := i) (i / m)
    rw [← h2]
    congr 1
    have := Int.emod_add_mul_ediv i m
    simp only [smul_eq_mul]
    linarith [mul_comm (i / (m : ℤ)) (m : ℤ)]
  have h3 := Int.emod_nonneg i hm'.ne'
  have h4 := Int.emod_lt_of_pos i hm'
  have h5 := hj₀ ⟨(i % m).toNat, by omega⟩
  have h6 : (((i % m).toNat : ℕ) : ℤ) = i % m := Int.toNat_of_nonneg h3
  simp only [h6, h1] at h5
  exact h5

/-- Renaming the outer parts and renumbering the terminals keeps the incidence graph a tree. -/
private theorem isTree_rename {m r : ℕ} {k : Fin r → ℕ} {owner : (i : Fin r) → Fin (k i) → Fin m}
    (h : (incidenceGraph owner).IsTree) (e : Fin m ≃ Fin m) (σ : (i : Fin r) → Fin (k i) ≃ Fin (k i)) :
    (incidenceGraph fun i ℓ => e.symm (owner i (σ i ℓ))).IsTree := by
  let f : incidenceGraph (fun i ℓ => e.symm (owner i (σ i ℓ))) ≃g incidenceGraph owner :=
    { toEquiv := Equiv.sumCongr e (Equiv.refl _)
      map_rel_iff' := by
        intro a b
        constructor
        · rintro (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩)
          · refine Or.inl ⟨i, (σ i).symm ℓ, ?_, ?_⟩
            · apply (Equiv.sumCongr e (Equiv.refl _)).injective
              rw [h1]; simp
            · apply (Equiv.sumCongr e (Equiv.refl _)).injective
              rw [h2]; simp
          · refine Or.inr ⟨i, (σ i).symm ℓ, ?_, ?_⟩
            · apply (Equiv.sumCongr e (Equiv.refl _)).injective
              rw [h1]; simp
            · apply (Equiv.sumCongr e (Equiv.refl _)).injective
              rw [h2]; simp
        · rintro (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩)
          · refine Or.inl ⟨i, σ i ℓ, ?_, ?_⟩
            · rw [h1]; simp
            · rw [h2]; simp
          · refine Or.inr ⟨i, σ i ℓ, ?_, ?_⟩
            · rw [h1]; simp
            · rw [h2]; simp }
  exact f.isTree_iff.2 h

/-- Later arcs lie to the right of earlier ones. -/
private theorem right_lt_left {uL uR : ℤ → ℝ} (hle : ∀ i, uL i ≤ uR i) (hlt : ∀ i, uR i < uL (i + 1)) (i : ℤ) (n : ℕ) :
    uR i < uL (i + 1 + n) := by
  induction n with
  | zero => simpa using hlt i
  | succ n ih =>
    have h1 := hle (i + 1 + n)
    have h2 := hlt (i + 1 + n)
    have h3 : i + 1 + ((n + 1 : ℕ) : ℤ) = i + 1 + n + 1 := by push_cast; ring
    rw [h3]
    linarith

/-- The arcs from the least to the greatest attachment of the parts `i₀, …, i₀ + m - 1`, with the terminals of the forest
    renumbered from the start of the first arc. -/
private theorem exists_arcForest {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m)
    {K : ℤ → Set (ℝ × ℝ)} {uL uR : ℤ → ℝ} (hle : ∀ i, uL i ≤ uR i) (hlt : ∀ i, uR i < uL (i + 1))
    (hperL : ∀ i, uL (i + F.m) = uL i + 2 * Real.pi)
    (hatt : ∀ i, ∀ p : ℝ, ((1 : ℝ), p) ∈ K i → uL i ≤ p ∧ p ≤ uR i) (i₀ : ℤ) (e : Fin F.m ≃ Fin F.m)
    (hproj : ∀ j : Fin F.m, (fun X => (R - 1) • projExt X) '' K (i₀ + j) = F.extComp (e j))
    (hIn : ∀ i, ∀ X ∈ K i, 1 ≤ X.1) :
    ∃ P : PlanarArcForest F.m F.r, (∀ j : Fin F.m, P.arcL j = uL (i₀ + j)) ∧ (∀ j : Fin F.m, P.arcR j = uR (i₀ + j)) ∧
      ∀ i : Fin F.r, ∃ (hkEq : P.k i = F.k i) (σ : Fin (F.k i) ≃ Fin (F.k i)), ∀ ℓ : Fin (F.k i),
        (if h : (Fin.cast hkEq.symm ℓ).val + 1 < P.k i then
           P.compGapLen i ⟨(Fin.cast hkEq.symm ℓ).val, Nat.lt_sub_of_add_lt h⟩
         else P.compRootGapLen i) = 2 * halfGap (F.terms i) (σ ℓ) := by
  have hρ : 0 < R - 1 := by linarith
  choose S σ hS1 hS2 hS3 using fun i => exists_window (F.terms i) (uL i₀)
  -- every arc lies in the window
  have hwin : ∀ j : Fin F.m, uL i₀ ≤ uL (i₀ + j) ∧ uR (i₀ + j) < uL i₀ + 2 * Real.pi := by
    intro j
    constructor
    · rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · simp [h0]
      · have h1 := right_lt_left hle hlt i₀ (j.val - 1)
        have h2 : i₀ + 1 + ((j.val - 1 : ℕ) : ℤ) = i₀ + j := by omega
        rw [h2] at h1
        linarith [hle i₀]
    · have h1 := right_lt_left hle hlt (i₀ + j) (F.m - 1 - j.val)
      have hj := j.isLt
      have h2 : i₀ + j + 1 + ((F.m - 1 - j.val : ℕ) : ℤ) = i₀ + F.m := by omega
      rw [h2, hperL] at h1
      exact h1
  -- every terminal lies in the arc of its owner
  have hterm : ∀ (i : Fin F.r) (ℓ : Fin (F.k i)),
      uL (i₀ + (e.symm (F.owner i (σ i ℓ)) : Fin F.m)) ≤ (S i).angle ℓ ∧
        (S i).angle ℓ ≤ uR (i₀ + (e.symm (F.owner i (σ i ℓ)) : Fin F.m)) := by
    intro i ℓ
    set j := e.symm (F.owner i (σ i ℓ)) with hj
    have h1 := F.attached i (σ i ℓ)
    have h2 : F.owner i (σ i ℓ) = e j := by rw [hj]; simp
    rw [h2, ← hproj j] at h1
    obtain ⟨⟨s, p⟩, hX, hXe⟩ := h1
    have hs1 : (1 : ℝ) ≤ s := hIn _ _ hX
    have h3 : s • unitPt p = unitPt ((F.terms i).angle (σ i ℓ)) :=
      smul_right_injective ℂ hρ.ne' hXe
    have hs : s = 1 := by
      have h4 := congrArg norm h3
      rw [norm_smul, norm_unitPt_one, norm_unitPt_one, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at h4
      exact h4
    subst hs
    rw [one_smul] at h3
    obtain ⟨z, hz⟩ := exists_int_of_unitPt_eq h3
    obtain ⟨y, hy⟩ := hS2 i ℓ
    obtain ⟨hp1, hp2⟩ := hatt _ p hX
    obtain ⟨hw1, hw2⟩ := hwin j
    obtain ⟨ha1, ha2⟩ := hS1 i ℓ
    have hpi := Real.pi_pos
    have hzy : z = y := by
      have hdiff : p - (S i).angle ℓ = 2 * Real.pi * ((z - y : ℤ) : ℝ) := by
        push_cast; rw [hz, hy]; ring
      have h5 : ((z - y : ℤ) : ℝ) < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h6 : (-1 : ℝ) < ((z - y : ℤ) : ℝ) := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h7 : z - y < 1 := by exact_mod_cast h5
      have h8 : -1 < z - y := by exact_mod_cast h6
      omega
    have hpe : p = (S i).angle ℓ := by rw [hz, hy, hzy]
    rw [← hpe]
    exact ⟨hp1, hp2⟩
  let P : PlanarArcForest F.m F.r :=
    { hm := hm
      arcL := fun j => uL (i₀ + j)
      arcR := fun j => uR (i₀ + j)
      arc_le := fun j => hle _
      arc_lt_next := by
        intro j h
        have h1 := hlt (i₀ + j)
        have h2 : i₀ + ((j.val + 1 : ℕ) : ℤ) = i₀ + j + 1 := by push_cast; ring
        show uR (i₀ + j) < uL (i₀ + ((j.val + 1 : ℕ) : ℤ))
        rw [h2]
        exact h1
      arc_span := by
        have h1 := (hwin ⟨F.m - 1, by omega⟩).2
        simpa using h1
      k := F.k
      hk := F.hk
      term := fun i => (S i).angle
      term_strictMono := fun i => (S i).strictMono
      term_owner := fun i ℓ => e.symm (F.owner i (σ i ℓ))
      term_in_arc := hterm
      owner_injective := fun i => e.symm.injective.comp ((F.owner_injective i).comp (σ i).injective)
      isTree := isTree_rename F.isTree e σ }
  refine ⟨P, fun _ => rfl, fun _ => rfl, fun i => ⟨rfl, σ i, fun ℓ => ?_⟩⟩
  rw [← hS3 i ℓ]
  by_cases h : ℓ.val + 1 < F.k i
  · have h' : (Fin.cast (rfl : P.k i = F.k i).symm ℓ).val + 1 < P.k i := h
    rw [dite_eq_left h', halfGap, dite_eq_left h]
    show (S i).angle ⟨ℓ.val + 1, h⟩ - (S i).angle ℓ = _
    ring
  · have h' : ¬(Fin.cast (rfl : P.k i = F.k i).symm ℓ).val + 1 < P.k i := h
    rw [dite_eq_right h', halfGap, dite_eq_right h]
    have h1 : ℓ = ⟨F.k i - 1, by have := F.hk i; omega⟩ := by
      apply Fin.ext
      have := ℓ.isLt
      show ℓ.val = F.k i - 1
      omega
    show (S i).angle ⟨0, _⟩ + 2 * Real.pi - (S i).angle ⟨F.k i - 1, _⟩ = _
    rw [← h1]
    ring

theorem exists_orderedForest {R : ℝ} (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) :
    Nonempty (OrderedForest F hm) := by
  obtain ⟨c, K, ψ, -, hbij, hKper, hψper, hK, hKψ, hKlt, hcontact, -⟩ :=
    exists_cyclic_order hR hm F.ext_compact F.ext_connected F.ext_in_annulus F.ext_finite F.ext_disjoint F.ext_covers
      F.ext_essential (exists_missed_ray hR F hm) (exists_touch hR F hm)
  have hρ : 0 < R - 1 := by linarith
  have hpi := Real.pi_pos
  have hne : ∀ i, ∃ p : ℝ, ((1 : ℝ), p) ∈ K i := by
    intro i
    obtain ⟨-, -, hIn, hproj, -, -⟩ := hK i
    obtain ⟨z, hz, hzn⟩ := exists_touch hR F hm (c i)
    rw [← hproj] at hz
    obtain ⟨⟨s, p⟩, hX, rfl⟩ := hz
    have hs1 : (1 : ℝ) ≤ s := (hIn _ hX).1
    have hs : s = 1 := by
      simp only [projExt] at hzn
      rw [norm_smul, norm_smul, norm_unitPt_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ,
        abs_of_pos (by linarith)] at hzn
      exact mul_left_cancel₀ hρ.ne' (by rw [hzn, mul_one])
    subst hs
    exact ⟨p, hX⟩
  choose uL uR huL huR hatt using fun i => exists_extreme_attachments (hK i).1 (hne i)
  have hle : ∀ i, uL i ≤ uR i := fun i => (hatt i _ (huL i)).2
  have hlt : ∀ i, uR i < uL (i + 1) := fun i => hKlt i _ _ (huR i) (huL (i + 1))
  have hshift : ∀ i p, ((1 : ℝ), p) ∈ K i → ((1 : ℝ), p + 2 * Real.pi) ∈ K (i + F.m) := by
    intro i p hp
    rw [hKper]
    exact ⟨_, hp, rfl⟩
  have hshift' : ∀ i p, ((1 : ℝ), p) ∈ K (i + F.m) → ((1 : ℝ), p - 2 * Real.pi) ∈ K i := by
    intro i p hp
    rw [hKper] at hp
    obtain ⟨⟨s, q⟩, hX, hXe⟩ := hp
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hXe
    simp only at h1 h2
    subst h1
    rw [← h2, add_sub_cancel_right]
    exact hX
  have hperL : ∀ i, uL (i + F.m) = uL i + 2 * Real.pi := by
    intro i
    have h1 := (hatt _ _ (hshift i _ (huL i))).1
    have h2 := (hatt _ _ (hshift' i _ (huL (i + F.m)))).1
    linarith
  have hperR : ∀ i, uR (i + F.m) = uR i + 2 * Real.pi := by
    intro i
    have h1 := (hatt _ _ (hshift i _ (huR i))).2
    have h2 := (hatt _ _ (hshift' i _ (huR (i + F.m)))).2
    linarith
  -- the gap before `i₀` is a largest one
  obtain ⟨i₀, hi₀⟩ := exists_max_of_periodic (g := fun i => uL i - uR (i - 1)) (m := F.m) (by omega) (by
    intro i
    have h1 : i + F.m - 1 = i - 1 + F.m := by ring
    simp only [h1, hperL, hperR]
    ring)
  let e : Fin F.m ≃ Fin F.m := Equiv.ofBijective _ (hbij i₀)
  have he : ∀ j : Fin F.m, e j = c (i₀ + j) := fun j => rfl
  obtain ⟨P, hPL, hPR, hPt⟩ := exists_arcForest hR F hm hle hlt hperL hatt i₀ e
    (fun j => by rw [he]; exact (hK _).2.2.2.1) (fun i X hX => ((hK i).2.2.1 X hX).1)
  have hψL : ∀ i, ψ (i - 1) ≤ uL i := fun i => (hKψ i _ (huL i)).1
  have hψR : ∀ i, uR i ≤ ψ i := fun i => (hKψ i _ (huR i)).2
  -- the omitted gap
  have hlast : i₀ + ((F.m - 1 : ℕ) : ℤ) = i₀ - 1 + F.m := by omega
  have hom : P.omittedGapLen = uL i₀ - uR (i₀ - 1) := by
    simp only [PlanarArcForest.omittedGapLen, hPL, hPR]
    rw [hlast, hperR]
    simp
  have hsucc : ∀ j : ℕ, i₀ + ((j + 1 : ℕ) : ℤ) = i₀ + j + 1 := fun j => by push_cast; ring
  have hgap : ∀ j : Fin (F.m - 1), P.gapLen j = uL (i₀ + j + 1) - uR (i₀ + j) := by
    intro j
    simp only [PlanarArcForest.gapLen, PlanarArcForest.gapRight, PlanarArcForest.gapLeft, hPL, hPR]
    rw [hsucc]
  have hgap_le : ∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen := by
    intro j
    have h1 := hi₀ (i₀ + j + 1)
    simp only [add_sub_cancel_right] at h1
    rw [hgap, hom]
    exact h1
  have hgap_pi : ∀ j : Fin (F.m - 1), P.gapLen j ≤ Real.pi := by
    intro j
    have h1 := hgap_le j
    have hj := j.isLt
    have h2 := arcL_mono P (j₁ := ⟨0, by omega⟩) (j₂ := ⟨j.val, by omega⟩) (Fin.mk_le_mk.2 (Nat.zero_le _))
    have h3 := P.arc_le ⟨j.val, by omega⟩
    have h4 := arcR_mono P (j₁ := ⟨j.val + 1, by omega⟩) (j₂ := ⟨F.m - 1, by omega⟩) (Fin.mk_le_mk.2 (by omega))
    have h5 := P.arc_le ⟨j.val + 1, by omega⟩
    have h6 : P.gapLen j + P.omittedGapLen ≤ 2 * Real.pi := by
      simp only [PlanarArcForest.gapLen, PlanarArcForest.gapRight, PlanarArcForest.gapLeft,
        PlanarArcForest.omittedGapLen]
      linarith
    linarith
  -- half-planes at the transition angles
  have hplus : ∀ i, ∃ X ∈ K i, InHalfPlaneExt (ψ i) X := fun i =>
    let ⟨X, hX, hd⟩ := (hcontact i).1
    ⟨X, hX, inHalfPlaneExt_of_inDiskExt hR hd⟩
  have hminus : ∀ i, ∃ X ∈ K i, InHalfPlaneExt (ψ (i - 1)) X := fun i =>
    let ⟨X, hX, hd⟩ := (hcontact i).2
    ⟨X, hX, inHalfPlaneExt_of_inDiskExt hR hd⟩
  have hIn : ∀ i, ∀ X ∈ K i, InOtildeOne X := fun i X hX => ((hK i).2.2.1 X hX).1
  have hconn : ∀ i, IsConnected (K i) := fun i => (hK i).2.1
  have hcov : ∀ i, HasSmallCovers dExt (K i) (H1Real (F.extComp (c i)) / (R - 1)) := fun i => (hK i).2.2.2.2.1
  -- the reaches at the gaps
  have hgap_eq : ∀ j : ℕ, (hj : j < F.m - 1) →
      ψ (i₀ + j) - uR (i₀ + j) ≤ Real.pi ∧ uL (i₀ + j + 1) - ψ (i₀ + j) ≤ Real.pi := by
    intro j hj
    have h1 := hgap_pi ⟨j, hj⟩
    rw [hgap] at h1
    have h2 := hψR (i₀ + j)
    have h3 := hψL (i₀ + j + 1)
    rw [add_sub_cancel_right] at h3
    simp only at h1
    constructor <;> linarith
  have hmid : ∀ j : Fin F.m, 0 < j.val → j.val + 1 < F.m →
      uL (i₀ + j) - ψ (i₀ + j - 1) ≤ Real.pi ∧ ψ (i₀ + j) - uR (i₀ + j) ≤ Real.pi := by
    intro j h0 h1
    refine ⟨?_, (hgap_eq j.val (by omega)).1⟩
    have h2 := (hgap_eq (j.val - 1) (by omega)).2
    have h3 : i₀ + ((j.val - 1 : ℕ) : ℤ) = i₀ + j - 1 := by omega
    rw [h3, sub_add_cancel] at h2
    exact h2
  refine ⟨{
    P := P
    perm := e
    θm := fun j => uL (i₀ + j) - ψ (i₀ + j - 1)
    θp := fun j => ψ (i₀ + j) - uR (i₀ + j)
    gap_le := hgap_le
    reach_nonneg := fun j => ⟨sub_nonneg.2 (hψL _), sub_nonneg.2 (hψR _)⟩
    omitted_eq := ?_
    gap_eq := ?_
    terms_match := hPt
    end_first := ?_
    end_last := ?_
    middle_c064 := ?_
    middle_loose := ?_ }⟩
  · rw [hom]
    simp only [hlast, hψper, hperR]
    simp
  · intro j
    obtain ⟨h1, h2⟩ := hgap_eq j.val j.isLt
    simp only [hsucc, add_sub_cancel_right]
    refine ⟨h1, h2, ?_⟩
    rw [hgap]
    ring
  · have h1 := end_bound hR (hIn i₀) (hconn i₀) (hcov i₀) (huR i₀) (hcontact i₀).2 (hplus i₀)
    rw [he]
    simp only [hPL, hPR]
    simp only [Nat.cast_zero, add_zero]
    have h2 : uL i₀ - ψ (i₀ - 1) + (uR i₀ - uL i₀) = uR i₀ - ψ (i₀ - 1) := by ring
    rw [h2]
    exact h1
  · have h1 := end_bound_mirror hR (hIn (i₀ + ((F.m - 1 : ℕ) : ℤ))) (hconn _) (hcov _) (huL _) (hminus _)
      (hcontact _).1
    rw [he]
    simp only [hPL, hPR]
    have h2 : ∀ i, ψ i - uR i + (uR i - uL i) = ψ i - uL i := fun i => by ring
    rw [h2]
    exact h1
  · intro j h0 h1
    obtain ⟨h2, h3⟩ := hmid j h0 h1
    rw [he, hPL, hPR]
    exact middle_bound_c064 (hle _) (sub_nonneg.2 (hψL _)) h2 (sub_nonneg.2 (hψR _)) h3 (hIn _) (hconn _) (hcov _)
      (huL _) (huR _) (by rw [sub_sub_cancel]; exact hminus _) (by rw [add_sub_cancel]; exact hplus _)
  · intro j h0 h1
    obtain ⟨h2, h3⟩ := hmid j h0 h1
    rw [he, hPL, hPR]
    exact middle_bound_loose (hle _) (sub_nonneg.2 (hψL _)) h2 (sub_nonneg.2 (hψR _)) h3 (hIn _) (hconn _) (hcov _)
      (huL _) (huR _) (by rw [sub_sub_cancel]; exact hminus _) (by rw [add_sub_cancel]; exact hplus _)

end MPSHorseshoe.Forest
end
