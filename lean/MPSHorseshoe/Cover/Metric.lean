/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MPSHorseshoe.Proofs.Calibrations
public import MPSHorseshoe.Proofs.EndDualBase
public import MPSHorseshoe.Proofs.EndRElim
public import MPSHorseshoe.Planar.Nerve

/-!
# The path metric of the cover at small scale, and lengths of sets in the cover
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs

/-- At small angle the path metric of the cover is almost the distance in the plane. -/
theorem dExt_le_mul_dist {η : ℝ} (hη : 0 < η) : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ X Y : ℝ × ℝ,
    InOtildeOne X → InOtildeOne Y → |X.2 - Y.2| ≤ θ₀ →
      dExt X Y ≤ (1 + η) * dist (projExt X) (projExt Y) := by
  let q : ℝ := Real.sqrt (1 + η)
  have hq0 : 0 < q := by
    dsimp [q]
    exact Real.sqrt_pos.mpr (by linarith)
  have hqSq : q ^ 2 = 1 + η := by
    dsimp [q]
    exact Real.sq_sqrt (by linarith)
  have hq1 : 1 < q := by
    nlinarith only [hq0, hqSq, hη]
  have hc0 : 1 / q < Real.cos 0 := by
    simpa only [Real.cos_zero] using (div_lt_one hq0).mpr hq1
  have hcc : Filter.Tendsto Real.cos (nhds (0 : ℝ)) (nhds (Real.cos 0)) :=
    Real.continuous_cos.continuousAt
  have hsmall : ∀ᶠ t : ℝ in nhds (0 : ℝ), 1 / q < Real.cos t :=
    hcc.eventually (Ioi_mem_nhds hc0)
  obtain ⟨δ, hδ, hδcos⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hcos : ∀ t : ℝ, 0 ≤ t → t ≤ δ / 2 → 1 / q < Real.cos t := by
    intro t ht htδ
    apply hδcos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
    linarith
  refine ⟨δ / 2, by positivity, ?_⟩
  intro X Y hX hY hangle
  change 1 ≤ X.1 at hX
  change 1 ≤ Y.1 at hY
  let θ : ℝ := |X.2 - Y.2|
  have hθ0 : 0 ≤ θ := abs_nonneg _
  have hθδ : θ ≤ δ / 2 := hangle
  by_cases hch : θ ≤ gammaRad X.1 + gammaRad Y.1
  · have heq : dExt X Y = dist (projExt X) (projExt Y) := by
      rw [dExt_eq_chord hch, dist_projExt]
    rw [heq]
    nlinarith only [mul_nonneg hη.le (dist_nonneg (x := projExt X) (y := projExt Y))]
  have hwrap : gammaRad X.1 + gammaRad Y.1 < θ := lt_of_not_ge hch
  have hγX : 0 ≤ gammaRad X.1 := gammaRad_nonneg _
  have hγY : 0 ≤ gammaRad Y.1 := gammaRad_nonneg _
  have hγXθ : gammaRad X.1 ≤ θ := by
    linarith only [hwrap, hγY]
  have hγYθ : gammaRad Y.1 ≤ θ := by
    linarith only [hwrap, hγX]
  have htan : ∀ t : ℝ, 0 ≤ t → t ≤ θ → Real.tan t ≤ q * t := by
    intro t ht0 ht
    have hc := hcos t ht0 (ht.trans hθδ)
    have hcpos : 0 < Real.cos t :=
      lt_trans (one_div_pos.mpr hq0) hc
    have hc' : 1 < Real.cos t * q := (div_lt_iff₀ hq0).mp hc
    have hm : 0 ≤ t * (Real.cos t * q - 1) :=
      mul_nonneg ht0 (by linarith only [hc'])
    have hs : Real.sin t ≤ t := sin_le_self_nonneg ht0
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_iff₀ hcpos).mpr
    nlinarith only [hs, hm]
  have hupper : dExt X Y ≤ q * θ := by
    rw [dExt_eq_wrap hwrap, F1_eq_tan_sub hX, F1_eq_tan_sub hY]
    have htX := htan (gammaRad X.1) hγX hγXθ
    have htY := htan (gammaRad Y.1) hγY hγYθ
    have hm : 0 ≤ (q - 1) * (θ - gammaRad X.1 - gammaRad Y.1) :=
      mul_nonneg (by linarith only [hq1]) (by linarith only [hwrap])
    nlinarith only [htX, htY, hm]
  have hsin : θ / q ≤ Real.sin θ := by
    have hs := nonneg_of_hasDerivAt_nonneg
      (f := fun t : ℝ => Real.sin t - t / q)
      (f' := fun t : ℝ => Real.cos t - 1 / q)
      hθ0
      (by simp)
      (by
        intro t ht
        exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const q))
      (by
        intro t ht
        exact sub_nonneg.mpr (hcos t ht.1 (ht.2.trans hθδ)).le)
    exact sub_nonneg.mp hs
  let D : ℝ := dist (projExt X) (projExt Y)
  have hD0 : 0 ≤ D := dist_nonneg
  have hxy : 1 ≤ X.1 * Y.1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)
    nlinarith only [hX, hY, hm]
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hprod : 0 ≤ (X.1 * Y.1 - 1) * (1 - Real.cos θ) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hc1)
  have hDSq :
      D ^ 2 = X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos θ := by
    dsimp only [D, θ]
    rw [dist_eq_norm, norm_sub_projExt_sq, Real.cos_abs]
  have hDlower : 2 - 2 * Real.cos θ ≤ D ^ 2 := by
    nlinarith only [hDSq, hprod, sq_nonneg (X.1 - Y.1)]
  have hsinSq : Real.sin θ ^ 2 ≤ D ^ 2 := by
    nlinarith only [hDlower, Real.sin_sq_add_cos_sq θ,
      sq_nonneg (1 - Real.cos θ)]
  have hsinD : Real.sin θ ≤ D := by
    by_contra hn
    have hlt : D < Real.sin θ := lt_of_not_ge hn
    have hp : 0 < (Real.sin θ - D) * (Real.sin θ + D) :=
      mul_pos (sub_pos.mpr hlt) (by linarith only [hlt, hD0])
    nlinarith only [hsinSq, hp]
  have hθD : θ ≤ q * D := by
    calc
      θ ≤ D * q := (div_le_iff₀ hq0).mp (hsin.trans hsinD)
      _ = q * D := mul_comm _ _
  calc
    dExt X Y ≤ q * θ := hupper
    _ ≤ q * (q * D) := mul_le_mul_of_nonneg_left hθD hq0.le
    _ = (1 + η) * D := by rw [← mul_assoc, ← pow_two, hqSq]

/-- `dExt` is continuous in both arguments on the cover. -/
theorem continuousOn_dExt :
    ContinuousOn (fun Z : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.1 Z.2)
      {Z | InOtildeOne Z.1 ∧ InOtildeOne Z.2} := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {Z | InOtildeOne Z.1 ∧ InOtildeOne Z.2}
  change ContinuousOn (fun Z : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.1 Z.2) S
  intro Z hZ
  have h₁ : ContinuousOn
      (fun W : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.1 W.1) S :=
    (continuousOn_dExt_snd Z.1 hZ.1).comp
      continuous_fst.continuousOn (fun W hW => hW.1)
  have h₂ : ContinuousOn
      (fun W : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.2 W.2) S :=
    (continuousOn_dExt_snd Z.2 hZ.2).comp
      continuous_snd.continuousOn (fun W hW => hW.2)
  have hlim : Filter.Tendsto
      (fun W : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.1 W.1 + dExt Z.2 W.2)
      (nhdsWithin Z S) (nhds (0 : ℝ)) := by
    have h := (h₁.add h₂) Z hZ
    change Filter.Tendsto
      (fun W : (ℝ × ℝ) × (ℝ × ℝ) => dExt Z.1 W.1 + dExt Z.2 W.2)
      (nhdsWithin Z S)
      (nhds (dExt Z.1 Z.1 + dExt Z.2 Z.2)) at h
    simpa only [dExt_self, zero_add] using h
  change Filter.Tendsto
    (fun W : (ℝ × ℝ) × (ℝ × ℝ) => dExt W.1 W.2)
    (nhdsWithin Z S) (nhds (dExt Z.1 Z.2))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : ∀ᶠ W in nhdsWithin Z S,
      dExt Z.1 W.1 + dExt Z.2 W.2 < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  have hmem : ∀ᶠ W in nhdsWithin Z S, W ∈ S :=
    self_mem_nhdsWithin
  refine (he.and hmem).mono ?_
  intro W hW
  rcases hW with ⟨hWε, hW⟩
  have h₃ := dExt_triangle hW.1 hZ.1 hW.2
  have h₄ := dExt_triangle hZ.1 hZ.2 hW.2
  have h₅ := dExt_triangle hZ.1 hW.1 hZ.2
  have h₆ := dExt_triangle hW.1 hW.2 hZ.2
  rw [dExt_symm W.1 Z.1] at h₃
  rw [dExt_symm W.2 Z.2] at h₆
  rw [Real.dist_eq]
  apply lt_of_le_of_lt ?_ hWε
  apply abs_le.mpr
  constructor <;> linarith

/-- Extract a countable cover with real diameter bounds and controlled finite partial sums. -/
private theorem exists_countable_dExt_cover {K : Set (ℝ × ℝ)}
    (hIn : ∀ X ∈ K, InOtildeOne X) (hfin : H1Ext K ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : ℕ → Set (ℝ × ℝ)) (w : ℕ → ℝ),
      (∀ n, U n ⊆ K) ∧
      K ⊆ ⋃ n, U n ∧
      (∀ n, 0 ≤ w n) ∧
      (∀ n, w n ≤ ε) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dExt x y ≤ w n) ∧
      (∀ t : Finset ℕ, ∑ n ∈ t, w n ≤ (H1Ext K).toReal + ε) := by
  classical
  have hδ : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hlevel :
      (⨅ (U : ℕ → Set (ℝ × ℝ)) (_ : K ⊆ ⋃ n, U n)
        (_ : ∀ n, diamExt (U n) ≤ ENNReal.ofReal ε),
        ∑' n, diamExt (U n)) ≤ H1Ext K := by
    unfold H1Ext
    exact le_iSup_of_le (ENNReal.ofReal ε) (le_iSup_of_le hδ le_rfl)
  have hlt :
      (⨅ (U : ℕ → Set (ℝ × ℝ)) (_ : K ⊆ ⋃ n, U n)
        (_ : ∀ n, diamExt (U n) ≤ ENNReal.ofReal ε),
        ∑' n, diamExt (U n)) < H1Ext K + ENNReal.ofReal ε :=
    hlevel.trans_lt (ENNReal.lt_add_right hfin hδ.ne')
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcover, hU'⟩ := iInf_lt_iff.mp hU
  obtain ⟨hdiam, hsum⟩ := iInf_lt_iff.mp hU'
  have hdiamfin : ∀ n, diamExt (U n) ≠ ⊤ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
  have hBfin : H1Ext K + ENNReal.ofReal ε ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
  refine ⟨fun n => U n ∩ K, fun n => (diamExt (U n)).toReal,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    exact hx.2
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨n, ⟨hn, hx⟩⟩
  · intro n
    exact ENNReal.toReal_nonneg
  · intro n
    simpa only [ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam n))
  · intro n x hx y hy
    have hxy : ENNReal.ofReal (dExt x y) ≤ diamExt (U n) := by
      unfold diamExt
      exact le_iSup_of_le x (le_iSup_of_le hx.1
        (le_iSup_of_le y (le_iSup_of_le hy.1 le_rfl)))
    have hd0 : 0 ≤ dExt x y := dExt_nonneg (hIn x hx.2) (hIn y hy.2)
    simpa only [ENNReal.toReal_ofReal hd0] using
      (ENNReal.toReal_mono (hdiamfin n) hxy)
  · intro t
    have ht :
        ∑ n ∈ t, diamExt (U n) ≤ H1Ext K + ENNReal.ofReal ε :=
      (ENNReal.sum_le_tsum t).trans hsum.le
    have ht' := ENNReal.toReal_mono hBfin ht
    rw [ENNReal.toReal_sum (fun n hn => hdiamfin n),
      ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at ht'
    exact ht'

/-- Compactify a countable small cover, allowing room for summably small thickenings. -/
private theorem compactify_countable_dExt_cover {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X)
    {L ε : ℝ} (hε : 0 < ε)
    {U : ℕ → Set (ℝ × ℝ)} {w : ℕ → ℝ}
    (hUK : ∀ n, U n ⊆ K)
    (hcover : K ⊆ ⋃ n, U n)
    (hw0 : ∀ n, 0 ≤ w n)
    (hwsmall : ∀ n, w n ≤ ε / 4)
    (hdiam : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dExt x y ≤ w n)
    (hsum : ∀ t : Finset ℕ, ∑ n ∈ t, w n ≤ L + ε / 4) :
    ∃ (n : ℕ) (V : Fin n → Set (ℝ × ℝ)) (v : Fin n → ℝ),
      (∀ i, IsCompact (V i)) ∧
      (∀ i, (V i).Nonempty) ∧
      (⋃ i, V i) = K ∧
      (∀ i, 0 ≤ v i) ∧
      (∀ i, v i ≤ ε) ∧
      (∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dExt x y ≤ v i) ∧
      ∑ i, v i ≤ L + ε := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨r, hrpos, hrsum⟩ :=
    (Set.countable_univ : (Set.univ : Set ℕ).Countable).exists_pos_forall_sum_le
      (show (0 : ℝ) < ε / 8 by positivity)
  have hrsmall (n : ℕ) : r n ≤ ε / 8 := by
    simpa using hrsum {n} (Set.subset_univ _)
  let J := {n : ℕ // (U n).Nonempty}
  let O : J → Set K :=
    fun n => {y | ∃ x ∈ U n.1, dExt x y.1 < r n.1}
  let v : J → ℝ := fun n => w n.1 + 2 * r n.1
  have hcont (x : ℝ × ℝ) (hx : InOtildeOne x) :
      Continuous (fun y : K => dExt x y.1) :=
    (continuousOn_dExt_snd x hx).comp_continuous continuous_subtype_val
      (fun y => hIn y.1 y.2)
  have hOopen (n : J) : IsOpen (O n) := by
    have heq :
        O n = ⋃ x : U n.1, {y : K | dExt x.1 y.1 < r n.1} := by
      ext y
      constructor
      · rintro ⟨x, hx, hy⟩
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hy⟩
      · intro hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
        exact ⟨x.1, x.2, hx⟩
    rw [heq]
    apply isOpen_iUnion
    intro x
    exact isOpen_lt (hcont x.1 (hIn x.1 (hUK n.1 x.2))) continuous_const
  have hOcover : (Set.univ : Set K) ⊆ ⋃ n : J, O n := by
    intro y _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover y.2)
    refine Set.mem_iUnion.mpr ⟨⟨n, ⟨y.1, hn⟩⟩, ?_⟩
    exact ⟨y.1, hn, by simpa only [dExt_self] using hrpos n⟩
  have hv0 (n : J) : 0 ≤ v n := by
    exact add_nonneg (hw0 n.1)
      (mul_nonneg (by norm_num) (hrpos n.1).le)
  have hvsmall (n : J) : v n ≤ ε := by
    dsimp only [v]
    linarith [hwsmall n.1, hrsmall n.1]
  have hOdiam (n : J) (a : K) (ha : a ∈ O n)
      (b : K) (hb : b ∈ O n) : dExt a.1 b.1 ≤ v n := by
    rcases ha with ⟨x, hx, hxa⟩
    rcases hb with ⟨y, hy, hyb⟩
    have h₁ := dExt_triangle (hIn a.1 a.2)
      (hIn x (hUK n.1 hx)) (hIn b.1 b.2)
    have h₂ := dExt_triangle (hIn x (hUK n.1 hx))
      (hIn y (hUK n.1 hy)) (hIn b.1 b.2)
    have hxy := hdiam n.1 x hx y hy
    rw [dExt_symm a.1 x] at h₁
    dsimp only [v]
    linarith
  have hcldiam (n : J) (a : K) (ha : a ∈ closure (O n))
      (b : K) (hb : b ∈ closure (O n)) : dExt a.1 b.1 ≤ v n := by
    have hbnd : ∀ z ∈ O n, dExt z.1 b.1 ≤ v n := by
      intro z hz
      have hclosed : IsClosed {y : K | dExt z.1 y.1 ≤ v n} :=
        isClosed_le (hcont z.1 (hIn z.1 z.2)) continuous_const
      exact (closure_minimal (fun y hy => hOdiam n z hz y hy) hclosed) hb
    have hclosed : IsClosed {y : K | dExt b.1 y.1 ≤ v n} :=
      isClosed_le (hcont b.1 (hIn b.1 b.2)) continuous_const
    have hsubset : O n ⊆ {y : K | dExt b.1 y.1 ≤ v n} := by
      intro y hy
      change dExt b.1 y.1 ≤ v n
      rw [dExt_symm b.1 y.1]
      exact hbnd y hy
    have hh := (closure_minimal hsubset hclosed) ha
    change dExt b.1 a.1 ≤ v n at hh
    rw [dExt_symm b.1 a.1] at hh
    exact hh
  let C : J → Set (ℝ × ℝ) :=
    fun n => Subtype.val '' closure (O n)
  have hCcompact (n : J) : IsCompact (C n) := by
    exact (isClosed_closure.isCompact : IsCompact (closure (O n))).image
      continuous_subtype_val
  have hCnonempty (n : J) : (C n).Nonempty := by
    obtain ⟨x, hx⟩ := n.2
    have hxO : (⟨x, hUK n.1 hx⟩ : K) ∈ O n := by
      exact ⟨x, hx, by simpa only [dExt_self] using hrpos n.1⟩
    exact ⟨x, ⟨⟨x, hUK n.1 hx⟩, subset_closure hxO, rfl⟩⟩
  have hCsub (n : J) : C n ⊆ K := by
    rintro x ⟨y, hy, rfl⟩
    exact y.2
  have hCdiam (n : J) :
      ∀ x ∈ C n, ∀ y ∈ C n, dExt x y ≤ v n := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    exact hcldiam n a ha b hb
  obtain ⟨t, ht⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set K)).elim_finite_subcover
      O hOopen hOcover
  have hsum_image (f : ℕ → ℝ) :
      (∑ n ∈ t.image (fun n : J => n.1), f n) =
        ∑ n ∈ t, f n.1 := by
    exact Finset.sum_image (fun a ha b hb hab => Subtype.ext hab)
  have hwt : (∑ n ∈ t, w n.1) ≤ L + ε / 4 := by
    rw [← hsum_image w]
    exact hsum _
  have hrt : (∑ n ∈ t, r n.1) ≤ ε / 8 := by
    rw [← hsum_image r]
    exact hrsum _ (Set.subset_univ _)
  have hvt : (∑ n ∈ t, v n) ≤ L + ε := by
    calc
      (∑ n ∈ t, v n) =
          (∑ n ∈ t, w n.1) + 2 * (∑ n ∈ t, r n.1) := by
        simp only [v, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ L + ε := by linarith
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hvs : (∑ i : Fin (Fintype.card t), v (e i).1) ≤ L + ε := by
    calc
      (∑ i : Fin (Fintype.card t), v (e i).1) =
          ∑ i : t, v i.1 := e.sum_comp (fun i : t => v i.1)
      _ = ∑ n ∈ t, v n := by simp only [Finset.sum_coe_sort]
      _ ≤ L + ε := hvt
  refine ⟨Fintype.card t, fun i => C (e i).1, fun i => v (e i).1,
    ?_, ?_, ?_, ?_, ?_, ?_, hvs⟩
  · intro i
    exact hCcompact _
  · intro i
    exact hCnonempty _
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hCsub (e i).1 hi
    · intro x hx
      have hxt := ht
        (show (⟨x, hx⟩ : K) ∈ Set.univ from Set.mem_univ _)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxt
      obtain ⟨hnt, hnO⟩ := Set.mem_iUnion.mp hn
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨n, hnt⟩, ?_⟩
      change x ∈ C ((e (e.symm ⟨n, hnt⟩)).1)
      rw [e.apply_symm_apply]
      exact ⟨⟨x, hx⟩, subset_closure hnO, rfl⟩
  · intro i
    exact hv0 _
  · intro i
    exact hvsmall _
  · intro i
    exact hCdiam _

/-- A compact subset of the cover of finite length has small covers for its length. -/
theorem hasSmallCovers_of_H1Ext {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X)
    (hfin : H1Ext K ≠ ⊤) : HasSmallCovers dExt K (H1Ext K).toReal := by
  intro ε hε
  obtain ⟨U, w, hUK, hcover, hw0, hwsmall, hdiam, hsum⟩ :=
    exists_countable_dExt_cover hIn hfin (ε := ε / 4) (by positivity)
  exact compactify_countable_dExt_cover hK hIn hε
    hUK hcover hw0 hwsmall hdiam hsum

/-- Tripod bound in the cover. -/
theorem exists_tripod_ext {K : Set (ℝ × ℝ)} {L : ℝ} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L) {a b c : ℝ × ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ K, dExt a X + dExt X b + dExt X c ≤ L + ε := by
  obtain ⟨X, hX, h⟩ := exists_tripod (fun X => dExt_self) dExt_symm
    (fun x hx y hy z hz => dExt_triangle (hIn x hx) (hIn y hy) (hIn z hz)) hconn hcov ha hb hc hε
  exact ⟨X, hX, by rw [dExt_symm X b, dExt_symm X c]; exact h⟩

end MPSHorseshoe.Cover
end
