/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.Auxiliary
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Covers by finitely many small compact pieces

A compact set of finite length can be cut into finitely many small compact pieces whose diameters add up to
little more than its length. All lower bounds for lengths of connected sets in this project use only this.
-/

@[expose] public section

namespace MPSHorseshoe.Planar

/-- For every `ε > 0` the set `K` is a finite union of nonempty compact pieces that are small for the distance
    function `d` (sizes `w i ≤ ε`) and whose sizes add up to at most `L + ε`. -/
def HasSmallCovers {α : Type*} [TopologicalSpace α] (d : α → α → ℝ) (K : Set α) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (U : Fin n → Set α) (w : Fin n → ℝ),
    (∀ i, IsCompact (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = K ∧
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ ε) ∧
    (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i) ∧ ∑ i, w i ≤ L + ε

/-- Extract a countable, arbitrarily fine, nearly optimal diameter cover from Hausdorff measure. -/
private theorem exists_countable_small_ediam_cover {K : Set ℂ}
    (hfin : H1 K ≠ ⊤) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ t : ℕ → Set ℂ, K ⊆ ⋃ n, t n ∧
      (∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal δ) ∧
      (∑' n, Metric.ediam (t n)) < ENNReal.ofReal (H1Real K + a) := by
  classical
  have hsup (s : Set ℂ) :
      (⨆ (_ : s.Nonempty), Metric.ediam s) = Metric.ediam s := by
    by_cases hs : s.Nonempty
    · simp [hs]
    · have hs' : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
      simp [hs']
  have hformula :
      H1 K =
        ⨆ (r : ENNReal) (_ : 0 < r),
          ⨅ (t : ℕ → Set ℂ) (_ : K ⊆ ⋃ n, t n)
            (_ : ∀ n, Metric.ediam (t n) ≤ r),
            ∑' n, Metric.ediam (t n) := by
    simpa only [H1, ENNReal.rpow_one, hsup] using
      (MeasureTheory.Measure.hausdorffMeasure_apply (1 : ℝ) K)
  have hbudget_nonneg : 0 ≤ H1Real K + a :=
    add_nonneg ENNReal.toReal_nonneg ha.le
  have hbudget : H1 K < ENNReal.ofReal (H1Real K + a) := by
    apply (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hbudget_nonneg]
    change H1Real K < H1Real K + a
    linarith only [ha]
  have happrox :
      (⨅ (t : ℕ → Set ℂ) (_ : K ⊆ ⋃ n, t n)
        (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal δ),
        ∑' n, Metric.ediam (t n)) <
        ENNReal.ofReal (H1Real K + a) := by
    apply lt_of_le_of_lt ?_ hbudget
    rw [hformula]
    exact le_iSup_of_le (ENNReal.ofReal δ)
      (le_iSup_of_le (ENNReal.ofReal_pos.mpr hδ) le_rfl)
  rcases iInf_lt_iff.mp happrox with ⟨t, ht⟩
  rcases iInf_lt_iff.mp ht with ⟨hcover, ht⟩
  rcases iInf_lt_iff.mp ht with ⟨hsmall, hsum⟩
  exact ⟨t, hcover, hsmall, hsum⟩

/-- The geometric thickening radii are positive and individually small. -/
private theorem smallCover_radius_bounds {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    0 < ε / 8 * (1 / 2 : ℝ) ^ n ∧
      ε / 8 * (1 / 2 : ℝ) ^ n ≤ ε / 8 := by
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith only [ih]
  constructor
  · exact mul_pos (div_pos hε (by norm_num)) (pow_pos (by norm_num) n)
  · have hε8 : 0 ≤ ε / 8 := by
      linarith only [hε]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_le hε8

/-- Every finite initial sum of the diameter costs of the thickenings is at most `ε / 2`. -/
private theorem smallCover_radius_sum {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    (∑ n ∈ Finset.range N, 2 * (ε / 8 * (1 / 2 : ℝ) ^ n)) ≤ ε / 2 := by
  have hgeom : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, 2 * (ε / 8 * (1 / 2 : ℝ) ^ n)) =
        ε / 2 * (1 - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hgeom]
  have hprod : 0 ≤ ε * (1 / 2 : ℝ) ^ N :=
    mul_nonneg hε (pow_nonneg (by norm_num) N)
  nlinarith only [hprod]

/-- Closing a thickening increases a finite diameter by at most twice its radius. -/
private theorem dist_le_diam_add_of_mem_closure_thickening
    {t : Set ℂ} (ht : Metric.ediam t ≠ ⊤) {r : ℝ} {x y : ℂ}
    (hx : x ∈ closure (Metric.thickening r t))
    (hy : y ∈ closure (Metric.thickening r t)) :
    dist x y ≤ Metric.diam t + 2 * r := by
  have hnear : ∀ a ∈ Metric.thickening r t,
      ∀ b ∈ Metric.thickening r t,
        dist a b ≤ Metric.diam t + 2 * r := by
    intro a ha b hb
    rcases Metric.mem_thickening_iff.mp ha with ⟨u, hu, hau⟩
    rcases Metric.mem_thickening_iff.mp hb with ⟨v, hv, hbv⟩
    have hau' : dist a u ≤ r := by
      simpa only [dist_comm] using hau.le
    have hvb : dist v b ≤ r := by
      simpa only [dist_comm] using hbv.le
    calc
      dist a b ≤ dist a u + dist u b := dist_triangle _ _ _
      _ ≤ dist a u + (dist u v + dist v b) :=
        add_le_add (le_refl (dist a u)) (dist_triangle u v b)
      _ ≤ r + (Metric.diam t + r) :=
        add_le_add hau'
          (add_le_add (Metric.dist_le_diam_of_mem' ht hu hv) hvb)
      _ = Metric.diam t + 2 * r := by ring
  have hleft (b : ℂ) (hb : b ∈ Metric.thickening r t) :
      closure (Metric.thickening r t) ⊆
        {a : ℂ | dist a b ≤ Metric.diam t + 2 * r} :=
    closure_minimal (fun a ha => hnear a ha b hb)
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hright :
      closure (Metric.thickening r t) ⊆
        {b : ℂ | dist x b ≤ Metric.diam t + 2 * r} :=
    closure_minimal (fun b hb => hleft b hb hx)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  exact hright hy

/-- Turn a countable diameter cover into a finite cover by nonempty compact pieces. -/
private theorem finite_smallCover_of_countable_ediam {K : Set ℂ}
    (hK : IsCompact K) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (t : ℕ → Set ℂ) (hcover : K ⊆ ⋃ n, t n)
    (hsmall : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (ε / 4))
    (hsum : (∑' n, Metric.ediam (t n)) < ENNReal.ofReal (L + ε / 4)) :
    ∃ (n : ℕ) (U : Fin n → Set ℂ) (w : Fin n → ℝ),
      (∀ i, IsCompact (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = K ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ ε) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ w i) ∧
      ∑ i, w i ≤ L + ε := by
  classical
  by_cases hKe : K = ∅
  · refine ⟨0, (fun _ => ∅), (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · simp [hKe]
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · simpa using add_nonneg hL hε.le
  obtain ⟨p, hp⟩ : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  have hthick_cover :
      K ⊆ ⋃ n : ℕ, Metric.thickening (ε / 8 * (1 / 2 : ℝ) ^ n) (t n) := by
    intro x hx
    rcases Set.mem_iUnion.mp (hcover hx) with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr
      ⟨n, Metric.self_subset_thickening (smallCover_radius_bounds hε n).1 (t n) hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun n : ℕ => Metric.thickening (ε / 8 * (1 / 2 : ℝ) ^ n) (t n))
    (fun _ => Metric.isOpen_thickening) hthick_cover
  let N : ℕ := s.sup id + 1
  let r : ℕ → ℝ := fun n => ε / 8 * (1 / 2 : ℝ) ^ n
  let A : ℕ → Set ℂ := fun n => K ∩ closure (Metric.thickening (r n) (t n))
  let U : Fin N → Set ℂ := fun i =>
    if (A i).Nonempty then A i else {p}
  let w : Fin N → ℝ := fun i => Metric.diam (t i) + 2 * r i
  have hfinite (n : ℕ) : Metric.ediam (t n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsmall n)
  have hdiam_small (n : ℕ) : Metric.diam (t n) ≤ ε / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by linarith only [hε]) (hsmall n)
  have hw_nonneg (i : Fin N) : 0 ≤ w i := by
    change 0 ≤ Metric.diam (t i) + 2 * (ε / 8 * (1 / 2 : ℝ) ^ (i : ℕ))
    exact add_nonneg Metric.diam_nonneg
      (mul_nonneg (by norm_num) (smallCover_radius_bounds hε (i : ℕ)).1.le)
  have hw_small (i : Fin N) : w i ≤ ε := by
    have hrad := (smallCover_radius_bounds hε (i : ℕ)).2
    change Metric.diam (t i) + 2 * (ε / 8 * (1 / 2 : ℝ) ^ (i : ℕ)) ≤ ε
    linarith only [hdiam_small (i : ℕ), hrad, hε]
  have hUsub (i : Fin N) : U i ⊆ K := by
    intro x hx
    by_cases hi : (A i).Nonempty
    · have hxA : x ∈ A i := by
        simpa only [U, hi, ↓reduceIte] using hx
      exact hxA.1
    · have hxp : x = p := by
        simpa only [U, hi, ↓reduceIte, Set.mem_singleton_iff] using hx
      simpa only [hxp] using hp
  refine ⟨N, U, w, ?_, ?_, ?_, hw_nonneg, hw_small, ?_, ?_⟩
  · intro i
    by_cases hi : (A i).Nonempty
    · have hA : IsCompact (A i) := hK.inter_right isClosed_closure
      simpa only [U, hi, ↓reduceIte] using hA
    · simpa only [U, hi, ↓reduceIte] using
        (isCompact_singleton : IsCompact ({p} : Set ℂ))
  · intro i
    by_cases hi : (A i).Nonempty
    · simpa only [U, hi, ↓reduceIte] using hi
    · simpa only [U, hi, ↓reduceIte] using Set.singleton_nonempty p
  · apply Set.Subset.antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact hUsub i hi
    · intro x hx
      rcases Set.mem_iUnion.mp (hs hx) with ⟨j, hj⟩
      rcases Set.mem_iUnion.mp hj with ⟨hjs, hjV⟩
      have hjN : j < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hjs : j ≤ s.sup id)
      let i : Fin N := ⟨j, hjN⟩
      have hxA : x ∈ A i := ⟨hx, subset_closure hjV⟩
      have hi : (A i).Nonempty := ⟨x, hxA⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      simpa only [U, hi, ↓reduceIte] using hxA
  · intro i x hx y hy
    by_cases hi : (A i).Nonempty
    · have hxA : x ∈ A i := by
        simpa only [U, hi, ↓reduceIte] using hx
      have hyA : y ∈ A i := by
        simpa only [U, hi, ↓reduceIte] using hy
      exact dist_le_diam_add_of_mem_closure_thickening
        (hfinite (i : ℕ)) hxA.2 hyA.2
    · have hxp : x = p := by
        simpa only [U, hi, ↓reduceIte, Set.mem_singleton_iff] using hx
      have hyp : y = p := by
        simpa only [U, hi, ↓reduceIte, Set.mem_singleton_iff] using hy
      rw [hxp, hyp, dist_self]
      exact hw_nonneg i
  · change (∑ i : Fin N, (Metric.diam (t (i : ℕ)) + 2 * r (i : ℕ))) ≤ L + ε
    rw [Fin.sum_univ_eq_sum_range
      (f := fun n : ℕ => Metric.diam (t n) + 2 * r n),
      Finset.sum_add_distrib]
    have hdiam_sum :
        (∑ n ∈ Finset.range N, Metric.diam (t n)) ≤ L + ε / 4 := by
      have hpartial :
          (∑ n ∈ Finset.range N, Metric.ediam (t n)) ≤
            ∑' n, Metric.ediam (t n) :=
        ENNReal.sum_le_tsum _
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hpartial.trans hsum.le)
      have hbudget_nonneg : 0 ≤ L + ε / 4 := by
        linarith only [hL, hε]
      rw [ENNReal.toReal_sum (fun n _ => hfinite n),
        ENNReal.toReal_ofReal hbudget_nonneg] at hreal
      exact hreal
    have hr_sum :
        (∑ n ∈ Finset.range N, 2 * r n) ≤ ε / 2 :=
      smallCover_radius_sum hε.le N
    linarith only [hdiam_sum, hr_sum, hε]

/-- A compact planar set of finite length has small covers for its length. -/
theorem hasSmallCovers_of_H1 {K : Set ℂ} (hK : IsCompact K) (hfin : H1 K ≠ ⊤) :
    HasSmallCovers dist K (H1Real K) := by
  intro ε hε
  have hquarter : 0 < ε / 4 :=
    div_pos hε (by norm_num)
  obtain ⟨t, htcover, htsmall, htsum⟩ :=
    exists_countable_small_ediam_cover hfin hquarter hquarter
  exact finite_smallCover_of_countable_ediam (L := H1Real K) hK
    ENNReal.toReal_nonneg hε t htcover htsmall htsum

/-- If `f` is continuous on the compact set `K` and, at small scale, increases distances at most by the factor
    `c + η` for every `η > 0`, then the image has small covers for `c * L`. -/
theorem HasSmallCovers.image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {d : α → α → ℝ} {d' : β → β → ℝ} {K : Set α} {L c : ℝ} (hK : HasSmallCovers d K L)
    (hL : 0 ≤ L) (hc : 0 ≤ c) {f : α → β} (hf : ContinuousOn f K)
    (hloc : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, d x y ≤ δ →
      d' (f x) (f y) ≤ (c + η) * d x y) :
    HasSmallCovers d' (f '' K) (c * L) := by
  classical
  intro ε hε
  have hLden : 0 < 2 * (L + 1) := by
    linarith
  let η : ℝ := min 1 (ε / (2 * (L + 1)))
  have hη : 0 < η :=
    lt_min zero_lt_one (div_pos hε hLden)
  have hη_one : η ≤ 1 :=
    min_le_left _ _
  have hη_budget : η * (L + 1) ≤ ε / 2 := by
    have hfrac : η ≤ ε / (2 * (L + 1)) :=
      min_le_right _ _
    have hmul : η * (2 * (L + 1)) ≤ ε :=
      (le_div_iff₀ hLden).mp hfrac
    nlinarith only [hmul]
  have hηL : η * L ≤ ε / 2 := by
    nlinarith only [hη_budget, hη]
  obtain ⟨δ, hδ, hdist⟩ := hloc η hη
  have hcden : 0 < 2 * (c + 1) := by
    linarith
  let t : ℝ := min δ (ε / (2 * (c + 1)))
  have ht : 0 < t :=
    lt_min hδ (div_pos hε hcden)
  have htδ : t ≤ δ :=
    min_le_left _ _
  have ht_budget : (c + 1) * t ≤ ε / 2 := by
    have hfrac : t ≤ ε / (2 * (c + 1)) :=
      min_le_right _ _
    have hmul : t * (2 * (c + 1)) ≤ ε :=
      (le_div_iff₀ hcden).mp hfrac
    nlinarith only [hmul]
  have hcη : 0 ≤ c + η :=
    add_nonneg hc hη.le
  have hcoef : c + η ≤ c + 1 := by
    linarith only [hη_one]
  have hsize : (c + η) * t ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hcoef ht.le).trans ht_budget
  obtain ⟨n, U, w, hcompact, hnonempty, hcover, hw_nonneg, hw_small, hdiam, hsum⟩ :=
    hK t ht
  have hsub : ∀ i, U i ⊆ K := by
    intro i x hx
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  refine ⟨n, (fun i => f '' U i), (fun i => (c + η) * w i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hcompact i).image_of_continuousOn (hf.mono (hsub i))
  · intro i
    rcases hnonempty i with ⟨x, hx⟩
    exact ⟨f x, x, hx, rfl⟩
  · apply Set.Subset.antisymm
    · intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      rcases hi with ⟨x, hx, rfl⟩
      exact ⟨x, hsub i hx, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ ⋃ i, U i := by
        rw [hcover]
        exact hx
      rcases Set.mem_iUnion.mp hx' with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
  · intro i
    exact mul_nonneg hcη (hw_nonneg i)
  · intro i
    calc
      (c + η) * w i ≤ (c + η) * t :=
        mul_le_mul_of_nonneg_left (hw_small i) hcη
      _ ≤ ε / 2 := hsize
      _ ≤ ε := by linarith only [hε]
  · intro i p hp q hq
    rcases hp with ⟨x, hx, rfl⟩
    rcases hq with ⟨y, hy, rfl⟩
    have hxy : d x y ≤ δ :=
      (hdiam i x hx y hy).trans ((hw_small i).trans htδ)
    exact (hdist x (hsub i hx) y (hsub i hy) hxy).trans
      (mul_le_mul_of_nonneg_left (hdiam i x hx y hy) hcη)
  · calc
      (∑ i : Fin n, (c + η) * w i) = (c + η) * (∑ i : Fin n, w i) := by
        rw [Finset.mul_sum]
      _ ≤ (c + η) * (L + t) :=
        mul_le_mul_of_nonneg_left hsum hcη
      _ ≤ c * L + ε := by
        nlinarith only [hηL, hsize]

end MPSHorseshoe.Planar
end
