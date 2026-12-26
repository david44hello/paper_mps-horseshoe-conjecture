/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Planar.Covers
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Almost every circle meets a set of finite length in finitely many points
-/

@[expose] public section

namespace MPSHorseshoe.Planar

open MeasureTheory Filter
open scoped ENNReal

/-- Finitely many positive real numbers have a strictly positive strict lower bound. -/
private theorem finset_pos_lower_bound {ι : Type*} (F : Finset ι) (v : ι → ℝ) :
    (∀ i ∈ F, 0 < v i) → ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ F, δ < v i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1, by norm_num, ?_⟩
      simp
  | @insert i F hi ih =>
      intro hv
      obtain ⟨δ, hδ, hbound⟩ :=
        ih (fun j hj => hv j (Finset.mem_insert.mpr (Or.inr hj)))
      have hvi : 0 < v i :=
        hv i (Finset.mem_insert.mpr (Or.inl rfl))
      refine ⟨min δ (v i / 2), by positivity, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hbound j hj)

/-- A finite set of complex points admits a positive strict separation scale. -/
private theorem finset_complex_separated (F : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ < dist x y := by
  classical
  let P : Finset (ℂ × ℂ) :=
    (F.product F).filter (fun p => p.1 ≠ p.2)
  have hpos : ∀ p ∈ P, 0 < dist p.1 p.2 := by
    intro p hp
    exact dist_pos.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨δ, hδ, hsep⟩ :=
    finset_pos_lower_bound P (fun p => dist p.1 p.2) hpos
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  exact hsep (x, y)
    (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)

/-- A uniform bound on the cardinalities of finite subsets implies finiteness. -/
private theorem finite_of_uniform_finset_card {α : Type*} {A : Set α} {N : ℕ}
    (hbound : ∀ F : Finset α, (↑F : Set α) ⊆ A → F.card ≤ N) :
    A.Finite := by
  classical
  by_contra hA
  have hlarge : ∀ m : ℕ,
      ∃ F : Finset α, (↑F : Set α) ⊆ A ∧ m ≤ F.card := by
    intro m
    induction m with
    | zero =>
        exact ⟨∅, by simp, by simp⟩
    | succ m ih =>
        obtain ⟨F, hFA, hm⟩ := ih
        have hextra : ∃ x, x ∈ A ∧ x ∉ F := by
          by_contra hn
          apply hA
          refine F.finite_toSet.subset ?_
          intro x hx
          by_contra hxF
          exact hn ⟨x, hx, hxF⟩
        obtain ⟨x, hxA, hxF⟩ := hextra
        refine ⟨insert x F, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with hyx | hy
          · subst y
            exact hxA
          · exact hFA hy
        · have hcard : (insert x F).card = F.card + 1 := by
            simp [hxF]
          omega
  obtain ⟨F, hFA, hcard⟩ := hlarge (N + 1)
  have hupper := hbound F hFA
  omega

/-- Small metric covers give radial interval covers with twice the total width. -/
private theorem exists_radial_small_cover {S : Set ℂ} {L : ℝ}
    (hS : HasSmallCovers dist S L) (x₀ : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set ℂ) (w c : Fin n → ℝ),
      (⋃ i, U i) = S ∧
      (∀ i, 0 ≤ w i) ∧
      (∀ i, w i ≤ ε) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ w i) ∧
      (∀ i, ∀ z ∈ U i,
        dist z x₀ ∈ Set.Icc (c i - w i) (c i + w i)) ∧
      ∑ i, w i ≤ L + ε := by
  classical
  obtain ⟨n, U, w, _hcompact, hne, hcover, hw0, hwε, hdiam, hsum⟩ :=
    hS ε hε
  choose p hp using hne
  refine ⟨n, U, w, (fun i => dist (p i) x₀),
    hcover, hw0, hwε, hdiam, ?_, hsum⟩
  intro i z hz
  have hzp := hdiam i z hz (p i) (hp i)
  have hpz := hdiam i (p i) (hp i) z hz
  have htri₁ := dist_triangle z (p i) x₀
  have htri₂ := dist_triangle (p i) z x₀
  change dist (p i) x₀ - w i ≤ dist z x₀ ∧
    dist z x₀ ≤ dist (p i) x₀ + w i
  constructor <;> linarith

/-- Separated points on a slice must occupy distinct active covering pieces. -/
private theorem card_le_radial_cover_count
    {S : Set ℂ} {x₀ : ℂ} {t ε : ℝ} {n : ℕ}
    {U : Fin n → Set ℂ} {w c : Fin n → ℝ}
    (hcover : S ⊆ ⋃ i, U i)
    (hsmall : ∀ i, w i ≤ ε)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ w i)
    (hradius : ∀ i, ∀ z ∈ U i,
      dist z x₀ ∈ Set.Icc (c i - w i) (c i + w i))
    (F : Finset ℂ)
    (hF : (↑F : Set ℂ) ⊆ S ∩ Metric.sphere x₀ t)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε < dist x y) :
    F.card ≤
      (Finset.univ.filter (fun i : Fin n =>
        t ∈ Set.Icc (c i - w i) (c i + w i))).card := by
  classical
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun i =>
      t ∈ Set.Icc (c i - w i) (c i + w i))
  have hchoose : ∀ z : F, ∃ i : Fin n, (z : ℂ) ∈ U i := by
    intro z
    exact Set.mem_iUnion.mp (hcover (hF z.property).1)
  choose idx hidx using hchoose
  have hactive : ∀ z : F, idx z ∈ A := by
    intro z
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have ht : dist (z : ℂ) x₀ = t := by
      simpa only [Metric.mem_sphere] using (hF z.property).2
    simpa only [ht] using hradius (idx z) (z : ℂ) (hidx z)
  let g : F → A := fun z => ⟨idx z, hactive z⟩
  have hg : Function.Injective g := by
    intro z z' hzz'
    have hi : idx z = idx z' := congrArg Subtype.val hzz'
    apply Subtype.ext
    by_contra hne
    have hz' : (z' : ℂ) ∈ U (idx z) := by
      rw [hi]
      exact hidx z'
    have hdist : dist (z : ℂ) (z' : ℂ) ≤ ε :=
      (hdiam (idx z) (z : ℂ) (hidx z) (z' : ℂ) hz').trans
        (hsmall (idx z))
    exact (not_lt_of_ge hdist)
      (hsep (z : ℂ) z.property (z' : ℂ) z'.property hne)
  have hcard : Fintype.card F ≤ Fintype.card A :=
    Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_coe] using hcard

/-- Uniform total interval length gives a radius with cofinally bounded overlap. -/
private theorem exists_bounded_interval_overlap
    (n : ℕ → ℕ) (c w : (k : ℕ) → Fin (n k) → ℝ) (L : ℝ)
    (hw : ∀ k i, 0 ≤ w k i)
    (hsum : ∀ k, ∑ i, w k i ≤ L)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ N : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (Finset.univ.filter (fun i : Fin (n k) =>
        t ∈ Set.Icc (c k i - w k i) (c k i + w k i))).card ≤ N := by
  classical
  let J : (k : ℕ) → Fin (n k) → Set ℝ :=
    fun k i => Set.Icc (c k i - w k i) (c k i + w k i)
  let G : ℕ → ℝ → ℝ≥0∞ :=
    fun k t => ∑ i : Fin (n k),
      (J k i).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t

  have hpiece (k : ℕ) (i : Fin (n k)) :
      Measurable ((J k i).indicator (fun _ : ℝ => (1 : ℝ≥0∞))) := by
    exact measurable_const.indicator measurableSet_Icc

  have hG (k : ℕ) : Measurable (G k) := by
    have hm (s : Finset (Fin (n k))) :
        Measurable (fun t : ℝ =>
          ∑ i ∈ s, (J k i).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t) := by
      induction s using Finset.induction_on with
      | empty =>
          simpa using
            (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ≥0∞)))
      | @insert i s hi ih =>
          convert (hpiece k i).add ih using 1 <;>
            funext t <;> simp only [Finset.sum_insert hi, Pi.add_apply]
    exact hm Finset.univ

  have hpieceInt (k : ℕ) (i : Fin (n k)) :
      (∫⁻ t : ℝ, (J k i).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t) =
        ENNReal.ofReal (2 * w k i) := by
    rw [lintegral_indicator_const
      (show MeasurableSet (J k i) from measurableSet_Icc), one_mul]
    change volume (Set.Icc (c k i - w k i) (c k i + w k i)) = _
    rw [Real.volume_Icc]
    congr 1
    ring

  have hsumInt (k : ℕ) (s : Finset (Fin (n k))) :
      (∫⁻ t : ℝ,
        ∑ i ∈ s, (J k i).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t) =
        ENNReal.ofReal (∑ i ∈ s, 2 * w k i) := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [lintegral_add_left (hpiece k i), hpieceInt k i, ih]
        exact (ENNReal.ofReal_add
          (mul_nonneg (by norm_num) (hw k i))
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (by norm_num) (hw k j))).symm

  have hint (k : ℕ) :
      (∫⁻ t : ℝ, G k t) ≤ ENNReal.ofReal (2 * L) := by
    calc
      (∫⁻ t : ℝ, G k t) =
          ENNReal.ofReal (∑ i : Fin (n k), 2 * w k i) :=
        hsumInt k Finset.univ
      _ ≤ ENNReal.ofReal (2 * L) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum k) (by norm_num)

  have hlim :
      (∫⁻ t : ℝ, liminf (fun k : ℕ => G k t) atTop) ≤
        ENNReal.ofReal (2 * L) := by
    calc
      (∫⁻ t : ℝ, liminf (fun k : ℕ => G k t) atTop) ≤
          liminf (fun k : ℕ => ∫⁻ t : ℝ, G k t) atTop := by
        first
        | exact lintegral_liminf_le hG
        | exact lintegral_liminf_le (fun k => (hG k).aemeasurable)
      _ ≤ ENNReal.ofReal (2 * L) := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat]
        refine iSup_le fun K => ?_
        exact iInf_le_of_le K (iInf_le_of_le le_rfl (hint K))

  -- An infinite liminf throughout the interval would have infinite integral.
  have hex : ∃ t ∈ Set.Ioo a b,
      liminf (fun k : ℕ => G k t) atTop ≠ ⊤ := by
    by_contra h
    have htop (t : ℝ) (ht : t ∈ Set.Ioo a b) :
        liminf (fun k : ℕ => G k t) atTop = ⊤ := by
      by_contra hne
      exact h ⟨t, ht, hne⟩
    have hvol : volume (Set.Ioo a b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    have hbad : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * L) := by
      calc
        (⊤ : ℝ≥0∞) =
            ∫⁻ t : ℝ,
              (Set.Ioo a b).indicator (fun _ : ℝ => (⊤ : ℝ≥0∞)) t := by
          rw [lintegral_indicator_const measurableSet_Ioo,
            ENNReal.top_mul hvol]
        _ ≤ ∫⁻ t : ℝ, liminf (fun k : ℕ => G k t) atTop := by
          apply lintegral_mono
          intro t
          by_cases ht : t ∈ Set.Ioo a b
          · simp [Set.indicator, ht, htop t ht]
          · simp [Set.indicator, ht]
        _ ≤ ENNReal.ofReal (2 * L) := hlim
    exact (not_le_of_gt
      (ENNReal.ofReal_lt_top : ENNReal.ofReal (2 * L) < ⊤)) hbad

  have hcount (k : ℕ) (t : ℝ) :
      G k t =
        ((Finset.univ.filter (fun i : Fin (n k) =>
          t ∈ J k i)).card : ℝ≥0∞) := by
    simp only [G, Set.indicator]
    rw [← Finset.sum_filter]
    simp

  obtain ⟨t, ht, hfinite⟩ := hex
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (liminf (fun k : ℕ => G k t) atTop).toReal
  have hstrict :
      liminf (fun k : ℕ => G k t) atTop < (N : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hfinite
      (by simp : (N : ℝ≥0∞) ≠ ⊤)).mp
    simpa using hN
  refine ⟨t, ht, N, ?_⟩
  intro K
  by_contra hK
  have hNle :
      (N : ℝ≥0∞) ≤ liminf (fun k : ℕ => G k t) atTop := by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    refine le_iSup_of_le K ?_
    refine le_iInf fun k => le_iInf fun hk => ?_
    have hkN :
        N ≤ (Finset.univ.filter (fun i : Fin (n k) =>
          t ∈ Set.Icc (c k i - w k i) (c k i + w k i))).card := by
      by_contra hn
      exact hK ⟨k, hk, le_of_lt (lt_of_not_ge hn)⟩
    rw [hcount k t]
    exact_mod_cast hkN
  exact (not_le_of_gt hstrict) hNle

/-- A compact set of finite length meets some circle with radius in a given interval in finitely many points. -/
theorem exists_finite_slice {S : Set ℂ} (hS : IsCompact S) (hfin : H1 S ≠ ⊤) (x₀ : ℂ) {a b : ℝ}
    (hab : a < b) : ∃ t ∈ Set.Ioo a b, (S ∩ Metric.sphere x₀ t).Finite := by
  classical
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos : ∀ k, 0 < ε k := by
    intro k
    dsimp [ε]
    positivity
  have hεle : ∀ k, ε k ≤ 1 := by
    intro k
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcovers := fun k : ℕ =>
    exists_radial_small_cover (hasSmallCovers_of_H1 hS hfin)
      x₀ (ε k) (hεpos k)
  choose n U w c hcov hw0 hwsmall hdiam hradius hsum using hcovers
  obtain ⟨t, ht, N, hN⟩ :=
    exists_bounded_interval_overlap n c w (H1Real S + 1) hw0
      (fun k => (hsum k).trans (by linarith [hεle k])) hab
  refine ⟨t, ht, ?_⟩
  apply finite_of_uniform_finset_card (N := N)
  intro F hF
  obtain ⟨δ, hδ, hsep⟩ := finset_complex_separated F
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  obtain ⟨k, hk, hcount⟩ := hN K
  have hεlt : ε k < δ := by
    have hK' : (1 : ℝ) < (K : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hK
    have hkle : (K : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk
    have hmul : (K : ℝ) * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hkle (le_of_lt hδ)
    dsimp [ε]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    nlinarith
  have hcover : S ⊆ ⋃ i, U k i := by
    intro z hz
    rw [hcov k]
    exact hz
  have hsep' : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε k < dist x y := by
    intro x hx y hy hxy
    exact hεlt.trans (hsep x hx y hy hxy)
  exact
    (card_le_radial_cover_count hcover (hwsmall k) (hdiam k)
      (hradius k) F hF hsep').trans hcount

/-- The length of a connected set is at least the variation of a 1-Lipschitz function on it. -/
theorem le_H1_of_connected {S : Set ℂ} (hS : IsConnected S) {f : ℂ → ℝ} (hf : LipschitzWith 1 f)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : ENNReal.ofReal (|f x - f y|) ≤ H1 S := by
  have himage : IsPreconnected (f '' S) :=
    hS.isPreconnected.image f hf.continuous.continuousOn
  have hinterval : Set.uIcc (f x) (f y) ⊆ f '' S :=
    himage.ordConnected.uIcc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hmeasure :
      MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (f '' S) ≤ H1 S := by
    simpa [H1] using
      hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) S
  calc
    ENNReal.ofReal (|f x - f y|) =
        MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)
          (Set.uIcc (f x) (f y)) := by
            first
            | simp [MeasureTheory.hausdorffMeasure_real, Real.dist_eq,
                abs_sub_comm]
            | simp [MeasureTheory.hausdorffMeasure_real, Real.volume_uIcc,
                Real.dist_eq, abs_sub_comm]
            | simp [MeasureTheory.Measure.hausdorffMeasure_real, Real.dist_eq,
                abs_sub_comm]
    _ ≤ MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (f '' S) :=
      MeasureTheory.measure_mono hinterval
    _ ≤ H1 S := hmeasure

end MPSHorseshoe.Planar
end
