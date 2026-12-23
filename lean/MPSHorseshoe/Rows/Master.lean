/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Lane2.MasterSteinerEngine
public import MPSHorseshoe.Network.Extract
public import MPSHorseshoe.Forest.Gaps
public import MPSHorseshoe.Forest.Build
public import MPSHorseshoe.Forest.Cyclic
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets

/-!
# The lower bound for every compact connected set (Theorem 4.2)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Lane2

/-- Two angles in one window of length `2π` with the same point are equal. -/
private theorem angle_eq_of_window {x a b : ℝ} (ha : x ≤ a ∧ a < x + 2 * Real.pi) (hb : x ≤ b ∧ b < x + 2 * Real.pi)
    (h : unitPt a = unitPt b) : a = b := by
  have hc : Real.cos a = Real.cos b := by
    have h1 := congrArg Complex.re h
    simpa only [unitPt] using h1
  have hs : Real.sin a = Real.sin b := by
    have h1 := congrArg Complex.im h
    simpa only [unitPt] using h1
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hpi := Real.pi_pos
  have h1 : (z : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h2 : (-1 : ℝ) < z := by
    by_contra hcon
    push Not at hcon
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h3 : z = 0 := by
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    omega
  rw [h3] at hz
  simp only [Int.cast_zero, mul_zero] at hz
  linarith

/-- A renumbering that keeps the half-gaps keeps the sum over all of them but one. -/
private theorem gapSumOmit_reindex (W : ℝ → ℝ) {k : ℕ} {S S' : CircleTerminals k} (σ : Fin k ≃ Fin k)
    (h : ∀ ℓ, halfGap S' ℓ = halfGap S (σ ℓ)) (ℓ₀ : Fin k) :
    gapSumOmit W S' ℓ₀ = gapSumOmit W S (σ ℓ₀) := by
  unfold gapSumOmit
  refine Finset.sum_equiv σ (fun ℓ => ?_) (fun ℓ _ => by rw [h ℓ])
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, σ.injective.eq_iff]

/-- The numbering can be chosen such that a given gap is the one after the last terminal. -/
private theorem exists_rotation {k : ℕ} (S : CircleTerminals k) (i₀ : Fin k) :
    ∃ (S' : CircleTerminals k) (σ : Fin k ≃ Fin k) (x : ℝ),
      (∀ ℓ, x ≤ S'.angle ℓ ∧ S'.angle ℓ < x + 2 * Real.pi) ∧
      (∀ ℓ, unitPt (S'.angle ℓ) = unitPt (S.angle (σ ℓ))) ∧
      (∀ ℓ, halfGap S' ℓ = halfGap S (σ ℓ)) ∧
      ∀ ℓ, σ ℓ = i₀ → ℓ.val + 1 = k := by
  have hk := S.hk
  have hpi := Real.pi_pos
  set x : ℝ := S.angle i₀ + 2 * halfGap S i₀ with hx
  obtain ⟨S', σ, h1, h2, h3⟩ := Forest.exists_window S x
  refine ⟨S', σ, x, h1, fun ℓ => ?_, h3, fun ℓ hℓ => ?_⟩
  · obtain ⟨z, hz⟩ := h2 ℓ
    rw [hz, Forest.unitPt_add_int_mul]
  · by_contra hne
    have hlt : ℓ.val + 1 < k := by have := ℓ.isLt; omega
    have hg := h3 ℓ
    rw [hℓ] at hg
    have hpos := halfGap_pos S i₀
    have hgle : halfGap S i₀ < Real.pi := by
      have hsum := sum_halfGap_eq_pi S
      have hother : ∃ j : Fin k, j ≠ i₀ := by
        by_cases h0 : i₀.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
      obtain ⟨j, hj⟩ := hother
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, i₀} : Finset (Fin k)))
        (fun t _ _ => (halfGap_pos S t).le)
      rw [Finset.sum_pair hj, hsum] at hpair
      linarith [halfGap_pos S j]
    obtain ⟨z, hz⟩ := h2 ℓ
    rw [hℓ] at hz
    have hw := h1 ℓ
    have hz1 : z = 1 := by
      have ha : (0 : ℝ) < z := by
        by_contra hcon
        push Not at hcon
        nlinarith [hw.1]
      have hb : (z : ℝ) < 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith [hw.2]
      have ha' : 0 < z := by exact_mod_cast ha
      have hb' : z < 2 := by exact_mod_cast hb
      omega
    have hnext := (h1 ⟨ℓ.val + 1, hlt⟩).2
    unfold halfGap at hg
    rw [dite_eq_left hlt] at hg
    change _ = halfGap S i₀ at hg
    rw [hz1] at hz
    simp only [Int.cast_one, mul_one] at hz
    linarith

/-- Renumbering the terminals keeps the incidence graph. -/
private theorem incidenceGraph_renumber {m r : ℕ} {k : Fin r → ℕ} (owner : (i : Fin r) → Fin (k i) → Fin m)
    (σ : (i : Fin r) → Fin (k i) ≃ Fin (k i)) :
    incidenceGraph (fun i ℓ => owner i (σ i ℓ)) = incidenceGraph owner := by
  ext a b
  constructor
  · rintro (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩)
    · exact Or.inl ⟨i, σ i ℓ, h1, h2⟩
    · exact Or.inr ⟨i, σ i ℓ, h1, h2⟩
  · rintro (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩)
    · exact Or.inl ⟨i, (σ i).symm ℓ, by simpa using h1, h2⟩
    · exact Or.inr ⟨i, (σ i).symm ℓ, h1, by simpa using h2⟩

/-- The sum of `W` over all half-gaps but the last one is at most the sum over the full trees. -/
private theorem gapSum_le_trees (W : ℝ → ℝ) (hW : AdmissibleW W) {k r : ℕ} (S : CircleTerminals k) {x : ℝ}
    (hwin : ∀ ℓ, x ≤ S.angle ℓ ∧ S.angle ℓ < x + 2 * Real.pi) (last : Fin k) (hlast : last.val + 1 = k)
    (hmax : IsMaxGapIdx S last) {κ : Fin r → ℕ} (hκ : ∀ i, 2 ≤ κ i) (terms : (i : Fin r) → CircleTerminals (κ i))
    (owner : (i : Fin r) → Fin (κ i) → Fin k) (hinj : ∀ i, Function.Injective (owner i))
    (hown : ∀ i ℓ, unitPt ((terms i).angle ℓ) = unitPt (S.angle (owner i ℓ)))
    (htree : (incidenceGraph owner).IsTree) (iM : (i : Fin r) → Fin (κ i))
    (hiM : ∀ i, IsMaxGapIdx (terms i) (iM i)) :
    gapSumOmit W S last ≤ ∑ i, gapSumOmit W (terms i) (iM i) := by
  classical
  have hk := S.hk
  have hWmono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)) :=
    fun a ha b hb hab => by have := hW.2.2.1 a b ha.1 hab hb.2; linarith
  choose S'' σ hw hz hg using fun i => Forest.exists_window (terms i) x
  let P : PlanarArcForest k r :=
    { hm := hk
      arcL := S.angle
      arcR := S.angle
      arc_le := fun _ => le_rfl
      arc_lt_next := fun j h => S.strictMono (by change j.val < j.val + 1; omega)
      arc_span := S.span_lt
      k := κ
      hk := hκ
      term := fun i => (S'' i).angle
      term_strictMono := fun i => (S'' i).strictMono
      term_owner := fun i ℓ => owner i (σ i ℓ)
      term_in_arc := fun i ℓ => by
        have h : (S'' i).angle ℓ = S.angle (owner i (σ i ℓ)) := by
          refine angle_eq_of_window (hw i ℓ) (hwin _) ?_
          obtain ⟨z, hz'⟩ := hz i ℓ
          rw [hz', Forest.unitPt_add_int_mul, hown]
        exact ⟨h.ge, h.le⟩
      owner_injective := fun i => (hinj i).comp (σ i).injective
      isTree := by rw [incidenceGraph_renumber owner σ]; exact htree }
  have hgapP : ∀ j : Fin (k - 1), P.gapLen j / 2 = halfGap S ⟨j.val, by omega⟩ := by
    intro j
    have hlt : j.val + 1 < k := by omega
    unfold halfGap
    rw [dite_eq_left (show (⟨j.val, by omega⟩ : Fin k).val + 1 < k from hlt)]
    rfl
  have homit : P.omittedGapLen / 2 = halfGap S last := by
    unfold halfGap
    rw [dite_eq_right (by omega)]
    have h : last = ⟨k - 1, by omega⟩ := Fin.ext (by change last.val = k - 1; omega)
    rw [h]
    rfl
  have hgapT : ∀ (i : Fin r) (ℓ : Fin (P.k i)),
      (if h : ℓ.val + 1 < P.k i then P.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else P.compRootGapLen i) / 2 =
        halfGap (S'' i) ℓ := by
    intro i ℓ
    unfold halfGap
    by_cases h : ℓ.val + 1 < P.k i
    · rw [dite_eq_left h, dite_eq_left (show ℓ.val + 1 < κ i from h)]
      rfl
    · rw [dite_eq_right h, dite_eq_right (show ¬ ℓ.val + 1 < κ i from h)]
      have h' : ℓ = ⟨κ i - 1, show κ i - 1 < κ i by have := hκ i; omega⟩ :=
        Fin.ext (by
          have h1 : ℓ.val < κ i := ℓ.isLt
          have h2 : ¬ ℓ.val + 1 < κ i := h
          exact Nat.eq_sub_of_add_eq (by omega))
      rw [h']
      rfl
  have hlift := (Forest.thm_6_5_forest_bijection_proof P).2 W hWmono
    (fun j => by
      have h1 := hmax ⟨j.val, by omega⟩
      rw [← hgapP j, ← homit] at h1
      linarith)
    (fun i => (σ i).symm (iM i))
    (fun i ℓ => by
      have h1 := hgapT i ℓ
      have h2 := hgapT i ((σ i).symm (iM i))
      have h3 : halfGap (S'' i) ℓ ≤ halfGap (S'' i) ((σ i).symm (iM i)) := by
        rw [hg, hg, Equiv.apply_symm_apply]
        exact hiM i _
      rw [← h1, ← h2] at h3
      linarith)
  have hL : gapSumOmit W S last = ∑ j : Fin (k - 1), W (P.gapLen j / 2) := by
    unfold gapSumOmit
    symm
    refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k)) (fun j _ => ?_) (fun a _ b _ h => ?_)
      (fun ℓ hℓ => ?_) (fun j _ => by rw [hgapP j])
    · refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
      have := congrArg Fin.val h
      simp only at this
      omega
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · have hne := (Finset.mem_erase.1 hℓ).1
      have hne' : ℓ.val ≠ last.val := fun h => hne (Fin.ext h)
      exact ⟨⟨ℓ.val, by have := ℓ.isLt; omega⟩, Finset.mem_univ _, rfl⟩
  rw [hL]
  refine hlift.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  have h1 := gapSumOmit_reindex W (σ i) (hg i) ((σ i).symm (iM i))
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1]
  unfold gapSumOmit
  exact Finset.sum_congr rfl fun ℓ _ => by rw [hgapT i ℓ]

/-- **Theorem 4.2 (Concave-potential lower bound for circle-inscribed Steiner trees):**
For every `W` with (A1)–(A4), every `k ≥ 2` points of `S¹` and every compact connected set `T` that
contains them, `ℋ¹(T)` is larger than the sum of `W` over all half-gaps except one largest one. -/
theorem thm_4_2_master_engine
    (W : ℝ → ℝ) (hW : AdmissibleW W) {k : ℕ} (S : CircleTerminals k)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax)
    (T : Set ℂ) (hComp : IsCompact T) (hConn : IsConnected T)
    (hSpan : ∀ i : Fin k, unitPt (S.angle i) ∈ T) :
    ENNReal.ofReal (gapSumOmit W S iMax) < H1 T := by
  classical
  by_cases hfin : H1 T = ⊤
  · rw [hfin]
    exact ENNReal.ofReal_lt_top
  have hk := S.hk
  obtain ⟨S', σ, x, hwin, hpt, hgap, hrot⟩ := exists_rotation S iMax
  set last : Fin k := σ.symm iMax with hlastdef
  have hσl : σ last = iMax := by rw [hlastdef, Equiv.apply_symm_apply]
  have hlast : last.val + 1 = k := hrot last hσl
  have hmax' : IsMaxGapIdx S' last := fun j => by
    rw [hgap, hgap, hσl]
    exact hiMax _
  have hLip := projClosedDisk_lipschitz_one (R := 1) one_pos
  set I : Set ℂ := projClosedDisk 1 '' T with hI
  have hIcomp : IsCompact I := hComp.image hLip.continuous
  have hIle : H1 I ≤ H1 T := projClosedDisk_H1_le one_pos T
  have hIfin : H1 I ≠ ⊤ := ne_top_of_le_ne_top hfin hIle
  have hIsub : ∀ z ∈ I, ‖z‖ ≤ 1 := by
    rintro _ ⟨z, _, rfl⟩
    unfold projClosedDisk
    split_ifs with h
    · exact h
    · have hz : 0 < ‖z‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz.ne']
  have hmem : ∀ j, unitPt (S'.angle j) ∈ I := by
    intro j
    refine ⟨unitPt (S.angle (σ j)), hSpan _, ?_⟩
    rw [hpt]
    unfold projClosedDisk
    rw [ite_eq_left (by rw [Lane2.norm_unitPt])]
  obtain ⟨r, κ, terms, tree, owner, h1, h2, h3, h4, h5, _, h7, h8⟩ :=
    Network.exists_full_forest (m := k) (by omega) (D := fun j => {unitPt (S'.angle j)})
      (fun j => isCompact_singleton) (fun j => isConnected_singleton)
      (fun i j hij => Set.disjoint_singleton.2 fun h =>
        hij (S'.strictMono.injective (angle_eq_of_window (hwin i) (hwin j) h)))
      (fun j z hz => by rw [Set.mem_singleton_iff.1 hz, Lane2.norm_unitPt])
      hIcomp hIsub
      (by
        have hU : (⋃ j : Fin k, ({unitPt (S'.angle j)} : Set ℂ)) ∪ I = I :=
          Set.union_eq_self_of_subset_left (Set.iUnion_subset fun j => Set.singleton_subset_iff.2 (hmem j))
        rw [hU]
        exact hConn.image _ hLip.continuous.continuousOn)
      hIfin
  have hr : 0 < r := by
    have hc := Forest.tree_count (fun i => le_trans one_le_two (h1 i)) h5 h7
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
      omega
    · exact h0
  have hM : ∀ i, ∃ iM : Fin (κ i), IsMaxGapIdx (terms i) iM := fun i => by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (halfGap (terms i))
      ⟨⟨0, by have := h1 i; omega⟩, Finset.mem_univ _⟩
    exact ⟨m, fun j => hm j (Finset.mem_univ j)⟩
  choose iM hiM using hM
  have hle := gapSum_le_trees W hW S' hwin last hlast hmax' h1 terms owner h5
    (fun i ℓ => Set.mem_singleton_iff.1 (h4 i ℓ)) h7 iM hiM
  rw [gapSumOmit_reindex W σ hgap last, hσl] at hle
  have hlt : ∑ i, gapSumOmit W (terms i) (iM i) < ∑ i, (tree i).length := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => ?_
    exact thm_4_2_master_engine_tree W hW (κ i) (terms i) (iM i) (hiM i) (tree i)
      ⟨h3 i, (h2 i).1, fun t => by have h := (h2 i).2.1 t; omega, (h2 i).2.2⟩
  have hnn : 0 ≤ gapSumOmit W S iMax := by
    unfold gapSumOmit
    refine Finset.sum_nonneg fun ℓ hℓ => ?_
    have hh1 := halfGap_pos S ℓ
    have hh2 := halfGap_le_pi_div_two_of_ne_max S hiMax (Finset.mem_erase.1 hℓ).1
    have hh3 := hW.2.2.1 0 (halfGap S ℓ) le_rfl hh1.le hh2
    rw [hW.2.1] at hh3
    linarith
  refine lt_of_lt_of_le ?_ hIle
  rw [ENNReal.ofReal_lt_iff_lt_toReal hnn hIfin]
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt h8)

end MPSHorseshoe.Rows
end
