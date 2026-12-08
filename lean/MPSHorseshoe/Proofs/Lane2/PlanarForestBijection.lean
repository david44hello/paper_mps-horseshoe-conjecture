/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.PlanarForest
public import MPSHorseshoe.Defs.ExternalInputs

/-!
# Planar Forest Gap-Assignment Bijection (Theorem 6.5) and Annulus Ordering (Theorem 6.4)

100%-unconditional combinatorial proof of Theorem 6.5 (`thm_6_5_forest_bijection`) by
induction on the number of interior components `r ≥ 1`, plus Theorem 6.4 (`thm_6_4_annulus_order`)
combining `PlanarJordanTopology.annulus_forest_order` with the exact `2π` angle-partition sum.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### Auxiliary Lemmas on `PlanarArcForest` -/

lemma arcL_lt_arcL {m r : ℕ} (F : PlanarArcForest m r) {j₁ j₂ : Fin m} (h : j₁ < j₂) :
    F.arcR j₁ < F.arcL j₂ := by
  have aux : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d + 1 < m),
      F.arcR ⟨a, by omega⟩ < F.arcL ⟨a + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      simpa using F.arc_lt_next ⟨a, by omega⟩ ha
    | succ d ih =>
      intro a ha
      have h1 : F.arcR ⟨a, by omega⟩ < F.arcL ⟨a + d + 1, by omega⟩ := ih a (by omega)
      have h2 : F.arcL ⟨a + d + 1, by omega⟩ ≤ F.arcR ⟨a + d + 1, by omega⟩ := F.arc_le _
      have h3 : F.arcR ⟨a + d + 1, by omega⟩ < F.arcL ⟨a + d + 2, ha⟩ :=
        F.arc_lt_next ⟨a + d + 1, by omega⟩ ha
      have hcast : (⟨a + d + 2, ha⟩ : Fin m) = ⟨a + (d + 1) + 1, ha⟩ := by ext; simp; omega
      rw [hcast] at h3
      linarith
  have hd : j₁.val < j₂.val := h
  have := aux (j₂.val - j₁.val - 1) j₁.val (by omega)
  have hcast : (⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by omega⟩ : Fin m) = j₂ := by
    ext; simp; omega
  rw [hcast] at this
  exact this

lemma arcL_mono {m r : ℕ} (F : PlanarArcForest m r) {j₁ j₂ : Fin m} (h : j₁ ≤ j₂) :
    F.arcL j₁ ≤ F.arcL j₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · linarith [F.arc_le j₁, arcL_lt_arcL F hlt]

lemma arcR_mono {m r : ℕ} (F : PlanarArcForest m r) {j₁ j₂ : Fin m} (h : j₁ ≤ j₂) :
    F.arcR j₁ ≤ F.arcR j₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · linarith [F.arc_le j₂, arcL_lt_arcL F hlt]

lemma term_owner_strictMono {m r : ℕ} (F : PlanarArcForest m r) (i : Fin r) :
    StrictMono (F.term_owner i) := by
  intro ℓ₁ ℓ₂ hlt
  have hne : F.term_owner i ℓ₁ ≠ F.term_owner i ℓ₂ := fun heq =>
    (ne_of_lt hlt) (F.inc_distinct_owners i heq)
  by_contra hnot
  have hgt : F.term_owner i ℓ₂ < F.term_owner i ℓ₁ := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have h1 := F.term_in_arc i ℓ₁
  have h2 := F.term_in_arc i ℓ₂
  have h3 := arcL_lt_arcL F hgt
  have h4 := F.term_strictMono i hlt
  linarith

lemma owner_eq_of_term_eq {m r : ℕ} (F : PlanarArcForest m r)
    {i₁ i₂ : Fin r} {ℓ₁ : Fin (F.k i₁)} {ℓ₂ : Fin (F.k i₂)}
    (heq : F.term i₁ ℓ₁ = F.term i₂ ℓ₂) :
    F.term_owner i₁ ℓ₁ = F.term_owner i₂ ℓ₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(F.term_in_arc i₁ ℓ₁).2, (F.term_in_arc i₂ ℓ₂).1, arcL_lt_arcL F hlt]
  · linarith [(F.term_in_arc i₂ ℓ₂).2, (F.term_in_arc i₁ ℓ₁).1, arcL_lt_arcL F hgt]

/-- First and last terminal indices of component `i`. -/
def firstIdx {m r : ℕ} (F : PlanarArcForest m r) (i : Fin r) : Fin (F.k i) :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩

def lastIdx {m r : ℕ} (F : PlanarArcForest m r) (i : Fin r) : Fin (F.k i) :=
  ⟨F.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)) Nat.zero_lt_one⟩

lemma firstIdx_lt_lastIdx {m r : ℕ} (F : PlanarArcForest m r) (i : Fin r) :
    firstIdx F i < lastIdx F i := by
  change (0 : ℕ) < F.k i - 1
  have := F.hk i; omega

lemma no_four_cycle {m r : ℕ} (F : PlanarArcForest m r)
    {j₁ j₂ : Fin m} {i₁ i₂ : Fin r}
    (hj : j₁ ≠ j₂) (hi : i₁ ≠ i₂)
    (h11 : F.incGraph.Adj (Sum.inl j₁) (Sum.inr i₁))
    (h21 : F.incGraph.Adj (Sum.inl j₂) (Sum.inr i₁))
    (h12 : F.incGraph.Adj (Sum.inl j₁) (Sum.inr i₂))
    (h22 : F.incGraph.Adj (Sum.inl j₂) (Sum.inr i₂)) : False := by
  let p₁ : F.incGraph.Walk (Sum.inl j₁) (Sum.inl j₂) :=
    SimpleGraph.Walk.cons h11 (SimpleGraph.Walk.cons h21.symm SimpleGraph.Walk.nil)
  let p₂ : F.incGraph.Walk (Sum.inl j₁) (Sum.inl j₂) :=
    SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h22.symm SimpleGraph.Walk.nil)
  have hp₁ : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [p₁, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
    exact hj
  have hp₂ : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [p₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
    exact hj
  have huniq := F.inc_isTree.existsUnique_path (Sum.inl j₁) (Sum.inl j₂)
  have heq : p₁ = p₂ := huniq.unique hp₁ hp₂
  have hsupp : p₁.support = p₂.support := congrArg SimpleGraph.Walk.support heq
  simp only [p₁, p₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.cons.injEq, Sum.inr.injEq, and_true, true_and] at hsupp
  exact hi hsupp

/-- For a minimal-span component `i*`, no other component `i' ≠ i*` has a terminal strictly
    inside `(F.term i* 0, F.term i* (last))`. -/
lemma no_other_term_in_min_span {m r : ℕ} (F : PlanarArcForest m r)
    (iStar : Fin r)
    (hMin : ∀ i : Fin r,
      F.term iStar (lastIdx F iStar) - F.term iStar (firstIdx F iStar) ≤
      F.term i (lastIdx F i) - F.term i (firstIdx F i))
    {i' : Fin r} (hi' : i' ≠ iStar) (ℓ' : Fin (F.k i')) :
    ¬(F.term iStar (firstIdx F iStar) < F.term i' ℓ' ∧
      F.term i' ℓ' < F.term iStar (lastIdx F iStar)) := by
  rintro ⟨hL, hR⟩
  have hgeL : F.term iStar (firstIdx F iStar) ≤ F.term i' (firstIdx F i') := by
    by_contra hlt
    push Not at hlt
    exact F.non_crossing i' iStar (firstIdx F i') ℓ' (firstIdx F iStar) (lastIdx F iStar)
      ⟨hlt, hL, hR⟩
  have hleR : F.term i' (lastIdx F i') ≤ F.term iStar (lastIdx F iStar) := by
    by_contra hgt
    push Not at hgt
    exact F.non_crossing iStar i' (firstIdx F iStar) (lastIdx F iStar) ℓ' (lastIdx F i')
      ⟨hL, hR, hgt⟩
  have hspan := hMin i'
  have hEqL : F.term i' (firstIdx F i') = F.term iStar (firstIdx F iStar) := by linarith
  have hEqR : F.term i' (lastIdx F i') = F.term iStar (lastIdx F iStar) := by linarith
  have hoL := owner_eq_of_term_eq F hEqL
  have hoR := owner_eq_of_term_eq F hEqR
  have hjne : F.term_owner iStar (firstIdx F iStar) ≠ F.term_owner iStar (lastIdx F iStar) :=
    ne_of_lt (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar))
  exact no_four_cycle F hjne hi'.symm
    ((F.inc_iff _ _).2 ⟨firstIdx F iStar, rfl⟩)
    ((F.inc_iff _ _).2 ⟨lastIdx F iStar, rfl⟩)
    ((F.inc_iff _ _).2 ⟨firstIdx F i', hoL⟩)
    ((F.inc_iff _ _).2 ⟨lastIdx F i', hoR⟩)

/-- Consecutive ownership and exact boundary alignment for a minimal-span component `i*`. -/
lemma min_span_arc_structure {m r : ℕ} (F : PlanarArcForest m r)
    (iStar : Fin r)
    (hMin : ∀ i : Fin r,
      F.term iStar (lastIdx F iStar) - F.term iStar (firstIdx F iStar) ≤
      F.term i (lastIdx F i) - F.term i (firstIdx F i)) :
    let jL := F.term_owner iStar (firstIdx F iStar)
    let jR := F.term_owner iStar (lastIdx F iStar)
    (∀ (i' : Fin r) (ℓ' : Fin (F.k i')),
      jL < F.term_owner i' ℓ' → F.term_owner i' ℓ' < jR → i' = iStar) ∧
    (∀ ℓ : Fin (F.k iStar), (F.term_owner iStar ℓ).val = jL.val + ℓ.val) ∧
    F.arcR jL = F.term iStar (firstIdx F iStar) ∧
    F.arcL jR = F.term iStar (lastIdx F iStar) ∧
    (∀ ℓ : Fin (F.k iStar), 0 < ℓ.val → ℓ.val + 1 < F.k iStar →
      F.arcL (F.term_owner iStar ℓ) = F.term iStar ℓ ∧
      F.arcR (F.term_owner iStar ℓ) = F.term iStar ℓ) := by
  intro jL jR
  have hOnly : ∀ (i' : Fin r) (ℓ' : Fin (F.k i')),
      jL < F.term_owner i' ℓ' → F.term_owner i' ℓ' < jR → i' = iStar := by
    intro i' ℓ' h1 h2
    by_contra hne
    have hL : F.term iStar (firstIdx F iStar) < F.term i' ℓ' :=
      lt_of_le_of_lt (F.term_in_arc iStar (firstIdx F iStar)).2
        (lt_of_lt_of_le (arcL_lt_arcL F h1) (F.term_in_arc i' ℓ').1)
    have hR : F.term i' ℓ' < F.term iStar (lastIdx F iStar) :=
      lt_of_le_of_lt (F.term_in_arc i' ℓ').2
        (lt_of_lt_of_le (arcL_lt_arcL F h2) (F.term_in_arc iStar (lastIdx F iStar)).1)
    exact no_other_term_in_min_span F iStar hMin hne ℓ' ⟨hL, hR⟩
  have hEveryMid : ∀ j : Fin m, jL < j → j < jR → ∃ ℓ : Fin (F.k iStar), F.term_owner iStar ℓ = j := by
    intro j hj1 hj2
    obtain ⟨i', ℓ', ho, _⟩ := F.hull_left j
    have hiEq : i' = iStar := hOnly i' ℓ' (ho.symm ▸ hj1) (ho.symm ▸ hj2)
    subst hiEq
    exact ⟨ℓ', ho⟩
  have hConsec : ∀ ℓ : Fin (F.k iStar), (F.term_owner iStar ℓ).val = jL.val + ℓ.val := by
    have hStep : ∀ (t : ℕ) (ht : t + 1 < F.k iStar),
        (F.term_owner iStar ⟨t + 1, ht⟩).val = (F.term_owner iStar ⟨t, by omega⟩).val + 1 := by
      intro t ht
      have hlt : F.term_owner iStar ⟨t, by omega⟩ < F.term_owner iStar ⟨t + 1, ht⟩ :=
        term_owner_strictMono F iStar (by change t < t + 1; omega)
      by_contra hne
      have hgap : (F.term_owner iStar ⟨t, by omega⟩).val + 1 < (F.term_owner iStar ⟨t + 1, ht⟩).val := by
        change (F.term_owner iStar ⟨t, by omega⟩).val < _ at hlt; omega
      let jMid : Fin m := ⟨(F.term_owner iStar ⟨t, by omega⟩).val + 1, by omega⟩
      have hj1 : jL < jMid := by
        have h0 : jL ≤ F.term_owner iStar ⟨t, by omega⟩ :=
          (term_owner_strictMono F iStar).monotone (by change 0 ≤ t; omega)
        change jL.val < (F.term_owner iStar ⟨t, by omega⟩).val + 1
        change jL.val ≤ _ at h0; omega
      have hj2 : jMid < jR := by
        have hlast : F.term_owner iStar ⟨t + 1, ht⟩ ≤ jR :=
          (term_owner_strictMono F iStar).monotone (by change t + 1 ≤ F.k iStar - 1; omega)
        change (F.term_owner iStar ⟨t, by omega⟩).val + 1 < jR.val
        change _ ≤ jR.val at hlast; omega
      obtain ⟨ℓ, hℓ⟩ := hEveryMid jMid hj1 hj2
      have hgt_t : (⟨t, by omega⟩ : Fin (F.k iStar)) < ℓ := by
        by_contra hle
        have hm := (term_owner_strictMono F iStar).monotone (not_lt.mp hle)
        rw [hℓ] at hm
        change (F.term_owner iStar ⟨t, by omega⟩).val + 1 ≤ _ at hm
        omega
      have hlt_t1 : ℓ < (⟨t + 1, ht⟩ : Fin (F.k iStar)) := by
        by_contra hge
        have hm := (term_owner_strictMono F iStar).monotone (not_lt.mp hge)
        rw [hℓ] at hm
        change _ ≤ (F.term_owner iStar ⟨t, by omega⟩).val + 1 at hm
        omega
      change t < ℓ.val at hgt_t
      change ℓ.val < t + 1 at hlt_t1
      omega
    intro ⟨t, ht⟩
    induction t with
    | zero =>
      simp only [jL, firstIdx, add_zero]
    | succ t ih =>
      have h1 := hStep t ht
      have h2 := ih (by omega)
      simp only [h1, h2]
      omega
  have hArcR_jL : F.arcR jL = F.term iStar (firstIdx F iStar) := by
    apply le_antisymm _ (F.term_in_arc iStar (firstIdx F iStar)).2
    obtain ⟨i', ℓ', ho, heq⟩ := F.hull_right jL
    rw [← heq]
    by_contra hgt
    push Not at hgt
    have hltR : F.term i' ℓ' < F.term iStar (lastIdx F iStar) := by
      have hjlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
      have := arcL_lt_arcL F hjlt
      linarith [heq, (F.term_in_arc iStar (lastIdx F iStar)).1]
    have hiEq : i' = iStar := by
      by_contra hne
      exact no_other_term_in_min_span F iStar hMin hne ℓ' ⟨hgt, hltR⟩
    rcases hiEq with rfl
    have hℓEq : ℓ' = firstIdx F i' := F.inc_distinct_owners i' ho
    rw [hℓEq] at hgt
    exact lt_irrefl _ hgt
  have hArcL_jR : F.arcL jR = F.term iStar (lastIdx F iStar) := by
    apply le_antisymm (F.term_in_arc iStar (lastIdx F iStar)).1
    obtain ⟨i', ℓ', ho, heq⟩ := F.hull_left jR
    rw [← heq]
    by_contra hlt
    push Not at hlt
    have hgtL : F.term iStar (firstIdx F iStar) < F.term i' ℓ' := by
      have hjlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
      have := arcL_lt_arcL F hjlt
      linarith [heq, (F.term_in_arc iStar (firstIdx F iStar)).2]
    have hiEq : i' = iStar := by
      by_contra hne
      exact no_other_term_in_min_span F iStar hMin hne ℓ' ⟨hgtL, hlt⟩
    rcases hiEq with rfl
    have hℓEq : ℓ' = lastIdx F i' := F.inc_distinct_owners i' ho
    rw [hℓEq] at hlt
    exact lt_irrefl _ hlt
  have hMidSingleton : ∀ ℓ : Fin (F.k iStar), 0 < ℓ.val → ℓ.val + 1 < F.k iStar →
      F.arcL (F.term_owner iStar ℓ) = F.term iStar ℓ ∧
      F.arcR (F.term_owner iStar ℓ) = F.term iStar ℓ := by
    intro ℓ hℓ0 hℓ1
    have hj1 : jL < F.term_owner iStar ℓ :=
      term_owner_strictMono F iStar (by change 0 < ℓ.val; exact hℓ0)
    have hj2 : F.term_owner iStar ℓ < jR :=
      term_owner_strictMono F iStar (by change ℓ.val < F.k iStar - 1; omega)
    constructor
    · obtain ⟨i', ℓ', ho, heq⟩ := F.hull_left (F.term_owner iStar ℓ)
      have hiEq : i' = iStar := hOnly i' ℓ' (ho.symm ▸ hj1) (ho.symm ▸ hj2)
      rcases hiEq with rfl
      have hℓEq : ℓ' = ℓ := F.inc_distinct_owners i' ho
      rw [← heq, hℓEq]
    · obtain ⟨i', ℓ', ho, heq⟩ := F.hull_right (F.term_owner iStar ℓ)
      have hiEq : i' = iStar := hOnly i' ℓ' (ho.symm ▸ hj1) (ho.symm ▸ hj2)
      rcases hiEq with rfl
      have hℓEq : ℓ' = ℓ := F.inc_distinct_owners i' ho
      rw [← heq, hℓEq]
  exact ⟨hOnly, hConsec, hArcR_jL, hArcL_jR, hMidSingleton⟩

/-- Deleting a star rooted at `v0` (where every dropped vertex `≠ v0` is adjacent ONLY to `v0`,
    and `v0` has at most one kept neighbor `anchor`) leaves a tree on `{v | P v}`. -/
lemma isTree_delete_star {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (v0 anchor : V) (P : V → Prop) (hv0P : ¬P v0) (hAncP : P anchor)
    (hDropLeaf : ∀ x : V, ¬P x → x ≠ v0 → ∀ y : V, G.Adj x y → y = v0)
    (hNbrV0 : ∀ y : V, G.Adj v0 y → y = anchor ∨ ¬P y) :
    (G.induce {v : V | P v}).IsTree := by
  rw [SimpleGraph.isTree_iff_existsUnique_path]
  refine ⟨⟨⟨anchor, hAncP⟩⟩, ?_⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path u v
  have hStay : ∀ w ∈ p.support, P w := by
    have hNoV0 : v0 ∉ p.support := by
      intro hv0Mem
      have hAux : ∀ {x y : V} (q : G.Walk x y), q.IsPath → P x → P y → v0 ∉ q.support := by
        intro x y q hq hx hy hmem
        have hStepIn : ∀ {a : V} (r : G.Walk v0 a), r.IsPath → P a →
            ∃ z : V, G.Adj v0 z ∧ z = anchor ∧ z ∈ r.support.tail := by
          intro a r hr ha
          cases r with
          | nil => exact False.elim (hv0P ha)
          | @cons _ z _ hvz r' =>
            rcases hNbrV0 z hvz with hEq | hzNotP
            · exact ⟨z, hvz, hEq, SimpleGraph.Walk.start_mem_support _⟩
            · exfalso
              have hzv0 : z ≠ v0 := (G.ne_of_adj hvz).symm
              cases r' with
              | nil => exact hzNotP ha
              | @cons _ w _ hzw r'' =>
                have hwv0 : w = v0 := hDropLeaf z hzNotP hzv0 w hzw
                have hn := hr.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hn
                exact hn.1 (Or.inr (hwv0 ▸ SimpleGraph.Walk.start_mem_support _))
        classical
        let q1 := q.takeUntil v0 hmem
        let q2 := q.dropUntil v0 hmem
        have hq1 : q1.IsPath := hq.takeUntil hmem
        have hq2 : q2.IsPath := hq.dropUntil hmem
        obtain ⟨z1, _, hz1Eq, hz1Mem⟩ := hStepIn q1.reverse hq1.reverse hx
        obtain ⟨z2, _, hz2Eq, hz2Mem⟩ := hStepIn q2 hq2 hy
        have hApp : q1.append q2 = q := SimpleGraph.Walk.take_spec q hmem
        have hNodup : q.support.Nodup := hq.support_nodup
        rw [← hApp, SimpleGraph.Walk.support_append] at hNodup
        have hIn1 : anchor ∈ q1.support := by
          have : z1 ∈ q1.reverse.support := List.mem_of_mem_tail hz1Mem
          rw [hz1Eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact this
        have hIn2 : anchor ∈ q2.support.tail := hz2Eq ▸ hz2Mem
        have hDisj := List.nodup_append.mp hNodup
        exact hDisj.2.2 anchor hIn1 anchor hIn2 rfl
      exact hAux p hp hu hv hv0Mem
    intro w hw
    by_contra hwNotP
    by_cases hwv0 : w = v0
    · exact hNoV0 (hwv0 ▸ hw)
    · have hwu : w ≠ u := fun h => hwNotP (h ▸ hu)
      have hAuxLeaf : ∀ {x y : V} (q : G.Walk x y), w ∈ q.support → x ≠ w →
          ∃ z : V, G.Adj z w ∧ z ∈ q.support := by
        intro x y q hmem hxw
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact False.elim (hxw hmem.symm)
        | @cons x z y hxz q' ih =>
          by_cases hzw : z = w
          · subst hzw
            exact ⟨x, hxz, SimpleGraph.Walk.start_mem_support _⟩
          · have hmem' : w ∈ q'.support := by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with rfl | hm
              · exact False.elim (hxw rfl)
              · exact hm
            obtain ⟨z', hz'w, hz'm⟩ := ih hmem' hzw
            exact ⟨z', hz'w, List.mem_cons_of_mem _ hz'm⟩
      obtain ⟨z, hzw, hzm⟩ := hAuxLeaf p hw hwu.symm
      have hzv0 : z = v0 := hDropLeaf w hwNotP hwv0 z hzw.symm
      exact hNoV0 (hzv0 ▸ hzm)
  let q : (G.induce {v : V | P v}).Walk ⟨u, hu⟩ ⟨v, hv⟩ := p.induce {v : V | P v} hStay
  have hqMap : q.map (SimpleGraph.Embedding.induce (G := G) {v | P v}).toHom = p := by
    simp [q]
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hS : q.support.map Subtype.val = p.support := by
      have := congrArg SimpleGraph.Walk.support hqMap
      rw [SimpleGraph.Walk.support_map] at this
      exact this
    exact List.Nodup.of_map Subtype.val (hS.symm ▸ hp.support_nodup)
  refine ⟨q, hq, ?_⟩
  intro r hr
  have hrMap : (r.map (SimpleGraph.Embedding.induce (G := G) {v | P v}).toHom).IsPath :=
    hr.map (SimpleGraph.Embedding.induce (G := G) {v | P v}).injective
  have heq : r.map (SimpleGraph.Embedding.induce (G := G) {v | P v}).toHom = p := huniq _ hrMap
  apply SimpleGraph.Walk.map_injective_of_injective
    (f := (SimpleGraph.Embedding.induce (G := G) {v | P v}).toHom)
    (SimpleGraph.Embedding.induce (G := G) {v | P v}).injective
  rw [heq, hqMap]

/-- Transporting `SimpleGraph.IsTree` along a graph isomorphism `G ≃g H`. -/
lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  rw [SimpleGraph.isTree_iff_existsUnique_path] at hG ⊢
  rcases hG with ⟨⟨v0⟩, hG⟩
  refine ⟨⟨e v0⟩, ?_⟩
  intro u v
  obtain ⟨p, hp, huniq⟩ := hG (e.symm u) (e.symm v)
  let p' : H.Walk u v := (p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)
  have hp' : p'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hS : p'.support = (p.map e.toHom).support := SimpleGraph.Walk.support_copy _ _ _
    rw [hS, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map e.injective
  refine ⟨p', hp', fun q hq => ?_⟩
  have hq0 : q.map e.symm.toHom = p := huniq _ (hq.map (f := e.symm.toHom) e.symm.injective)
  have hp'0 : p'.map e.symm.toHom = p := huniq _ (hp'.map (f := e.symm.toHom) e.symm.injective)
  have hMapEq : q.map e.symm.toHom = p'.map e.symm.toHom := hq0.trans hp'0.symm
  have hEqSupp : q.support = p'.support :=
    List.map_injective_iff.2 e.symm.injective
      (by simpa [SimpleGraph.Walk.support_map] using congrArg SimpleGraph.Walk.support hMapEq)
  exact SimpleGraph.Walk.ext_support hEqSupp

/-- Contracting `{a, v0, b}` (and deleting dropped degree-1 leaves of `v0`) in a tree `G`
    produces a tree `H` on `{v : V | P v}`. -/
lemma isTree_contract_three {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (a v0 b : V) (hab : a ≠ b) (hav : G.Adj a v0) (hbv : G.Adj b v0)
    (P : V → Prop)
    (haP : P a) (hv0P : ¬P v0) (hbP : ¬P b)
    (hDropLeaf : ∀ x : V, ¬P x → x ≠ v0 → x ≠ b → ∀ y : V, G.Adj x y → y = v0)
    (hNbrV0 : ∀ y : V, G.Adj v0 y → y = a ∨ y = b ∨ ¬P y) :
    let H : SimpleGraph {v : V | P v} :=
      { Adj := fun x y => x ≠ y ∧
          (G.Adj x.1 y.1 ∨ (x.1 = a ∧ G.Adj b y.1) ∨ (y.1 = a ∧ G.Adj x.1 b))
        symm := ⟨fun x y ⟨hne, h⟩ => by
          refine ⟨hne.symm, ?_⟩
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
          · exact Or.inr (Or.inl ⟨rfl, h.symm⟩)⟩
        loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
    H.IsTree := by
  intro H
  classical
  have hanev : a ≠ v0 := G.ne_of_adj hav
  have hbnev : b ≠ v0 := G.ne_of_adj hbv
  have hConnH : H.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨a, haP⟩, fun x => ?_⟩
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path a x.1
    have hAux : ∀ {u v : V} (w : G.Walk u v), w.IsPath → (P u ∨ u = v0 ∨ u = b) → (hv : P v) →
        H.Reachable (if hu : P u then ⟨u, hu⟩ else ⟨a, haP⟩) ⟨v, hv⟩ := by
      intro u v w hw hu hv
      induction w with
      | nil =>
        simp only [hv, ↓reduceDIte]
        exact SimpleGraph.Reachable.refl _
      | @cons u z v huz q ih =>
        have hq : q.IsPath := hw.of_cons
        have hz : P z ∨ z = v0 ∨ z = b := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzP, hzv0, hzb⟩
          have hu0 : u = v0 := hDropLeaf z hzP hzv0 hzb u huz.symm
          cases q with
          | nil => exact hzP hv
          | @cons _ w' _ hzw' q' =>
            have hw0 : w' = v0 := hDropLeaf z hzP hzv0 hzb w' hzw'
            have hnodup := hw.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
            have hv0Mem : v0 ∈ q'.support := hw0 ▸ SimpleGraph.Walk.start_mem_support q'
            exact hnodup.1 (Or.inr (hu0.symm ▸ hv0Mem))
        have hstep : H.Reachable
            (if hu' : P u then ⟨u, hu'⟩ else ⟨a, haP⟩)
            (if hz' : P z then ⟨z, hz'⟩ else ⟨a, haP⟩) := by
          by_cases hu' : P u <;> by_cases hz' : P z
          · simp only [hu', hz', ↓reduceDIte]
            exact SimpleGraph.Adj.reachable
              ⟨fun h => G.ne_of_adj huz (congrArg Subtype.val h), Or.inl huz⟩
          · simp only [hu', hz', ↓reduceDIte]
            by_cases hua : u = a
            · subst hua; exact SimpleGraph.Reachable.refl _
            · rcases hz with hzP | rfl | rfl
              · exact False.elim (hz' hzP)
              · rcases hNbrV0 u huz.symm with rfl | rfl | hnotP
                · exact False.elim (hua rfl)
                · exact False.elim (hbP hu')
                · exact False.elim (hnotP hu')
              · exact SimpleGraph.Adj.reachable
                  ⟨fun h => hua (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, huz⟩)⟩
          · simp only [hu', hz', ↓reduceDIte]
            by_cases hza : z = a
            · subst hza; exact SimpleGraph.Reachable.refl _
            · rcases hu with huP | rfl | rfl
              · exact False.elim (hu' huP)
              · rcases hNbrV0 z huz with rfl | rfl | hnotP
                · exact False.elim (hza rfl)
                · exact False.elim (hbP hz')
                · exact False.elim (hnotP hz')
              · exact SimpleGraph.Adj.reachable
                  ⟨fun h => hza (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, huz⟩)⟩
          · simp only [hu', hz', ↓reduceDIte]
            exact SimpleGraph.Reachable.refl _
        exact hstep.trans (ih hq hz hv)
    simpa [haP] using hAux p hp (Or.inl haP) x.2
  have hAcycH : H.IsAcyclic := by
    intro u c hc
    have liftAvoid : ∀ {x y : {v : V | P v}} (w : H.Walk x y),
        (⟨a, haP⟩ : {v : V | P v}) ∉ w.support →
        ∃ gw : G.Walk x.1 y.1,
          gw.support = w.support.map Subtype.val ∧
          gw.edges = w.edges.map (Sym2.map Subtype.val) := by
      intro x y w hna
      induction w with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons x z y hxz q ih =>
        have hxa : x.1 ≠ a := fun h => hna (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inl (Subtype.ext h.symm))
        have hza : z.1 ≠ a := fun h => hna (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (SimpleGraph.Walk.start_mem_support _ |> fun hm => by
            convert hm using 1; exact Subtype.ext h.symm))
        have hGxz : G.Adj x.1 z.1 := by
          rcases hxz.2 with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact False.elim (hxa h)
          · exact False.elim (hza h)
        obtain ⟨gq, hgqS, hgqE⟩ := ih (fun hm => hna (List.mem_cons_of_mem _ hm))
        exact ⟨SimpleGraph.Walk.cons hGxz gq, by simp [hgqS], by simp [hgqE]⟩
    by_cases haMem : (⟨a, haP⟩ : {v : V | P v}) ∈ c.support
    · let c0 := c.rotate ⟨a, haP⟩ haMem
      have hc0 : c0.IsCycle := hc.rotate haMem
      cases hEq0 : c0 with
      | nil => exact hc0.ne_nil hEq0
      | @cons _ x _ hax q0 =>
        have hq0_path : q0.IsPath := by
          rw [hEq0] at hc0
          rw [SimpleGraph.Walk.isPath_def]
          have hnd := hc0.support_nodup
          simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hnd
        cases hEq1 : q0.reverse with
        | nil =>
          have : q0 = SimpleGraph.Walk.nil := by
            have := congrArg SimpleGraph.Walk.reverse hEq1
            simpa using this
          rw [hEq0, this] at hc0
          have := hc0.three_le_length
          simp at this
        | @cons _ y _ hay q1 =>
          have hq1_path : q1.IsPath := by
            have hr : q0.reverse.IsPath := hq0_path.reverse
            rw [hEq1] at hr
            exact hr.of_cons
          have hxy : x ≠ y := by
            intro hxyEq
            subst hxyEq
            have hq1_nil : q1 = SimpleGraph.Walk.nil := by
              cases q1 with
              | nil => rfl
              | cons _ _ =>
                have hn := hq1_path.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
                exact False.elim (hn.1 (SimpleGraph.Walk.end_mem_support _))
            have hlen : c0.length = 2 := by
              have hq0_len : q0.length = q0.reverse.length :=
                (SimpleGraph.Walk.length_reverse q0).symm
              rw [hEq0, SimpleGraph.Walk.length_cons, hq0_len, hEq1, hq1_nil]
              simp
            have := hc0.three_le_length
            omega
          have haNotQ1 : (⟨a, haP⟩ : {v : V | P v}) ∉ q1.support := by
            have hr : q0.reverse.IsPath := hq0_path.reverse
            rw [hEq1] at hr
            have hn := hr.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
            exact hn.1
          obtain ⟨gq, hgq, _⟩ := liftAvoid q1 haNotQ1
          have hgq_path : gq.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, hgq]
            exact hq1_path.support_nodup.map Subtype.val_injective
          have hP_gq : ∀ w ∈ gq.support, P w := by
            intro w hw
            rw [hgq, List.mem_map] at hw
            obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw
            exact hw'
          have hv0Not : v0 ∉ gq.support := fun hm => hv0P (hP_gq v0 hm)
          have hbNot : b ∉ gq.support := fun hm => hbP (hP_gq b hm)
          have haNot : a ∉ gq.support := by
            intro hm
            rw [hgq, List.mem_map] at hm
            obtain ⟨z, hz, hza⟩ := hm
            exact haNotQ1 (by convert hz using 1; exact Subtype.ext hza.symm)
          have hxG : G.Adj a x.1 ∨ G.Adj b x.1 := by
            rcases hax.2 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hax.1 (Subtype.ext h.symm))
          have hyG : G.Adj a y.1 ∨ G.Adj b y.1 := by
            rcases hay.2 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (hay.1 (Subtype.ext h.symm))
          have hxyVal : y.1 ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
          have hgq_pos : 1 ≤ gq.length := by
            by_contra h0
            have hzero : gq.length = 0 := by omega
            exact hxyVal (SimpleGraph.Walk.eq_of_length_eq_zero hzero)
          rcases hxG with haxG | hbxG <;> rcases hyG with hayG | hbyG
          · let p1 : G.Walk a x.1 := SimpleGraph.Walk.cons haxG SimpleGraph.Walk.nil
            have hp1 : p1.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]; simp [p1, G.ne_of_adj haxG]
            let p2 : G.Walk a x.1 := SimpleGraph.Walk.cons hayG gq
            have hp2 : p2.IsPath := by
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
              exact ⟨haNot, hgq_path.support_nodup⟩
            have heq := (hT.existsUnique_path a x.1).unique hp1 hp2
            have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
            simp only [p1, p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
            omega
          · let p1 : G.Walk a b :=
              SimpleGraph.Walk.cons hav (SimpleGraph.Walk.cons hbv.symm SimpleGraph.Walk.nil)
            have hp1 : p1.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp [p1, hanev, hab, hbnev.symm]
            let p2 : G.Walk a b :=
              SimpleGraph.Walk.cons haxG
                (gq.reverse.append (SimpleGraph.Walk.cons hbyG.symm SimpleGraph.Walk.nil))
            have hp2 : p2.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              have h1 : (gq.reverse.append
                  (SimpleGraph.Walk.cons hbyG.symm SimpleGraph.Walk.nil)).support =
                  gq.reverse.support ++ [b] := by
                rw [SimpleGraph.Walk.support_append]
                simp
              rw [SimpleGraph.Walk.support_cons, h1, List.nodup_cons, List.nodup_append]
              refine ⟨?_, hgq_path.reverse.support_nodup, List.nodup_singleton _, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, not_or]
                exact ⟨by simpa [SimpleGraph.Walk.support_reverse] using haNot, hab⟩
              · intro w hw1 w' hw2 hEq
                simp only [List.mem_singleton] at hw2
                subst hw2; subst hEq
                exact hbNot (by simpa [SimpleGraph.Walk.support_reverse] using hw1)
            have heq := (hT.existsUnique_path a b).unique hp1 hp2
            have hsupp : p1.support = p2.support := congrArg SimpleGraph.Walk.support heq
            have hv0In : v0 ∈ p2.support := by
              rw [← hsupp]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            have hp2S : p2.support = a :: (gq.reverse.support ++ [b]) := by
              rw [show p2 = SimpleGraph.Walk.cons haxG
                (gq.reverse.append (SimpleGraph.Walk.cons hbyG.symm SimpleGraph.Walk.nil)) from rfl,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append]
              rfl
            rw [hp2S] at hv0In
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
              SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv0In
            rcases hv0In with h | h | h
            · exact hanev h.symm
            · exact hv0Not h
            · exact hbnev h.symm
          · let p1 : G.Walk a b :=
              SimpleGraph.Walk.cons hav (SimpleGraph.Walk.cons hbv.symm SimpleGraph.Walk.nil)
            have hp1 : p1.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp [p1, hanev, hab, hbnev.symm]
            let p2 : G.Walk a b :=
              SimpleGraph.Walk.cons hayG
                (gq.append (SimpleGraph.Walk.cons hbxG.symm SimpleGraph.Walk.nil))
            have hp2 : p2.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              have h1 : (gq.append
                  (SimpleGraph.Walk.cons hbxG.symm SimpleGraph.Walk.nil)).support =
                  gq.support ++ [b] := by
                rw [SimpleGraph.Walk.support_append]
                rfl
              rw [SimpleGraph.Walk.support_cons, h1, List.nodup_cons, List.nodup_append]
              refine ⟨?_, hgq_path.support_nodup, List.nodup_singleton _, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, not_or]
                exact ⟨haNot, hab⟩
              · intro w hw1 w' hw2 hEq
                simp only [List.mem_singleton] at hw2
                subst hw2; subst hEq
                exact hbNot hw1
            have heq := (hT.existsUnique_path a b).unique hp1 hp2
            have hsupp : p1.support = p2.support := congrArg SimpleGraph.Walk.support heq
            have hv0In : v0 ∈ p2.support := by
              rw [← hsupp]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            have hp2S : p2.support = a :: (gq.support ++ [b]) := by
              rw [show p2 = SimpleGraph.Walk.cons hayG
                (gq.append (SimpleGraph.Walk.cons hbxG.symm SimpleGraph.Walk.nil)) from rfl,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append]
              rfl
            rw [hp2S] at hv0In
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv0In
            rcases hv0In with h | h | h
            · exact hanev h.symm
            · exact hv0Not h
            · exact hbnev h.symm
          · let p1 : G.Walk b x.1 := SimpleGraph.Walk.cons hbxG SimpleGraph.Walk.nil
            have hp1 : p1.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]; simp [p1, G.ne_of_adj hbxG]
            let p2 : G.Walk b x.1 := SimpleGraph.Walk.cons hbyG gq
            have hp2 : p2.IsPath := by
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
              exact ⟨hbNot, hgq_path.support_nodup⟩
            have heq := (hT.existsUnique_path b x.1).unique hp1 hp2
            have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
            simp only [p1, p2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
            omega
    · obtain ⟨gc, hgcS, hgcE⟩ := liftAvoid c haMem
      have hgc_cyc : gc.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, hgcE]
          exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        · intro hnil
          have hlen := congrArg List.length hgcS
          simp only [hnil, SimpleGraph.Walk.support_nil, List.length_singleton,
            List.length_map, SimpleGraph.Walk.length_support] at hlen
          have h3 := hc.three_le_length
          omega
        · have ht : gc.support.tail = c.support.tail.map Subtype.val := by
            cases h1 : gc.support with
            | nil => exact absurd h1 (SimpleGraph.Walk.support_ne_nil _)
            | cons _ _ =>
              rw [h1] at hgcS
              cases h2 : c.support with
              | nil => exact absurd h2 (SimpleGraph.Walk.support_ne_nil _)
              | cons _ _ =>
                rw [h2] at hgcS
                simpa using (List.cons.inj hgcS).2
          rw [ht]
          exact hc.support_nodup.map Subtype.val_injective
      exact hT.isAcyclic gc hgc_cyc
  exact ⟨hConnH, hAcycH⟩

/-- Base case `r = 1` of Theorem 6.5(1). -/
lemma forest_bijection_base {m : ℕ} (F : PlanarArcForest m 1) :
    ∃ e : Fin (m - 1) ≃ Σ i : Fin 1, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2 := by
  let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hSurj : Function.Surjective (F.term_owner i0) := by
    intro j
    obtain ⟨i', ℓ', ho, _⟩ := F.hull_left j
    have hi : i' = i0 := Subsingleton.elim i' i0
    subst hi
    exact ⟨ℓ', ho⟩
  have hBij : Function.Bijective (F.term_owner i0) :=
    ⟨F.inc_distinct_owners i0, hSurj⟩
  have hkEq : F.k i0 = m := by
    have := Fintype.card_of_bijective hBij
    simpa using this
  have hOwnerVal : ∀ ℓ : Fin (F.k i0), (F.term_owner i0 ℓ).val = ℓ.val := by
    have hmono := term_owner_strictMono F i0
    have hge : ∀ ℓ : Fin (F.k i0), ℓ.val ≤ (F.term_owner i0 ℓ).val := by
      intro ⟨t, ht⟩
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt := hmono (show (⟨t, by omega⟩ : Fin (F.k i0)) < ⟨t + 1, ht⟩ by
          change t < t + 1; omega)
        have h1 := ih (by omega)
        change t ≤ (F.term_owner i0 ⟨t, by omega⟩).val at h1
        change (F.term_owner i0 ⟨t, by omega⟩).val < (F.term_owner i0 ⟨t + 1, ht⟩).val at hlt
        change t + 1 ≤ (F.term_owner i0 ⟨t + 1, ht⟩).val
        omega
    have hle : ∀ ℓ : Fin (F.k i0), (F.term_owner i0 ℓ).val ≤ ℓ.val := by
      intro ⟨t, ht⟩
      have hdesc : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d = F.k i0 - 1),
          (F.term_owner i0 ⟨a, by omega⟩).val ≤ a := by
        intro d
        induction d with
        | zero =>
          intro a ha
          have hltm := (F.term_owner i0 ⟨a, by omega⟩).isLt
          omega
        | succ d ih =>
          intro a ha
          have h1 := ih (a + 1) (by omega)
          have hlt := hmono (show (⟨a, by omega⟩ : Fin (F.k i0)) < ⟨a + 1, by omega⟩ by
            change a < a + 1; omega)
          change (F.term_owner i0 ⟨a, by omega⟩).val < _ at hlt
          omega
      exact hdesc (F.k i0 - 1 - t) t (by omega)
    intro ℓ
    exact le_antisymm (hle ℓ) (hge ℓ)
  have hArcEq : ∀ (t : ℕ) (ht : t < m),
      F.arcL ⟨t, ht⟩ = F.term i0 ⟨t, by omega⟩ ∧
      F.arcR ⟨t, ht⟩ = F.term i0 ⟨t, by omega⟩ := by
    intro t ht
    constructor
    · obtain ⟨i', ℓ', ho, heq⟩ := F.hull_left ⟨t, ht⟩
      have hi : i' = i0 := Subsingleton.elim i' i0
      subst hi
      have hℓv : ℓ'.val = t := by
        have := hOwnerVal ℓ'
        rw [ho] at this
        exact this.symm
      have hℓ : ℓ' = ⟨t, by omega⟩ := Fin.ext hℓv
      rw [← heq, hℓ]
    · obtain ⟨i', ℓ', ho, heq⟩ := F.hull_right ⟨t, ht⟩
      have hi : i' = i0 := Subsingleton.elim i' i0
      subst hi
      have hℓv : ℓ'.val = t := by
        have := hOwnerVal ℓ'
        rw [ho] at this
        exact this.symm
      have hℓ : ℓ' = ⟨t, by omega⟩ := Fin.ext hℓv
      rw [← heq, hℓ]
  let e : Fin (m - 1) ≃ Σ i : Fin 1, Fin (F.k i - 1) :=
    { toFun := fun j => ⟨i0, ⟨j.val, by omega⟩⟩
      invFun := fun ⟨i, ℓ⟩ => ⟨ℓ.val, by
        have hi : i = i0 := Subsingleton.elim i i0
        subst hi; omega⟩
      left_inv := fun j => by ext; rfl
      right_inv := fun ⟨i, ℓ⟩ => by
        have hi : i = i0 := Subsingleton.elim i i0
        subst hi; rfl }
  refine ⟨e, fun j => ?_⟩
  have h1 := (hArcEq j.val (by omega)).2
  have h2 := (hArcEq (j.val + 1) (by omega)).1
  constructor
  · change F.term i0 ⟨j.val, _⟩ ≤ F.arcR ⟨j.val, _⟩
    rw [h1]
  · change F.arcL ⟨j.val + 1, _⟩ ≤ F.term i0 ⟨j.val + 1, _⟩
    rw [h2]

/-- Glue a bijection on the `(r - 1)`-component reduced forest `F'` with the `d = F.k iStar - 1`
    consecutive gaps `jL, ..., jL + d - 1` assigned to `iStar`. -/
lemma combine_gap_bijection {m r : ℕ} (F : PlanarArcForest m r)
    (iStar : Fin r) (r' : ℕ) (_hrEq : r = r' + 1)
    (jL : Fin m) (d : ℕ) (hdEq : d = F.k iStar - 1)
    (hBound : jL.val + d < m)
    (hStarGaps : ∀ ℓ : Fin (F.k iStar - 1),
      F.compGapLeft iStar ℓ ≤ F.gapLeft ⟨jL.val + ℓ.val, by omega⟩ ∧
      F.gapRight ⟨jL.val + ℓ.val, by omega⟩ ≤ F.compGapRight iStar ℓ)
    (embComp : Fin r' → Fin r)
    (hEmbInj : Function.Injective embComp)
    (hEmbNe : ∀ i' : Fin r', embComp i' ≠ iStar)
    (hEmbSurj : ∀ i : Fin r, i ≠ iStar → ∃ i' : Fin r', embComp i' = i)
    (F' : PlanarArcForest (m - d) r')
    (hk' : ∀ i' : Fin r', F'.k i' = F.k (embComp i'))
    (hterm' : ∀ (i' : Fin r') (ℓ : Fin (F'.k i')),
      F'.term i' ℓ = F.term (embComp i') (Fin.cast (hk' i') ℓ))
    (hGapContain : ∀ g' : Fin (m - d - 1),
      let orig : Fin (m - 1) :=
        if g'.val < jL.val then ⟨g'.val, by omega⟩ else ⟨g'.val + d, by omega⟩
      F'.gapLeft g' ≤ F.gapLeft orig ∧ F.gapRight orig ≤ F'.gapRight g')
    (e' : Fin (m - d - 1) ≃ Σ i' : Fin r', Fin (F'.k i' - 1))
    (he' : ∀ g' : Fin (m - d - 1),
      F'.compGapLeft (e' g').1 (e' g').2 ≤ F'.gapLeft g' ∧
      F'.gapRight g' ≤ F'.compGapRight (e' g').1 (e' g').2) :
    ∃ e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2 := by
  classical
  -- Build equivalence `Fin (m - 1) ≃ Fin (F.k iStar - 1) ⊕ Fin (m - d - 1)`.
  let splitGap : Fin (m - 1) ≃ Fin (F.k iStar - 1) ⊕ Fin (m - d - 1) :=
    { toFun := fun j =>
        if h1 : j.val < jL.val then
          Sum.inr ⟨j.val, by omega⟩
        else if h2 : j.val < jL.val + d then
          Sum.inl ⟨j.val - jL.val, by omega⟩
        else
          Sum.inr ⟨j.val - d, by omega⟩
      invFun := fun s => match s with
        | Sum.inl ℓ => ⟨jL.val + ℓ.val, by omega⟩
        | Sum.inr g' => if g'.val < jL.val then ⟨g'.val, by omega⟩ else ⟨g'.val + d, by omega⟩
      left_inv := fun j => by
        by_cases h1 : j.val < jL.val
        · simp [h1]
        · by_cases h2 : j.val < jL.val + d
          · simp only [h1, h2, ↓reduceDIte]
            ext; simp; omega
          · simp only [h1, h2, ↓reduceDIte]
            have hge : ¬(j.val - d < jL.val) := by omega
            simp only [hge, ↓reduceIte]
            ext; simp; omega
      right_inv := fun s => by
        cases s with
        | inl ℓ =>
          have h1 : ¬(jL.val + ℓ.val < jL.val) := by omega
          have h2 : jL.val + ℓ.val < jL.val + d := by omega
          simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq]
          ext; simp
        | inr g' =>
          by_cases h1 : g'.val < jL.val
          · simp [h1]
          · have h1' : ¬(g'.val + d < jL.val) := by omega
            have h2' : ¬(g'.val + d < jL.val + d) := by omega
            simp only [h1, ↓reduceIte, h1', h2', ↓reduceDIte, Sum.inr.injEq]
            ext; simp }
  -- Build equivalence `Fin r ≃ Unit ⊕ Fin r'`.
  let splitComp : Unit ⊕ Fin r' ≃ Fin r :=
    { toFun := fun s => match s with
        | Sum.inl () => iStar
        | Sum.inr i' => embComp i'
      invFun := fun i =>
        if h : i = iStar then Sum.inl ()
        else Sum.inr (Classical.choose (hEmbSurj i h))
      left_inv := fun s => by
        cases s with
        | inl u => cases u; simp
        | inr i' =>
          simp only [hEmbNe i', ↓reduceDIte, Sum.inr.injEq]
          exact hEmbInj (Classical.choose_spec (hEmbSurj (embComp i') (hEmbNe i')))
      right_inv := fun i => by
        by_cases h : i = iStar
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact Classical.choose_spec (hEmbSurj i h) }
  let combineSigma : Fin (F.k iStar - 1) ⊕ (Σ i' : Fin r', Fin (F'.k i' - 1)) ≃
      Σ i : Fin r, Fin (F.k i - 1) :=
    { toFun := fun s => match s with
        | Sum.inl ℓ => ⟨iStar, ℓ⟩
        | Sum.inr ⟨i', ℓ'⟩ => ⟨embComp i', ⟨ℓ'.val, by have := hk' i'; omega⟩⟩
      invFun := fun ⟨i, ℓ⟩ =>
        if h : i = iStar then
          Sum.inl ⟨ℓ.val, by subst h; exact ℓ.isLt⟩
        else
          let i' := Classical.choose (hEmbSurj i h)
          have hi' : embComp i' = i := Classical.choose_spec (hEmbSurj i h)
          Sum.inr ⟨i', ⟨ℓ.val, by have := hk' i'; rw [hi'] at this; omega⟩⟩
      left_inv := fun s => by
        cases s with
        | inl ℓ => simp
        | inr p =>
          rcases p with ⟨i', ℓ'⟩
          simp only [hEmbNe i', ↓reduceDIte, Sum.inr.injEq]
          have heq : Classical.choose (hEmbSurj (embComp i') (hEmbNe i')) = i' :=
            hEmbInj (Classical.choose_spec (hEmbSurj (embComp i') (hEmbNe i')))
          refine Sigma.ext heq ?_
          exact (Fin.heq_ext_iff (congrArg (fun x => F'.k x - 1) heq)).2 rfl
      right_inv := fun ⟨i, ℓ⟩ => by
        by_cases h : i = iStar
        · subst h; simp
        · simp only [h, ↓reduceDIte]
          have hi' : embComp (Classical.choose (hEmbSurj i h)) = i :=
            Classical.choose_spec (hEmbSurj i h)
          refine Sigma.ext hi' ?_
          exact (Fin.heq_ext_iff (congrArg (fun x => F.k x - 1) hi')).2 rfl }
  let e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1) :=
    splitGap.trans ((Equiv.sumCongr (Equiv.refl _) e').trans combineSigma)
  refine ⟨e, fun j => ?_⟩
  cases hs : splitGap j with
  | inl ℓ =>
    have hjEq : j = ⟨jL.val + ℓ.val, by omega⟩ := by
      have := splitGap.symm_apply_apply j
      rw [hs] at this
      exact this.symm
    have hej : e j = ⟨iStar, ℓ⟩ := by
      simp [e, hs, combineSigma]
    rw [hej, hjEq]
    exact hStarGaps ℓ
  | inr g' =>
    have hjEq : j = if g'.val < jL.val then ⟨g'.val, by omega⟩ else ⟨g'.val + d, by omega⟩ := by
      have := splitGap.symm_apply_apply j
      rw [hs] at this
      exact this.symm
    have hej : e j = ⟨embComp (e' g').1, ⟨(e' g').2.val, by have := hk' (e' g').1; omega⟩⟩ := by
      simp [e, hs, combineSigma]
    rw [hej, hjEq]
    have h1 := he' g'
    have h2 := hGapContain g'
    have hL : F.compGapLeft (embComp (e' g').1) ⟨(e' g').2.val, by have := hk' (e' g').1; omega⟩ =
        F'.compGapLeft (e' g').1 (e' g').2 := by
      unfold PlanarArcForest.compGapLeft
      rw [hterm']
      rfl
    have hR : F.compGapRight (embComp (e' g').1) ⟨(e' g').2.val, by have := hk' (e' g').1; omega⟩ =
        F'.compGapRight (e' g').1 (e' g').2 := by
      unfold PlanarArcForest.compGapRight
      rw [hterm']
      rfl
    rw [hL, hR]
    exact ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

/-- Main induction for Theorem 6.5(1): `∀ r ≥ 1, ∀ m, ∀ F : PlanarArcForest m r, ...`. -/
lemma forest_bijection_part1 : ∀ (r : ℕ), 1 ≤ r → ∀ (m : ℕ) (F : PlanarArcForest m r),
    ∃ e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2 := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r' ih =>
    intro _ m F
    by_cases hr0 : r' = 0
    · subst hr0
      exact forest_bijection_base F
    · have hr'pos : 1 ≤ r' := by omega
      classical
      -- Choose `iStar : Fin (r' + 1)` minimizing `F.term i (last) - F.term i (first)`.
      have hne : (Finset.univ : Finset (Fin (r' + 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨iStar, _, hMin⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin (r' + 1) => F.term i (lastIdx F i) - F.term i (firstIdx F i)) hne
      have hMin' : ∀ i : Fin (r' + 1),
          F.term iStar (lastIdx F iStar) - F.term iStar (firstIdx F iStar) ≤
          F.term i (lastIdx F i) - F.term i (firstIdx F i) := fun i => hMin i (Finset.mem_univ i)
      obtain ⟨hOnly, hConsec, hArcR_jL, hArcL_jR, hMidSing⟩ := min_span_arc_structure F iStar hMin'
      let jL : Fin m := F.term_owner iStar (firstIdx F iStar)
      let jR : Fin m := F.term_owner iStar (lastIdx F iStar)
      let d : ℕ := F.k iStar - 1
      have hd_pos : 1 ≤ d := by have := F.hk iStar; omega
      have hjR_val : jR.val = jL.val + d := hConsec (lastIdx F iStar)
      have hBound : jL.val + d < m := hjR_val ▸ jR.isLt
      -- Exact containment for the `d` gaps assigned to `iStar`:
      have hStarGaps : ∀ ℓ : Fin (F.k iStar - 1),
          F.compGapLeft iStar ℓ ≤ F.gapLeft ⟨jL.val + ℓ.val, by omega⟩ ∧
          F.gapRight ⟨jL.val + ℓ.val, by omega⟩ ≤ F.compGapRight iStar ℓ := by
        intro ℓ
        let ℓ0 : Fin (F.k iStar) := ⟨ℓ.val, by omega⟩
        let ℓ1 : Fin (F.k iStar) := ⟨ℓ.val + 1, by omega⟩
        have ho0 : F.term_owner iStar ℓ0 = ⟨jL.val + ℓ.val, by omega⟩ :=
          Fin.ext (hConsec ℓ0)
        have ho1 : F.term_owner iStar ℓ1 = ⟨jL.val + ℓ.val + 1, by omega⟩ :=
          Fin.ext (by have := hConsec ℓ1; change _ = jL.val + (ℓ.val + 1) at this; omega)
        constructor
        · change F.term iStar ℓ0 ≤ F.arcR ⟨jL.val + ℓ.val, by omega⟩
          rw [← ho0]
          exact (F.term_in_arc iStar ℓ0).2
        · change F.arcL ⟨jL.val + ℓ.val + 1, by omega⟩ ≤ F.term iStar ℓ1
          rw [← ho1]
          exact (F.term_in_arc iStar ℓ1).1
      -- Component embedding `Fin r' → Fin (r' + 1)` skipping `iStar`:
      let embComp : Fin r' → Fin (r' + 1) := iStar.succAbove
      have hEmbInj : Function.Injective embComp := Fin.succAbove_right_injective
      have hEmbNe : ∀ i' : Fin r', embComp i' ≠ iStar := fun i' => Fin.succAbove_ne iStar i'
      have hEmbSurj : ∀ i : Fin (r' + 1), i ≠ iStar → ∃ i' : Fin r', embComp i' = i :=
        fun i hi => Fin.exists_succAbove_eq hi
      -- Predicate: does arc `j` have another neighbor `i' ≠ iStar`?
      let hasOther (j : Fin m) : Prop :=
        ∃ i' : Fin (r' + 1), i' ≠ iStar ∧ F.incGraph.Adj (Sum.inl j) (Sum.inr i')
      -- Since `r' ≥ 1` and `F.incGraph` is connected, at least one of `jL`, `jR` has another neighbor!
      have hAtLeastOne : hasOther jL ∨ hasOther jR := by
        -- Take any `i0 ≠ iStar` (exists since `r' ≥ 1`), look at unique path from `Sum.inr iStar`
        -- to `Sum.inr i0`. Its first step goes to some `Sum.inl j` owned by `iStar`, and its
        -- second step goes to some `Sum.inr i1` (`i1 ≠ iStar`)! By `hOnly`, `j ∈ {jL, jR}`!
        let i0 : Fin (r' + 1) := embComp ⟨0, by omega⟩
        have hi0 : i0 ≠ iStar := hEmbNe _
        obtain ⟨p, hp, _⟩ := F.inc_isTree.existsUnique_path (Sum.inr iStar) (Sum.inr i0)
        match p, hp with
        | .nil, _ => exact False.elim (hi0 rfl)
        | .cons (v := Sum.inr i1) h1 _, _ => exact False.elim (F.inc_bipartite_r iStar i1 h1)
        | .cons (v := Sum.inl j1) h1 (.cons (v := Sum.inl j2) h2 _), _ =>
            exact False.elim (F.inc_bipartite_l j1 j2 h2)
        | .cons (v := Sum.inl j1) h1 (.cons (v := Sum.inr i2) h2 q2), hp =>
            have hi2 : i2 ≠ iStar := by
              intro heq
              subst heq
              have hn := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hn
              exact hn.1 (Or.inr (SimpleGraph.Walk.start_mem_support q2))
            obtain ⟨ℓ1, hℓ1⟩ := (F.inc_iff j1 iStar).1 h1.symm
            obtain ⟨ℓ2, hℓ2⟩ := (F.inc_iff j1 i2).1 h2
            have hj1_ge : jL ≤ j1 := by
              rw [← hℓ1]
              exact (term_owner_strictMono F iStar).monotone (Nat.zero_le _)
            have hj1_le : j1 ≤ jR := by
              rw [← hℓ1]
              exact (term_owner_strictMono F iStar).monotone (by
                change ℓ1.val ≤ F.k iStar - 1; omega)
            rcases eq_or_lt_of_le hj1_ge with rfl | hgt
            · exact Or.inl ⟨i2, hi2, h2⟩
            · rcases eq_or_lt_of_le hj1_le with rfl | hlt
              · exact Or.inr ⟨i2, hi2, h2⟩
              · exact False.elim (hi2 (hOnly i2 ℓ2 (hℓ2.symm ▸ hgt) (hℓ2.symm ▸ hlt)))
      -- Helper: any `i ≠ iStar` has NO owner strictly in `(jL, jR)`.
      have hNotMid : ∀ (i' : Fin r') (ℓ : Fin (F.k (embComp i'))),
          (F.term_owner (embComp i') ℓ).val ≤ jL.val ∨ jR.val ≤ (F.term_owner (embComp i') ℓ).val := by
        intro i' ℓ
        by_contra hnot
        push Not at hnot
        exact hEmbNe i' (hOnly (embComp i') ℓ hnot.1 hnot.2)
      -- Helper: `2 ≤ m - d` in all three cases!
      -- We split into Case A (`hasOther jL ∧ hasOther jR`), Case B1 (`¬hasOther jL ∧ hasOther jR`),
      -- and Case B2 (`hasOther jL ∧ ¬hasOther jR`).
      by_cases hL : hasOther jL
      · by_cases hR : hasOther jR
        · -- ========================================================================
          -- CASE A: BOTH `jL` AND `jR` HAVE OTHER NEIGHBORS (MERGE `jL..jR` -> `jL`)
          -- ========================================================================
          have hm'2 : 2 ≤ m - d := by
            -- Take `i0 := embComp ⟨0, _⟩`. Its two distinct owners cannot both be in `{jL, jR}`
            -- (else 4-cycle with `iStar`!), so at least one lies outside `[jL, jR]`, giving `m - d ≥ 2`.
            let i0 : Fin r' := ⟨0, by omega⟩
            let a0 := F.term_owner (embComp i0) (firstIdx F (embComp i0))
            let a1 := F.term_owner (embComp i0) (lastIdx F (embComp i0))
            have ha_lt : a0 < a1 := term_owner_strictMono F (embComp i0) (firstIdx_lt_lastIdx F (embComp i0))
            rcases hNotMid i0 (firstIdx F (embComp i0)) with h0L | h0R <;>
            rcases hNotMid i0 (lastIdx F (embComp i0)) with h1L | h1R
            · -- Both ≤ jL, so a0 < a1 ≤ jL, hence jL ≥ 1, so m - d > jL ≥ 1 -> m - d ≥ 2!
              change a0.val < a1.val at ha_lt; omega
            · -- a0 ≤ jL and jR ≤ a1. Cannot have a0 = jL and a1 = jR (4-cycle!).
              by_cases hBoth : a0 = jL ∧ a1 = jR
              · exfalso
                exact no_four_cycle F (ne_of_lt (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)))
                  (hEmbNe i0).symm
                  ((F.inc_iff _ _).2 ⟨firstIdx F iStar, rfl⟩)
                  ((F.inc_iff _ _).2 ⟨lastIdx F iStar, rfl⟩)
                  ((F.inc_iff _ _).2 ⟨firstIdx F (embComp i0), hBoth.1⟩)
                  ((F.inc_iff _ _).2 ⟨lastIdx F (embComp i0), hBoth.2⟩)
              · have : a0.val < jL.val ∨ jR.val < a1.val := by
                  by_contra hnot; push Not at hnot
                  exact hBoth ⟨Fin.ext (le_antisymm h0L hnot.1), Fin.ext (le_antisymm hnot.2 h1R)⟩
                have := a1.isLt; omega
            · change a0.val < a1.val at ha_lt; omega
            · change a0.val < a1.val at ha_lt; have := a1.isLt; omega
          -- Map `Fin (m - d) → Fin m` skipping `jL+1..jR`:
          let keepA (t : Fin (m - d)) : Fin m :=
            if t.val ≤ jL.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
          let arcLA (t : Fin (m - d)) : ℝ := F.arcL (keepA t)
          let arcRA (t : Fin (m - d)) : ℝ :=
            if t.val = jL.val then F.arcR jR else F.arcR (keepA t)
          let ownerA (i' : Fin r') (ℓ : Fin (F.k (embComp i'))) : Fin (m - d) :=
            let j := F.term_owner (embComp i') ℓ
            if h1 : j.val ≤ jL.val then ⟨j.val, by omega⟩
            else if h2 : j.val = jR.val then ⟨jL.val, by omega⟩
            else ⟨j.val - d, by
              have := hNotMid i' ℓ
              have := j.isLt
              omega⟩
          -- Build `F' : PlanarArcForest (m - d) r'`!
          let PA : Fin m ⊕ Fin (r' + 1) → Prop := fun v => match v with
            | Sum.inl j => j.val ≤ jL.val ∨ jR.val < j.val
            | Sum.inr i => i ≠ iStar
          have hTreeSub := isTree_contract_three F.inc_isTree
            (Sum.inl jL) (Sum.inr iStar) (Sum.inl jR)
            (fun h => (ne_of_lt (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar))) (Sum.inl.inj h))
            ((F.inc_iff _ _).2 ⟨firstIdx F iStar, rfl⟩)
            ((F.inc_iff _ _).2 ⟨lastIdx F iStar, rfl⟩)
            PA (Or.inl le_rfl) (fun h => h rfl) (by
              show ¬(jR.val ≤ jL.val ∨ jR.val < jR.val); omega)
            (by
              intro x hxP hxv0 hxb y hxy
              cases x with
              | inr i => exact False.elim (hxP (fun h => hxv0 (congrArg Sum.inr h)))
              | inl j =>
                have hjRange : jL < j ∧ j < jR := by
                  simp only [PA] at hxP; push Not at hxP
                  have hneR : j ≠ jR := fun h => hxb (congrArg Sum.inl h)
                  have hneRv : j.val ≠ jR.val := fun h => hneR (Fin.ext h)
                  exact ⟨hxP.1, by change j.val < jR.val; omega⟩
                cases y with
                | inl j2 => exact False.elim (F.inc_bipartite_l j j2 hxy)
                | inr i =>
                  obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j i).1 hxy
                  exact congrArg Sum.inr (hOnly i ℓ (hℓ.symm ▸ hjRange.1) (hℓ.symm ▸ hjRange.2)))
            (by
              intro y hy
              cases y with
              | inr i => exact False.elim (F.inc_bipartite_r iStar i hy)
              | inl j =>
                obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j iStar).1 hy.symm
                have hjGe : jL.val ≤ j.val := by
                  have := hConsec ℓ; rw [hℓ] at this; omega
                have hjLe : j.val ≤ jR.val := by
                  have := hConsec ℓ; rw [hℓ] at this; omega
                by_cases h1 : j = jL
                · exact Or.inl (congrArg Sum.inl h1)
                · by_cases h2 : j = jR
                  · exact Or.inr (Or.inl (congrArg Sum.inl h2))
                  · right; right
                    have h1v : j.val ≠ jL.val := fun h => h1 (Fin.ext h)
                    have h2v : j.val ≠ jR.val := fun h => h2 (Fin.ext h)
                    show ¬(j.val ≤ jL.val ∨ jR.val < j.val); omega)
          let G' : SimpleGraph (Fin (m - d) ⊕ Fin r') :=
            { Adj := fun u v => match u, v with
                | Sum.inl t, Sum.inr i' => ∃ ℓ : Fin (F.k (embComp i')), ownerA i' ℓ = t
                | Sum.inr i', Sum.inl t => ∃ ℓ : Fin (F.k (embComp i')), ownerA i' ℓ = t
                | _, _ => False
              symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
              loopless := ⟨fun u => by cases u <;> simp⟩ }
          let isoA : {v : Fin m ⊕ Fin (r' + 1) | PA v} ≃ Fin (m - d) ⊕ Fin r' :=
            { toFun := fun ⟨v, hv⟩ => match v with
                | Sum.inl j =>
                  if h1 : j.val ≤ jL.val then Sum.inl ⟨j.val, by omega⟩
                  else Sum.inl ⟨j.val - d, by simp only [PA] at hv; have := j.isLt; omega⟩
                | Sum.inr i => Sum.inr (Classical.choose (hEmbSurj i hv))
              invFun := fun u => match u with
                | Sum.inl t => ⟨Sum.inl (keepA t), by
                    simp only [PA, keepA]
                    split_ifs with h1
                    · exact Or.inl h1
                    · exact Or.inr (by change jR.val < t.val + d; omega)⟩
                | Sum.inr i' => ⟨Sum.inr (embComp i'), hEmbNe i'⟩
              left_inv := fun ⟨v, hv⟩ => by
                cases v with
                | inl j =>
                  ext1; dsimp only
                  by_cases h1 : j.val ≤ jL.val
                  · simp [h1, keepA]
                  · simp only [h1, ↓reduceDIte, keepA]
                    have hPA : j.val ≤ jL.val ∨ jR.val < j.val := hv
                    have h2 : ¬(j.val - d ≤ jL.val) := by omega
                    simp only [h2, ↓reduceIte, Sum.inl.injEq]
                    apply Fin.ext; simp; omega
                | inr i =>
                  ext1
                  simp only [Sum.inr.injEq]
                  exact Classical.choose_spec (hEmbSurj i hv)
              right_inv := fun u => by
                cases u with
                | inl t =>
                  dsimp only [keepA]
                  by_cases h1 : t.val ≤ jL.val
                  · simp [h1]
                  · simp only [h1, ↓reduceIte]
                    have h2 : ¬(t.val + d ≤ jL.val) := by omega
                    simp only [h2, ↓reduceDIte, Sum.inl.injEq]
                    apply Fin.ext; simp
                | inr i' =>
                  simp only [Sum.inr.injEq]
                  exact hEmbInj (Classical.choose_spec (hEmbSurj (embComp i') (hEmbNe i'))) }
          have hGraphIso : ∀ x y : {v : Fin m ⊕ Fin (r' + 1) | PA v},
              (x ≠ y ∧ (F.incGraph.Adj x.1 y.1 ∨
                (x.1 = Sum.inl jL ∧ F.incGraph.Adj (Sum.inl jR) y.1) ∨
                (y.1 = Sum.inl jL ∧ F.incGraph.Adj x.1 (Sum.inl jR)))) ↔
              G'.Adj (isoA x) (isoA y) := by
            intro ⟨x, hx⟩ ⟨y, hy⟩
            -- Helper for inl-inr case:
            have hInlInr : ∀ (j : Fin m) (hj : j.val ≤ jL.val ∨ jR.val < j.val)
                (i : Fin (r' + 1)) (hi : i ≠ iStar),
                let t : Fin (m - d) := if h1 : j.val ≤ jL.val then ⟨j.val, by omega⟩
                  else ⟨j.val - d, by have := j.isLt; omega⟩
                let i' : Fin r' := Classical.choose (hEmbSurj i hi)
                (F.incGraph.Adj (Sum.inl j) (Sum.inr i) ∨
                  (j = jL ∧ F.incGraph.Adj (Sum.inl jR) (Sum.inr i))) ↔
                ∃ ℓ : Fin (F.k (embComp i')), ownerA i' ℓ = t := by
              intro j hj i hi t i'
              have hiEq : embComp i' = i := Classical.choose_spec (hEmbSurj i hi)
              constructor
              · rintro (hAdj | ⟨rfl, hAdj⟩)
                · rw [← hiEq, F.inc_iff] at hAdj
                  obtain ⟨ℓ, hℓ⟩ := hAdj
                  refine ⟨ℓ, ?_⟩
                  simp only [ownerA, hℓ, t]
                  by_cases h1 : j.val ≤ jL.val
                  · simp [h1]
                  · have hneR : j.val ≠ jR.val := by rcases hj with h | h <;> omega
                    simp [h1, hneR]
                · rw [← hiEq, F.inc_iff] at hAdj
                  obtain ⟨ℓ, hℓ⟩ := hAdj
                  refine ⟨ℓ, ?_⟩
                  simp only [ownerA, hℓ, t, le_rfl, ↓reduceDIte]
                  have hnotLe : ¬(jR.val ≤ jL.val) := by omega
                  simp [hnotLe]
              · rintro ⟨ℓ, hℓ⟩
                have hOwner := hNotMid i' ℓ
                simp only [ownerA, t] at hℓ
                by_cases h1 : (F.term_owner (embComp i') ℓ).val ≤ jL.val
                · simp only [h1, ↓reduceDIte] at hℓ
                  by_cases hj1 : j.val ≤ jL.val
                  · simp only [hj1, ↓reduceDIte, Fin.mk.injEq] at hℓ
                    left; rw [← hiEq, F.inc_iff]
                    exact ⟨ℓ, Fin.ext hℓ⟩
                  · simp only [hj1, ↓reduceDIte, Fin.mk.injEq] at hℓ
                    rcases hj with h | h <;> omega
                · by_cases h2 : (F.term_owner (embComp i') ℓ).val = jR.val
                  · have hRnotL : ¬(jR.val ≤ jL.val) := by omega
                    have hValL : (ownerA i' ℓ).val = jL.val := by
                      dsimp only [ownerA]; rw [dite_eq_right h1, dite_eq_left h2]
                    have hValT : t.val = if j.val ≤ jL.val then j.val else j.val - d := by
                      dsimp only [t]; split_ifs <;> rfl
                    have hEqVal : (ownerA i' ℓ).val = t.val := congrArg Fin.val hℓ
                    rw [hValL, hValT] at hEqVal
                    by_cases hj1 : j.val ≤ jL.val
                    · rw [ite_eq_left hj1] at hEqVal
                      right
                      refine ⟨Fin.ext hEqVal.symm, ?_⟩
                      rw [← hiEq, F.inc_iff]
                      exact ⟨ℓ, Fin.ext h2⟩
                    · rw [ite_eq_right hj1] at hEqVal
                      rcases hj with h | h <;> omega
                  · simp only [h1, h2, ↓reduceDIte] at hℓ
                    by_cases hj1 : j.val ≤ jL.val
                    · simp only [hj1, ↓reduceDIte, Fin.mk.injEq] at hℓ
                      omega
                    · simp only [hj1, ↓reduceDIte, Fin.mk.injEq] at hℓ
                      left; rw [← hiEq, F.inc_iff]
                      exact ⟨ℓ, Fin.ext (by omega)⟩
            cases x with
            | inl j1 =>
              cases y with
              | inl j2 =>
                constructor
                · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩
                  · exact False.elim (F.inc_bipartite_l j1 j2 h)
                  · exact False.elim (F.inc_bipartite_l jR j2 h)
                  · exact False.elim (F.inc_bipartite_l j1 jR h)
                · intro h
                  simp only [isoA, Equiv.coe_fn_mk, G'] at h
                  split_ifs at h <;> exact False.elim h
              | inr i2 =>
                have hne : (⟨Sum.inl j1, hx⟩ : {v | PA v}) ≠ ⟨Sum.inr i2, hy⟩ := by simp
                have hAdjEq : (F.incGraph.Adj (Sum.inl j1) (Sum.inr i2) ∨
                    ((Sum.inl j1 : Fin m ⊕ Fin (r' + 1)) = Sum.inl jL ∧ F.incGraph.Adj (Sum.inl jR) (Sum.inr i2)) ∨
                    ((Sum.inr i2 : Fin m ⊕ Fin (r' + 1)) = Sum.inl jL ∧ F.incGraph.Adj (Sum.inl j1) (Sum.inl jR))) ↔
                    (F.incGraph.Adj (Sum.inl j1) (Sum.inr i2) ∨
                    (j1 = jL ∧ F.incGraph.Adj (Sum.inl jR) (Sum.inr i2))) := by
                  simp
                rw [and_iff_right hne, hAdjEq]
                have hMain := hInlInr j1 hx i2 hy
                simp only [isoA, Equiv.coe_fn_mk, G']
                by_cases h1 : j1.val ≤ jL.val <;> simp only [h1, ↓reduceDIte] at hMain ⊢ <;> exact hMain
            | inr i1 =>
              cases y with
              | inl j2 =>
                have hne : (⟨Sum.inr i1, hx⟩ : {v | PA v}) ≠ ⟨Sum.inl j2, hy⟩ := by simp
                have hAdjEq : (F.incGraph.Adj (Sum.inr i1) (Sum.inl j2) ∨
                    ((Sum.inr i1 : Fin m ⊕ Fin (r' + 1)) = Sum.inl jL ∧ F.incGraph.Adj (Sum.inl jR) (Sum.inl j2)) ∨
                    ((Sum.inl j2 : Fin m ⊕ Fin (r' + 1)) = Sum.inl jL ∧ F.incGraph.Adj (Sum.inr i1) (Sum.inl jR))) ↔
                    (F.incGraph.Adj (Sum.inl j2) (Sum.inr i1) ∨
                    (j2 = jL ∧ F.incGraph.Adj (Sum.inl jR) (Sum.inr i1))) := by
                  simp [SimpleGraph.adj_comm]
                rw [and_iff_right hne, hAdjEq]
                have hMain := hInlInr j2 hy i1 hx
                simp only [isoA, Equiv.coe_fn_mk, G']
                by_cases h2 : j2.val ≤ jL.val <;> simp only [h2, ↓reduceDIte] at hMain ⊢ <;> exact hMain
              | inr i2 =>
                constructor
                · rintro ⟨_, h | ⟨h, _⟩ | ⟨h, _⟩⟩
                  · exact False.elim (F.inc_bipartite_r i1 i2 h)
                  · exact False.elim (by simp at h)
                  · exact False.elim (by simp at h)
                · intro h; simp only [isoA, G'] at h; exact False.elim h
          have hG'Tree : G'.IsTree := by
            let HA : SimpleGraph {v : Fin m ⊕ Fin (r' + 1) | PA v} :=
              { Adj := fun x y => x ≠ y ∧ (F.incGraph.Adj x.1 y.1 ∨
                  (x.1 = Sum.inl jL ∧ F.incGraph.Adj (Sum.inl jR) y.1) ∨
                  (y.1 = Sum.inl jL ∧ F.incGraph.Adj x.1 (Sum.inl jR)))
                symm := ⟨fun x y ⟨hne, h⟩ => by
                  refine ⟨hne.symm, ?_⟩
                  rcases h with h | ⟨hxEq, h⟩ | ⟨hyEq, h⟩
                  · exact Or.inl h.symm
                  · exact Or.inr (Or.inr ⟨hxEq, h.symm⟩)
                  · exact Or.inr (Or.inl ⟨hyEq, h.symm⟩)⟩
                loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
            let eIso : HA ≃g G' :=
              { toEquiv := isoA
                map_rel_iff' := by
                  intro x y
                  exact (hGraphIso x y).symm }
            exact isTree_of_iso eIso hTreeSub
          let F' : PlanarArcForest (m - d) r' :=
            { hm := hm'2
              hr := hr'pos
              arcL := arcLA
              arcR := arcRA
              arc_nonneg := fun t => F.arc_nonneg (keepA t)
              arc_le := fun t => by
                simp only [arcLA, arcRA]
                split_ifs with h1
                · have hk : keepA t = jL := by
                    dsimp only [keepA]; rw [ite_eq_left (le_of_eq h1)]; exact Fin.ext h1
                  rw [hk]
                  exact le_of_lt (lt_of_le_of_lt (F.arc_le jL)
                    (lt_of_lt_of_le (arcL_lt_arcL F (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar))) (F.arc_le jR)))
                · exact F.arc_le (keepA t)
              arc_lt_next := fun t ht => by
                simp only [arcLA, arcRA]
                by_cases h1 : t.val = jL.val
                · simp only [h1, ↓reduceIte]
                  have hk2 : keepA ⟨jL.val + 1, by omega⟩ = ⟨jR.val + 1, by omega⟩ := by
                    simp only [keepA, show ¬(jL.val + 1 ≤ jL.val) by omega, ↓reduceIte]
                    apply Fin.ext; simp; omega
                  have hltm : jR.val + 1 < m := by have := t.isLt; omega
                  rw [hk2]
                  exact F.arc_lt_next jR hltm
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : t.val < jL.val
                  · have hk1 : keepA t = ⟨t.val, by omega⟩ := by simp [keepA, le_of_lt h2]
                    have hk2 : keepA ⟨t.val + 1, ht⟩ = ⟨t.val + 1, by omega⟩ := by
                      simp [keepA, show t.val + 1 ≤ jL.val by omega]
                    rw [hk1, hk2]
                    exact F.arc_lt_next ⟨t.val, by omega⟩ (by simp; have := t.isLt; omega)
                  · have hk1 : keepA t = ⟨t.val + d, by omega⟩ := by
                      simp [keepA, show ¬(t.val ≤ jL.val) by omega]
                    have hk2 : keepA ⟨t.val + 1, ht⟩ = ⟨t.val + d + 1, by omega⟩ := by
                      simp only [keepA, show ¬(t.val + 1 ≤ jL.val) by omega, ↓reduceIte]
                      apply Fin.ext; simp; omega
                    rw [hk1, hk2]
                    exact F.arc_lt_next ⟨t.val + d, by omega⟩ (by simp; have := t.isLt; omega)
              arc_span := by
                simp only [arcLA, arcRA]
                have h0 : keepA ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
                  simp [keepA]
                rw [h0]
                split_ifs with h1
                · have hRlast : jR = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
                  rw [hRlast]
                  exact F.arc_span
                · have hlast : keepA ⟨m - d - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
                    simp only [keepA, show ¬(m - d - 1 ≤ jL.val) by omega, ↓reduceIte]
                    apply Fin.ext; simp; omega
                  rw [hlast]
                  exact F.arc_span
              k := fun i' => F.k (embComp i')
              hk := fun i' => F.hk (embComp i')
              term := fun i' ℓ => F.term (embComp i') ℓ
              term_strictMono := fun i' => F.term_strictMono (embComp i')
              term_owner := ownerA
              term_in_arc := fun i' ℓ => by
                simp only [arcLA, arcRA, ownerA]
                have hIn := F.term_in_arc (embComp i') ℓ
                have hNM := hNotMid i' ℓ
                by_cases h1 : (F.term_owner (embComp i') ℓ).val ≤ jL.val
                · simp only [h1, ↓reduceDIte]
                  by_cases hEq : (F.term_owner (embComp i') ℓ).val = jL.val
                  · simp only [hEq, ↓reduceIte, keepA, le_rfl]
                    have hoEq : F.term_owner (embComp i') ℓ = jL := Fin.ext hEq
                    rw [hoEq] at hIn
                    have hjLltR : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
                    exact ⟨by simpa [Fin.ext hEq] using hIn.1,
                      le_trans hIn.2 (arcR_mono F (le_of_lt hjLltR))⟩
                  · simp only [hEq, ↓reduceIte, keepA, h1]
                    simpa using hIn
                · by_cases h2 : (F.term_owner (embComp i') ℓ).val = jR.val
                  · have hOwnEq : ownerA i' ℓ = ⟨jL.val, by omega⟩ := by
                      apply Fin.ext; dsimp only [ownerA]; rw [dite_eq_right h1, dite_eq_left h2]
                    change arcLA (ownerA i' ℓ) ≤ F.term (embComp i') ℓ ∧ F.term (embComp i') ℓ ≤ arcRA (ownerA i' ℓ)
                    rw [hOwnEq]
                    have hArcL_eq : arcLA ⟨jL.val, by omega⟩ = F.arcL jL := by
                      dsimp only [arcLA, keepA]; rw [ite_eq_left le_rfl]
                    have hArcR_eq : arcRA ⟨jL.val, by omega⟩ = F.arcR jR := by
                      dsimp only [arcRA]; rw [ite_eq_left rfl]
                    rw [hArcL_eq, hArcR_eq]
                    have hoEq : F.term_owner (embComp i') ℓ = jR := Fin.ext h2
                    rw [hoEq] at hIn
                    have hjLltR : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
                    exact ⟨le_trans (arcL_mono F (le_of_lt hjLltR)) hIn.1, hIn.2⟩
                  · simp only [h1, h2, ↓reduceDIte]
                    have hneL : (F.term_owner (embComp i') ℓ).val - d ≠ jL.val := by omega
                    have hnotLe : ¬((F.term_owner (embComp i') ℓ).val - d ≤ jL.val) := by omega
                    simp only [hneL, ↓reduceIte, keepA, hnotLe]
                    have heq : (⟨(F.term_owner (embComp i') ℓ).val - d + d, by omega⟩ : Fin m) =
                        F.term_owner (embComp i') ℓ := Fin.ext (by simp; omega)
                    rw [heq]
                    exact hIn
              non_crossing := fun i₁ i₂ p₁ q₁ p₂ q₂ =>
                F.non_crossing (embComp i₁) (embComp i₂) p₁ q₁ p₂ q₂
              incGraph := G'
              inc_iff := fun t i' => Iff.rfl
              inc_bipartite_l := fun _ _ h => h
              inc_bipartite_r := fun _ _ h => h
              inc_distinct_owners := fun i' ℓ₁ ℓ₂ heq => by
                by_contra hne
                have hoNe := fun h => hne (F.inc_distinct_owners (embComp i') h)
                have hNM1 := hNotMid i' ℓ₁
                have hNM2 := hNotMid i' ℓ₂
                have hVal : (ownerA i' ℓ₁).val = (ownerA i' ℓ₂).val := congrArg Fin.val heq
                by_cases h1 : (F.term_owner (embComp i') ℓ₁).val ≤ jL.val
                · have hV1 : (ownerA i' ℓ₁).val = (F.term_owner (embComp i') ℓ₁).val := by
                    dsimp only [ownerA]; rw [dite_eq_left h1]
                  by_cases h2 : (F.term_owner (embComp i') ℓ₂).val ≤ jL.val
                  · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val := by
                      dsimp only [ownerA]; rw [dite_eq_left h2]
                    exact hoNe (Fin.ext (by omega))
                  · by_cases h2R : (F.term_owner (embComp i') ℓ₂).val = jR.val
                    · have hV2 : (ownerA i' ℓ₂).val = jL.val := by
                        dsimp only [ownerA]; rw [dite_eq_right h2, dite_eq_left h2R]
                      have hv1 : (F.term_owner (embComp i') ℓ₁).val = jL.val := by omega
                      exact no_four_cycle F
                        (ne_of_lt (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)))
                        (hEmbNe i').symm
                        ((F.inc_iff _ _).2 ⟨firstIdx F iStar, rfl⟩)
                        ((F.inc_iff _ _).2 ⟨lastIdx F iStar, rfl⟩)
                        ((F.inc_iff _ _).2 ⟨ℓ₁, Fin.ext hv1⟩)
                        ((F.inc_iff _ _).2 ⟨ℓ₂, Fin.ext h2R⟩)
                    · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val - d := by
                        dsimp only [ownerA]; rw [dite_eq_right h2, dite_eq_right h2R]
                      omega
                · by_cases h1R : (F.term_owner (embComp i') ℓ₁).val = jR.val
                  · have hV1 : (ownerA i' ℓ₁).val = jL.val := by
                      dsimp only [ownerA]; rw [dite_eq_right h1, dite_eq_left h1R]
                    by_cases h2 : (F.term_owner (embComp i') ℓ₂).val ≤ jL.val
                    · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val := by
                        dsimp only [ownerA]; rw [dite_eq_left h2]
                      have hv2 : (F.term_owner (embComp i') ℓ₂).val = jL.val := by omega
                      exact no_four_cycle F
                        (ne_of_lt (term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)))
                        (hEmbNe i').symm
                        ((F.inc_iff _ _).2 ⟨firstIdx F iStar, rfl⟩)
                        ((F.inc_iff _ _).2 ⟨lastIdx F iStar, rfl⟩)
                        ((F.inc_iff _ _).2 ⟨ℓ₂, Fin.ext hv2⟩)
                        ((F.inc_iff _ _).2 ⟨ℓ₁, Fin.ext h1R⟩)
                    · by_cases h2R : (F.term_owner (embComp i') ℓ₂).val = jR.val
                      · exact hoNe (Fin.ext (by omega))
                      · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val - d := by
                          dsimp only [ownerA]; rw [dite_eq_right h2, dite_eq_right h2R]
                        omega
                  · have hV1 : (ownerA i' ℓ₁).val = (F.term_owner (embComp i') ℓ₁).val - d := by
                      dsimp only [ownerA]; rw [dite_eq_right h1, dite_eq_right h1R]
                    by_cases h2 : (F.term_owner (embComp i') ℓ₂).val ≤ jL.val
                    · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val := by
                        dsimp only [ownerA]; rw [dite_eq_left h2]
                      omega
                    · by_cases h2R : (F.term_owner (embComp i') ℓ₂).val = jR.val
                      · have hV2 : (ownerA i' ℓ₂).val = jL.val := by
                          dsimp only [ownerA]; rw [dite_eq_right h2, dite_eq_left h2R]
                        omega
                      · have hV2 : (ownerA i' ℓ₂).val = (F.term_owner (embComp i') ℓ₂).val - d := by
                          dsimp only [ownerA]; rw [dite_eq_right h2, dite_eq_right h2R]
                        exact hoNe (Fin.ext (by omega))
              inc_isTree := hG'Tree
              hull_left := fun t => by
                simp only [arcLA]
                by_cases h1 : t.val = jL.val
                · have hk : keepA t = jL := by dsimp only [keepA]; rw [ite_eq_left (le_of_eq h1)]; exact Fin.ext h1
                  rw [hk]
                  obtain ⟨i, ℓ, ho, heq⟩ := F.hull_left jL
                  by_cases hi : i = iStar
                  · rcases hi with rfl
                    have hℓ0 : ℓ = firstIdx F i := F.inc_distinct_owners i ho
                    have hSing : F.arcL jL = F.arcR jL := by rw [← heq, hℓ0, hArcR_jL]
                    obtain ⟨i2, hi2Ne, hAdj2⟩ := hL
                    obtain ⟨i2', rfl⟩ := hEmbSurj i2 hi2Ne
                    obtain ⟨ℓ2, hℓ2⟩ := (F.inc_iff jL (embComp i2')).1 hAdj2
                    refine ⟨i2', ℓ2, ?_, ?_⟩
                    · apply Fin.ext; dsimp only [ownerA]
                      have hv : (F.term_owner (embComp i2') ℓ2).val = jL.val := congrArg Fin.val hℓ2
                      split_ifs <;> simp only [] <;> omega
                    · have hIn := F.term_in_arc (embComp i2') ℓ2
                      rw [hℓ2] at hIn; linarith
                  · obtain ⟨i', rfl⟩ := hEmbSurj i hi
                    refine ⟨i', ℓ, ?_, heq⟩
                    apply Fin.ext; dsimp only [ownerA]
                    have hv : (F.term_owner (embComp i') ℓ).val = jL.val := congrArg Fin.val ho
                    split_ifs <;> simp only [] <;> omega
                · obtain ⟨i, ℓ, ho, heq⟩ := F.hull_left (keepA t)
                  have hi : i ≠ iStar := by
                    intro hEq; rcases hEq with rfl
                    have hc := hConsec ℓ; rw [ho] at hc
                    have hℓlt := ℓ.isLt
                    simp only [keepA] at hc
                    split_ifs at hc with hle <;> simp at hc <;> omega
                  obtain ⟨i', rfl⟩ := hEmbSurj i hi
                  refine ⟨i', ℓ, ?_, heq⟩
                  apply Fin.ext; dsimp only [ownerA]
                  by_cases hle : t.val ≤ jL.val
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                      rw [ho]; dsimp only [keepA]; rw [ite_eq_left hle]
                    rw [dite_eq_left (by omega)]; exact hVal
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                      rw [ho]; dsimp only [keepA]; rw [ite_eq_right hle]
                    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; simp; omega
              hull_right := fun t => by
                simp only [arcRA]
                by_cases h1 : t.val = jL.val
                · simp only [h1, ↓reduceIte]
                  obtain ⟨i, ℓ, ho, heq⟩ := F.hull_right jR
                  by_cases hi : i = iStar
                  · rcases hi with rfl
                    have hℓL : ℓ = lastIdx F i := F.inc_distinct_owners i ho
                    have hSing : F.arcL jR = F.arcR jR := by rw [← heq, hℓL, hArcL_jR]
                    obtain ⟨i2, hi2Ne, hAdj2⟩ := hR
                    obtain ⟨i2', rfl⟩ := hEmbSurj i2 hi2Ne
                    obtain ⟨ℓ2, hℓ2⟩ := (F.inc_iff jR (embComp i2')).1 hAdj2
                    refine ⟨i2', ℓ2, ?_, ?_⟩
                    · apply Fin.ext; dsimp only [ownerA]
                      have hv : (F.term_owner (embComp i2') ℓ2).val = jR.val := congrArg Fin.val hℓ2
                      split_ifs <;> simp only [] <;> omega
                    · have hIn := F.term_in_arc (embComp i2') ℓ2
                      rw [hℓ2] at hIn; linarith
                  · obtain ⟨i', rfl⟩ := hEmbSurj i hi
                    refine ⟨i', ℓ, ?_, heq⟩
                    apply Fin.ext; dsimp only [ownerA]
                    have hv : (F.term_owner (embComp i') ℓ).val = jR.val := congrArg Fin.val ho
                    split_ifs <;> simp only [] <;> omega
                · simp only [h1, ↓reduceIte]
                  obtain ⟨i, ℓ, ho, heq⟩ := F.hull_right (keepA t)
                  have hi : i ≠ iStar := by
                    intro hEq; rcases hEq with rfl
                    have hc := hConsec ℓ; rw [ho] at hc
                    have hℓlt := ℓ.isLt
                    simp only [keepA] at hc
                    split_ifs at hc with hle <;> simp at hc <;> omega
                  obtain ⟨i', rfl⟩ := hEmbSurj i hi
                  refine ⟨i', ℓ, ?_, heq⟩
                  apply Fin.ext; dsimp only [ownerA]
                  by_cases hle : t.val ≤ jL.val
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                      rw [ho]; dsimp only [keepA]; rw [ite_eq_left hle]
                    rw [dite_eq_left (by omega)]; exact hVal
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                      rw [ho]; dsimp only [keepA]; rw [ite_eq_right hle]
                    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; simp; omega }
          obtain ⟨e', he'⟩ := ih hr'pos (m - d) F'
          refine combine_gap_bijection F iStar r' rfl jL d rfl hBound hStarGaps
            embComp hEmbInj hEmbNe hEmbSurj F' (fun _ => rfl) (fun _ _ => rfl) ?_ e' he'
          intro g'
          by_cases hg : g'.val < jL.val
          · simp only [hg, ↓reduceIte]
            constructor
            · change arcRA ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val, _⟩
              simp [arcRA, keepA, ne_of_lt hg, le_of_lt hg]
            · change F.arcL ⟨g'.val + 1, _⟩ ≤ arcLA ⟨g'.val + 1, _⟩
              simp [arcLA, keepA, show g'.val + 1 ≤ jL.val by omega]
          · simp only [hg, ↓reduceIte]
            constructor
            · change arcRA ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val + d, _⟩
              by_cases hEq : g'.val = jL.val
              · simp only [arcRA, hEq, ↓reduceIte]
                have : (⟨jL.val + d, by omega⟩ : Fin m) = jR := Fin.ext hjR_val.symm
                rw [this]
              · simp only [arcRA, hEq, ↓reduceIte, keepA, show ¬(g'.val ≤ jL.val) by omega]
                exact le_rfl
            · change F.arcL ⟨g'.val + d + 1, _⟩ ≤ arcLA ⟨g'.val + 1, _⟩
              simp only [arcLA, keepA, show ¬(g'.val + 1 ≤ jL.val) by omega, ↓reduceIte]
              have : (⟨g'.val + 1 + d, by omega⟩ : Fin m) = ⟨g'.val + d + 1, by omega⟩ := by
                apply Fin.ext; simp; omega
              rw [this]
        · -- ========================================================================
          -- CASE B2: `hasOther jL` AND `¬hasOther jR` (DELETE `iStar` AND `jL+1..jR`)
          -- ========================================================================
          have hNotR : ∀ (i' : Fin r') (ℓ : Fin (F.k (embComp i'))),
              (F.term_owner (embComp i') ℓ).val ≤ jL.val ∨ jR.val < (F.term_owner (embComp i') ℓ).val := by
            intro i' ℓ
            rcases hNotMid i' ℓ with h | h
            · exact Or.inl h
            · right
              by_contra hle
              have hEq : F.term_owner (embComp i') ℓ = jR := Fin.ext (by omega)
              exact hR ⟨embComp i', hEmbNe i', (F.inc_iff _ _).2 ⟨ℓ, hEq⟩⟩
          have hm'2 : 2 ≤ m - d := by
            let i0 : Fin r' := ⟨0, by omega⟩
            let a0 := F.term_owner (embComp i0) (firstIdx F (embComp i0))
            let a1 := F.term_owner (embComp i0) (lastIdx F (embComp i0))
            have ha_lt : a0 < a1 := term_owner_strictMono F (embComp i0) (firstIdx_lt_lastIdx F (embComp i0))
            rcases hNotR i0 (firstIdx F (embComp i0)) with h0 | h0 <;>
            rcases hNotR i0 (lastIdx F (embComp i0)) with h1 | h1 <;>
            · change a0.val < a1.val at ha_lt; have := a1.isLt; omega
          -- New right endpoint `Rnew` of `jL`: max of all `F.term (embComp i') ℓ` owned by `jL`!
          let S_jL : Finset (Σ i' : Fin r', Fin (F.k (embComp i'))) :=
            Finset.univ.filter (fun p => F.term_owner (embComp p.1) p.2 = jL)
          have hS_ne : S_jL.Nonempty := by
            obtain ⟨i2, hi2Ne, hAdj2⟩ := hL
            obtain ⟨i2', rfl⟩ := hEmbSurj i2 hi2Ne
            obtain ⟨ℓ2, hℓ2⟩ := (F.inc_iff jL (embComp i2')).1 hAdj2
            exact ⟨⟨i2', ℓ2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ2⟩⟩
          obtain ⟨pMax, hpMaxMem, hpMax⟩ :=
            Finset.exists_max_image S_jL (fun p => F.term (embComp p.1) p.2) hS_ne
          let Rnew : ℝ := F.term (embComp pMax.1) pMax.2
          have hRnew_ge : F.arcL jL ≤ Rnew := by
            have ho := (Finset.mem_filter.1 hpMaxMem).2
            simpa [ho] using (F.term_in_arc (embComp pMax.1) pMax.2).1
          have hRnew_le : Rnew ≤ F.arcR jL := by
            have ho := (Finset.mem_filter.1 hpMaxMem).2
            simpa [ho] using (F.term_in_arc (embComp pMax.1) pMax.2).2
          let keepB2 (t : Fin (m - d)) : Fin m :=
            if t.val ≤ jL.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
          let arcLB2 (t : Fin (m - d)) : ℝ := F.arcL (keepB2 t)
          let arcRB2 (t : Fin (m - d)) : ℝ :=
            if t.val = jL.val then Rnew else F.arcR (keepB2 t)
          let ownerB2 (i' : Fin r') (ℓ : Fin (F.k (embComp i'))) : Fin (m - d) :=
            let j := F.term_owner (embComp i') ℓ
            if h1 : j.val ≤ jL.val then ⟨j.val, by omega⟩
            else ⟨j.val - d, by have := hNotR i' ℓ; have := j.isLt; omega⟩
          let PB2 : Fin m ⊕ Fin (r' + 1) → Prop := fun v => match v with
            | Sum.inl j => j.val ≤ jL.val ∨ jR.val < j.val
            | Sum.inr i => i ≠ iStar
          have hTreeSub := isTree_delete_star F.inc_isTree (Sum.inr iStar) (Sum.inl jL) PB2
            (fun h => h rfl) (Or.inl le_rfl)
            (by
              intro x hxP hxv0 y hxy
              cases x with
              | inr i => exact False.elim (hxP (fun h => hxv0 (congrArg Sum.inr h)))
              | inl j =>
                simp only [PB2] at hxP; push Not at hxP
                cases y with
                | inl j2 => exact False.elim (F.inc_bipartite_l j j2 hxy)
                | inr i =>
                  by_cases hEqR : j = jR
                  · subst hEqR
                    by_contra hiNe
                    exact hR ⟨i, fun h => hiNe (congrArg Sum.inr h), hxy⟩
                  · obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j i).1 hxy
                    have hltR : j < jR := by
                      have hneRv : j.val ≠ jR.val := fun h => hEqR (Fin.ext h)
                      change j.val < jR.val; omega
                    exact congrArg Sum.inr (hOnly i ℓ (hℓ.symm ▸ hxP.1) (hℓ.symm ▸ hltR)))
            (by
              intro y hy
              cases y with
              | inr i => exact False.elim (F.inc_bipartite_r iStar i hy)
              | inl j =>
                obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j iStar).1 hy.symm
                have hc := hConsec ℓ; rw [hℓ] at hc
                have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
                by_cases hEqL : j = jL
                · exact Or.inl (congrArg Sum.inl hEqL)
                · right
                  have hneLv : j.val ≠ jL.val := fun h => hEqL (Fin.ext h)
                  show ¬(j.val ≤ jL.val ∨ jR.val < j.val)
                  have := hjR_val; omega)
          let G' : SimpleGraph (Fin (m - d) ⊕ Fin r') :=
            { Adj := fun u v => match u, v with
                | Sum.inl t, Sum.inr i' => ∃ ℓ : Fin (F.k (embComp i')), ownerB2 i' ℓ = t
                | Sum.inr i', Sum.inl t => ∃ ℓ : Fin (F.k (embComp i')), ownerB2 i' ℓ = t
                | _, _ => False
              symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
              loopless := ⟨fun u => by cases u <;> simp⟩ }
          let isoB2 : {v : Fin m ⊕ Fin (r' + 1) | PB2 v} ≃ Fin (m - d) ⊕ Fin r' :=
            { toFun := fun ⟨v, hv⟩ => match v with
                | Sum.inl j =>
                  if h1 : j.val ≤ jL.val then Sum.inl ⟨j.val, by omega⟩
                  else Sum.inl ⟨j.val - d, by simp only [PB2] at hv; have := j.isLt; omega⟩
                | Sum.inr i => Sum.inr (Classical.choose (hEmbSurj i hv))
              invFun := fun u => match u with
                | Sum.inl t => ⟨Sum.inl (keepB2 t), by
                    simp only [PB2, keepB2]
                    split_ifs with h1
                    · exact Or.inl h1
                    · exact Or.inr (by change jR.val < t.val + d; omega)⟩
                | Sum.inr i' => ⟨Sum.inr (embComp i'), hEmbNe i'⟩
              left_inv := fun ⟨v, hv⟩ => by
                cases v with
                | inl j =>
                  ext1; dsimp only
                  by_cases h1 : j.val ≤ jL.val
                  · simp [h1, keepB2]
                  · simp only [h1, ↓reduceDIte, keepB2]
                    have hPB : j.val ≤ jL.val ∨ jR.val < j.val := hv
                    have h2 : ¬(j.val - d ≤ jL.val) := by omega
                    simp only [h2, ↓reduceIte, Sum.inl.injEq]
                    apply Fin.ext; simp; omega
                | inr i =>
                  ext1; simp only [Sum.inr.injEq]
                  exact Classical.choose_spec (hEmbSurj i hv)
              right_inv := fun u => by
                cases u with
                | inl t =>
                  dsimp only [keepB2]
                  by_cases h1 : t.val ≤ jL.val
                  · simp [h1]
                  · simp only [h1, ↓reduceIte]
                    have h2 : ¬(t.val + d ≤ jL.val) := by omega
                    simp only [h2, ↓reduceDIte, Sum.inl.injEq]
                    apply Fin.ext; simp
                | inr i' =>
                  simp only [Sum.inr.injEq]
                  exact hEmbInj (Classical.choose_spec (hEmbSurj (embComp i') (hEmbNe i'))) }
          have hG'Tree : G'.IsTree := by
            let eIso : F.incGraph.induce {v | PB2 v} ≃g G' :=
              { toEquiv := isoB2
                map_rel_iff' := by
                  intro ⟨x, hx⟩ ⟨y, hy⟩
                  have hAux : ∀ (j : Fin m) (hj : j.val ≤ jL.val ∨ jR.val < j.val)
                      (i : Fin (r' + 1)) (hi : i ≠ iStar),
                      let t : Fin (m - d) := if h1 : j.val ≤ jL.val then ⟨j.val, by omega⟩
                        else ⟨j.val - d, by have := j.isLt; omega⟩
                      let i' : Fin r' := Classical.choose (hEmbSurj i hi)
                      (∃ ℓ : Fin (F.k (embComp i')), ownerB2 i' ℓ = t) ↔
                        F.incGraph.Adj (Sum.inl j) (Sum.inr i) := by
                    intro j hj i hi t i'
                    have hiEq : embComp i' = i := Classical.choose_spec (hEmbSurj i hi)
                    rw [← hiEq, F.inc_iff]
                    constructor
                    · rintro ⟨ℓ, hℓ⟩
                      refine ⟨ℓ, ?_⟩
                      have hNR := hNotR i' ℓ
                      simp only [ownerB2, t] at hℓ
                      split_ifs at hℓ with h1 h2 h3
                      · exact Fin.ext (by simpa using congrArg Fin.val hℓ)
                      · have hv := congrArg Fin.val hℓ; simp at hv; rcases hj with h | h <;> omega
                      · have hv := congrArg Fin.val hℓ; simp at hv; omega
                      · exact Fin.ext (by have hv := congrArg Fin.val hℓ; simp at hv; rcases hj with h | h <;> omega)
                    · rintro ⟨ℓ, hℓ⟩
                      refine ⟨ℓ, ?_⟩
                      apply Fin.ext; dsimp only [ownerB2, t]
                      have hv : (F.term_owner (embComp i') ℓ).val = j.val := congrArg Fin.val hℓ
                      split_ifs with h1 h2 h2 <;> simp <;> omega
                  cases x with
                  | inl j1 =>
                    cases y with
                    | inl j2 =>
                      constructor
                      · intro h
                        simp only [isoB2, Equiv.coe_fn_mk, G'] at h
                        split_ifs at h <;> exact False.elim h
                      · intro h; exact False.elim (F.inc_bipartite_l j1 j2 h)
                    | inr i2 =>
                      by_cases h1 : j1.val ≤ jL.val
                      · have ht1 : isoB2 ⟨Sum.inl j1, hx⟩ = Sum.inl ⟨j1.val, by omega⟩ := by
                          dsimp only [isoB2, Equiv.coe_fn_mk]; simp only [h1, ↓reduceDIte]
                        have ht2 : isoB2 ⟨Sum.inr i2, hy⟩ = Sum.inr (Classical.choose (hEmbSurj i2 hy)) := rfl
                        rw [ht1, ht2]
                        have hM := hAux j1 hx i2 hy
                        dsimp only at hM; simp only [h1, ↓reduceDIte] at hM; exact hM
                      · have ht1 : isoB2 ⟨Sum.inl j1, hx⟩ = Sum.inl ⟨j1.val - d, by have := j1.isLt; omega⟩ := by
                          dsimp only [isoB2, Equiv.coe_fn_mk]; simp only [h1, ↓reduceDIte]
                        have ht2 : isoB2 ⟨Sum.inr i2, hy⟩ = Sum.inr (Classical.choose (hEmbSurj i2 hy)) := rfl
                        rw [ht1, ht2]
                        have hM := hAux j1 hx i2 hy
                        dsimp only at hM; simp only [h1, ↓reduceDIte] at hM; exact hM
                  | inr i1 =>
                    cases y with
                    | inl j2 =>
                      by_cases h2 : j2.val ≤ jL.val
                      · have ht1 : isoB2 ⟨Sum.inr i1, hx⟩ = Sum.inr (Classical.choose (hEmbSurj i1 hx)) := rfl
                        have ht2 : isoB2 ⟨Sum.inl j2, hy⟩ = Sum.inl ⟨j2.val, by omega⟩ := by
                          dsimp only [isoB2, Equiv.coe_fn_mk]; simp only [h2, ↓reduceDIte]
                        rw [ht1, ht2]
                        have hM := hAux j2 hy i1 hx
                        dsimp only at hM; simp only [h2, ↓reduceDIte] at hM
                        rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.induce _ _)]
                        exact hM
                      · have ht1 : isoB2 ⟨Sum.inr i1, hx⟩ = Sum.inr (Classical.choose (hEmbSurj i1 hx)) := rfl
                        have ht2 : isoB2 ⟨Sum.inl j2, hy⟩ = Sum.inl ⟨j2.val - d, by have := j2.isLt; omega⟩ := by
                          dsimp only [isoB2, Equiv.coe_fn_mk]; simp only [h2, ↓reduceDIte]
                        rw [ht1, ht2]
                        have hM := hAux j2 hy i1 hx
                        dsimp only at hM; simp only [h2, ↓reduceDIte] at hM
                        rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.induce _ _)]
                        exact hM
                    | inr i2 =>
                      constructor
                      · intro h; simp only [isoB2, G'] at h; exact False.elim h
                      · intro h; exact False.elim (F.inc_bipartite_r i1 i2 h) }
            exact isTree_of_iso eIso hTreeSub
          let F' : PlanarArcForest (m - d) r' :=
            { hm := hm'2
              hr := hr'pos
              arcL := arcLB2
              arcR := arcRB2
              arc_nonneg := fun t => F.arc_nonneg (keepB2 t)
              arc_le := fun t => by
                simp only [arcLB2, arcRB2]
                split_ifs with h1
                · have hk : keepB2 t = jL := by dsimp only [keepB2]; rw [ite_eq_left (le_of_eq h1)]; exact Fin.ext h1
                  rw [hk]; exact hRnew_ge
                · exact F.arc_le (keepB2 t)
              arc_lt_next := fun t ht => by
                simp only [arcLB2, arcRB2]
                by_cases h1 : t.val = jL.val
                · simp only [h1, ↓reduceIte]
                  have hk2 : keepB2 ⟨jL.val + 1, by omega⟩ = ⟨jR.val + 1, by omega⟩ := by
                    simp only [keepB2, show ¬(jL.val + 1 ≤ jL.val) by omega, ↓reduceIte]
                    apply Fin.ext; simp; omega
                  rw [hk2]
                  exact lt_of_le_of_lt hRnew_le (arcL_lt_arcL F (by change jL.val < jR.val + 1; omega))
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : t.val < jL.val
                  · have hk1 : keepB2 t = ⟨t.val, by omega⟩ := by simp [keepB2, le_of_lt h2]
                    have hk2 : keepB2 ⟨t.val + 1, ht⟩ = ⟨t.val + 1, by omega⟩ := by
                      simp [keepB2, show t.val + 1 ≤ jL.val by omega]
                    rw [hk1, hk2]; exact F.arc_lt_next ⟨t.val, by omega⟩ (by simp; have := t.isLt; omega)
                  · have hk1 : keepB2 t = ⟨t.val + d, by omega⟩ := by
                      simp [keepB2, show ¬(t.val ≤ jL.val) by omega]
                    have hk2 : keepB2 ⟨t.val + 1, ht⟩ = ⟨t.val + d + 1, by omega⟩ := by
                      simp only [keepB2, show ¬(t.val + 1 ≤ jL.val) by omega, ↓reduceIte]
                      apply Fin.ext; simp; omega
                    rw [hk1, hk2]; exact F.arc_lt_next ⟨t.val + d, by omega⟩ (by simp; have := t.isLt; omega)
              arc_span := by
                simp only [arcLB2, arcRB2]
                have h0 : keepB2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [keepB2]
                rw [h0]
                split_ifs with h1
                · have hRlast : jR = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
                  have hlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
                  linarith [hRnew_le, arcR_mono F (le_of_lt hlt), hRlast ▸ F.arc_span]
                · have hlast : keepB2 ⟨m - d - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
                    simp only [keepB2, show ¬(m - d - 1 ≤ jL.val) by omega, ↓reduceIte]
                    apply Fin.ext; simp; omega
                  rw [hlast]; exact F.arc_span
              k := fun i' => F.k (embComp i')
              hk := fun i' => F.hk (embComp i')
              term := fun i' ℓ => F.term (embComp i') ℓ
              term_strictMono := fun i' => F.term_strictMono (embComp i')
              term_owner := ownerB2
              term_in_arc := fun i' ℓ => by
                simp only [arcLB2, arcRB2, ownerB2]
                have hIn := F.term_in_arc (embComp i') ℓ
                have hNR := hNotR i' ℓ
                by_cases h1 : (F.term_owner (embComp i') ℓ).val ≤ jL.val
                · simp only [h1, ↓reduceDIte]
                  by_cases hEq : (F.term_owner (embComp i') ℓ).val = jL.val
                  · simp only [hEq, ↓reduceIte, keepB2, le_rfl]
                    have hoEq : F.term_owner (embComp i') ℓ = jL := Fin.ext hEq
                    exact ⟨by simpa [Fin.ext hEq, hoEq] using hIn.1,
                      hpMax ⟨i', ℓ⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hoEq⟩)⟩
                  · simp only [hEq, ↓reduceIte, keepB2, h1]; simpa using hIn
                · simp only [h1, ↓reduceDIte]
                  have hneL : (F.term_owner (embComp i') ℓ).val - d ≠ jL.val := by omega
                  have hnotLe : ¬((F.term_owner (embComp i') ℓ).val - d ≤ jL.val) := by omega
                  simp only [hneL, ↓reduceIte, keepB2, hnotLe]
                  have heq : (⟨(F.term_owner (embComp i') ℓ).val - d + d, by omega⟩ : Fin m) =
                      F.term_owner (embComp i') ℓ := Fin.ext (by simp; omega)
                  rw [heq]; exact hIn
              non_crossing := fun i₁ i₂ p₁ q₁ p₂ q₂ =>
                F.non_crossing (embComp i₁) (embComp i₂) p₁ q₁ p₂ q₂
              incGraph := G'
              inc_iff := fun _ _ => Iff.rfl
              inc_bipartite_l := fun _ _ h => h
              inc_bipartite_r := fun _ _ h => h
              inc_distinct_owners := fun i' ℓ₁ ℓ₂ heq => by
                by_contra hne
                have hoNe := fun h => hne (F.inc_distinct_owners (embComp i') h)
                have hNR1 := hNotR i' ℓ₁
                have hNR2 := hNotR i' ℓ₂
                simp only [ownerB2] at heq
                split_ifs at heq with h1 h2 h3
                · exact hoNe (Fin.ext (by simpa using congrArg Fin.val heq))
                · have hv := congrArg Fin.val heq; simp at hv; omega
                · have hv := congrArg Fin.val heq; simp at hv; omega
                · exact hoNe (Fin.ext (by have hv := congrArg Fin.val heq; simp at hv; omega))
              inc_isTree := hG'Tree
              hull_left := fun t => by
                simp only [arcLB2]
                by_cases h1 : t.val = jL.val
                · have hk : keepB2 t = jL := by dsimp only [keepB2]; rw [ite_eq_left (le_of_eq h1)]; exact Fin.ext h1
                  rw [hk]
                  obtain ⟨i, ℓ, ho, heq⟩ := F.hull_left jL
                  by_cases hi : i = iStar
                  · rcases hi with rfl
                    have hℓ0 : ℓ = firstIdx F i := F.inc_distinct_owners i ho
                    have hSing : F.arcL jL = F.arcR jL := by rw [← heq, hℓ0, hArcR_jL]
                    refine ⟨pMax.1, pMax.2, ?_, ?_⟩
                    · have hpO := (Finset.mem_filter.1 hpMaxMem).2
                      simp only [ownerB2, hpO, le_rfl, ↓reduceDIte]; exact Fin.ext h1.symm
                    · change Rnew = F.arcL jL; linarith
                  · obtain ⟨i', rfl⟩ := hEmbSurj i hi
                    refine ⟨i', ℓ, ?_, heq⟩
                    simp only [ownerB2, ho, le_rfl, ↓reduceDIte]; exact Fin.ext h1.symm
                · obtain ⟨i, ℓ, ho, heq⟩ := F.hull_left (keepB2 t)
                  have hi : i ≠ iStar := by
                    intro hEq; rcases hEq with rfl
                    have hc := hConsec ℓ; rw [ho] at hc
                    have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
                    dsimp only [keepB2] at hc
                    by_cases hle : t.val ≤ jL.val
                    · rw [ite_eq_left hle] at hc; simp at hc; omega
                    · rw [ite_eq_right hle] at hc; simp at hc; omega
                  obtain ⟨i', rfl⟩ := hEmbSurj i hi
                  refine ⟨i', ℓ, ?_, heq⟩
                  apply Fin.ext; dsimp only [ownerB2]
                  by_cases hle : t.val ≤ jL.val
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                      rw [ho]; dsimp only [keepB2]; rw [ite_eq_left hle]
                    rw [dite_eq_left (by omega)]; exact hVal
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                      rw [ho]; dsimp only [keepB2]; rw [ite_eq_right hle]
                    rw [dite_eq_right (by omega)]; simp; omega
              hull_right := fun t => by
                simp only [arcRB2]
                by_cases h1 : t.val = jL.val
                · simp only [h1, ↓reduceIte]
                  refine ⟨pMax.1, pMax.2, ?_, rfl⟩
                  have hpO := (Finset.mem_filter.1 hpMaxMem).2
                  simp only [ownerB2, hpO, le_rfl, ↓reduceDIte]; exact Fin.ext h1.symm
                · simp only [h1, ↓reduceIte]
                  obtain ⟨i, ℓ, ho, heq⟩ := F.hull_right (keepB2 t)
                  have hi : i ≠ iStar := by
                    intro hEq; rcases hEq with rfl
                    have hc := hConsec ℓ; rw [ho] at hc
                    have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
                    dsimp only [keepB2] at hc
                    by_cases hle : t.val ≤ jL.val
                    · rw [ite_eq_left hle] at hc; simp at hc; omega
                    · rw [ite_eq_right hle] at hc; simp at hc; omega
                  obtain ⟨i', rfl⟩ := hEmbSurj i hi
                  refine ⟨i', ℓ, ?_, heq⟩
                  apply Fin.ext; dsimp only [ownerB2]
                  by_cases hle : t.val ≤ jL.val
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                      rw [ho]; dsimp only [keepB2]; rw [ite_eq_left hle]
                    rw [dite_eq_left (by omega)]; exact hVal
                  · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                      rw [ho]; dsimp only [keepB2]; rw [ite_eq_right hle]
                    rw [dite_eq_right (by omega)]; simp; omega }
          obtain ⟨e', he'⟩ := ih hr'pos (m - d) F'
          refine combine_gap_bijection F iStar r' rfl jL d rfl hBound hStarGaps
            embComp hEmbInj hEmbNe hEmbSurj F' (fun _ => rfl) (fun _ _ => rfl) ?_ e' he'
          intro g'
          by_cases hg : g'.val < jL.val
          · simp only [hg, ↓reduceIte]
            constructor
            · change arcRB2 ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val, _⟩
              simp [arcRB2, keepB2, ne_of_lt hg, le_of_lt hg]
            · change F.arcL ⟨g'.val + 1, _⟩ ≤ arcLB2 ⟨g'.val + 1, _⟩
              simp [arcLB2, keepB2, show g'.val + 1 ≤ jL.val by omega]
          · simp only [hg, ↓reduceIte]
            constructor
            · change arcRB2 ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val + d, _⟩
              by_cases hEq : g'.val = jL.val
              · simp only [arcRB2, hEq, ↓reduceIte]
                have hlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
                have hEqR : (⟨jL.val + d, by omega⟩ : Fin m) = jR := Fin.ext hjR_val.symm
                rw [hEqR]
                exact le_trans hRnew_le (arcR_mono F (le_of_lt hlt))
              · simp only [arcRB2, hEq, ↓reduceIte, keepB2, show ¬(g'.val ≤ jL.val) by omega]
                exact le_rfl
            · change F.arcL ⟨g'.val + d + 1, _⟩ ≤ arcLB2 ⟨g'.val + 1, _⟩
              simp only [arcLB2, keepB2, show ¬(g'.val + 1 ≤ jL.val) by omega, ↓reduceIte]
              have : (⟨g'.val + 1 + d, by omega⟩ : Fin m) = ⟨g'.val + d + 1, by omega⟩ := by
                apply Fin.ext; simp; omega
              rw [this]
      · -- ========================================================================
        -- CASE B1: `¬hasOther jL` AND `hasOther jR` (DELETE `iStar` AND `jL..jR-1`)
        -- ========================================================================
        have hR : hasOther jR := hAtLeastOne.resolve_left hL
        have hNotL : ∀ (i' : Fin r') (ℓ : Fin (F.k (embComp i'))),
            (F.term_owner (embComp i') ℓ).val < jL.val ∨ jR.val ≤ (F.term_owner (embComp i') ℓ).val := by
          intro i' ℓ
          rcases hNotMid i' ℓ with h | h
          · left
            by_contra hge
            have hEq : F.term_owner (embComp i') ℓ = jL := Fin.ext (by omega)
            exact hL ⟨embComp i', hEmbNe i', (F.inc_iff _ _).2 ⟨ℓ, hEq⟩⟩
          · exact Or.inr h
        have hm'2 : 2 ≤ m - d := by
          let i0 : Fin r' := ⟨0, by omega⟩
          let a0 := F.term_owner (embComp i0) (firstIdx F (embComp i0))
          let a1 := F.term_owner (embComp i0) (lastIdx F (embComp i0))
          have ha_lt : a0 < a1 := term_owner_strictMono F (embComp i0) (firstIdx_lt_lastIdx F (embComp i0))
          rcases hNotL i0 (firstIdx F (embComp i0)) with h0 | h0 <;>
          rcases hNotL i0 (lastIdx F (embComp i0)) with h1 | h1 <;>
          · change a0.val < a1.val at ha_lt; have := a1.isLt; omega
        -- New left endpoint `Lnew` of `jR`: min of all `F.term (embComp i') ℓ` owned by `jR`!
        let S_jR : Finset (Σ i' : Fin r', Fin (F.k (embComp i'))) :=
          Finset.univ.filter (fun p => F.term_owner (embComp p.1) p.2 = jR)
        have hS_ne : S_jR.Nonempty := by
          obtain ⟨i2, hi2Ne, hAdj2⟩ := hR
          obtain ⟨i2', rfl⟩ := hEmbSurj i2 hi2Ne
          obtain ⟨ℓ2, hℓ2⟩ := (F.inc_iff jR (embComp i2')).1 hAdj2
          exact ⟨⟨i2', ℓ2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ2⟩⟩
        obtain ⟨pMin, hpMinMem, hpMin⟩ :=
          Finset.exists_min_image S_jR (fun p => F.term (embComp p.1) p.2) hS_ne
        let Lnew : ℝ := F.term (embComp pMin.1) pMin.2
        have hLnew_ge : F.arcL jR ≤ Lnew := by
          have ho := (Finset.mem_filter.1 hpMinMem).2
          simpa [ho] using (F.term_in_arc (embComp pMin.1) pMin.2).1
        have hLnew_le : Lnew ≤ F.arcR jR := by
          have ho := (Finset.mem_filter.1 hpMinMem).2
          simpa [ho] using (F.term_in_arc (embComp pMin.1) pMin.2).2
        let keepB1 (t : Fin (m - d)) : Fin m :=
          if t.val < jL.val then ⟨t.val, by omega⟩ else ⟨t.val + d, by omega⟩
        let arcLB1 (t : Fin (m - d)) : ℝ :=
          if t.val = jL.val then Lnew else F.arcL (keepB1 t)
        let arcRB1 (t : Fin (m - d)) : ℝ := F.arcR (keepB1 t)
        let ownerB1 (i' : Fin r') (ℓ : Fin (F.k (embComp i'))) : Fin (m - d) :=
          let j := F.term_owner (embComp i') ℓ
          if h1 : j.val < jL.val then ⟨j.val, by omega⟩
          else ⟨j.val - d, by have := hNotL i' ℓ; have := j.isLt; omega⟩
        let PB1 : Fin m ⊕ Fin (r' + 1) → Prop := fun v => match v with
          | Sum.inl j => j.val < jL.val ∨ jR.val ≤ j.val
          | Sum.inr i => i ≠ iStar
        have hTreeSub := isTree_delete_star F.inc_isTree (Sum.inr iStar) (Sum.inl jR) PB1
          (fun h => h rfl) (Or.inr le_rfl)
          (by
            intro x hxP hxv0 y hxy
            cases x with
            | inr i => exact False.elim (hxP (fun h => hxv0 (congrArg Sum.inr h)))
            | inl j =>
              simp only [PB1] at hxP; push Not at hxP
              cases y with
              | inl j2 => exact False.elim (F.inc_bipartite_l j j2 hxy)
              | inr i =>
                by_cases hEqL : j = jL
                · subst hEqL
                  by_contra hiNe
                  exact hL ⟨i, fun h => hiNe (congrArg Sum.inr h), hxy⟩
                · obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j i).1 hxy
                  have hgtL : jL < j := by
                    have hneLv : j.val ≠ jL.val := fun h => hEqL (Fin.ext h)
                    change jL.val < j.val; omega
                  exact congrArg Sum.inr (hOnly i ℓ (hℓ.symm ▸ hgtL) (hℓ.symm ▸ hxP.2)))
          (by
            intro y hy
            cases y with
            | inr i => exact False.elim (F.inc_bipartite_r iStar i hy)
            | inl j =>
              obtain ⟨ℓ, hℓ⟩ := (F.inc_iff j iStar).1 hy.symm
              have hc := hConsec ℓ; rw [hℓ] at hc
              have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
              by_cases hEqR : j = jR
              · exact Or.inl (congrArg Sum.inl hEqR)
              · right
                have hneRv : j.val ≠ jR.val := fun h => hEqR (Fin.ext h)
                show ¬(j.val < jL.val ∨ jR.val ≤ j.val)
                have := hjR_val; omega)
        let G' : SimpleGraph (Fin (m - d) ⊕ Fin r') :=
          { Adj := fun u v => match u, v with
              | Sum.inl t, Sum.inr i' => ∃ ℓ : Fin (F.k (embComp i')), ownerB1 i' ℓ = t
              | Sum.inr i', Sum.inl t => ∃ ℓ : Fin (F.k (embComp i')), ownerB1 i' ℓ = t
              | _, _ => False
            symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
            loopless := ⟨fun u => by cases u <;> simp⟩ }
        let isoB1 : {v : Fin m ⊕ Fin (r' + 1) | PB1 v} ≃ Fin (m - d) ⊕ Fin r' :=
          { toFun := fun ⟨v, hv⟩ => match v with
              | Sum.inl j =>
                if h1 : j.val < jL.val then Sum.inl ⟨j.val, by omega⟩
                else Sum.inl ⟨j.val - d, by simp only [PB1] at hv; have := j.isLt; omega⟩
              | Sum.inr i => Sum.inr (Classical.choose (hEmbSurj i hv))
            invFun := fun u => match u with
              | Sum.inl t => ⟨Sum.inl (keepB1 t), by
                  simp only [PB1, keepB1]
                  split_ifs with h1
                  · exact Or.inl h1
                  · exact Or.inr (by change jR.val ≤ t.val + d; omega)⟩
              | Sum.inr i' => ⟨Sum.inr (embComp i'), hEmbNe i'⟩
            left_inv := fun ⟨v, hv⟩ => by
              cases v with
              | inl j =>
                ext1; dsimp only
                by_cases h1 : j.val < jL.val
                · simp [h1, keepB1]
                · simp only [h1, ↓reduceDIte, keepB1]
                  have hPB : j.val < jL.val ∨ jR.val ≤ j.val := hv
                  have h2 : ¬(j.val - d < jL.val) := by omega
                  simp only [h2, ↓reduceIte, Sum.inl.injEq]
                  apply Fin.ext; simp; omega
              | inr i =>
                ext1; simp only [Sum.inr.injEq]
                exact Classical.choose_spec (hEmbSurj i hv)
            right_inv := fun u => by
              cases u with
              | inl t =>
                dsimp only [keepB1]
                by_cases h1 : t.val < jL.val
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  have h2 : ¬(t.val + d < jL.val) := by omega
                  simp only [h2, ↓reduceDIte, Sum.inl.injEq]
                  apply Fin.ext; simp
              | inr i' =>
                simp only [Sum.inr.injEq]
                exact hEmbInj (Classical.choose_spec (hEmbSurj (embComp i') (hEmbNe i'))) }
        have hG'Tree : G'.IsTree := by
          let eIso : F.incGraph.induce {v | PB1 v} ≃g G' :=
            { toEquiv := isoB1
              map_rel_iff' := by
                intro ⟨x, hx⟩ ⟨y, hy⟩
                have hAux : ∀ (j : Fin m) (hj : j.val < jL.val ∨ jR.val ≤ j.val)
                    (i : Fin (r' + 1)) (hi : i ≠ iStar),
                    let t : Fin (m - d) := if h1 : j.val < jL.val then ⟨j.val, by omega⟩
                      else ⟨j.val - d, by have := j.isLt; omega⟩
                    let i' : Fin r' := Classical.choose (hEmbSurj i hi)
                    (∃ ℓ : Fin (F.k (embComp i')), ownerB1 i' ℓ = t) ↔
                      F.incGraph.Adj (Sum.inl j) (Sum.inr i) := by
                  intro j hj i hi t i'
                  have hiEq : embComp i' = i := Classical.choose_spec (hEmbSurj i hi)
                  rw [← hiEq, F.inc_iff]
                  constructor
                  · rintro ⟨ℓ, hℓ⟩
                    refine ⟨ℓ, ?_⟩
                    have hNL := hNotL i' ℓ
                    simp only [ownerB1, t] at hℓ
                    split_ifs at hℓ with h1 h2 h3
                    · exact Fin.ext (by simpa using congrArg Fin.val hℓ)
                    · have hv := congrArg Fin.val hℓ; simp at hv; rcases hj with h | h <;> omega
                    · have hv := congrArg Fin.val hℓ; simp at hv; omega
                    · exact Fin.ext (by have hv := congrArg Fin.val hℓ; simp at hv; rcases hj with h | h <;> omega)
                  · rintro ⟨ℓ, hℓ⟩
                    refine ⟨ℓ, ?_⟩
                    apply Fin.ext; dsimp only [ownerB1, t]
                    have hv : (F.term_owner (embComp i') ℓ).val = j.val := congrArg Fin.val hℓ
                    split_ifs with h1 h2 h2 <;> simp <;> omega
                cases x with
                | inl j1 =>
                  cases y with
                  | inl j2 =>
                    constructor
                    · intro h
                      simp only [isoB1, Equiv.coe_fn_mk, G'] at h
                      split_ifs at h <;> exact False.elim h
                    · intro h; exact False.elim (F.inc_bipartite_l j1 j2 h)
                  | inr i2 =>
                    by_cases h1 : j1.val < jL.val
                    · have ht1 : isoB1 ⟨Sum.inl j1, hx⟩ = Sum.inl ⟨j1.val, by omega⟩ := by
                        dsimp only [isoB1, Equiv.coe_fn_mk]; simp only [h1, ↓reduceDIte]
                      have ht2 : isoB1 ⟨Sum.inr i2, hy⟩ = Sum.inr (Classical.choose (hEmbSurj i2 hy)) := rfl
                      rw [ht1, ht2]
                      have hM := hAux j1 hx i2 hy
                      dsimp only at hM; simp only [h1, ↓reduceDIte] at hM; exact hM
                    · have ht1 : isoB1 ⟨Sum.inl j1, hx⟩ = Sum.inl ⟨j1.val - d, by have := j1.isLt; omega⟩ := by
                        dsimp only [isoB1, Equiv.coe_fn_mk]; simp only [h1, ↓reduceDIte]
                      have ht2 : isoB1 ⟨Sum.inr i2, hy⟩ = Sum.inr (Classical.choose (hEmbSurj i2 hy)) := rfl
                      rw [ht1, ht2]
                      have hM := hAux j1 hx i2 hy
                      dsimp only at hM; simp only [h1, ↓reduceDIte] at hM; exact hM
                | inr i1 =>
                  cases y with
                  | inl j2 =>
                    by_cases h2 : j2.val < jL.val
                    · have ht1 : isoB1 ⟨Sum.inr i1, hx⟩ = Sum.inr (Classical.choose (hEmbSurj i1 hx)) := rfl
                      have ht2 : isoB1 ⟨Sum.inl j2, hy⟩ = Sum.inl ⟨j2.val, by omega⟩ := by
                        dsimp only [isoB1, Equiv.coe_fn_mk]; simp only [h2, ↓reduceDIte]
                      rw [ht1, ht2]
                      have hM := hAux j2 hy i1 hx
                      dsimp only at hM; simp only [h2, ↓reduceDIte] at hM
                      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.induce _ _)]
                      exact hM
                    · have ht1 : isoB1 ⟨Sum.inr i1, hx⟩ = Sum.inr (Classical.choose (hEmbSurj i1 hx)) := rfl
                      have ht2 : isoB1 ⟨Sum.inl j2, hy⟩ = Sum.inl ⟨j2.val - d, by have := j2.isLt; omega⟩ := by
                        dsimp only [isoB1, Equiv.coe_fn_mk]; simp only [h2, ↓reduceDIte]
                      rw [ht1, ht2]
                      have hM := hAux j2 hy i1 hx
                      dsimp only at hM; simp only [h2, ↓reduceDIte] at hM
                      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.induce _ _)]
                      exact hM
                  | inr i2 =>
                    constructor
                    · intro h; simp only [isoB1, G'] at h; exact False.elim h
                    · intro h; exact False.elim (F.inc_bipartite_r i1 i2 h) }
          exact isTree_of_iso eIso hTreeSub
        let F' : PlanarArcForest (m - d) r' :=
          { hm := hm'2
            hr := hr'pos
            arcL := arcLB1
            arcR := arcRB1
            arc_nonneg := fun t => by
              simp only [arcLB1]
              split_ifs with h1
              · exact le_trans (F.arc_nonneg jR) hLnew_ge
              · exact F.arc_nonneg (keepB1 t)
            arc_le := fun t => by
              simp only [arcLB1, arcRB1]
              split_ifs with h1
              · have hk : keepB1 t = jR := by
                  simp only [keepB1, show ¬(t.val < jL.val) by omega, ↓reduceIte]
                  apply Fin.ext; simp; omega
                rw [hk]; exact hLnew_le
              · exact F.arc_le (keepB1 t)
            arc_lt_next := fun t ht => by
              simp only [arcLB1, arcRB1]
              by_cases h1 : t.val + 1 = jL.val
              · simp only [h1, ↓reduceIte]
                have hk1 : keepB1 t = ⟨t.val, by omega⟩ := by
                  simp [keepB1, show t.val < jL.val by omega]
                rw [hk1]
                exact lt_of_lt_of_le (arcL_lt_arcL F (by change t.val < jR.val; omega)) hLnew_ge
              · simp only [h1, ↓reduceIte]
                by_cases h2 : t.val < jL.val
                · have hk1 : keepB1 t = ⟨t.val, by omega⟩ := by simp [keepB1, h2]
                  have hk2 : keepB1 ⟨t.val + 1, ht⟩ = ⟨t.val + 1, by omega⟩ := by
                    simp [keepB1, show t.val + 1 < jL.val by omega]
                  rw [hk1, hk2]; exact F.arc_lt_next ⟨t.val, by omega⟩ (by simp; have := t.isLt; omega)
                · have hk1 : keepB1 t = ⟨t.val + d, by omega⟩ := by simp [keepB1, h2]
                  have hk2 : keepB1 ⟨t.val + 1, ht⟩ = ⟨t.val + d + 1, by omega⟩ := by
                    simp only [keepB1, show ¬(t.val + 1 < jL.val) by omega, ↓reduceIte]
                    apply Fin.ext; simp; omega
                  rw [hk1, hk2]; exact F.arc_lt_next ⟨t.val + d, by omega⟩ (by simp; have := t.isLt; omega)
            arc_span := by
              simp only [arcLB1, arcRB1]
              have hlast : keepB1 ⟨m - d - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
                simp only [keepB1, show ¬(m - d - 1 < jL.val) by omega, ↓reduceIte]
                apply Fin.ext; simp; omega
              rw [hlast]
              split_ifs with h1
              · have hL0 : jL = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
                have hlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
                linarith [hLnew_ge, arcL_mono F (le_of_lt hlt), hL0 ▸ F.arc_span]
              · have h0 : keepB1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
                  simp [keepB1, show 0 < jL.val by omega]
                rw [h0]; exact F.arc_span
            k := fun i' => F.k (embComp i')
            hk := fun i' => F.hk (embComp i')
            term := fun i' ℓ => F.term (embComp i') ℓ
            term_strictMono := fun i' => F.term_strictMono (embComp i')
            term_owner := ownerB1
            term_in_arc := fun i' ℓ => by
              have hIn := F.term_in_arc (embComp i') ℓ
              have hNL := hNotL i' ℓ
              by_cases h1 : (F.term_owner (embComp i') ℓ).val < jL.val
              · simp only [arcLB1, arcRB1, ownerB1, h1, ↓reduceDIte, ne_of_lt h1, ↓reduceIte, keepB1]
                simpa using hIn
              · by_cases hEq : (F.term_owner (embComp i') ℓ).val - d = jL.val
                · have hOwnEq : ownerB1 i' ℓ = ⟨jL.val, by omega⟩ := by
                    apply Fin.ext; dsimp only [ownerB1]; rw [dite_eq_right h1]; exact hEq
                  rw [hOwnEq]
                  have hArcL_eq : arcLB1 ⟨jL.val, by omega⟩ = Lnew := by
                    dsimp only [arcLB1]; rw [ite_eq_left rfl]
                  have hArcR_eq : arcRB1 ⟨jL.val, by omega⟩ = F.arcR jR := by
                    dsimp only [arcRB1, keepB1]; rw [ite_eq_right (by omega)]
                    exact congrArg F.arcR (Fin.ext hjR_val.symm)
                  rw [hArcL_eq, hArcR_eq]
                  have hoEq : F.term_owner (embComp i') ℓ = jR := Fin.ext (by omega)
                  exact ⟨hpMin ⟨i', ℓ⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hoEq⟩),
                    by simpa [hoEq] using hIn.2⟩
                · simp only [arcLB1, arcRB1, ownerB1, h1, ↓reduceDIte]
                  have hnotLt : ¬((F.term_owner (embComp i') ℓ).val - d < jL.val) := by omega
                  simp only [hEq, ↓reduceIte, keepB1, hnotLt]
                  have heq : (⟨(F.term_owner (embComp i') ℓ).val - d + d, by omega⟩ : Fin m) =
                      F.term_owner (embComp i') ℓ := Fin.ext (by simp; omega)
                  rw [heq]; exact hIn
            non_crossing := fun i₁ i₂ p₁ q₁ p₂ q₂ =>
              F.non_crossing (embComp i₁) (embComp i₂) p₁ q₁ p₂ q₂
            incGraph := G'
            inc_iff := fun _ _ => Iff.rfl
            inc_bipartite_l := fun _ _ h => h
            inc_bipartite_r := fun _ _ h => h
            inc_distinct_owners := fun i' ℓ₁ ℓ₂ heq => by
              by_contra hne
              have hoNe := fun h => hne (F.inc_distinct_owners (embComp i') h)
              have hNL1 := hNotL i' ℓ₁
              have hNL2 := hNotL i' ℓ₂
              simp only [ownerB1] at heq
              split_ifs at heq with h1 h2 h3
              · exact hoNe (Fin.ext (by simpa using congrArg Fin.val heq))
              · have hv := congrArg Fin.val heq; simp at hv; omega
              · have hv := congrArg Fin.val heq; simp at hv; omega
              · exact hoNe (Fin.ext (by have hv := congrArg Fin.val heq; simp at hv; omega))
            inc_isTree := hG'Tree
            hull_left := fun t => by
              simp only [arcLB1]
              by_cases h1 : t.val = jL.val
              · simp only [h1, ↓reduceIte]
                refine ⟨pMin.1, pMin.2, ?_, rfl⟩
                have hpO := (Finset.mem_filter.1 hpMinMem).2
                simp only [ownerB1, hpO, show ¬(jR.val < jL.val) by omega, ↓reduceDIte]
                apply Fin.ext; simp; omega
              · simp only [h1, ↓reduceIte]
                obtain ⟨i, ℓ, ho, heq⟩ := F.hull_left (keepB1 t)
                have hi : i ≠ iStar := by
                  intro hEq; rcases hEq with rfl
                  have hc := hConsec ℓ; rw [ho] at hc
                  have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
                  dsimp only [keepB1] at hc
                  by_cases hlt : t.val < jL.val
                  · rw [ite_eq_left hlt] at hc; simp at hc; omega
                  · rw [ite_eq_right hlt] at hc; simp at hc; omega
                obtain ⟨i', rfl⟩ := hEmbSurj i hi
                refine ⟨i', ℓ, ?_, heq⟩
                apply Fin.ext; dsimp only [ownerB1]
                by_cases hlt : t.val < jL.val
                · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                    rw [ho]; dsimp only [keepB1]; rw [ite_eq_left hlt]
                  rw [dite_eq_left (by omega)]; exact hVal
                · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                    rw [ho]; dsimp only [keepB1]; rw [ite_eq_right hlt]
                  rw [dite_eq_right (by omega)]; simp; omega
            hull_right := fun t => by
              simp only [arcRB1]
              by_cases h1 : t.val = jL.val
              · have hk : keepB1 t = jR := by
                  simp only [keepB1, show ¬(t.val < jL.val) by omega, ↓reduceIte]
                  apply Fin.ext; simp; omega
                rw [hk]
                obtain ⟨i, ℓ, ho, heq⟩ := F.hull_right jR
                by_cases hi : i = iStar
                · rcases hi with rfl
                  have hℓL : ℓ = lastIdx F i := F.inc_distinct_owners i ho
                  have hSing : F.arcL jR = F.arcR jR := by rw [← heq, hℓL, hArcL_jR]
                  refine ⟨pMin.1, pMin.2, ?_, ?_⟩
                  · have hpO := (Finset.mem_filter.1 hpMinMem).2
                    simp only [ownerB1, hpO, show ¬(jR.val < jL.val) by omega, ↓reduceDIte]
                    apply Fin.ext; simp; omega
                  · change Lnew = F.arcR jR; linarith
                · obtain ⟨i', rfl⟩ := hEmbSurj i hi
                  refine ⟨i', ℓ, ?_, heq⟩
                  simp only [ownerB1, ho, show ¬(jR.val < jL.val) by omega, ↓reduceDIte]
                  apply Fin.ext; simp; omega
              · obtain ⟨i, ℓ, ho, heq⟩ := F.hull_right (keepB1 t)
                have hi : i ≠ iStar := by
                  intro hEq; rcases hEq with rfl
                  have hc := hConsec ℓ; rw [ho] at hc
                  have hℓ_le : ℓ.val ≤ d := Nat.le_sub_one_of_lt ℓ.isLt
                  dsimp only [keepB1] at hc
                  by_cases hlt : t.val < jL.val
                  · rw [ite_eq_left hlt] at hc; simp at hc; omega
                  · rw [ite_eq_right hlt] at hc; simp at hc; omega
                obtain ⟨i', rfl⟩ := hEmbSurj i hi
                refine ⟨i', ℓ, ?_, heq⟩
                apply Fin.ext; dsimp only [ownerB1]
                by_cases hlt : t.val < jL.val
                · have hVal : (F.term_owner (embComp i') ℓ).val = t.val := by
                    rw [ho]; dsimp only [keepB1]; rw [ite_eq_left hlt]
                  rw [dite_eq_left (by omega)]; exact hVal
                · have hVal : (F.term_owner (embComp i') ℓ).val = t.val + d := by
                    rw [ho]; dsimp only [keepB1]; rw [ite_eq_right hlt]
                  rw [dite_eq_right (by omega)]; simp; omega }
        obtain ⟨e', he'⟩ := ih hr'pos (m - d) F'
        refine combine_gap_bijection F iStar r' rfl jL d rfl hBound hStarGaps
          embComp hEmbInj hEmbNe hEmbSurj F' (fun _ => rfl) (fun _ _ => rfl) ?_ e' he'
        intro g'
        by_cases hg : g'.val < jL.val
        · simp only [hg, ↓reduceIte]
          constructor
          · change arcRB1 ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val, _⟩
            simp [arcRB1, keepB1, hg]
          · change F.arcL ⟨g'.val + 1, _⟩ ≤ arcLB1 ⟨g'.val + 1, _⟩
            by_cases hEq : g'.val + 1 = jL.val
            · simp only [arcLB1, hEq, ↓reduceIte]
              have hlt : jL < jR := term_owner_strictMono F iStar (firstIdx_lt_lastIdx F iStar)
              have hEqL : (⟨jL.val, by omega⟩ : Fin m) = jL := rfl
              rw [hEqL]
              exact le_trans (arcL_mono F (le_of_lt hlt)) hLnew_ge
            · simp only [arcLB1, hEq, ↓reduceIte, keepB1, show g'.val + 1 < jL.val by omega]
              exact le_rfl
        · simp only [hg, ↓reduceIte]
          constructor
          · change arcRB1 ⟨g'.val, _⟩ ≤ F.arcR ⟨g'.val + d, _⟩
            simp only [arcRB1, keepB1, hg, ↓reduceIte]
            exact le_rfl
          · change F.arcL ⟨g'.val + d + 1, _⟩ ≤ arcLB1 ⟨g'.val + 1, _⟩
            simp only [arcLB1, show g'.val + 1 ≠ jL.val by omega, ↓reduceIte,
              keepB1, show ¬(g'.val + 1 < jL.val) by omega]
            have : (⟨g'.val + 1 + d, by omega⟩ : Fin m) = ⟨g'.val + d + 1, by omega⟩ := by
              apply Fin.ext; simp; omega
            rw [this]

/-! ### Part (2): Forest-to-Single-Tree Lift & Telescoping Angle Sums -/

lemma sum_comp_gaps_eq_two_pi {m r : ℕ} (F : PlanarArcForest m r) (i : Fin r) :
    (∑ ℓ : Fin (F.k i),
      if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩
      else F.compRootGapLen i) = 2 * Real.pi := by
  have hAux : ∀ (n : ℕ) (hn : n < F.k i),
      (∑ t : Fin n, (F.term i ⟨t.val + 1, by omega⟩ - F.term i ⟨t.val, by omega⟩)) =
      F.term i ⟨n, hn⟩ - F.term i (firstIdx F i) := by
    intro n
    induction n with
    | zero => intro _; simp [firstIdx]
    | succ n ih =>
      intro hn
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have hSplit :
      (∑ ℓ : Fin (F.k i),
        if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩
        else F.compRootGapLen i) =
      (∑ t : Fin (F.k i - 1), (F.term i ⟨t.val + 1, by omega⟩ - F.term i ⟨t.val, by omega⟩)) +
        F.compRootGapLen i := by
    have hk1 : F.k i = (F.k i - 1) + 1 := by have := F.hk i; omega
    let eqv : Fin (F.k i) ≃ Fin ((F.k i - 1) + 1) := finCongr hk1
    rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro t _
      have hlt : t.val + 1 < F.k i := by omega
      simp [eqv, hlt, PlanarArcForest.compGapLen, PlanarArcForest.compGapRight,
        PlanarArcForest.compGapLeft]
    · have hnot : ¬(F.k i - 1 + 1 < F.k i) := by omega
      simp [eqv, hnot]
  rw [hSplit, hAux (F.k i - 1) (by have := F.hk i; omega)]
  unfold PlanarArcForest.compRootGapLen firstIdx
  ring

lemma sum_arcs_and_gaps_eq_two_pi {m r : ℕ} (F : PlanarArcForest m r) :
    (∑ j : Fin m, (F.arcR j - F.arcL j)) + F.omittedGapLen +
      (∑ j : Fin (m - 1), F.gapLen j) = 2 * Real.pi := by
  have hAux : ∀ (n : ℕ) (hn : n < m),
      (∑ j : Fin (n + 1), (F.arcR ⟨j.val, by omega⟩ - F.arcL ⟨j.val, by omega⟩)) +
        (∑ j : Fin n, (F.arcL ⟨j.val + 1, by omega⟩ - F.arcR ⟨j.val, by omega⟩)) =
      F.arcR ⟨n, hn⟩ - F.arcL ⟨0, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      conv_lhs =>
        arg 1
        rw [Fin.sum_univ_castSucc]
      conv_lhs =>
        arg 2
        rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (by omega)
      linarith
  have hm1 : m = (m - 1) + 1 := by have := F.hm; omega
  have hSum1 : (∑ j : Fin m, (F.arcR j - F.arcL j)) =
      ∑ j : Fin ((m - 1) + 1), (F.arcR ⟨j.val, by omega⟩ - F.arcL ⟨j.val, by omega⟩) := by
    rw [← Equiv.sum_comp (finCongr hm1).symm]
    apply Finset.sum_congr rfl; intro j _; rfl
  have hSum2 : (∑ j : Fin (m - 1), F.gapLen j) =
      ∑ j : Fin (m - 1), (F.arcL ⟨j.val + 1, by omega⟩ - F.arcR ⟨j.val, by omega⟩) := by
    apply Finset.sum_congr rfl; intro j _; rfl
  rw [hSum1, hSum2]
  have hTel := hAux (m - 1) (by have := F.hm; omega)
  unfold PlanarArcForest.omittedGapLen
  linarith

/-- **Theorem 6.5 (Planar Forest Gap-Assignment Bijection & Forest-to-Single-Tree Lift).** -/
theorem thm_6_5_forest_bijection_proof
    {m r : ℕ} (F : PlanarArcForest m r) :
    (∃ e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2) ∧
    (∀ (W : ℝ → ℝ), MonotoneOn W (Set.Icc 0 (Real.pi / 2)) →
      (∀ j : Fin (m - 1), F.gapLen j ≤ F.omittedGapLen) →
      ∀ (iMax : (i : Fin r) → Fin (F.k i)),
        (∀ i : Fin r, ∀ ℓ : Fin (F.k i),
          (if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) ≤
          (if h : (iMax i).val + 1 < F.k i then F.compGapLen i ⟨(iMax i).val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i)) →
        ∑ j : Fin (m - 1), W (F.gapLen j / 2) ≤
          ∑ i : Fin r, ∑ ℓ ∈ Finset.univ.erase (iMax i),
            W ((if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) / 2)) := by
  obtain ⟨e, he⟩ := forest_bijection_part1 r F.hr m F
  refine ⟨⟨e, he⟩, ?_⟩
  intro W hW_mono hMaxGap iMax hiMax
  -- Rewrite LHS via the bijection `e`:
  have hLHS : (∑ j : Fin (m - 1), W (F.gapLen j / 2)) =
      ∑ i : Fin r, ∑ ℓ : Fin (F.k i - 1), W (F.gapLen (e.symm ⟨i, ℓ⟩) / 2) := by
    rw [← Equiv.sum_comp e.symm]
    exact Fintype.sum_sigma (fun p => W (F.gapLen (e.symm p) / 2))
  rw [hLHS]
  apply Finset.sum_le_sum
  intro i _
  -- Let `G_all ℓ` denote the `ℓ`-th gap length of component `i` (non-root or root).
  let G_all (ℓ : Fin (F.k i)) : ℝ :=
    if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩
    else F.compRootGapLen i
  have hG_pos : ∀ ℓ : Fin (F.k i), 0 < G_all ℓ := by
    intro ℓ
    simp only [G_all]
    split_ifs with h
    · unfold PlanarArcForest.compGapLen PlanarArcForest.compGapRight PlanarArcForest.compGapLeft
      have := F.term_strictMono i (show (⟨ℓ.val, by omega⟩ : Fin (F.k i)) < ⟨ℓ.val + 1, h⟩ by
        change ℓ.val < ℓ.val + 1; omega)
      linarith
    · unfold PlanarArcForest.compRootGapLen
      have h1 := (F.term_in_arc i (firstIdx F i)).1
      have h2 := (F.term_in_arc i (lastIdx F i)).2
      have h3 : F.arcL ⟨0, by have := F.hm; omega⟩ ≤ F.arcL (F.term_owner i (firstIdx F i)) :=
        arcL_mono F (Nat.zero_le _)
      have h4 : F.arcR (F.term_owner i (lastIdx F i)) ≤ F.arcR ⟨m - 1, by have := F.hm; omega⟩ :=
        arcR_mono F (by change (F.term_owner i (lastIdx F i)).val ≤ m - 1; omega)
      have h5 := F.arc_span
      change F.arcL (F.term_owner i ⟨0, _⟩) ≤ F.term i ⟨0, _⟩ at h1
      change F.term i ⟨F.k i - 1, _⟩ ≤ F.arcR (F.term_owner i ⟨F.k i - 1, _⟩) at h2
      change F.arcL ⟨0, _⟩ ≤ F.arcL (F.term_owner i ⟨0, _⟩) at h3
      change F.arcR (F.term_owner i ⟨F.k i - 1, _⟩) ≤ F.arcR ⟨m - 1, _⟩ at h4
      linarith
  have hG_sum : ∑ ℓ : Fin (F.k i), G_all ℓ = 2 * Real.pi := sum_comp_gaps_eq_two_pi F i
  have hG_half_mem : ∀ ℓ : Fin (F.k i), ℓ ≠ iMax i → G_all ℓ / 2 ∈ Set.Icc 0 (Real.pi / 2) := by
    intro ℓ hne
    have h1 := hG_pos ℓ
    have h2 : G_all ℓ + G_all (iMax i) ≤ ∑ t : Fin (F.k i), G_all t := by
      have hpair : ({ℓ, iMax i} : Finset (Fin (F.k i))) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun t _ _ => le_of_lt (hG_pos t))
      simpa [Finset.sum_pair hne] using this
    have h3 : G_all ℓ ≤ G_all (iMax i) := hiMax i ℓ
    rw [hG_sum] at h2
    exact ⟨by linarith, by linarith⟩
  have hGap_pos : ∀ j : Fin (m - 1), 0 < F.gapLen j := by
    intro j
    unfold PlanarArcForest.gapLen PlanarArcForest.gapRight PlanarArcForest.gapLeft
    have h1 := F.arc_lt_next ⟨j.val, by omega⟩ (by have := F.hm; have := j.isLt; simp; omega)
    linarith
  have hGap_le_pi : ∀ j : Fin (m - 1), F.gapLen j / 2 ∈ Set.Icc 0 (Real.pi / 2) := by
    intro j
    have hsum := sum_arcs_and_gaps_eq_two_pi F
    have harcs : 0 ≤ ∑ t : Fin m, (F.arcR t - F.arcL t) :=
      Finset.sum_nonneg (fun t _ => sub_nonneg.2 (F.arc_le t))
    have hsingle : F.gapLen j ≤ ∑ t : Fin (m - 1), F.gapLen t :=
      Finset.single_le_sum (fun t _ => le_of_lt (hGap_pos t)) (Finset.mem_univ j)
    have hmax := hMaxGap j
    exact ⟨by linarith [hGap_pos j], by linarith⟩
  have hOmit_le_root : F.omittedGapLen ≤ F.compRootGapLen i := by
    unfold PlanarArcForest.omittedGapLen PlanarArcForest.compRootGapLen
    have h1 := (F.term_in_arc i (firstIdx F i)).1
    have h2 := (F.term_in_arc i (lastIdx F i)).2
    have h3 : F.arcL ⟨0, by have := F.hm; omega⟩ ≤ F.arcL (F.term_owner i (firstIdx F i)) :=
      arcL_mono F (Nat.zero_le _)
    have h4 : F.arcR (F.term_owner i (lastIdx F i)) ≤ F.arcR ⟨m - 1, by have := F.hm; omega⟩ :=
      arcR_mono F (by change (F.term_owner i (lastIdx F i)).val ≤ m - 1; omega)
    change F.arcL (F.term_owner i ⟨0, _⟩) ≤ F.term i ⟨0, _⟩ at h1
    change F.term i ⟨F.k i - 1, _⟩ ≤ F.arcR (F.term_owner i ⟨F.k i - 1, _⟩) at h2
    change F.arcL ⟨0, _⟩ ≤ F.arcL (F.term_owner i ⟨0, _⟩) at h3
    change F.arcR (F.term_owner i ⟨F.k i - 1, _⟩) ≤ F.arcR ⟨m - 1, _⟩ at h4
    linarith
  let φ (ℓ : Fin (F.k i - 1)) : Fin (F.k i) :=
    if ℓ.val = (iMax i).val then lastIdx F i else ⟨ℓ.val, by omega⟩
  have hφ_mem : ∀ ℓ : Fin (F.k i - 1), φ ℓ ∈ Finset.univ.erase (iMax i) := by
    intro ℓ
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    simp only [φ]
    split_ifs with h
    · intro hEq
      have : (lastIdx F i).val = (iMax i).val := congrArg Fin.val hEq
      simp only [lastIdx] at this
      omega
    · intro hEq
      exact h (congrArg Fin.val hEq)
  have hφ_inj : ∀ a ∈ (Finset.univ : Finset (Fin (F.k i - 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin (F.k i - 1))), φ a = φ b → a = b := by
    intro a _ b _ hEq
    simp only [φ] at hEq
    split_ifs at hEq with ha hb hb
    · exact Fin.ext (by omega)
    · exfalso; have := congrArg Fin.val hEq; simp only [lastIdx] at this; omega
    · exfalso; have := congrArg Fin.val hEq; simp only [lastIdx] at this; omega
    · exact Fin.ext (by simpa using congrArg Fin.val hEq)
  have hφ_surj : ∀ y ∈ Finset.univ.erase (iMax i), ∃ x, ∃ (_ : x ∈ Finset.univ), φ x = y := by
    intro y hy
    rw [Finset.mem_erase] at hy
    by_cases hlast : y = lastIdx F i
    · subst hlast
      have hne : (iMax i).val < F.k i - 1 := by
        have hne' : (iMax i).val ≠ F.k i - 1 := fun h => hy.1 (Fin.ext h.symm)
        omega
      exact ⟨⟨(iMax i).val, hne⟩, Finset.mem_univ _, by simp [φ]⟩
    · have hlt : y.val < F.k i - 1 := by
        have hne' : y.val ≠ F.k i - 1 := fun h => hlast (Fin.ext h)
        omega
      have hneM : y.val ≠ (iMax i).val := fun h => hy.1 (Fin.ext h)
      exact ⟨⟨y.val, hlt⟩, Finset.mem_univ _, by simp [φ, hneM]⟩
  calc ∑ ℓ : Fin (F.k i - 1), W (F.gapLen (e.symm ⟨i, ℓ⟩) / 2)
      ≤ ∑ ℓ : Fin (F.k i - 1), W (G_all (φ ℓ) / 2) := by
        apply Finset.sum_le_sum
        intro ℓ _
        have hneM : φ ℓ ≠ iMax i := (Finset.mem_erase.1 (hφ_mem ℓ)).1
        apply hW_mono (hGap_le_pi _) (hG_half_mem (φ ℓ) hneM)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simp only [φ]
        split_ifs with hEq
        · have hRoot : G_all (lastIdx F i) = F.compRootGapLen i := by
            have hnot : ¬((lastIdx F i).val + 1 < F.k i) := by
              have := F.hk i; simp only [lastIdx]; omega
            simp only [G_all, hnot, ↓reduceDIte]
          rw [hRoot]
          exact le_trans (hMaxGap _) hOmit_le_root
        · have hNonRoot : G_all ⟨ℓ.val, by omega⟩ = F.compGapLen i ℓ := by
            have hlt : ℓ.val + 1 < F.k i := by omega
            simp only [G_all, hlt, ↓reduceDIte]
          rw [hNonRoot]
          have hC := he (e.symm ⟨i, ℓ⟩)
          have hApply : e (e.symm ⟨i, ℓ⟩) = ⟨i, ℓ⟩ := Equiv.apply_symm_apply e ⟨i, ℓ⟩
          rw [hApply] at hC
          unfold PlanarArcForest.gapLen PlanarArcForest.compGapLen
          linarith [hC.1, hC.2]
    _ = ∑ ℓ ∈ Finset.univ.erase (iMax i), W (G_all ℓ / 2) := by
        exact Finset.sum_bij (fun ℓ _ => φ ℓ) (fun ℓ _ => hφ_mem ℓ) hφ_inj hφ_surj (fun _ _ => rfl)

/-- **Theorem 6.4 (Attachment Hulls and Non-Crossing Annulus Ordering).** -/
theorem thm_6_4_annulus_order_proof
    (hJor : PlanarJordanTopology)
    (R : ℝ) (hR : 1 < R) (F : FiniteForestApprox R) :
    (horseshoeLen R 1 + (R - 1) * G1 R ≤ F.totalLen) ∨
    (∃ (P : PlanarArcForest F.m F.r) (_ : Fin F.m ≃ Fin F.m) (θm θp : Fin F.m → ℝ),
      (∀ j : Fin (F.m - 1), P.gapLen j ≤ P.omittedGapLen) ∧
      (∀ j : Fin F.m, 0 ≤ θm j ∧ 0 ≤ θp j) ∧
      (∑ j : Fin F.m, (P.arcR j - P.arcL j)) +
        (θm ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm⟩ +
         θp ⟨F.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) F.hm) Nat.zero_lt_one⟩) +
        (∑ j : Fin (F.m - 1), P.gapLen j) = 2 * Real.pi ∧
      (∀ j : Fin (F.m - 1),
        let jL : Fin F.m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le F.m 1)⟩
        let jR : Fin F.m := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
        θp jL ≤ Real.pi ∧ θm jR ≤ Real.pi ∧ θp jL + θm jR = P.gapLen j)) := by
  rcases hJor.annulus_forest_order R F hR with hWind | ⟨P, perm, θm, θp, hMax, hNonneg, hOmit, hGaps, _⟩
  · exact Or.inl hWind
  · right
    refine ⟨P, perm, θm, θp, hMax, hNonneg, ?_, hGaps⟩
    rw [hOmit]
    exact sum_arcs_and_gaps_eq_two_pi P

end Lane2

end MPSHorseshoe
end