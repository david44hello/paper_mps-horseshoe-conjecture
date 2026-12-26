/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Edges
public import MPSHorseshoe.Network.Minimal
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Local structure of a shortest network: edges of positive length, free points of degree three with 120 degree angles
-/

@[expose] public section

namespace MPSHorseshoe.Network

variable {m n : ℕ} {Q : Fin m → Set ℂ} {N : Network m n}

/-- The free points remaining after deleting `s`. -/
private abbrev RemainingFree (s : Fin n) := {t : Fin n // t ≠ s}

/-- Include a retained node into the original node type. -/
private def retainedNode (s : Fin n) :
    Fin m ⊕ RemainingFree s → Fin m ⊕ Fin n
  | Sum.inl j => Sum.inl j
  | Sum.inr t => Sum.inr t.val

/-- Send the deleted free point to `target`, retaining every other node. -/
private def contractNode (s : Fin n) (target : Fin m ⊕ RemainingFree s) :
    Fin m ⊕ Fin n → Fin m ⊕ RemainingFree s
  | Sum.inl j => Sum.inl j
  | Sum.inr t =>
      if ht : t = s then target else Sum.inr ⟨t, ht⟩

/-- Contraction is a left inverse of the inclusion of retained nodes. -/
private lemma contractNode_retained
    (s : Fin n) (target u : Fin m ⊕ RemainingFree s) :
    contractNode s target (retainedNode s u) = u := by
  cases u with
  | inl j => rfl
  | inr t =>
      simp [contractNode, retainedNode, t.property]

/-- Away from the deleted free point, contraction followed by inclusion is the identity. -/
private lemma retainedNode_contractNode
    (s : Fin n) (target : Fin m ⊕ RemainingFree s)
    {u : Fin m ⊕ Fin n} (hu : u ≠ Sum.inr s) :
    retainedNode s (contractNode s target u) = u := by
  cases u with
  | inl j => rfl
  | inr t =>
      have ht : t ≠ s := by
        intro hts
        subst t
        exact hu rfl
      simp [contractNode, retainedNode, ht]

/-- The graph obtained by identifying a deleted free point with a retained node. -/
private def contractedFreeGraph (N : Network m n) (s : Fin n)
    (target : Fin m ⊕ RemainingFree s) :
    SimpleGraph (Fin m ⊕ RemainingFree s) where
  Adj u w :=
    u ≠ w ∧
      (N.graph.Adj (retainedNode s u) (retainedNode s w) ∨
        (u = target ∧ N.graph.Adj (Sum.inr s) (retainedNode s w)) ∨
        (w = target ∧ N.graph.Adj (retainedNode s u) (Sum.inr s)))
  symm := by
    first | constructor | skip
    intro u w huv
    refine ⟨huv.1.symm, ?_⟩
    rcases huv.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.1, h.2.symm⟩)
    · exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)
  loopless := by
    first | constructor | skip
    intro u huu
    exact huu.1 rfl

/-- Identifying two nodes preserves connectedness. -/
private lemma contractedFreeGraph_connected
    (hN : N.Admissible Q) (s : Fin n)
    (target : Fin m ⊕ RemainingFree s) :
    (contractedFreeGraph N s target).Connected := by
  refine connected_of_map hN.connected (contractNode s target)
    (fun u => ⟨retainedNode s u, contractNode_retained s target u⟩) ?_
  intro a b hab
  by_cases heq : contractNode s target a = contractNode s target b
  · rw [heq]
  · apply SimpleGraph.Adj.reachable
    change contractNode s target a ≠ contractNode s target b ∧ _
    refine ⟨heq, ?_⟩
    by_cases ha : a = Sum.inr s
    · subst a
      have hb : b ≠ Sum.inr s := by
        intro hbs
        subst b
        exact (N.graph.loopless.irrefl (Sum.inr s)) hab
      right
      left
      constructor
      · simp [contractNode]
      · rw [retainedNode_contractNode s target hb]
        exact hab
    · by_cases hb : b = Sum.inr s
      · subst b
        right
        right
        constructor
        · simp [contractNode]
        · rw [retainedNode_contractNode s target ha]
          exact hab
      · left
        rw [retainedNode_contractNode s target ha,
          retainedNode_contractNode s target hb]
        exact hab

/-- Redirected edges use their old attachments; a target part uses the deleted position. -/
private noncomputable def contractedFreeAtt (N : Network m n) (s : Fin n)
    (target : Fin m ⊕ RemainingFree s) (j : Fin m)
    (w : Fin m ⊕ RemainingFree s) : ℂ :=
  open Classical in
  if Sum.inl j = target ∧ N.graph.Adj (Sum.inr s) (retainedNode s w) then
    N.pos s
  else if w = target ∧ N.graph.Adj (Sum.inl j) (Sum.inr s) then
    N.att j (Sum.inr s)
  else
    N.att j (retainedNode s w)

/-- The redirected attachments remain in their prescribed parts. -/
private lemma contractedFreeAtt_mem
    (hN : N.Admissible Q) (s : Fin n)
    (target : Fin m ⊕ RemainingFree s)
    (heq : N.pos s = N.endpt (retainedNode s target) (Sum.inr s)) :
    ∀ j w, contractedFreeAtt N s target j w ∈ Q j := by
  classical
  intro j w
  unfold contractedFreeAtt
  split_ifs with h₁ h₂
  · have heq' := heq
    rw [← h₁.1] at heq'
    change N.pos s = N.att j (Sum.inr s) at heq'
    rw [heq']
    exact hN.att_mem j (Sum.inr s)
  · exact hN.att_mem j (Sum.inr s)
  · exact hN.att_mem j (retainedNode s w)

/-- The unrenumbered length of the contracted network. -/
private noncomputable def contractedFreeCost (N : Network m n) (s : Fin n)
    (target : Fin m ⊕ RemainingFree s) : ℝ :=
  open Classical in
  (1 / 2 : ℝ) *
    ∑ u : Fin m ⊕ RemainingFree s, ∑ w : Fin m ⊕ RemainingFree s,
      if (contractedFreeGraph N s target).Adj u w then
        dist
          (Sum.elim (fun j => contractedFreeAtt N s target j w)
            (fun t => N.pos t.val) u)
          (Sum.elim (fun j => contractedFreeAtt N s target j u)
            (fun t => N.pos t.val) w)
      else 0

/-- Identifying coincident ends does not increase the total edge length.
Inherited edges are charged to themselves, and redirected edges to edges at `s`. -/
private lemma contractedFreeCost_le
    (s : Fin n) (target : Fin m ⊕ RemainingFree s)
    (heq : N.pos s = N.endpt (retainedNode s target) (Sum.inr s)) :
    contractedFreeCost N s target ≤ N.length := by
  classical
  have hrinj : ∀ a b : Fin m ⊕ RemainingFree s, retainedNode s a = retainedNode s b → a = b := by
    intro a b h
    have h1 := congrArg (contractNode s target) h
    rwa [contractNode_retained, contractNode_retained] at h1
  have hrne : ∀ a : Fin m ⊕ RemainingFree s, retainedNode s a ≠ Sum.inr s := by
    rintro (j | t) h
    · cases h
    · exact t.property (Sum.inr.inj h)
  let W := Fin m ⊕ RemainingFree s
  let S' : Finset (W × W) := Finset.univ.filter fun p => (contractedFreeGraph N s target).Adj p.1 p.2
  let S : Finset ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) := Finset.univ.filter fun p => N.graph.Adj p.1 p.2
  let d' : W × W → ℝ := fun p =>
    dist (Sum.elim (fun j => contractedFreeAtt N s target j p.2) (fun t => N.pos t.val) p.1)
      (Sum.elim (fun j => contractedFreeAtt N s target j p.1) (fun t => N.pos t.val) p.2)
  let φ : W × W → (Fin m ⊕ Fin n) × (Fin m ⊕ Fin n) := fun p =>
    if p.1 = target ∧ N.graph.Adj (Sum.inr s) (retainedNode s p.2) then (Sum.inr s, retainedNode s p.2)
    else if p.2 = target ∧ N.graph.Adj (retainedNode s p.1) (Sum.inr s) then (retainedNode s p.1, Sum.inr s)
    else (retainedNode s p.1, retainedNode s p.2)
  -- the end at the target of a redirected edge
  have hend1 : ∀ w : W, N.graph.Adj (Sum.inr s) (retainedNode s w) →
      Sum.elim (fun j => contractedFreeAtt N s target j w) (fun t : RemainingFree s => N.pos t.val) target = N.pos s := by
    intro w hw
    rcases htar : target with j | t
    · simp only [Sum.elim_inl, contractedFreeAtt, hw, and_self, ite_true]
    · rw [htar] at heq
      simp only [Sum.elim_inr]
      exact heq.symm
  -- the other end of a redirected edge
  have hend2 : ∀ w : W, w ≠ target → N.graph.Adj (Sum.inr s) (retainedNode s w) →
      Sum.elim (fun j => contractedFreeAtt N s target j target) (fun t : RemainingFree s => N.pos t.val) w =
        N.endpt (retainedNode s w) (Sum.inr s) := by
    intro w hwt hw
    rcases w with j | t
    · have h1 : ¬(Sum.inl j = target ∧ N.graph.Adj (Sum.inr s) (retainedNode s target)) := fun h => hwt h.1
      have h2 : (True ∧ N.graph.Adj (Sum.inl j) (Sum.inr s)) := ⟨trivial, hw.symm⟩
      simp only [Sum.elim_inl, contractedFreeAtt]
      rw [ite_eq_right h1, ite_eq_left h2]
      rfl
    · rfl
  have hφ : ∀ p ∈ S', φ p ∈ S ∧ d' p = N.edgeLen (φ p).1 (φ p).2 := by
    rintro ⟨u, w⟩ hp
    obtain ⟨huw, hadj⟩ : (contractedFreeGraph N s target).Adj u w := (Finset.mem_filter.mp hp).2
    simp only [φ]
    split_ifs with h1 h2
    · obtain ⟨rfl, hw⟩ := h1
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, ?_⟩
      simp only [d']
      rw [hend1 w hw, hend2 w huw.symm hw]
      rfl
    · obtain ⟨rfl, hu⟩ := h2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
      simp only [d']
      rw [hend1 u hu.symm, hend2 u huw hu.symm]
      rfl
    · have hadj' : N.graph.Adj (retainedNode s u) (retainedNode s w) := by
        rcases hadj with h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj'⟩, ?_⟩
      have e1 : Sum.elim (fun j => contractedFreeAtt N s target j w) (fun t : RemainingFree s => N.pos t.val) u =
          N.endpt (retainedNode s u) (retainedNode s w) := by
        rcases u with j | t
        · have h2'' : ¬(w = target ∧ N.graph.Adj (Sum.inl j) (Sum.inr s)) := h2
          simp only [Sum.elim_inl, contractedFreeAtt]
          rw [ite_eq_right h1, ite_eq_right h2'']
          rfl
        · rfl
      have e2 : Sum.elim (fun j => contractedFreeAtt N s target j u) (fun t : RemainingFree s => N.pos t.val) w =
          N.endpt (retainedNode s w) (retainedNode s u) := by
        rcases w with j | t
        · have h1' : ¬(Sum.inl j = target ∧ N.graph.Adj (Sum.inr s) (retainedNode s u)) :=
            fun h => h2 ⟨h.1, h.2.symm⟩
          have h2' : ¬(u = target ∧ N.graph.Adj (Sum.inl j) (Sum.inr s)) := fun h => h1 ⟨h.1, h.2.symm⟩
          simp only [Sum.elim_inl, contractedFreeAtt]
          rw [ite_eq_right h1', ite_eq_right h2']
          rfl
        · rfl
      simp only [d']
      rw [e1, e2]
      rfl
  have hinj : ∀ p ∈ S', ∀ q ∈ S', φ p = φ q → p = q := by
    rintro ⟨u, w⟩ - ⟨u', w'⟩ - h
    simp only [φ] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h <;> simp only at ha hb
    · exact Prod.ext (h1.1.trans h2.1.symm) (hrinj _ _ hb)
    · exact absurd ha.symm (hrne _)
    · exact absurd ha.symm (hrne _)
    · exact absurd ha (hrne _)
    · exact Prod.ext (hrinj _ _ ha) (h4.1.trans h6.1.symm)
    · exact absurd hb.symm (hrne _)
    · exact absurd ha (hrne _)
    · exact absurd hb (hrne _)
    · exact Prod.ext (hrinj _ _ ha) (hrinj _ _ hb)
  have hsum1 : contractedFreeCost N s target = (1 / 2 : ℝ) * ∑ p ∈ S', d' p := by
    unfold contractedFreeCost
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsum2 : N.length = (1 / 2 : ℝ) * ∑ p ∈ S, N.edgeLen p.1 p.2 := by
    unfold Network.length
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hsum1, hsum2]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ p ∈ S', d' p = ∑ p ∈ S', N.edgeLen (φ p).1 (φ p).2 := Finset.sum_congr rfl fun p hp => (hφ p hp).2
    _ = ∑ q ∈ S'.image φ, N.edgeLen q.1 q.2 := (Finset.sum_image (f := fun q => N.edgeLen q.1 q.2) hinj).symm
    _ ≤ ∑ q ∈ S, N.edgeLen q.1 q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => edgeLen_nonneg N _ _
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact (hφ p hp).1

/-- Deleting a specified free point reduces the cardinality by one. -/
private lemma card_remainingFree (s : Fin n) :
    Fintype.card (RemainingFree s) = n - 1 := by
  classical
  let e : RemainingFree s ≃ ↥(Finset.univ.erase s) :=
    { toFun := fun t =>
        ⟨t.val, Finset.mem_erase.mpr ⟨t.property, Finset.mem_univ _⟩⟩
      invFun := fun t =>
        ⟨t.val, (Finset.mem_erase.mp t.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Fintype.card (RemainingFree s) =
        Fintype.card ↥(Finset.univ.erase s) := Fintype.card_congr e
    _ = n - 1 := by
      rw [Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin]

/-- Contracting a zero-length edge incident to a free point removes one free point
without increasing length. -/
private lemma exists_contract_zero_free_edge
    (hN : N.Admissible Q) (hT : N.graph.IsTree)
    (s : Fin n) {v : Fin m ⊕ Fin n}
    (h : N.graph.Adj (Sum.inr s) v)
    (heq : N.pos s = N.endpt v (Sum.inr s)) :
    ∃ N' : Network m (n - 1), N'.Admissible Q ∧ N'.length ≤ N.length := by
  classical
  have hv : v ≠ Sum.inr s := by
    intro hvs
    subst v
    exact (N.graph.loopless.irrefl (Sum.inr s)) h
  obtain ⟨target, htarget⟩ :
      ∃ target : Fin m ⊕ RemainingFree s, retainedNode s target = v := by
    cases v with
    | inl j =>
        exact ⟨Sum.inl j, rfl⟩
    | inr t =>
        have ht : t ≠ s := by
          intro hts
          subst t
          exact hv rfl
        exact ⟨Sum.inr ⟨t, ht⟩, rfl⟩
  have heq' :
      N.pos s = N.endpt (retainedNode s target) (Sum.inr s) := by
    rw [htarget]
    exact heq
  obtain ⟨N', hadm, hlen⟩ :=
    exists_network_of_fintype (Q := Q)
      (contractedFreeGraph N s target)
      (contractedFreeGraph_connected hN s target)
      (fun t : RemainingFree s => N.pos t.val)
      (contractedFreeAtt N s target)
      (fun t => hN.pos_mem t.val)
      (contractedFreeAtt_mem hN s target heq')
  have hlen' : N'.length ≤ N.length := by
    rw [hlen]
    change contractedFreeCost N s target ≤ N.length
    exact contractedFreeCost_le s target heq'
  have hex :
      ∃ N' : Network m (Fintype.card (RemainingFree s)),
        N'.Admissible Q ∧ N'.length ≤ N.length :=
    ⟨N', hadm, hlen'⟩
  have hcard : Fintype.card (RemainingFree s) = n - 1 := by
    convert card_remainingFree s using 1 <;>
      exact Fintype.card_congr (Equiv.refl _)
  rw [hcard] at hex
  exact hex

/-- Minimality in the number of free points excludes coincident ends at a free point. -/
lemma free_endpt_ne
    (hN : N.IsMinimal Q) (s : Fin n) {v : Fin m ⊕ Fin n}
    (h : N.graph.Adj (Sum.inr s) v) :
    N.pos s ≠ N.endpt v (Sum.inr s) := by
  intro heq
  obtain ⟨N', hN', hlen⟩ :=
    exists_contract_zero_free_edge hN.admissible hN.isTree s h heq
  have hn : n ≤ n - 1 := hN.few_points (n - 1) N' hN' hlen
  have hs : s.val < n := s.isLt
  omega

/-- Attachments belonging to distinct disjoint parts cannot coincide. -/
private lemma part_endpt_ne
    (hN : N.Admissible Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    {i j : Fin m} (hij : i ≠ j) :
    N.att i (Sum.inl j) ≠ N.att j (Sum.inl i) := by
  intro heq
  have hj : N.att i (Sum.inl j) ∈ Q j := by
    rw [heq]
    exact hN.att_mem j (Sum.inl i)
  exact Set.disjoint_left.mp (hdisj hij)
    (hN.att_mem i (Sum.inl j)) hj

/-- No edge of a shortest network has length zero. -/
theorem IsMinimal.edgeLen_pos (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) {u v : Fin m ⊕ Fin n} (h : N.graph.Adj u v) :
    0 < N.edgeLen u v := by
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          have hij : i ≠ j := by
            intro hij
            subst j
            exact (N.graph.loopless.irrefl (Sum.inl i)) h
          change 0 < dist (N.att i (Sum.inl j)) (N.att j (Sum.inl i))
          exact dist_pos.mpr (part_endpt_ne hN.admissible hdisj hij)
      | inr t =>
          change 0 < dist (N.att i (Sum.inr t)) (N.pos t)
          exact dist_pos.mpr (Ne.symm (free_endpt_ne hN t h.symm))
  | inr s =>
      change 0 < dist (N.pos s) (N.endpt v (Sum.inr s))
      exact dist_pos.mpr (free_endpt_ne hN s h)

/-- Every endpoint lies in the closed unit disk when the parts lie on its boundary. -/
private lemma endpt_norm_le_one
    (hN : N.Admissible Q)
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    (u v : Fin m ⊕ Fin n) :
    ‖N.endpt u v‖ ≤ 1 := by
  cases u with
  | inl j =>
      change ‖N.att j v‖ ≤ 1
      exact (hQ1 j (N.att j v) (hN.att_mem j v)).le
  | inr s =>
      exact hN.pos_mem s

/-- Move a single free point, retaining the graph and all attachments. -/
private def moveFreePoint (N : Network m n) (s : Fin n) (z : ℂ) :
    Network m n :=
  { N with pos := Function.update N.pos s z }

/-- Moving a free point within the closed unit disk preserves admissibility. -/
private lemma moveFreePoint_admissible
    (hN : N.Admissible Q) (s : Fin n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (moveFreePoint N s z).Admissible Q := by
  refine
    { connected := hN.connected
      pos_mem := ?_
      att_mem := hN.att_mem }
  intro t
  by_cases ht : t = s
  · subst t
    simpa [moveFreePoint] using hz
  · simpa [moveFreePoint, ht] using hN.pos_mem t

/-- Endpoint formula for a variation of one free point. -/
private lemma endpt_moveFreePoint
    (s : Fin n) (z : ℂ) (u v : Fin m ⊕ Fin n) :
    (moveFreePoint N s z).endpt u v =
      if u = Sum.inr s then z else N.endpt u v := by
  classical
  cases u with
  | inl j =>
      simp [moveFreePoint, Network.endpt]
  | inr t =>
      by_cases ht : t = s
      · subst t
        simp [moveFreePoint, Network.endpt]
      · simp [moveFreePoint, Network.endpt, ht]

/-- Minimality applies to every feasible variation of one free point. -/
private lemma length_le_moveFreePoint
    (hN : N.IsMinimal Q) (s : Fin n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    N.length ≤ (moveFreePoint N s z).length := by
  exact hN.length_le n (moveFreePoint N s z)
    (moveFreePoint_admissible hN.admissible s z hz)

/-- The sum of the lengths of edges incident to a free point, with that point placed at `z`. -/
private noncomputable def incidentLength (N : Network m n) (s : Fin n) (z : ℂ) : ℝ :=
  open Classical in
  ∑ w ∈ Finset.univ.filter (fun w => N.graph.Adj (Sum.inr s) w),
    dist z (N.endpt w (Sum.inr s))

/-- Moving one free point changes precisely the sum of its incident edge lengths. -/
private lemma length_moveFreePoint (s : Fin n) (z : ℂ) :
    (moveFreePoint N s z).length =
      N.length + incidentLength N s z - incidentLength N s (N.pos s) := by
  classical
  let C : Fin m ⊕ Fin n → ℝ := fun w =>
    if N.graph.Adj (Sum.inr s) w then
      dist z (N.endpt w (Sum.inr s)) -
        dist (N.pos s) (N.endpt w (Sum.inr s))
    else 0
  have hterm (u v : Fin m ⊕ Fin n) :
      (if (moveFreePoint N s z).graph.Adj u v then
        (moveFreePoint N s z).edgeLen u v else 0) =
      (if N.graph.Adj u v then N.edgeLen u v else 0) +
        (if u = Sum.inr s then C v else 0) +
        (if v = Sum.inr s then C u else 0) := by
    change
      (if N.graph.Adj u v then
        dist ((moveFreePoint N s z).endpt u v)
          ((moveFreePoint N s z).endpt v u) else 0) = _
    simp only [endpt_moveFreePoint]
    by_cases hu : u = Sum.inr s
    · subst u
      by_cases hv : v = Sum.inr s
      · subst v
        simp [C]
      · by_cases hadj : N.graph.Adj (Sum.inr s) v
        · simp [C, hadj, hv, Network.edgeLen, Network.endpt] <;> ring
        · simp [C, hadj, hv]
    · by_cases hv : v = Sum.inr s
      · subst v
        by_cases hadj : N.graph.Adj (Sum.inr s) u
        · have hadj' : N.graph.Adj u (Sum.inr s) := hadj.symm
          simp [C, hadj, hadj', hu, Network.edgeLen, Network.endpt,
            dist_comm] <;> ring
        · have hadj' : ¬ N.graph.Adj u (Sum.inr s) := by
            intro h
            exact hadj h.symm
          simp [C, hadj, hadj', hu]
      · simp [hu, hv, Network.edgeLen]
  have hrow :
      (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
        if u = Sum.inr s then C v else 0) =
      ∑ v : Fin m ⊕ Fin n, C v := by
    calc
      _ = ∑ u : Fin m ⊕ Fin n,
          if u = Sum.inr s then (∑ v : Fin m ⊕ Fin n, C v) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hu : u = Sum.inr s <;> simp [hu]
      _ = _ := by simp
  have hcol :
      (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
        if v = Sum.inr s then C u else 0) =
      ∑ u : Fin m ⊕ Fin n, C u := by
    apply Finset.sum_congr rfl
    intro u _
    simp
  have hsum :
      (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
        if (moveFreePoint N s z).graph.Adj u v then
          (moveFreePoint N s z).edgeLen u v else 0) =
      (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
        if N.graph.Adj u v then N.edgeLen u v else 0) +
        2 * ∑ w : Fin m ⊕ Fin n, C w := by
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [hrow, hcol]
    ring
  have hC :
      (∑ w : Fin m ⊕ Fin n, C w) =
        incidentLength N s z - incidentLength N s (N.pos s) := by
    simp only [incidentLength, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [C]
    by_cases hw : N.graph.Adj (Sum.inr s) w <;> simp [hw]
  unfold Network.length
  rw [hsum, hC]
  ring

/-- The current position minimizes the incident-distance sum over the closed unit disk. -/
private lemma incidentLength_minimal
    (hN : N.IsMinimal Q) (s : Fin n) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    incidentLength N s (N.pos s) ≤ incidentLength N s z := by
  have hlen := length_le_moveFreePoint hN s z hz
  rw [length_moveFreePoint] at hlen
  linarith

/-- A disk-constrained distance minimizer balances when all distinct targets are in the disk. -/
private lemma balance_of_disk_distance_minimum
    {ι : Type*} (I : Finset ι) (q : ι → ℂ) (p : ℂ)
    (hp : ‖p‖ ≤ 1)
    (hq : ∀ i ∈ I, ‖q i‖ ≤ 1)
    (hne : ∀ i ∈ I, q i ≠ p)
    (hmin : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∑ i ∈ I, dist p (q i)) ≤ ∑ i ∈ I, dist z (q i)) :
    (∑ i ∈ I, (1 / dist (q i) p) • (q i - p)) = 0 := by
  classical
  by_cases hI : I = ∅
  · subst I
    simp
  · let d : ι → ℝ := fun i => dist p (q i)
    let a : ι → ℝ := fun i => (d i)⁻¹
    have hd (i : ι) (hi : i ∈ I) : 0 < d i := by
      exact dist_pos.mpr (hne i hi).symm
    have ha (i : ι) (hi : i ∈ I) : 0 ≤ a i := by
      exact (inv_pos.mpr (hd i hi)).le
    let A : ℝ := ∑ i ∈ I, a i
    let B : ℂ := ∑ i ∈ I, a i • q i
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have hA : 0 < A := by
      have hsingle : a i₀ ≤ A :=
        Finset.single_le_sum (fun i hi => ha i hi) hi₀
      exact lt_of_lt_of_le (inv_pos.mpr (hd i₀ hi₀)) hsingle
    let z : ℂ := A⁻¹ • B
    have hB : ‖B‖ ≤ A := by
      calc
        ‖B‖ ≤ ∑ i ∈ I, ‖a i • q i‖ := norm_sum_le I _
        _ ≤ ∑ i ∈ I, a i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
          calc
            a i * ‖q i‖ ≤ a i * 1 :=
              mul_le_mul_of_nonneg_left (hq i hi) (ha i hi)
            _ = a i := mul_one _
        _ = A := rfl
    have hz : ‖z‖ ≤ 1 := by
      calc
        ‖z‖ = A⁻¹ * ‖B‖ := by
          change ‖A⁻¹ • B‖ = _
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hA.le)]
        _ ≤ A⁻¹ * A :=
          mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hA.le)
        _ = 1 := by
          field_simp [hA.ne']
    have hmean : (∑ i ∈ I, a i • (z - q i)) = 0 := by
      calc
        (∑ i ∈ I, a i • (z - q i)) =
            (∑ i ∈ I, a i) • z - ∑ i ∈ I, a i • q i := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = A • (A⁻¹ • B) - B := rfl
        _ = 0 := by
          rw [smul_smul]
          simp [hA.ne']
    have hcross :
        (∑ i ∈ I, a i * inner ℝ (z - q i) (p - z)) = 0 := by
      calc
        (∑ i ∈ I, a i * inner ℝ (z - q i) (p - z)) =
            inner ℝ (∑ i ∈ I, a i • (z - q i)) (p - z) := by
          simp only [sum_inner, real_inner_smul_left]
        _ = 0 := by
          rw [hmean]
          simp
    have hsq (i : ι) :
        ‖p - q i‖ ^ 2 =
          ‖z - q i‖ ^ 2 + 2 * inner ℝ (z - q i) (p - z) +
            ‖p - z‖ ^ 2 := by
      have hid : (z - q i) + (p - z) = p - q i := by
        abel
      simpa only [hid] using norm_add_sq_real (z - q i) (p - z)
    have hcost :
        (∑ i ∈ I, a i * ‖p - q i‖ ^ 2) =
          (∑ i ∈ I, a i * ‖z - q i‖ ^ 2) + A * ‖p - z‖ ^ 2 := by
      calc
        (∑ i ∈ I, a i * ‖p - q i‖ ^ 2) =
            ∑ i ∈ I,
              (a i * ‖z - q i‖ ^ 2 +
                2 * (a i * inner ℝ (z - q i) (p - z)) +
                a i * ‖p - z‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hsq i]
          ring
        _ = (∑ i ∈ I, a i * ‖z - q i‖ ^ 2) + A * ‖p - z‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, hcross, ← Finset.sum_mul]
          simp only [mul_zero, add_zero]
          rfl
    have hcostp :
        (∑ i ∈ I, a i * ‖p - q i‖ ^ 2) = ∑ i ∈ I, d i := by
      apply Finset.sum_congr rfl
      intro i hi
      change (d i)⁻¹ * ‖p - q i‖ ^ 2 = d i
      rw [← dist_eq_norm]
      change (d i)⁻¹ * (d i) ^ 2 = d i
      have hdi : d i ≠ 0 := (hd i hi).ne'
      field_simp [hdi] <;> ring
    have hmajor (i : ι) (hi : i ∈ I) :
        2 * dist z (q i) - d i ≤ a i * ‖z - q i‖ ^ 2 := by
      calc
        2 * dist z (q i) - d i ≤ dist z (q i) ^ 2 / d i := by
          apply (le_div_iff₀ (hd i hi)).2
          nlinarith [sq_nonneg (dist z (q i) - d i)]
        _ = a i * ‖z - q i‖ ^ 2 := by
          rw [dist_eq_norm]
          simp only [a, div_eq_mul_inv]
          ring
    have hmajor_sum :
        2 * (∑ i ∈ I, dist z (q i)) - (∑ i ∈ I, d i) ≤
          ∑ i ∈ I, a i * ‖z - q i‖ ^ 2 := by
      have hsum := Finset.sum_le_sum (fun i hi => hmajor i hi)
      simpa only [Finset.sum_sub_distrib, Finset.mul_sum] using hsum
    have hminz :
        (∑ i ∈ I, d i) ≤ ∑ i ∈ I, dist z (q i) :=
      hmin z hz
    have hcost_lower :
        (∑ i ∈ I, d i) ≤ ∑ i ∈ I, a i * ‖z - q i‖ ^ 2 := by
      linarith
    have hsquare : A * ‖p - z‖ ^ 2 ≤ 0 := by
      linarith [hcost, hcostp]
    have hsqle : ‖p - z‖ ^ 2 ≤ 0 := by
      by_contra hnot
      have hpos : 0 < ‖p - z‖ ^ 2 := lt_of_not_ge hnot
      exact (not_lt_of_ge hsquare) (mul_pos hA hpos)
    have hnorm : ‖p - z‖ = 0 := by
      nlinarith [norm_nonneg (p - z)]
    have hpz : p = z := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hm : (∑ i ∈ I, a i • (p - q i)) = 0 := by
      simpa only [← hpz] using hmean
    have htarget : (∑ i ∈ I, a i • (q i - p)) = 0 := by
      calc
        (∑ i ∈ I, a i • (q i - p)) =
            ∑ i ∈ I, -(a i • (p - q i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← smul_neg, neg_sub]
        _ = -(∑ i ∈ I, a i • (p - q i)) := by
          rw [Finset.sum_neg_distrib]
        _ = 0 := by
          rw [hm, neg_zero]
    simpa only [a, d, one_div, dist_comm] using htarget

/-- A nonempty balanced family of directions toward distinct points in the disk has its base point in the open disk. -/
private lemma norm_lt_one_of_balanced_directions
    {ι : Type*} (I : Finset ι) (q : ι → ℂ) (p : ℂ)
    (hI : I.Nonempty)
    (hp : ‖p‖ ≤ 1)
    (hq : ∀ i ∈ I, ‖q i‖ ≤ 1)
    (hne : ∀ i ∈ I, q i ≠ p)
    (hbalance : (∑ i ∈ I, (1 / dist (q i) p) • (q i - p)) = 0) :
    ‖p‖ < 1 := by
  classical
  by_contra hnot
  have hp1 : ‖p‖ = 1 := le_antisymm hp (le_of_not_gt hnot)
  have hneg (i : ι) (hi : i ∈ I) :
      inner ℝ (q i - p) p < 0 := by
    have hsq : 0 < ‖q i - p‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i hi))) 2
    have hq_sq : ‖q i‖ ^ 2 ≤ (1 : ℝ) := by
      have hprod := mul_le_mul (hq i hi) (hq i hi)
        (norm_nonneg (q i)) (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [hprod]
    have hexpand := norm_add_sq_real (q i - p) p
    rw [sub_add_cancel, hp1] at hexpand
    nlinarith only [hexpand, hq_sq, hsq]
  have hcoeff (i : ι) (hi : i ∈ I) :
      0 < 1 / dist (q i) p :=
    one_div_pos.mpr (dist_pos.mpr (hne i hi))
  have hsum :
      (∑ i ∈ I, (1 / dist (q i) p) * inner ℝ (q i - p) p) < 0 := by
    have hlt :
        (∑ i ∈ I, (1 / dist (q i) p) * inner ℝ (q i - p) p) <
          ∑ _i ∈ I, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact (mul_neg_of_pos_of_neg (hcoeff i hi) (hneg i hi)).le
      · obtain ⟨i, hi⟩ := hI
        exact ⟨i, hi, mul_neg_of_pos_of_neg (hcoeff i hi) (hneg i hi)⟩
    simpa using hlt
  have hinner :
      (∑ i ∈ I, (1 / dist (q i) p) * inner ℝ (q i - p) p) = 0 := by
    calc
      _ = inner ℝ (∑ i ∈ I, (1 / dist (q i) p) • (q i - p)) p := by
        simp only [sum_inner, real_inner_smul_left]
      _ = 0 := by
        rw [hbalance]
        simp
  linarith

/-- The unit vectors along the edges at a free point of a shortest network add up to zero. -/
theorem IsMinimal.balance (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n) :
    open Classical in
    (∑ w ∈ Finset.univ.filter (fun w => N.graph.Adj (Sum.inr s) w),
      (1 / dist (N.endpt w (Sum.inr s)) (N.pos s)) • (N.endpt w (Sum.inr s) - N.pos s)) = 0 := by
  classical
  refine balance_of_disk_distance_minimum
    (Finset.univ.filter (fun w => N.graph.Adj (Sum.inr s) w))
    (fun w => N.endpt w (Sum.inr s)) (N.pos s) ?_ ?_ ?_ ?_
  · exact hN.admissible.pos_mem s
  · intro w _
    exact endpt_norm_le_one hN.admissible hQ1 w (Sum.inr s)
  · intro w hw
    have hadj : N.graph.Adj (Sum.inr s) w := (Finset.mem_filter.mp hw).2
    exact (free_endpt_ne hN s hadj).symm
  · intro z hz
    exact incidentLength_minimal hN s z hz

/-- A free point with a neighbor lies in the open disk; the isolated singleton is excluded explicitly. -/
theorem IsMinimal.norm_pos_lt_one_of_has_neighbor (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n)
    (hneighbor : ∃ w, N.graph.Adj (Sum.inr s) w) :
    ‖N.pos s‖ < 1 := by
  classical
  refine norm_lt_one_of_balanced_directions
    (Finset.univ.filter (fun w => N.graph.Adj (Sum.inr s) w))
    (fun w => N.endpt w (Sum.inr s)) (N.pos s)
    ?_ (hN.admissible.pos_mem s) ?_ ?_ (hN.balance hdisj hQ1 s)
  · obtain ⟨w, hw⟩ := hneighbor
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  · intro w _
    exact endpt_norm_le_one hN.admissible hQ1 w (Sum.inr s)
  · intro w hw
    exact (free_endpt_ne hN s (Finset.mem_filter.mp hw).2).symm

/-- A boundary free point must be isolated. -/
theorem IsMinimal.not_adj_of_norm_pos_eq_one (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n)
    (hs : ‖N.pos s‖ = 1) (w : Fin m ⊕ Fin n) :
    ¬ N.graph.Adj (Sum.inr s) w := by
  intro hw
  have hlt := hN.norm_pos_lt_one_of_has_neighbor hdisj hQ1 s ⟨w, hw⟩
  linarith

/-- Every neighbor of a free point is accompanied by a distinct second neighbor. -/
theorem IsMinimal.exists_other_neighbor (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n)
    {w : Fin m ⊕ Fin n} (hw : N.graph.Adj (Sum.inr s) w) :
    ∃ v, N.graph.Adj (Sum.inr s) v ∧ v ≠ w := by
  classical
  by_contra hnot
  have hall (v : Fin m ⊕ Fin n) (hv : N.graph.Adj (Sum.inr s) v) :
      v = w := by
    by_contra hvw
    exact hnot ⟨v, hv, hvw⟩
  have hfilter :
      Finset.univ.filter (fun v => N.graph.Adj (Sum.inr s) v) = {w} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact hall v
    · intro hv
      subst v
      exact hw
  have hbal := hN.balance hdisj hQ1 s
  rw [hfilter, Finset.sum_singleton] at hbal
  have hdist : 0 < dist (N.endpt w (Sum.inr s)) (N.pos s) :=
    dist_pos.mpr (free_endpt_ne hN s hw).symm
  have hcoeff : (1 / dist (N.endpt w (Sum.inr s)) (N.pos s) : ℝ) ≠ 0 :=
    ne_of_gt (one_div_pos.mpr hdist)
  have hvec : N.endpt w (Sum.inr s) - N.pos s = 0 :=
    (smul_eq_zero.mp hbal).resolve_left hcoeff
  exact (free_endpt_ne hN s hw) (sub_eq_zero.mp hvec).symm

/-- A new free point `z` between a free point and two of its neighbours can not make the network shorter. -/
theorem IsMinimal.steiner_ineq (hN : N.IsMinimal Q) {s : Fin n} {v w : Fin m ⊕ Fin n}
    (hv : N.graph.Adj (Sum.inr s) v) (hw : N.graph.Adj (Sum.inr s) w) (hvw : v ≠ w) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dist (N.pos s) (N.endpt v (Sum.inr s)) + dist (N.pos s) (N.endpt w (Sum.inr s)) ≤
      dist z (N.pos s) + dist z (N.endpt v (Sum.inr s)) + dist z (N.endpt w (Sum.inr s)) := by
  classical
  let W := Fin m ⊕ Option (Fin n)
  let ι : Fin m ⊕ Fin n → W := Sum.map id some
  have hι : Function.Injective ι := Sum.map_injective.mpr ⟨Function.injective_id, Option.some_injective _⟩
  let N0 : W := Sum.inr none
  have hN0 : ∀ u, ι u ≠ N0 := by
    rintro (j | t) h
    · exact Sum.inl_ne_inr (show (Sum.inl j : W) = Sum.inr none from h)
    · exact Option.some_ne_none t (Sum.inr.inj (show (Sum.inr (some t) : W) = Sum.inr none from h))
  let e₁ : Sym2 (Fin m ⊕ Fin n) := s(Sum.inr s, v)
  let e₂ : Sym2 (Fin m ⊕ Fin n) := s(Sum.inr s, w)
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact hvw h
    · exact hvw (h2.trans h1)
  let A : Finset (Sym2 (Fin m ⊕ Fin n)) := (N.graph.edgeFinset.erase e₁).erase e₂
  let T : Finset (Sym2 W) := {s(N0, ι (Sum.inr s)), s(N0, ι v), s(N0, ι w)}
  let E : Finset (Sym2 W) := A.image (Sym2.map ι) ∪ T
  let G : SimpleGraph W := SimpleGraph.fromEdgeSet (E : Set (Sym2 W))
  let pos' : Option (Fin n) → ℂ := fun o => o.elim z N.pos
  let att' : Fin m → W → ℂ := fun j b =>
    match b with
    | Sum.inl j' => N.att j (Sum.inl j')
    | Sum.inr (some t) => N.att j (Sum.inr t)
    | Sum.inr none => N.att j (Sum.inr s)
  let f : W → W → ℝ := fun a b => dist (Sum.elim (fun j => att' j b) pos' a) (Sum.elim (fun j => att' j a) pos' b)
  have hf : ∀ a b, f a b = f b a := fun a b => dist_comm _ _
  -- the new graph is connected
  have hT1 : G.Adj N0 (ι (Sum.inr s)) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, T], (hN0 _).symm⟩
  have hT2 : G.Adj N0 (ι v) := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, T], (hN0 _).symm⟩
  have hT3 : G.Adj N0 (ι w) := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, T], (hN0 _).symm⟩
  have hold : ∀ a b, N.graph.Adj a b → G.Reachable (ι a) (ι b) := by
    intro a b hab
    by_cases h1 : s(a, b) = e₁
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT1.reachable.symm.trans hT2.reachable
      · exact hT2.reachable.symm.trans hT1.reachable
    by_cases h2 : s(a, b) = e₂
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT1.reachable.symm.trans hT3.reachable
      · exact hT3.reachable.symm.trans hT1.reachable
    refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨?_, fun h => hab.ne (hι h)⟩)
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a, b), ?_, rfl⟩))
    exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, SimpleGraph.mem_edgeFinset.mpr hab⟩⟩
  have hwalk : ∀ a b (_ : N.graph.Walk a b), G.Reachable (ι a) (ι b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih => exact (hold _ _ h).trans ih
  have hbase : ∀ a : W, G.Reachable a (ι (Sum.inr s)) := by
    have hι' : ∀ u, G.Reachable (ι u) (ι (Sum.inr s)) := by
      intro u
      obtain ⟨p⟩ := hN.admissible.connected.preconnected u (Sum.inr s)
      exact hwalk _ _ p
    rintro (j | (_ | t))
    · exact hι' (Sum.inl j)
    · exact hT1.reachable
    · exact hι' (Sum.inr t)
  have hG : G.Connected := by
    have : Nonempty W := ⟨N0⟩
    exact ⟨fun a b => (hbase a).trans (hbase b).symm⟩
  obtain ⟨N', hN', hlen⟩ := exists_network_of_fintype (Q := Q) G hG pos' att'
    (by
      rintro (_ | t)
      · exact hz
      · exact hN.admissible.pos_mem t)
    (by
      rintro j (j' | (_ | t))
      · exact hN.admissible.att_mem j _
      · exact hN.admissible.att_mem j _
      · exact hN.admissible.att_mem j _)
  -- its length
  have hmin := hN.length_le _ N' hN'
  have hlen' : N'.length = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
    rw [hlen]
    convert half_sum_eq_sum_edges G f hf
  have hF0 : ∀ e, 0 ≤ Sym2.lift ⟨f, hf⟩ e := by
    intro e
    induction e with
    | h a b =>
      rw [Sym2.lift_mk]
      exact dist_nonneg
  have hsub : G.edgeFinset ⊆ E := by
    intro e he
    have h1 : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h1
    exact Finset.mem_coe.mp h1.1
  have himg : ∀ e, Sym2.lift ⟨f, hf⟩ (Sym2.map ι e) = N.edgeLen' e := by
    intro e
    induction e with
    | h a b => rcases a with j | t <;> rcases b with j' | t' <;> rfl
  have hold_sum : ∑ e ∈ A.image (Sym2.map ι), Sym2.lift ⟨f, hf⟩ e =
      N.length - N.edgeLen' e₁ - N.edgeLen' e₂ := by
    rw [Finset.sum_image fun a _ b _ h => Sym2.map.injective hι h]
    simp only [himg]
    rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨he₁₂.symm, SimpleGraph.mem_edgeFinset.mpr hw⟩),
      Finset.sum_erase_eq_sub (SimpleGraph.mem_edgeFinset.mpr hv), length_eq_sum_edges]
  have hv' : Sym2.lift ⟨f, hf⟩ s(N0, ι v) = dist z (N.endpt v (Sum.inr s)) := by
    rcases v with j | t <;> rfl
  have hw' : Sym2.lift ⟨f, hf⟩ s(N0, ι w) = dist z (N.endpt w (Sum.inr s)) := by
    rcases w with j | t <;> rfl
  have hs' : Sym2.lift ⟨f, hf⟩ s(N0, ι (Sum.inr s)) = dist z (N.pos s) := rfl
  have hT : ∑ e ∈ T, Sym2.lift ⟨f, hf⟩ e ≤
      dist z (N.pos s) + (dist z (N.endpt v (Sum.inr s)) + dist z (N.endpt w (Sum.inr s))) := by
    refine (sum_insert_le hF0 _ _).trans (add_le_add hs'.le ((sum_insert_le hF0 _ _).trans (add_le_add hv'.le ?_)))
    rw [Finset.sum_singleton]
    exact hw'.le
  have htotal : N'.length ≤ (N.length - N.edgeLen' e₁ - N.edgeLen' e₂) +
      (dist z (N.pos s) + (dist z (N.endpt v (Sum.inr s)) + dist z (N.endpt w (Sum.inr s)))) := by
    rw [hlen']
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hF0 e).trans ?_
    refine (sum_union_le hF0 _ _).trans ?_
    rw [hold_sum]
    exact add_le_add le_rfl hT
  have h1 : N.edgeLen' e₁ = dist (N.pos s) (N.endpt v (Sum.inr s)) := rfl
  have h2 : N.edgeLen' e₂ = dist (N.pos s) (N.endpt w (Sum.inr s)) := rfl
  rw [h1, h2] at htotal
  linarith

/-- If no point `z` near `p` makes the star shorter, the two directions enclose an angle of at least 120 degrees. -/
theorem inner_le_neg_half {p q₁ q₂ : ℂ} (hp : ‖p‖ < 1) (h1 : q₁ ≠ p) (h2 : q₂ ≠ p)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → dist p q₁ + dist p q₂ ≤ dist z p + dist z q₁ + dist z q₂) :
    inner ℝ ((1 / dist q₁ p) • (q₁ - p)) ((1 / dist q₂ p) • (q₂ - p)) ≤ -(1 / 2 : ℝ) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = dist q₁ p := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℝ, a = dist q₂ p := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := ha₁ ▸ dist_pos.mpr h1
  have ha₂0 : 0 < a₂ := ha₂ ▸ dist_pos.mpr h2
  rw [← ha₁, ← ha₂]
  obtain ⟨u₁, hu₁⟩ : ∃ u : ℂ, u = (1 / a₁) • (q₁ - p) := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u : ℂ, u = (1 / a₂) • (q₂ - p) := ⟨_, rfl⟩
  rw [← hu₁, ← hu₂]
  have hq₁ : q₁ - p = a₁ • u₁ := by rw [hu₁, smul_smul, mul_one_div_cancel ha₁0.ne', one_smul]
  have hq₂ : q₂ - p = a₂ • u₂ := by rw [hu₂, smul_smul, mul_one_div_cancel ha₂0.ne', one_smul]
  have hn₁ : ‖u₁‖ = 1 := by
    rw [hu₁, norm_smul, ← dist_eq_norm, ← ha₁, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha₁0.ne']
  have hn₂ : ‖u₂‖ = 1 := by
    rw [hu₂, norm_smul, ← dist_eq_norm, ← ha₂, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha₂0.ne']
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ u₁ u₂ := ⟨_, rfl⟩
  rw [← hc] at hcon
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ‖u₁ + u₂‖ := ⟨_, rfl⟩
  have hV2 : V ^ 2 = 2 * (1 + c) := by
    rw [hV, norm_add_sq_real, hn₁, hn₂, ← hc]
    ring
  have hV0 : 0 ≤ V := hV ▸ norm_nonneg _
  have hV1 : 1 < V := by nlinarith
  -- the distance from the moved point to one end
  have hfar : ∀ (a : ℝ) (u : ℂ), 0 < a → ‖u‖ = 1 → inner ℝ u (u₁ + u₂) = 1 + c → ∀ τ : ℝ, 0 ≤ τ → τ * V ^ 2 ≤ a →
      ‖a • u - τ • (u₁ + u₂)‖ ≤ a - τ * V ^ 2 / 2 + τ ^ 2 * V ^ 2 / (2 * a) := by
    intro a u ha hu hin τ hτ hτa
    have hrhs : 0 ≤ a - τ * V ^ 2 / 2 + τ ^ 2 * V ^ 2 / (2 * a) := by
      have : 0 ≤ τ ^ 2 * V ^ 2 / (2 * a) := by positivity
      linarith
    refine abs_le_of_sq_le_sq' ?_ hrhs |>.2
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu, ← hV, real_inner_smul_left, real_inner_smul_right, hin,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hτ]
    have hy : a * (τ ^ 2 * V ^ 2 / (2 * a)) = τ ^ 2 * V ^ 2 / 2 := by field_simp
    have hsq := sq_nonneg (τ * V ^ 2 / 2 - τ ^ 2 * V ^ 2 / (2 * a))
    nlinarith
  have hin₁ : inner ℝ u₁ (u₁ + u₂) = 1 + c := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hn₁, ← hc]
    norm_num
  have hin₂ : inner ℝ u₂ (u₁ + u₂) = 1 + c := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hn₂, real_inner_comm, ← hc]
    ring
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = V ^ 2 / (2 * a₁) + V ^ 2 / (2 * a₂) := ⟨_, rfl⟩
  have hK0 : 0 < Kc := by rw [hKc]; positivity
  have hgap : 0 < V ^ 2 - V := by nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (min ((1 - ‖p‖) / V) ((V ^ 2 - V) / (2 * Kc))) (min (a₁ / V ^ 2) (a₂ / V ^ 2)) :=
    ⟨_, rfl⟩
  have hp' : 0 < 1 - ‖p‖ := by linarith
  have hVpos : 0 < V := by linarith
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hτ1 : τ * V ≤ 1 - ‖p‖ := by
    rw [← le_div_iff₀ hVpos, hτ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ * (2 * Kc) ≤ V ^ 2 - V := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ * V ^ 2 ≤ a₁ := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hτ4 : τ * V ^ 2 ≤ a₂ := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hz : ‖p + τ • (u₁ + u₂)‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hτ0.le, ← hV]
    linarith
  have hineq := h _ hz
  have e0 : dist (p + τ • (u₁ + u₂)) p = τ * V := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0.le, ← hV]
  have e1 : dist (p + τ • (u₁ + u₂)) q₁ ≤ a₁ - τ * V ^ 2 / 2 + τ ^ 2 * V ^ 2 / (2 * a₁) := by
    rw [dist_comm, dist_eq_norm, ← sub_sub, hq₁]
    exact hfar a₁ u₁ ha₁0 hn₁ hin₁ τ hτ0.le hτ3
  have e2 : dist (p + τ • (u₁ + u₂)) q₂ ≤ a₂ - τ * V ^ 2 / 2 + τ ^ 2 * V ^ 2 / (2 * a₂) := by
    rw [dist_comm, dist_eq_norm, ← sub_sub, hq₂]
    exact hfar a₂ u₂ ha₂0 hn₂ hin₂ τ hτ0.le hτ4
  rw [e0, dist_comm p q₁, dist_comm p q₂, ← ha₁, ← ha₂] at hineq
  have e3 : τ ^ 2 * V ^ 2 / (2 * a₁) + τ ^ 2 * V ^ 2 / (2 * a₂) = τ * (τ * Kc) := by
    rw [hKc]
    ring
  have e4 : 0 ≤ τ * (V - V ^ 2 + τ * Kc) := by nlinarith
  have e5 : V - V ^ 2 + τ * Kc < 0 := by nlinarith
  nlinarith

/-- At most three directions with pairwise angles of at least 120 degrees. -/
theorem card_le_three_of_inner {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℂ) (hu : ∀ i ∈ I, ‖u i‖ = 1)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → inner ℝ (u i) (u j) ≤ -(1 / 2 : ℝ)) : I.card ≤ 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq (show 4 ≤ I.card by omega)
  have h1 : 0 ≤ inner ℝ (∑ i ∈ J, u i) (∑ j ∈ J, u j) := real_inner_self_nonneg
  rw [sum_inner] at h1
  have h2 : ∑ i ∈ J, inner ℝ (u i) (∑ j ∈ J, u j) ≤ ∑ i ∈ J, (-(1 / 2) : ℝ) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [inner_sum, ← Finset.add_sum_erase J _ hi, real_inner_self_eq_norm_sq, hu i (hJI hi)]
    have h3 : ∑ j ∈ J.erase i, inner ℝ (u i) (u j) ≤ ∑ _j ∈ J.erase i, (-(1 / 2) : ℝ) :=
      Finset.sum_le_sum fun j hj => h i (hJI hi) j (hJI (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, hJ] at h3
    norm_num at h3 ⊢
    linarith
  rw [Finset.sum_const, hJ] at h2
  have h4 : (4 : ℕ) • (-(1 / 2) : ℝ) = -2 := by norm_num
  rw [h4] at h2
  linarith

/-- A shortest network with at least one part has a neighbour at every free point. -/
theorem IsMinimal.exists_adj (hm : 1 ≤ m) (hN : N.IsMinimal Q) (s : Fin n) : ∃ w, N.graph.Adj (Sum.inr s) w := by
  obtain ⟨p⟩ := hN.admissible.connected.preconnected (Sum.inr s) (Sum.inl ⟨0, hm⟩)
  cases p with
  | cons h p => exact ⟨_, h⟩

/-- Every free point of a shortest network lies in the open disk. -/
theorem IsMinimal.norm_pos_lt_one (hm : 1 ≤ m) (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n) :
    ‖N.pos s‖ < 1 :=
  hN.norm_pos_lt_one_of_has_neighbor hdisj hQ1 s (hN.exists_adj hm s)

/-- With one part only there are no free points. -/
theorem IsMinimal.two_le_of_free (hm : 1 ≤ m) (hN : N.IsMinimal Q) (s : Fin n) : 2 ≤ m := by
  by_contra hcon
  have hm1 : m = 1 := by omega
  subst hm1
  let N₁ : Network 1 0 :=
    { graph := ⊥, pos := fun t => t.elim0, att := fun j _ => N.att j (Sum.inr s) }
  have hsing : Subsingleton (Fin 1 ⊕ Fin 0) := inferInstance
  have hadm : N₁.Admissible Q := by
    refine ⟨?_, fun t => t.elim0, fun j _ => hN.admissible.att_mem j _⟩
    have : Nonempty (Fin 1 ⊕ Fin 0) := ⟨Sum.inl 0⟩
    exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  have hlen0 : N₁.length = 0 := by
    unfold Network.length
    simp [N₁]
  have hlen : N₁.length ≤ N.length := by
    rw [hlen0, length_eq_sum_edges]
    exact Finset.sum_nonneg fun e _ => edgeLen'_nonneg N e
  have := hN.few_points 0 N₁ hadm hlen
  have := s.isLt
  omega

/-- Every free point of a shortest network has degree three. (Without parts a single free point is a shortest network.) -/
theorem IsMinimal.degree_eq_three (hm : 1 ≤ m) (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (s : Fin n) :
    (N.graph.neighborSet (Sum.inr s)).ncard = 3 := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin m ⊕ Fin n), I = Finset.univ.filter (fun w => N.graph.Adj (Sum.inr s) w) := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ I ↔ N.graph.Adj (Sum.inr s) w := by
    intro w
    rw [hI]
    simp
  have hcard : (N.graph.neighborSet (Sum.inr s)).ncard = I.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [hmem]
  have hle : I.card ≤ 3 := by
    refine card_le_three_of_inner I
      (fun w => (1 / dist (N.endpt w (Sum.inr s)) (N.pos s)) • (N.endpt w (Sum.inr s) - N.pos s)) ?_ ?_
    · intro w hw
      have hpos : 0 < dist (N.endpt w (Sum.inr s)) (N.pos s) :=
        dist_pos.mpr (free_endpt_ne hN s ((hmem w).mp hw)).symm
      rw [norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hpos.ne']
    · intro v hv w hw hvw
      exact inner_le_neg_half (hN.norm_pos_lt_one hm hdisj hQ1 s) (free_endpt_ne hN s ((hmem v).mp hv)).symm
        (free_endpt_ne hN s ((hmem w).mp hw)).symm
        fun z hz => hN.steiner_ineq ((hmem v).mp hv) ((hmem w).mp hw) hvw hz
  have hge : ¬(N.graph.neighborSet (Sum.inr s)).ncard ≤ 2 := by
    intro h2
    obtain ⟨n', N', hn', hadm, hlen⟩ :=
      minimal_remove_free_point (hN.two_le_of_free hm s) N hN.admissible hN.isTree s h2
    have := hN.few_points n' N' hadm hlen
    omega
  omega

/-- Minimality in the number of free points inherits the global bound from network reduction. -/
theorem IsMinimal.free_point_count_le_parts_sub_two
    (hN : N.IsMinimal Q) (hm : 2 ≤ m) :
    n ≤ m - 2 := by
  obtain ⟨n', N', hn', _, hadm, hlen, _, _⟩ :=
    exists_few_points hm N hN.admissible
  exact (hN.few_points n' N' hadm hlen).trans hn'

end MPSHorseshoe.Network
end
