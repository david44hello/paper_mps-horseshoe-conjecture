/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MPSHorseshoe.Defs.Auxiliary

/-!
# Networks: finite trees that join `m` given sets with the help of free points

The nodes are the `m` parts (`Sum.inl j`) and `n` free points (`Sum.inr s`). An edge at a part `j` begins at a point
of the set `Q j`, which may depend on the edge. Edges are straight segments.
-/

@[expose] public section

namespace MPSHorseshoe

/-- A network on `m` parts and `n` free points. -/
structure Network (m n : ℕ) where
  graph : SimpleGraph (Fin m ⊕ Fin n)
  /-- Position of a free point. -/
  pos : Fin n → ℂ
  /-- `att j v` is the point of part `j` at which the edge from `j` to `v` begins. -/
  att : Fin m → Fin m ⊕ Fin n → ℂ

variable {m n : ℕ}

/-- The end at `u` of the edge from `u` to `v`. -/
def Network.endpt (N : Network m n) (u v : Fin m ⊕ Fin n) : ℂ :=
  match u with
  | Sum.inl j => N.att j v
  | Sum.inr s => N.pos s

/-- Length of the edge from `u` to `v`. -/
noncomputable def Network.edgeLen (N : Network m n) (u v : Fin m ⊕ Fin n) : ℝ :=
  dist (N.endpt u v) (N.endpt v u)

/-- Sum of the lengths of all edges. -/
noncomputable def Network.length (N : Network m n) : ℝ :=
  open Classical in
  (1 / 2 : ℝ) * ∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
    if N.graph.Adj u v then N.edgeLen u v else 0

/-- The network joins the sets `Q j` inside the closed unit disk. -/
structure Network.Admissible (N : Network m n) (Q : Fin m → Set ℂ) : Prop where
  connected : N.graph.Connected
  pos_mem : ∀ s, ‖N.pos s‖ ≤ 1
  att_mem : ∀ j v, N.att j v ∈ Q j

/-- A tree network of least length among all admissible networks, and with the least number of free points among
    those of least length. -/
structure Network.IsMinimal (N : Network m n) (Q : Fin m → Set ℂ) : Prop where
  admissible : N.Admissible Q
  isTree : N.graph.IsTree
  length_le : ∀ (n' : ℕ) (N' : Network m n'), N'.Admissible Q → N.length ≤ N'.length
  few_points : ∀ (n' : ℕ) (N' : Network m n'), N'.Admissible Q → N'.length ≤ N.length → n ≤ n'

end MPSHorseshoe

namespace MPSHorseshoe.Network

variable {m n : ℕ}

lemma edgeLen_comm (N : Network m n) (u v : Fin m ⊕ Fin n) : N.edgeLen u v = N.edgeLen v u :=
  dist_comm _ _

lemma edgeLen_nonneg (N : Network m n) (u v : Fin m ⊕ Fin n) : 0 ≤ N.edgeLen u v := dist_nonneg

/-- **Transfer principle.** Let `f` map the nodes of a connected graph `G` onto the nodes of `N'` in such a way that
    the images of adjacent nodes are equal or joined by a path of `N'`. Then `N'` is connected. -/
lemma connected_of_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (f : V → W) (hf : Function.Surjective f) (h : ∀ u v, G.Adj u v → H.Reachable (f u) (f v)) :
    H.Connected := by
  have hreach : ∀ {u v : V}, G.Reachable u v → H.Reachable (f u) (f v) := by
    intro u v huv
    obtain ⟨p⟩ := huv
    induction p with
    | nil =>
        exact ⟨SimpleGraph.Walk.nil⟩
    | @cons u v w huv p ih =>
        exact (h u v huv).trans ih
  letI : Nonempty W := by
    obtain ⟨u⟩ := hG.nonempty
    exact ⟨f u⟩
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨v, rfl⟩ := hf y
  exact hreach (hG.preconnected u v)

/-- A network can be thinned out to a tree network that is not longer. -/
theorem exists_tree (N : Network m n) {Q : Fin m → Set ℂ} (hN : N.Admissible Q) :
    ∃ N' : Network m n, N'.Admissible Q ∧ N'.graph.IsTree ∧ N'.graph ≤ N.graph ∧ N'.pos = N.pos ∧
      N'.att = N.att ∧ N'.length ≤ N.length := by
  classical
  obtain ⟨T, h₁, h₂⟩ := hN.connected.exists_isTree_le
  have hT : T.IsTree := by assumption
  have hle : T ≤ N.graph := by assumption
  let N' : Network m n := { N with graph := T }
  refine ⟨N', ?_, hT, hle, rfl, rfl, ?_⟩
  · exact ⟨hT.connected, hN.pos_mem, hN.att_mem⟩
  · unfold Network.length
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    change (if T.Adj u v then N.edgeLen u v else 0) ≤
      (if N.graph.Adj u v then N.edgeLen u v else 0)
    by_cases ht : T.Adj u v
    · simp [ht, hle ht]
    · simp only [ht, ite_false]
      split
      · exact edgeLen_nonneg N u v
      · exact le_rfl

/-- A network whose edges are given by any finite type of nodes can be renumbered. `V` are the free points. -/
theorem exists_network_of_fintype {V : Type*} [Fintype V] {Q : Fin m → Set ℂ}
    (G : SimpleGraph (Fin m ⊕ V)) (hG : G.Connected) (pos : V → ℂ) (att : Fin m → Fin m ⊕ V → ℂ)
    (hpos : ∀ s, ‖pos s‖ ≤ 1) (hatt : ∀ j v, att j v ∈ Q j) :
    ∃ N : Network m (Fintype.card V), N.Admissible Q ∧ N.length = open Classical in
      (1 / 2 : ℝ) * ∑ u : Fin m ⊕ V, ∑ v : Fin m ⊕ V, if G.Adj u v then
        dist (Sum.elim (fun j => att j v) pos u) (Sum.elim (fun j => att j u) pos v) else 0 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : (Fin m ⊕ V) ≃ (Fin m ⊕ Fin (Fintype.card V)) :=
    Equiv.sumCongr (Equiv.refl (Fin m)) eV
  let N : Network m (Fintype.card V) :=
    { graph := G.comap e.symm
      pos := fun s => pos (eV.symm s)
      att := fun j v => att j (e.symm v) }
  have hN : N.Admissible Q := by
    refine ⟨?_, ?_, ?_⟩
    · refine connected_of_map hG e e.surjective ?_
      intro u v huv
      have hadj : N.graph.Adj (e u) (e v) := by
        change G.Adj (e.symm (e u)) (e.symm (e v))
        simpa only [Equiv.symm_apply_apply] using huv
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
    · intro s
      exact hpos (eV.symm s)
    · intro j v
      exact hatt j (e.symm v)
  refine ⟨N, hN, ?_⟩
  have hend (u v : Fin m ⊕ Fin (Fintype.card V)) :
      N.endpt u v =
        Sum.elim (fun j => att j (e.symm v)) pos (e.symm u) := by
    cases u <;> rfl
  unfold Network.length
  apply congrArg (fun t : ℝ => (1 / 2 : ℝ) * t)
  apply Fintype.sum_equiv e.symm
  intro u
  apply Fintype.sum_equiv e.symm
  intro v
  change (if G.Adj (e.symm u) (e.symm v) then
      dist (N.endpt u v) (N.endpt v u) else 0) = _
  rw [hend u v, hend v u]

end MPSHorseshoe.Network
end
