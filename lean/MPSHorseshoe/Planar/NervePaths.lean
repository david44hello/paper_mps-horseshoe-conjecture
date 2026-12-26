/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Planar.Nerve
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Two crossing paths of pieces, or a pairing without crossing

The combinatorial part of Lemma B.7. Four points `a, b, p, q` of a connected set are given. Either a tree of pieces
separates `{a, p}` from `{b, q}` or `{a, b}` from `{p, q}`, or there are two paths of pieces, from `a` to `q` and from `b`
to `p`, without a common piece.
-/

@[expose] public section

namespace MPSHorseshoe.Planar

section

variable {α ι : Type*} {d : α → α → ℝ} {K : Set α} {U : ι → Set α} {w : ι → ℝ}

/-- Every point near a path of pieces from `b` to `p` can take the place of `q` in a pairing without crossing. -/
theorem exists_pairing_new_end [Fintype ι] (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z) (hUK : ∀ i, U i ⊆ K) (hne : ∀ i, (U i).Nonempty)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i, w i ≤ δ) (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    (hG : (nerveGraph U).Connected) {a b p : α} {ia ib ip : ι} (ha : a ∈ U ia) (hb : b ∈ U ib) (hp : p ∈ U ip)
    (B : (nerveGraph U).Walk ib ip) (hB : B.support.Nodup) {v : ι} (hv : v ∈ B.support) {W : α} (hW : W ∈ U v) :
    ∃ Y ∈ K, ∃ X ∈ K,
      (d a Y + d Y p + d Y X + d b X + d X W ≤ (∑ i, w i) + 4 * δ) ∨
      (d a Y + d b Y + d Y X + d X p + d X W ≤ (∑ i, w i) + 4 * δ) := by
  classical
  obtain ⟨r⟩ := hG.preconnected ia ip
  let C : (nerveGraph U).Walk ia ip := (r.toPath : (nerveGraph U).Walk ia ip)
  have hC : C.support.Nodup := (SimpleGraph.Walk.isPath_def C).mp r.toPath.property
  obtain ⟨x, hx, S, hS, -, hfirst⟩ :=
    walk_first_hit (S := {v | v ∈ B.support}) C hC (walk_end_mem_support B)
  have hsum := list_pair_sum_le_total_add w hw B.support S.support hB hS (walk_end_mem_support S) hfirst
  obtain ⟨X, hX⟩ := hne x
  have haX : d a X ≤ (S.support.map w).sum := nerveGraph_walk_distance_le_sum htri hUK hdiam S a ha X hX
  have hwx := hδ x
  have hwv := hδ v
  have hwx0 := hw x
  rcases nerveGraph_walk_two_split_distance_le_sum hsymm htri hUK hdiam B x hx v hv b hb p hp X hX W hW with h | h
  · refine ⟨X, hUK x hX, W, hUK v hW, Or.inl ?_⟩
    rw [hself W, hsymm X p, hsymm X W]
    linarith
  · refine ⟨X, hUK x hX, W, hUK v hW, Or.inr ?_⟩
    rw [hself W, hsymm W p]
    linarith

/-- Pairing 1, pairing 2, or two paths of pieces from `a` to `q` and from `b` to `p` without a common piece. -/
theorem exists_pairing_or_paths [Fintype ι] (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z) (hUK : ∀ i, U i ⊆ K) (hne : ∀ i, (U i).Nonempty)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i, w i ≤ δ) (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    (hG : (nerveGraph U).Connected) {a b p q : α} {ia ib ip iq : ι} (ha : a ∈ U ia) (hb : b ∈ U ib)
    (hp : p ∈ U ip) (hq : q ∈ U iq) :
    (∃ Y ∈ K, ∃ X ∈ K,
      (d a Y + d Y p + d Y X + d b X + d X q ≤ (∑ i, w i) + 4 * δ) ∨
      (d a Y + d b Y + d Y X + d X p + d X q ≤ (∑ i, w i) + 4 * δ)) ∨
    ∃ (A : (nerveGraph U).Walk ia iq) (B : (nerveGraph U).Walk ib ip), A.support.Nodup ∧ B.support.Nodup ∧
      ∀ v ∈ A.support, v ∉ B.support := by
  classical
  obtain ⟨rb⟩ := hG.preconnected ib ip
  let B : (nerveGraph U).Walk ib ip := (rb.toPath : (nerveGraph U).Walk ib ip)
  have hB : B.support.Nodup := (SimpleGraph.Walk.isPath_def B).mp rb.toPath.property
  obtain ⟨ra⟩ := hG.preconnected ia ip
  let C : (nerveGraph U).Walk ia ip := (ra.toPath : (nerveGraph U).Walk ia ip)
  have hC : C.support.Nodup := (SimpleGraph.Walk.isPath_def C).mp ra.toPath.property
  obtain ⟨x, hx, S, hS, -, hfirst⟩ :=
    walk_first_hit (S := {v | v ∈ B.support}) C hC (walk_end_mem_support B)
  obtain ⟨rq⟩ := hG.preconnected iq ip
  let D : (nerveGraph U).Walk iq ip := (rq.toPath : (nerveGraph U).Walk iq ip)
  have hD : D.support.Nodup := (SimpleGraph.Walk.isPath_def D).mp rq.toPath.property
  obtain ⟨y, hy, R, hR, -, hsecond⟩ :=
    walk_first_hit (S := {v | v ∈ B.support ∨ v ∈ S.support}) D hD (Or.inl (walk_end_mem_support B))
  by_cases hyB : y ∈ B.support
  · left
    have hsum := list_triple_sum_le_total_add w hw B.support S.support R.support hB hS hR
      (walk_end_mem_support S) (walk_end_mem_support R) hfirst hsecond
    obtain ⟨X, hX⟩ := hne x
    obtain ⟨Y, hY⟩ := hne y
    have haX : d a X ≤ (S.support.map w).sum := nerveGraph_walk_distance_le_sum htri hUK hdiam S a ha X hX
    have hqY : d q Y ≤ (R.support.map w).sum := nerveGraph_walk_distance_le_sum htri hUK hdiam R q hq Y hY
    have hwx := hδ x
    have hwy := hδ y
    rcases nerveGraph_walk_two_split_distance_le_sum hsymm htri hUK hdiam B x hx y hyB b hb p hp X hX Y hY with h | h
    · refine ⟨X, hUK x hX, Y, hUK y hY, Or.inl ?_⟩
      rw [hsymm X p, hsymm X Y, hsymm Y q]
      linarith
    · refine ⟨X, hUK x hX, Y, hUK y hY, Or.inr ?_⟩
      rw [hsymm Y p, hsymm Y q]
      linarith
  · right
    have hyS : y ∈ S.support := hy.resolve_left hyB
    have hxy : x ≠ y := fun h => hyB (h ▸ hx)
    refine ⟨((S.takeUntil y hyS).append R.reverse).bypass, B, ?_, hB, ?_⟩
    · exact (SimpleGraph.Walk.isPath_def _).mp (SimpleGraph.Walk.bypass_isPath _)
    · intro v hv hvB
      have hv' := SimpleGraph.Walk.support_bypass_subset_support _ hv
      rw [SimpleGraph.Walk.mem_support_append_iff] at hv'
      rcases hv' with h | h
      · have hvS : v ∈ S.support := SimpleGraph.Walk.support_takeUntil_subset_support S hyS h
        have hvx : v = x := hfirst v hvS hvB
        subst hvx
        exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil ((SimpleGraph.Walk.isPath_def S).mpr hS) hyS hxy h
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
        have hvy : v = y := hsecond v h (Or.inl hvB)
        exact hyB (hvy ▸ hvB)

/-- Points near two paths without a common piece. -/
theorem sum_dist_le_of_disjoint_paths [Fintype ι] (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z) (hUK : ∀ i, U i ⊆ K)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i, w i ≤ δ) (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    {a b p q : α} {ia ib ip iq : ι} (ha : a ∈ U ia) (hb : b ∈ U ib) (hp : p ∈ U ip) (hq : q ∈ U iq)
    (A : (nerveGraph U).Walk ia iq) (B : (nerveGraph U).Walk ib ip) (hA : A.support.Nodup) (hB : B.support.Nodup)
    (hAB : ∀ v ∈ A.support, v ∉ B.support) {u v : ι} (hu : u ∈ A.support) (hv : v ∈ B.support)
    {W W' : α} (hW : W ∈ U u) (hW' : W' ∈ U v) :
    d a W + d q W + d b W' + d p W' ≤ (∑ i, w i) + 2 * δ := by
  classical
  have h1 := nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam A u hu a ha q hq W hW
  have h2 := nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam B v hv b hb p hp W' hW'
  have hdisj : Disjoint A.support.toFinset B.support.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hAB x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  have h3 : (A.support.map w).sum + (B.support.map w).sum ≤ ∑ i, w i := by
    rw [list_map_sum_eq_finset_sum w _ hA, list_map_sum_eq_finset_sum w _ hB, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hw i
  have h4 := hδ u
  have h5 := hδ v
  linarith

/-- The union of connected sets that contain the pieces of a path is connected. -/
theorem isConnected_walk_iUnion [TopologicalSpace α] {V : ι → Set α} (hV : ∀ i, IsConnected (V i))
    (hUV : ∀ i, U i ⊆ V i) {i j : ι} (p : (nerveGraph U).Walk i j) : IsConnected (⋃ v ∈ p.support, V v) := by
  induction p with
  | nil => simpa using hV _
  | @cons i j k h p ih =>
      have hset : (⋃ v ∈ (SimpleGraph.Walk.cons h p).support, V v) = V i ∪ ⋃ v ∈ p.support, V v := by
        ext z
        simp [SimpleGraph.Walk.support_cons]
      rw [hset]
      obtain ⟨z, hzi, hzj⟩ := h.2
      exact IsConnected.union ⟨z, hUV i hzi, Set.mem_iUnion₂.mpr ⟨j, p.start_mem_support, hUV j hzj⟩⟩ (hV i) ih

end

end MPSHorseshoe.Planar
end
