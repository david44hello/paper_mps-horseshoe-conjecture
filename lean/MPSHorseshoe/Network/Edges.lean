/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The length of a network as a sum over its edges
-/

@[expose] public section

namespace MPSHorseshoe.Network

/-- Half the sum over all ordered pairs of neighbours is the sum over all edges. -/
theorem half_sum_eq_sum_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    (1 / 2 : ℝ) * ∑ u, ∑ v, (if G.Adj u v then f u v else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  have h1 : ∑ u, ∑ v, (if G.Adj u v then f u v else 0) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2), Sym2.lift ⟨f, hf⟩ s(p.1, p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Sym2.lift_mk]
  have h2 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2), Sym2.lift ⟨f, hf⟩ s(p.1, p.2) =
      ∑ e ∈ G.edgeFinset, ∑ p ∈ ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
        (fun p => s(p.1, p.2) = e), Sym2.lift ⟨f, hf⟩ s(p.1, p.2) := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  have h3 : ∀ e ∈ G.edgeFinset, ∑ p ∈ ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
        (fun p => s(p.1, p.2) = e), Sym2.lift ⟨f, hf⟩ s(p.1, p.2) = 2 * Sym2.lift ⟨f, hf⟩ e := by
    intro e he
    induction e with
    | h a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have hset : ((Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).filter
          (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hne : (a, b) ≠ (b, a) := fun h => hab.ne (congrArg Prod.fst h)
      rw [hset, Finset.sum_pair hne, Sym2.lift_mk, Sym2.lift_mk]
      simp only
      rw [hf b a]
      ring
  rw [h1, h2, Finset.sum_congr rfl h3, ← Finset.mul_sum]
  ring

variable {m n : ℕ}

/-- The length of an edge, as a function on unordered pairs of nodes. -/
noncomputable def edgeLen' (N : Network m n) : Sym2 (Fin m ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨N.edgeLen, N.edgeLen_comm⟩

theorem edgeLen'_mk (N : Network m n) (u v : Fin m ⊕ Fin n) : N.edgeLen' s(u, v) = N.edgeLen u v := rfl

theorem edgeLen'_nonneg (N : Network m n) (e : Sym2 (Fin m ⊕ Fin n)) : 0 ≤ N.edgeLen' e := by
  induction e with
  | h u v => exact N.edgeLen_nonneg u v

open Classical in
/-- The length of a network is the sum of the lengths of its edges. -/
theorem length_eq_sum_edges (N : Network m n) : N.length = ∑ e ∈ N.graph.edgeFinset, N.edgeLen' e := by
  unfold Network.length edgeLen'
  rw [← half_sum_eq_sum_edges]

/-- Adding one element to a finite set adds at most its value. -/
theorem sum_insert_le {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (a : ι) (s : Finset ι) :
    ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

/-- The sum over a union is at most the sum of the sums. -/
theorem sum_union_le {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (s t : Finset ι) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i _ => hf i
  linarith

end MPSHorseshoe.Network
end
