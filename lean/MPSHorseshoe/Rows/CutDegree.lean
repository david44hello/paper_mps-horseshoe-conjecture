/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Local

/-!
# A boundary vertex of a shortest straight tree has at most two incident edges

The competitors are finite connected networks in the plane containing all the terminals.
For two edges at a vertex we insert one junction, leaving every other edge alone.
-/

@[expose] public section

namespace MPSHorseshoe.Rows
open Network

variable {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hshort : ∀ (V : Type) [Fintype V] (E : Finset (Sym2 V)) (z : V → ℂ),
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Connected →
      (∀ i, unitPt (S.angle i) ∈ Set.range z) →
      T.length ≤ ∑ e ∈ E, Sym2.lift ⟨fun x y => dist (z x) (z y), fun _ _ => dist_comm _ _⟩ e)

include hshort

private theorem junction {p v w : Fin (k + T.nSteiner)}
    (hv : T.graph.Adj p v) (hw : T.graph.Adj p w) (hne : v ≠ w) (z : ℂ) :
    dist (T.pos p) (T.pos v) + dist (T.pos p) (T.pos w) ≤
      dist z (T.pos p) + dist z (T.pos v) + dist z (T.pos w) := by
  classical
  let V := Fin (k + T.nSteiner)
  let edge₁ := s(p, v)
  let edge₂ := s(p, w)
  have hedges : edge₂ ≠ edge₁ := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hne h.symm
    · exact hv.ne h
  let rest := (T.graph.edgeFinset.erase edge₁).erase edge₂
  let star : Finset (Sym2 (Option V)) := {s(none, some p), s(none, some v), s(none, some w)}
  let E := rest.image (Sym2.map some) ∪ star
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Option V)))
  have hp : G.Adj none (some p) := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, star], by simp⟩
  have hv' : G.Adj none (some v) := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, star], by simp⟩
  have hw' : G.Adj none (some w) := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by simp [E, star], by simp⟩
  have step : ∀ a b, T.graph.Adj a b → G.Reachable (some a) (some b) := by
    intro a b hab
    by_cases h : s(a, b) = edge₁
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.reachable.symm.trans hv'.reachable
      · exact hv'.reachable.symm.trans hp.reachable
    by_cases h' : s(a, b) = edge₂
    · rcases Sym2.eq_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.reachable.symm.trans hw'.reachable
      · exact hw'.reachable.symm.trans hp.reachable
    refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨?_, fun he => hab.ne (Option.some.inj he)⟩)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a, b), Finset.mem_erase.mpr
      ⟨h', Finset.mem_erase.mpr ⟨h, SimpleGraph.mem_edgeFinset.mpr hab⟩⟩, rfl⟩)
  have walk : ∀ a b, T.graph.Walk a b → G.Reachable (some a) (some b) := by
    intro a b path
    induction path with
    | nil => exact .refl _
    | cons h _ ih => exact (step _ _ h).trans ih
  have reach : ∀ x, G.Reachable x (some p) := by
    rintro (_ | a)
    · exact hp.reachable
    · exact walk _ _ (T.isTree.connected.preconnected a p).some
  let f : Option V → ℂ := fun x => x.elim z T.pos
  have hmin := hshort (Option V) E f ⟨fun x y => (reach x).trans (reach y).symm⟩
    (fun i => ⟨some ⟨i.val, Nat.lt_add_right _ i.isLt⟩, T.pos_terminal i⟩)
  let cost := Sym2.lift ⟨fun x y => dist (f x) (f y), fun _ _ => dist_comm _ _⟩
  let old := Sym2.lift ⟨fun x y => dist (T.pos x) (T.pos y), fun _ _ => dist_comm _ _⟩
  have pos : ∀ e, 0 ≤ cost e := by
    intro e
    induction e with | h a b => exact (dist_nonneg : 0 ≤ dist (f a) (f b))
  have rem : ∑ e ∈ rest.image (Sym2.map some), cost e = T.length - old edge₁ - old edge₂ := by
    rw [Finset.sum_image fun _ _ _ _ he => Sym2.map.injective (Option.some_injective _) he]
    have heq : ∀ e, cost (Sym2.map some e) = old e := by
      intro e
      induction e with | h a b => rfl
    have total : T.length = ∑ e ∈ T.graph.edgeFinset, old e := by
      unfold CircleSteinerTree.length
      convert half_sum_eq_sum_edges T.graph (fun x y => dist (T.pos x) (T.pos y)) (fun _ _ => dist_comm _ _)
    simp only [heq, rest, total]
    rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hedges, SimpleGraph.mem_edgeFinset.mpr hw⟩),
        Finset.sum_erase_eq_sub (SimpleGraph.mem_edgeFinset.mpr hv)]
  have extra : ∑ e ∈ star, cost e ≤
      dist z (T.pos p) + (dist z (T.pos v) + dist z (T.pos w)) := by
    refine (sum_insert_le pos _ _).trans (add_le_add le_rfl ((sum_insert_le pos _ _).trans (add_le_add le_rfl ?_)))
    rw [Finset.sum_singleton]
    exact le_rfl
  have bound := hmin.trans ((sum_union_le pos _ _).trans (add_le_add rem.le extra))
  change T.length ≤ T.length - dist (T.pos p) (T.pos v) - dist (T.pos p) (T.pos w) +
    (dist z (T.pos p) + (dist z (T.pos v) + dist z (T.pos w))) at bound
  linarith

/-- Each incident direction points strictly into the supporting half-plane. Three such
directions with pairwise inner products at most −1/2 would sum to zero. -/
theorem boundary_degree_le_two (p : Fin (k + T.nSteiner)) (hp : ‖T.pos p‖ = 1)
    (hne : ∀ v, T.graph.Adj p v → T.pos v ≠ T.pos p) : T.deg p ≤ 2 := by
  classical
  let I := Finset.univ.filter (fun v => T.graph.Adj p v)
  let u := fun v => (1 / dist (T.pos v) (T.pos p)) • (T.pos v - T.pos p)
  have ne (v) (hv : v ∈ I) := hne v (Finset.mem_filter.mp hv).2
  have unit (v) (hv : v ∈ I) : ‖u v‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity),
      one_div_mul_cancel (dist_ne_zero.mpr (ne v hv))]
  have inward (v) (hv : v ∈ I) : inner ℝ (u v) (T.pos p) < 0 := by
    have ht := norm_sub_sq_real (T.pos v) (T.pos p)
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne v hv)))
    have hle := T.pos_in_disk v
    dsimp only [u]
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (dist_pos.mpr (ne v hv)))
      (by nlinarith [norm_nonneg (T.pos v)])
  have angle (v) (hv : v ∈ I) (w) (hw : w ∈ I) (hvw : v ≠ w) :
      inner ℝ (u v) (u w) ≤ -(1 / 2 : ℝ) := by
    have ha := inner_le_neg_half (p := 0) (q₁ := T.pos v - T.pos p) (q₂ := T.pos w - T.pos p)
      (by simp) (sub_ne_zero.mpr (ne v hv)) (sub_ne_zero.mpr (ne w hw)) (fun z _ => by
        have h := junction T hshort (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 hvw (z + T.pos p)
        rw [← dist_add_right _ _ (T.pos p), ← dist_add_right 0 (T.pos w - T.pos p) (T.pos p),
          ← dist_add_right z 0 (T.pos p), ← dist_add_right z (T.pos v - T.pos p) (T.pos p),
          ← dist_add_right z (T.pos w - T.pos p) (T.pos p)]
        simpa using h)
    simpa only [sub_zero, dist_zero_right, ← dist_eq_norm, u] using ha
  suffices I.card ≤ 2 by
    unfold CircleSteinerTree.deg
    convert this
  by_contra! h
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
  have hn : ∑ i ∈ J, u i ≠ 0 := by
    intro he
    have hl : inner ℝ (∑ i ∈ J, u i) (T.pos p) < 0 := by
      rw [sum_inner]
      exact Finset.sum_neg (fun i hi => inward i (hJI hi)) (Finset.card_pos.mp (by omega))
    simp [he] at hl
  have hpos : 0 < inner ℝ (∑ i ∈ J, u i) (∑ i ∈ J, u i) := real_inner_self_pos.mpr hn
  rw [sum_inner] at hpos
  refine (not_le_of_gt hpos) (Finset.sum_nonpos fun i hi => ?_)
  rw [inner_sum, ← Finset.add_sum_erase J _ hi, real_inner_self_eq_norm_sq, unit i (hJI hi)]
  have hsum : ∑ j ∈ J.erase i, inner ℝ (u i) (u j) ≤ ∑ _j ∈ J.erase i, (-(1 / 2) : ℝ) :=
    Finset.sum_le_sum fun j hj => angle i (hJI hi) j (hJI (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
  rw [Finset.sum_const, Finset.card_erase_of_mem hi, hJ] at hsum
  norm_num at hsum ⊢
  linarith

end MPSHorseshoe.Rows
end
