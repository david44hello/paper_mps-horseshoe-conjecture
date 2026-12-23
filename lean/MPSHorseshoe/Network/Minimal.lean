/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Defs
public import Mathlib

/-!
# Existence of a shortest network
-/

@[expose] public section

namespace MPSHorseshoe.Network

/-- A connected finite graph has a spanning tree. -/
private theorem minimal_spanningTree {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ T : SimpleGraph V, T.Connected ∧ T.IsTree ∧ T ≤ G := by
  obtain ⟨T, hle, htree⟩ := hG.exists_isTree_le
  exact ⟨T, htree.connected, htree, hle⟩

/-- Passing to a spanning tree preserves admissibility and cannot increase length. -/
private theorem minimal_tree_reduction {m n : ℕ} {Q : Fin m → Set ℂ}
    (N : Network m n) (hN : N.Admissible Q) :
    ∃ N' : Network m n,
      N'.Admissible Q ∧ N'.graph.IsTree ∧ N'.length ≤ N.length := by
  classical
  obtain ⟨G, hconnected, htree, hle⟩ := minimal_spanningTree N.graph hN.connected
  let N' : Network m n := { N with graph := G }
  refine ⟨N', ⟨hconnected, hN.pos_mem, hN.att_mem⟩, htree, ?_⟩
  change
    (1 / 2 : ℝ) *
        (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
          if G.Adj u v then N.edgeLen u v else 0) ≤
      (1 / 2 : ℝ) *
        (∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
          if N.graph.Adj u v then N.edgeLen u v else 0)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum (fun u _ => ?_)
  refine Finset.sum_le_sum (fun v _ => ?_)
  by_cases huv : G.Adj u v
  · simp only [huv, hle huv, ite_true, le_refl]
  · simp only [huv, ite_false]
    split_ifs
    · unfold Network.edgeLen
      exact dist_nonneg
    · exact le_rfl

/-- Inclusion of the nodes remaining after deleting one free point. -/
private def minimalVertexInclusion {m n : ℕ} (s : Fin n) :
    Fin m ⊕ {t : Fin n // t ≠ s} → Fin m ⊕ Fin n
  | Sum.inl j => Sum.inl j
  | Sum.inr t => Sum.inr t.val

/-- Suppress a free point by joining its distinct neighbours and retaining old edges. -/
private def minimalSuppressedGraph {m n : ℕ} (N : Network m n) (s : Fin n) :
    SimpleGraph (Fin m ⊕ {t : Fin n // t ≠ s}) where
  Adj a b := a ≠ b ∧
    (N.graph.Adj (minimalVertexInclusion s a) (minimalVertexInclusion s b) ∨
      (N.graph.Adj (minimalVertexInclusion s a) (Sum.inr s) ∧
        N.graph.Adj (Sum.inr s) (minimalVertexInclusion s b)))
  symm := by
    constructor
    intro a b hab
    refine ⟨Ne.symm hab.1, ?_⟩
    rcases hab.2 with h | ⟨ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hb.symm, ha.symm⟩
  loopless := by
    constructor
    intro a ha
    exact ha.1 rfl

/-- Old edges keep their attachments; shortcut edges use the attachment toward the
suppressed free point. -/
private noncomputable def minimalSuppressedAtt {m n : ℕ}
    (N : Network m n) (s : Fin n) :
    Fin m → Fin m ⊕ {t : Fin n // t ≠ s} → ℂ :=
  open Classical in
  fun j v =>
    if N.graph.Adj (Sum.inl j) (minimalVertexInclusion s v) then
      N.att j (minimalVertexInclusion s v)
    else
      N.att j (Sum.inr s)

/-- Collapsing the suppressed point to one of its neighbours proves connectivity. -/
private theorem minimal_suppression_connected {m n : ℕ}
    (N : Network m n) (s : Fin n) (hconn : N.graph.Connected)
    (u : Fin m ⊕ {t : Fin n // t ≠ s})
    (hu : N.graph.Adj (Sum.inr s) (minimalVertexInclusion s u)) :
    (minimalSuppressedGraph N s).Connected := by
  classical
  let W := Fin m ⊕ {t : Fin n // t ≠ s}
  let e : W → Fin m ⊕ Fin n := minimalVertexInclusion s
  let f : Fin m ⊕ Fin n → W := fun v =>
    match v with
    | Sum.inl j => Sum.inl j
    | Sum.inr t => if h : t = s then u else Sum.inr ⟨t, h⟩
  have hfs : f (Sum.inr s) = u := by
    simp [f]
  have hfe (v : W) : f (e v) = v := by
    cases v with
    | inl j => rfl
    | inr t =>
        simp [f, e, minimalVertexInclusion, t.property]
  have hef (v : Fin m ⊕ Fin n) (hv : v ≠ Sum.inr s) :
      e (f v) = v := by
    cases v with
    | inl j => rfl
    | inr t =>
        have ht : t ≠ s := by
          intro h
          apply hv
          exact congrArg Sum.inr h
        simp [f, e, minimalVertexInclusion, ht]
  refine connected_of_map hconn f (fun v => ⟨e v, hfe v⟩) ?_
  intro a b hab
  by_cases hf : f a = f b
  · rw [hf]
  · have hadj : (minimalSuppressedGraph N s).Adj (f a) (f b) := by
      change f a ≠ f b ∧
        (N.graph.Adj (e (f a)) (e (f b)) ∨
          (N.graph.Adj (e (f a)) (Sum.inr s) ∧
            N.graph.Adj (Sum.inr s) (e (f b))))
      refine ⟨hf, ?_⟩
      by_cases ha : a = Sum.inr s
      · subst a
        have hb : b ≠ Sum.inr s := by
          intro hb
          subst b
          exact N.graph.loopless.irrefl _ hab
        right
        rw [hfs, hef b hb]
        exact ⟨hu.symm, hab⟩
      · by_cases hb : b = Sum.inr s
        · subst b
          right
          rw [hef a ha, hfs]
          exact ⟨hab, hu⟩
        · left
          simpa only [hef a ha, hef b hb] using hab
    first
    | exact hadj.reachable
    | exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
    | exact Relation.ReflTransGen.single hadj

/-- The inclusion after deletion is injective. -/
private theorem minimalVertexInclusion_injective {m n : ℕ} (s : Fin n) :
    Function.Injective (minimalVertexInclusion (m := m) s) := by
  intro a b hab
  cases a <;> cases b <;>
    simp_all [minimalVertexInclusion, Subtype.ext_iff]

/-- The deleted vertex is not in the image of the inclusion. -/
private theorem minimalVertexInclusion_ne {m n : ℕ} (s : Fin n)
    (u : Fin m ⊕ {t : Fin n // t ≠ s}) :
    minimalVertexInclusion s u ≠ Sum.inr s := by
  cases u with
  | inl j => simp [minimalVertexInclusion]
  | inr t =>
      intro h
      exact t.property (Sum.inr.inj h)

/-- Separate a finite vertex sum into the deleted vertex and all remaining vertices. -/
private theorem minimal_sum_delete {m n : ℕ} (s : Fin n)
    (f : Fin m ⊕ Fin n → ℝ) :
    (∑ v : Fin m ⊕ Fin n, f v) =
      f (Sum.inr s) +
        ∑ w : Fin m ⊕ {t : Fin n // t ≠ s},
          f (minimalVertexInclusion s w) := by
  classical
  have hsum :
      (∑ w : Fin m ⊕ {t : Fin n // t ≠ s},
        f (minimalVertexInclusion s w)) =
      ∑ v ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)).erase (Sum.inr s), f v := by
    refine Finset.sum_bij (fun w _ => minimalVertexInclusion s w) ?_ ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_erase.mpr
        ⟨minimalVertexInclusion_ne s w, Finset.mem_univ _⟩
    · intro a ha b hb hab
      exact minimalVertexInclusion_injective s hab
    · intro v hv
      have hvne : v ≠ Sum.inr s := (Finset.mem_erase.mp hv).1
      cases v with
      | inl j =>
          exact ⟨Sum.inl j, Finset.mem_univ _, rfl⟩
      | inr t =>
          have ht : t ≠ s := by
            intro h
            exact hvne (congrArg Sum.inr h)
          exact ⟨Sum.inr ⟨t, ht⟩, Finset.mem_univ _, rfl⟩
    · intro w hw
      rfl
  have h := Finset.sum_erase_add
    (Finset.univ : Finset (Fin m ⊕ Fin n)) f (Finset.mem_univ (Sum.inr s))
  rw [← hsum] at h
  linarith

/-- With at most two marked vertices, each marked vertex pays for at most one shortcut. -/
private theorem minimal_shortcut_charge_bound {W : Type*} [Fintype W]
    (p : W → Prop) (c : W → ℝ) (hc : ∀ u, 0 ≤ c u)
    (hthree : ∀ u v w, p u → p v → p w → u ≠ v → u ≠ w → v = w) :
    (open Classical in
      (∑ u : W, ∑ v : W,
        if u ≠ v ∧ p u ∧ p v then c u + c v else 0) ≤
        2 * ∑ u : W, if p u then c u else 0) := by
  classical
  let a : W → W → ℝ := fun u v =>
    if u ≠ v ∧ p u ∧ p v then c u else 0
  have hrow (u : W) :
      (∑ v : W, a u v) ≤ if p u then c u else 0 := by
    by_cases hu : p u
    · simp only [hu, ite_true]
      by_cases hex : ∃ v, u ≠ v ∧ p v
      · obtain ⟨v, huv, hv⟩ := hex
        have hsum : (∑ w : W, a u w) = a u v := by
          refine Finset.sum_eq_single v ?_ ?_
          · intro w hw hwv
            have hn : ¬ (u ≠ w ∧ p u ∧ p w) := by
              intro h
              exact hwv (hthree u v w hu hv h.2.2 huv h.1).symm
            simp only [a, hn, ite_false]
          · intro hvnot
            exact (hvnot (Finset.mem_univ v)).elim
        rw [hsum]
        have hcond : u ≠ v ∧ p u ∧ p v := ⟨huv, hu, hv⟩
        simpa [a, huv, hu, hv] using (le_rfl : c u ≤ c u)
      · have hz (v : W) : a u v = 0 := by
          have hn : ¬ (u ≠ v ∧ p u ∧ p v) := by
            intro h
            exact hex ⟨v, h.1, h.2.2⟩
          simp only [a, hn, ite_false]
        simpa only [hz, Finset.sum_const_zero] using hc u
    · simp [a, hu]
  have hsplit (u v : W) :
      (if u ≠ v ∧ p u ∧ p v then c u + c v else 0) =
        a u v + a v u := by
    by_cases h : u ≠ v ∧ p u ∧ p v
    · have h' : v ≠ u ∧ p v ∧ p u :=
        ⟨Ne.symm h.1, h.2.2, h.2.1⟩
      simp [a, h.1, h.2.1, h.2.2, h'.1]
    · have h' : ¬ (v ≠ u ∧ p v ∧ p u) := by
        intro hv
        exact h ⟨Ne.symm hv.1, hv.2.2, hv.2.1⟩
      simp only [a, h, h', ite_false, zero_add]
  calc
    (∑ u : W, ∑ v : W,
        if u ≠ v ∧ p u ∧ p v then c u + c v else 0) =
        (∑ u : W, ∑ v : W, a u v) +
          (∑ u : W, ∑ v : W, a v u) := by
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ u : W, ∑ v : W, a u v) := by
      have hcomm :
          (∑ u : W, ∑ v : W, a v u) =
            ∑ u : W, ∑ v : W, a u v := Finset.sum_comm
      rw [hcomm]
      ring
    _ ≤ 2 * ∑ u : W, if p u then c u else 0 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun u _ => hrow u)) (by norm_num)

/-- The weighted double sum cannot increase when a vertex with at most two
neighbours is suppressed. The only possible new undirected edge is bounded by
the two old incident edge lengths using the triangle inequality. -/
private theorem minimal_suppression_length {m n : ℕ}
    (N : Network m n) (s : Fin n)
    (hs : (N.graph.neighborSet (Sum.inr s)).ncard ≤ 2) :
    (open Classical in
      (1 / 2 : ℝ) *
        ∑ u : Fin m ⊕ {t : Fin n // t ≠ s},
          ∑ v : Fin m ⊕ {t : Fin n // t ≠ s},
            if (minimalSuppressedGraph N s).Adj u v then
              dist
                (Sum.elim (fun j => minimalSuppressedAtt N s j v)
                  (fun t : {t : Fin n // t ≠ s} => N.pos t.val) u)
                (Sum.elim (fun j => minimalSuppressedAtt N s j u)
                  (fun t : {t : Fin n // t ≠ s} => N.pos t.val) v)
            else 0) ≤ N.length := by
  classical
  let V := Fin m ⊕ Fin n
  let W := Fin m ⊕ {t : Fin n // t ≠ s}
  let e : W → V := minimalVertexInclusion s
  let z : V := Sum.inr s
  let p : W → Prop := fun u => N.graph.Adj (e u) z
  let c : W → ℝ := fun u => N.edgeLen (e u) z
  let B : V → V → ℝ := fun u v =>
    if N.graph.Adj u v then N.edgeLen u v else 0
  let ep : W → W → ℂ := fun u v =>
    Sum.elim (fun j => minimalSuppressedAtt N s j v)
      (fun t : {t : Fin n // t ≠ s} => N.pos t.val) u
  let f : W → W → ℝ := fun u v =>
    if (minimalSuppressedGraph N s).Adj u v then
      dist (ep u v) (ep v u)
    else 0
  have hinj : Function.Injective e :=
    minimalVertexInclusion_injective s
  have hc (u : W) : 0 ≤ c u :=
    edgeLen_nonneg N (e u) z
  have hBnonneg (u v : V) : 0 ≤ B u v := by
    dsimp [B]
    split_ifs
    · exact edgeLen_nonneg N u v
    · exact le_rfl
  have hBsymm (u v : V) : B u v = B v u := by
    by_cases h : N.graph.Adj u v
    · simp only [B, h, h.symm, ite_true, edgeLen_comm N u v]
    · have h' : ¬ N.graph.Adj v u := fun hvu => h hvu.symm
      simp only [B, h, h', ite_false]
  have hBss : B z z = 0 := by
    have hnot : ¬ N.graph.Adj z z := fun h => N.graph.loopless.irrefl _ h
    simp only [B, hnot, ite_false]
  have hBrow (u : W) : B (e u) z = if p u then c u else 0 := rfl
  have hBcol (u : W) : B z (e u) = if p u then c u else 0 := by
    exact (hBsymm z (e u)).trans (hBrow u)
  have hthree (u v w : W) (hu : p u) (hv : p v) (hw : p w)
      (huv : u ≠ v) (huw : u ≠ w) : v = w := by
    by_contra hvw
    have hu' : N.graph.Adj z (e u) :=
      (show N.graph.Adj (e u) z from hu).symm
    have hv' : N.graph.Adj z (e v) :=
      (show N.graph.Adj (e v) z from hv).symm
    have hw' : N.graph.Adj z (e w) :=
      (show N.graph.Adj (e w) z from hw).symm
    have hlarge : 2 < (N.graph.neighborSet z).ncard := by
      apply (Set.two_lt_ncard).2
      exact ⟨e u, hu', e v, hv', e w, hw',
        (fun h => huv (hinj h)), (fun h => huw (hinj h)),
        (fun h => hvw (hinj h))⟩
    exact (not_lt_of_ge hs) hlarge
  have hep_old (u v : W) (h : N.graph.Adj (e u) (e v)) :
      ep u v = N.endpt (e u) (e v) := by
    cases u with
    | inl j =>
        change N.graph.Adj (Sum.inl j) (minimalVertexInclusion s v) at h
        change
          (if N.graph.Adj (Sum.inl j) (minimalVertexInclusion s v) then
            N.att j (minimalVertexInclusion s v)
          else N.att j (Sum.inr s)) =
            N.att j (minimalVertexInclusion s v)
        simp only [h, ite_true]
    | inr t => rfl
  have hep_new (u v : W) (h : ¬ N.graph.Adj (e u) (e v)) :
      ep u v = N.endpt (e u) z := by
    cases u with
    | inl j =>
        change ¬ N.graph.Adj (Sum.inl j) (minimalVertexInclusion s v) at h
        change
          (if N.graph.Adj (Sum.inl j) (minimalVertexInclusion s v) then
            N.att j (minimalVertexInclusion s v)
          else N.att j (Sum.inr s)) = N.att j (Sum.inr s)
        simp only [h, ite_false]
    | inr t => rfl
  have htri (u v : W) :
      dist (N.endpt (e u) z) (N.endpt (e v) z) ≤ c u + c v := by
    calc
      dist (N.endpt (e u) z) (N.endpt (e v) z) ≤
          dist (N.endpt (e u) z) (N.pos s) +
            dist (N.pos s) (N.endpt (e v) z) :=
        dist_triangle _ _ _
      _ = c u + c v := by
        change
          dist (N.endpt (e u) z) (N.pos s) +
              dist (N.pos s) (N.endpt (e v) z) =
            dist (N.endpt (e u) z) (N.pos s) +
              dist (N.endpt (e v) z) (N.pos s)
        rw [dist_comm (N.pos s) (N.endpt (e v) z)]
  have hedge (u v : W) :
      f u v ≤ B (e u) (e v) +
        if u ≠ v ∧ p u ∧ p v then c u + c v else 0 := by
    have hq_nonneg :
        0 ≤ (if u ≠ v ∧ p u ∧ p v then c u + c v else 0) := by
      split_ifs
      · exact add_nonneg (hc u) (hc v)
      · exact le_rfl
    by_cases hsu : (minimalSuppressedGraph N s).Adj u v
    · simp only [f, hsu, ite_true]
      by_cases hold : N.graph.Adj (e u) (e v)
      · rw [hep_old u v hold, hep_old v u hold.symm]
        change N.edgeLen (e u) (e v) ≤ _
        simp only [B, hold, ite_true]
        exact le_add_of_nonneg_right hq_nonneg
      · have holdrev : ¬ N.graph.Adj (e v) (e u) :=
          fun h => hold h.symm
        have hsu' :
            u ≠ v ∧
              (N.graph.Adj (e u) (e v) ∨
                (N.graph.Adj (e u) z ∧ N.graph.Adj z (e v))) := hsu
        have hpath := hsu'.2.resolve_left hold
        have hq : u ≠ v ∧ p u ∧ p v :=
          ⟨hsu'.1, hpath.1, hpath.2.symm⟩
        have hBzero : B (e u) (e v) = 0 := by
          simp only [B, hold, ite_false]
        rw [hBzero, zero_add]
        rw [hep_new u v hold, hep_new v u holdrev]
        simpa [hq.1, hq.2.1, hq.2.2] using htri u v
    · simpa only [f, hsu, ite_false] using
        add_nonneg (hBnonneg (e u) (e v)) hq_nonneg
  have hsum (g : V → ℝ) :
      (∑ v : V, g v) = g z + ∑ w : W, g (e w) :=
    minimal_sum_delete s g
  have hdouble :
      (∑ u : V, ∑ v : V, B u v) =
        (∑ u : W, ∑ v : W, B (e u) (e v)) +
          2 * ∑ u : W, if p u then c u else 0 := by
    calc
      (∑ u : V, ∑ v : V, B u v) =
          (∑ v : V, B z v) + ∑ u : W, ∑ v : V, B (e u) v :=
        hsum (fun u => ∑ v : V, B u v)
      _ = (B z z + ∑ v : W, B z (e v)) +
          ∑ u : W, (B (e u) z + ∑ v : W, B (e u) (e v)) := by
        refine congrArg₂ (fun a b : ℝ => a + b) (hsum (fun v => B z v)) ?_
        exact Finset.sum_congr rfl (fun u _ => hsum (fun v => B (e u) v))
      _ = (∑ u : W, ∑ v : W, B (e u) (e v)) +
          2 * ∑ u : W, if p u then c u else 0 := by
        simp only [hBss, hBrow, hBcol, Finset.sum_add_distrib]
        ring
  have htotal :
      (∑ u : W, ∑ v : W, f u v) ≤
        (∑ u : W, ∑ v : W, B (e u) (e v)) +
          2 * ∑ u : W, if p u then c u else 0 := by
    calc
      (∑ u : W, ∑ v : W, f u v) ≤
          ∑ u : W, ∑ v : W,
            (B (e u) (e v) +
              if u ≠ v ∧ p u ∧ p v then c u + c v else 0) := by
        exact Finset.sum_le_sum
          (fun u _ => Finset.sum_le_sum (fun v _ => hedge u v))
      _ = (∑ u : W, ∑ v : W, B (e u) (e v)) +
          ∑ u : W, ∑ v : W,
            if u ≠ v ∧ p u ∧ p v then c u + c v else 0 := by
        simp only [Finset.sum_add_distrib]
      _ ≤ (∑ u : W, ∑ v : W, B (e u) (e v)) +
          2 * ∑ u : W, if p u then c u else 0 := by
        refine add_le_add le_rfl ?_
        convert minimal_shortcut_charge_bound p c hc hthree using 1 <;>
          first
          | rfl
          | apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            by_cases h : u ≠ v ∧ p u ∧ p v <;> simp [h]
  change
    (1 / 2 : ℝ) * (∑ u : W, ∑ v : W, f u v) ≤
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, B u v)
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hdouble]
  exact htotal

/-- Removing a free vertex of degree at most two strictly reduces the number of free
points without increasing length. -/
theorem minimal_remove_free_point {m n : ℕ} (hm : 2 ≤ m)
    {Q : Fin m → Set ℂ} (N : Network m n) (hN : N.Admissible Q)
    (htree : N.graph.IsTree) (s : Fin n)
    (hs : (N.graph.neighborSet (Sum.inr s)).ncard ≤ 2) :
    ∃ (n' : ℕ) (N' : Network m n'),
      n' < n ∧ N'.Admissible Q ∧ N'.length ≤ N.length := by
  classical
  letI : Nontrivial (Fin m ⊕ Fin n) :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, by simp⟩⟩
  have hminpos : 0 < N.graph.minDegree :=
    htree.preconnected.minDegree_pos_of_nontrivial
  have hpositive : 0 < N.graph.degree (Sum.inr s) :=
    lt_of_lt_of_le hminpos (N.graph.minDegree_le_degree (Sum.inr s))
  change 0 < (N.graph.neighborFinset (Sum.inr s)).card at hpositive
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpositive
  have hw' : N.graph.Adj (Sum.inr s) w := by
    simpa only [SimpleGraph.mem_neighborFinset] using hw
  have hex : ∃ u : Fin m ⊕ {t : Fin n // t ≠ s},
      N.graph.Adj (Sum.inr s) (minimalVertexInclusion s u) := by
    cases w with
    | inl j =>
        exact ⟨Sum.inl j, hw'⟩
    | inr t =>
        have ht : t ≠ s := by
          intro h
          subst t
          exact N.graph.loopless.irrefl _ hw'
        exact ⟨Sum.inr ⟨t, ht⟩, hw'⟩
  obtain ⟨u, hu⟩ := hex
  have hG := minimal_suppression_connected N s hN.connected u hu
  have hpos : ∀ t : {t : Fin n // t ≠ s}, ‖N.pos t.val‖ ≤ 1 :=
    fun t => hN.pos_mem t.val
  have hatt : ∀ (j : Fin m) (v : Fin m ⊕ {t : Fin n // t ≠ s}),
      minimalSuppressedAtt N s j v ∈ Q j := by
    intro j v
    unfold minimalSuppressedAtt
    split_ifs <;> exact hN.att_mem _ _
  obtain ⟨N', hN', hlength⟩ :=
    exists_network_of_fintype (Q := Q) (minimalSuppressedGraph N s) hG
      (fun t : {t : Fin n // t ≠ s} => N.pos t.val)
      (minimalSuppressedAtt N s) hpos hatt
  have hcard : Fintype.card {t : Fin n // t ≠ s} < n := by
    have h := Fintype.card_lt_of_injective_not_surjective
      (fun t : {t : Fin n // t ≠ s} => t.val)
      (by
        intro a b hab
        exact Subtype.ext hab)
      (by
        intro hsurj
        obtain ⟨t, ht⟩ := hsurj s
        exact t.property ht)
    simpa only [Fintype.card_fin] using h
  refine ⟨_, N', hcard, hN', ?_⟩
  calc
    N'.length = _ := hlength
    _ ≤ N.length := minimal_suppression_length N s hs

/-- The degree sum bounds the number of free points once every free degree is at least
three. -/
private theorem minimal_free_point_bound {m n : ℕ} (hm : 2 ≤ m)
    (N : Network m n) (htree : N.graph.IsTree)
    (hdeg : ∀ s : Fin n, 3 ≤ (N.graph.neighborSet (Sum.inr s)).ncard) :
    n ≤ m - 2 := by
  classical
  letI : Nontrivial (Fin m ⊕ Fin n) :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, by simp⟩⟩
  have hdegree (v : Fin m ⊕ Fin n) :
      (N.graph.neighborSet v).ncard = N.graph.degree v := by
    first
    | simpa [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.ncard] using
        (Nat.card_eq_fintype_card (N.graph.neighborSet v))
    | simpa [SimpleGraph.degree, SimpleGraph.neighborFinset,
        Set.ncard_eq_toFinset_card']
    | simpa [SimpleGraph.degree, SimpleGraph.neighborFinset,
        Set.ncard_eq_toFinset_card]
    | simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using
        (Set.ncard_eq_toFinset_card (Set.toFinite (N.graph.neighborSet v)))
    | simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using
        (Set.ncard_eq_toFinset_card' (Set.toFinite (N.graph.neighborSet v)))
  have hpos : 0 < N.graph.minDegree :=
    htree.preconnected.minDegree_pos_of_nontrivial
  have hparts : m ≤ ∑ j : Fin m, N.graph.degree (Sum.inl j) := by
    calc
      m = ∑ _j : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ j : Fin m, N.graph.degree (Sum.inl j) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact Nat.succ_le_of_lt
          (lt_of_lt_of_le hpos (N.graph.minDegree_le_degree (Sum.inl j)))
  have hfree : 3 * n ≤ ∑ s : Fin n, N.graph.degree (Sum.inr s) := by
    calc
      3 * n = ∑ _s : Fin n, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ s : Fin n, N.graph.degree (Sum.inr s) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        simpa only [hdegree (Sum.inr s)] using hdeg s
  have hcard := htree.card_edgeFinset
  have hsum := N.graph.sum_degrees_eq_twice_card_edges
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  simp only [Fintype.sum_sum_type] at hsum
  omega

/-- A free point of degree at most two can be removed without making the network longer. So at most `m - 2` free points
    are needed. -/
theorem exists_few_points {m n : ℕ} (hm : 2 ≤ m) {Q : Fin m → Set ℂ} (N : Network m n) (hN : N.Admissible Q) :
    ∃ (n' : ℕ) (N' : Network m n'), n' ≤ m - 2 ∧ n' ≤ n ∧ N'.Admissible Q ∧ N'.length ≤ N.length ∧
      N'.graph.IsTree ∧ ∀ s : Fin n', 3 ≤ (N'.graph.neighborSet (Sum.inr s)).ncard := by
  classical
  obtain ⟨T, hT, hTtree, hTL⟩ := minimal_tree_reduction N hN
  let P (k : ℕ) : Prop :=
    ∃ M : Network m k, M.Admissible Q ∧ M.graph.IsTree ∧ M.length ≤ N.length
  have hex : ∃ k : ℕ, P k := ⟨n, T, hT, hTtree, hTL⟩
  obtain ⟨M, hM, hMtree, hML⟩ := Nat.find_spec hex
  have hn : Nat.find hex ≤ n :=
    Nat.find_min' hex ⟨T, hT, hTtree, hTL⟩
  have hdeg : ∀ s : Fin (Nat.find hex),
      3 ≤ (M.graph.neighborSet (Sum.inr s)).ncard := by
    intro s
    by_contra hs
    have hs' : (M.graph.neighborSet (Sum.inr s)).ncard ≤ 2 := by omega
    obtain ⟨n', M', hlt, hM', hM'L⟩ :=
      minimal_remove_free_point hm M hM hMtree s hs'
    obtain ⟨T', hT', hT'tree, hT'L⟩ := minimal_tree_reduction M' hM'
    have hP : P n' :=
      ⟨T', hT', hT'tree, hT'L.trans (hM'L.trans hML)⟩
    have hge : Nat.find hex ≤ n' := Nat.find_min' hex hP
    omega
  exact ⟨Nat.find hex, M, minimal_free_point_bound hm M hMtree hdeg,
    hn, hM, hML, hMtree, hdeg⟩

/-- Coordinates with all geometric admissibility conditions built into their types. -/
private abbrev MinimalData {m : ℕ} (Q : Fin m → Set ℂ) (n : ℕ) :=
  (Fin n → {z : ℂ // ‖z‖ ≤ 1}) ×
    ((j : Fin m) → Fin m ⊕ Fin n → Q j)

/-- Construct a network from its graph and constrained coordinates. -/
private def networkOfData {m n : ℕ} {Q : Fin m → Set ℂ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) (x : MinimalData Q n) : Network m n where
  graph := G
  pos := fun s => (x.1 s : ℂ)
  att := fun j v => (x.2 j v : ℂ)

/-- Each endpoint depends continuously on the coordinate data. -/
private theorem continuous_networkOfData_endpt {m n : ℕ} {Q : Fin m → Set ℂ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) (u v : Fin m ⊕ Fin n) :
    Continuous (fun x : MinimalData Q n => (networkOfData G x).endpt u v) := by
  cases u with
  | inl j =>
      exact continuous_subtype_val.comp
        ((continuous_apply v).comp ((continuous_apply j).comp continuous_snd))
  | inr s =>
      exact continuous_subtype_val.comp ((continuous_apply s).comp continuous_fst)

/-- For a fixed graph, network length is continuous in the coordinates. -/
private theorem continuous_networkOfData_length {m n : ℕ} {Q : Fin m → Set ℂ}
    (G : SimpleGraph (Fin m ⊕ Fin n)) :
    Continuous (fun x : MinimalData Q n => (networkOfData G x).length) := by
  classical
  change Continuous (fun x : MinimalData Q n =>
    (1 / 2 : ℝ) *
      ∑ u : Fin m ⊕ Fin n, ∑ v : Fin m ⊕ Fin n,
        if G.Adj u v then (networkOfData G x).edgeLen u v else 0)
  refine continuous_const.mul ?_
  refine continuous_finset_sum _ (fun u _ => ?_)
  refine continuous_finset_sum _ (fun v _ => ?_)
  by_cases huv : G.Adj u v
  · simpa only [huv, ite_true, Network.edgeLen] using
      (continuous_networkOfData_endpt (Q := Q) G u v).dist
        (continuous_networkOfData_endpt (Q := Q) G v u)
  · simp only [huv, ite_false]
    exact continuous_const

/-- Lengths realized by admissible tree networks with at most `k` free points. -/
private def boundedTreeLengths {m : ℕ} (Q : Fin m → Set ℂ) (k : ℕ) : Set ℝ :=
  {L | ∃ (n : ℕ) (N : Network m n),
    n ≤ k ∧ N.Admissible Q ∧ N.graph.IsTree ∧ N.length = L}

/-- The set of bounded-size admissible tree lengths is compact. -/
private theorem isCompact_boundedTreeLengths {m : ℕ} {Q : Fin m → Set ℂ}
    (hQ : ∀ j, IsCompact (Q j)) (k : ℕ) :
    IsCompact (boundedTreeLengths Q k) := by
  classical
  have hdisk : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : ℂ) (1 : ℝ))
  letI : CompactSpace {z : ℂ // ‖z‖ ≤ 1} :=
    isCompact_iff_compactSpace.mp hdisk
  letI : ∀ j : Fin m, CompactSpace (Q j) :=
    fun j => isCompact_iff_compactSpace.mp (hQ j)
  letI : ∀ r : ℕ, Finite (SimpleGraph (Fin m ⊕ Fin r)) := fun r =>
    Finite.of_injective
      (fun G : SimpleGraph (Fin m ⊕ Fin r) => G.Adj)
      (by
        intro G H h
        ext u v
        exact Iff.of_eq (congrFun (congrFun h u) v))
  let S (i : Fin (k + 1)) (G : SimpleGraph (Fin m ⊕ Fin i.val)) : Set ℝ :=
    if G.Connected ∧ G.IsTree then
      Set.range (fun x : MinimalData Q i.val => (networkOfData G x).length)
    else ∅
  have hS (i : Fin (k + 1)) (G : SimpleGraph (Fin m ⊕ Fin i.val)) :
      IsCompact (S i G) := by
    by_cases hG : G.Connected ∧ G.IsTree
    · simpa only [S, hG, and_self, ite_true, Set.image_univ] using
        (isCompact_univ : IsCompact (Set.univ : Set (MinimalData Q i.val))).image
          (continuous_networkOfData_length (Q := Q) G)
    · simpa only [S, hG, ite_false] using
        (isCompact_empty : IsCompact (∅ : Set ℝ))
  have heq :
      boundedTreeLengths Q k =
        ⋃ i : Fin (k + 1), ⋃ G : SimpleGraph (Fin m ⊕ Fin i.val), S i G := by
    ext L
    constructor
    · rintro ⟨n, N, hn, hN, htree, hlength⟩
      have hnlt : n < k + 1 := Nat.lt_succ_iff.mpr hn
      refine Set.mem_iUnion.mpr ⟨⟨n, hnlt⟩, ?_⟩
      refine Set.mem_iUnion.mpr ⟨N.graph, ?_⟩
      have hG : N.graph.Connected ∧ N.graph.IsTree := ⟨hN.connected, htree⟩
      change L ∈ S ⟨n, hnlt⟩ N.graph
      simp only [S, hG, and_self, ite_true, Set.mem_range]
      let x : MinimalData Q n :=
        (fun s => ⟨N.pos s, hN.pos_mem s⟩,
          fun j v => ⟨N.att j v, hN.att_mem j v⟩)
      have hx : networkOfData N.graph x = N := by
        cases N
        rfl
      refine ⟨x, ?_⟩
      simpa only [hx] using hlength
    · intro hL
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hL
      obtain ⟨G, hG⟩ := Set.mem_iUnion.mp hi
      by_cases hGT : G.Connected ∧ G.IsTree
      · simp only [S, hGT, and_self, ite_true, Set.mem_range] at hG
        obtain ⟨x, hx⟩ := hG
        have hn : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        refine ⟨i.val, networkOfData G x, hn, ?_, hGT.2, hx⟩
        exact ⟨hGT.1, fun s => (x.1 s).property,
          fun j v => (x.2 j v).property⟩
      · simp [S, hGT] at hG
  rw [heq]
  exact isCompact_iUnion (fun i => isCompact_iUnion (fun G => hS i G))

/-- There is a shortest network. -/
theorem exists_minimal {m : ℕ} (hm : 2 ≤ m) {Q : Fin m → Set ℂ} (hQ : ∀ j, IsCompact (Q j))
    (hne : ∀ j, (Q j).Nonempty) : ∃ (n : ℕ) (N : Network m n), N.IsMinimal Q := by
  classical
  letI : Nonempty (Fin m ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  let N₀ : Network m 0 :=
    { graph := ⊤
      pos := Fin.elim0
      att := fun j _ => Classical.choose (hne j) }
  have hN₀ : N₀.Admissible Q := by
    refine ⟨?_, ?_, ?_⟩
    · change (⊤ : SimpleGraph (Fin m ⊕ Fin 0)).Connected
      exact SimpleGraph.connected_top
    · intro s
      exact Fin.elim0 s
    · intro j v
      exact Classical.choose_spec (hne j)
  obtain ⟨T, hT, hTtree, _⟩ := minimal_tree_reduction N₀ hN₀
  have hnonempty : (boundedTreeLengths Q (m - 2)).Nonempty := by
    exact ⟨T.length, 0, T, Nat.zero_le _, hT, hTtree, rfl⟩
  obtain ⟨L, hL, hmin⟩ :=
    (isCompact_boundedTreeLengths hQ (m - 2)).exists_isMinOn
      hnonempty continuousOn_id
  change ∀ y ∈ boundedTreeLengths Q (m - 2), L ≤ y at hmin
  have hex : ∃ n : ℕ, ∃ N : Network m n,
      n ≤ m - 2 ∧ N.Admissible Q ∧ N.graph.IsTree ∧ N.length = L := hL
  obtain ⟨N, hn, hN, htree, hlength⟩ := Nat.find_spec hex
  have hglobal : ∀ (n' : ℕ) (N' : Network m n'),
      N'.Admissible Q → N.length ≤ N'.length := by
    intro n' N' hN'
    obtain ⟨n'', M, hbound, _, hM, hML, hMtree, _⟩ :=
      exists_few_points hm N' hN'
    have hmem : M.length ∈ boundedTreeLengths Q (m - 2) :=
      ⟨n'', M, hbound, hM, hMtree, rfl⟩
    calc
      N.length = L := hlength
      _ ≤ M.length := hmin M.length hmem
      _ ≤ N'.length := hML
  refine ⟨Nat.find hex, N,
    { admissible := hN
      isTree := htree
      length_le := hglobal
      few_points := ?_ }⟩
  intro n' N' hN' hle
  obtain ⟨n'', M, hbound, hcard, hM, hML, hMtree, _⟩ :=
    exists_few_points hm N' hN'
  have hMlength : M.length = L := by
    apply le_antisymm
    · calc
        M.length ≤ N'.length := hML
        _ ≤ N.length := hle
        _ = L := hlength
    · exact hmin M.length ⟨n'', M, hbound, hM, hMtree, rfl⟩
  exact (Nat.find_min' hex ⟨M, hbound, hM, hMtree, hMlength⟩).trans hcard

end MPSHorseshoe.Network
end
