/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Defs
public import MPSHorseshoe.Planar.Nerve
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A connected set between outer parts contains, up to `ε`, a network
-/

@[expose] public section

namespace MPSHorseshoe.Network

open MPSHorseshoe.Planar
open scoped BigOperators

/-- Handshaking bounds the total degree surplus at the free vertices of a tree. -/
private theorem tree_free_degree_surplus_le {m : ℕ} {V : Type*} [Fintype V]
    (T : SimpleGraph (Fin m ⊕ V)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hdegree : ∀ j, 1 ≤ T.degree (Sum.inl j)) :
    (∑ i : V, ((T.degree (Sum.inr i) : ℝ) - 2)) ≤ (m : ℝ) - 2 := by
  classical
  have hsum :
      (∑ v : Fin m ⊕ V, (T.degree v : ℝ)) =
        2 * (T.edgeFinset.card : ℝ) := by
    exact_mod_cast T.sum_degrees_eq_twice_card_edges
  have hcardNat : T.edgeFinset.card + 1 = m + Fintype.card V := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hT.card_edgeFinset
  have hcard :
      (T.edgeFinset.card : ℝ) + 1 =
        (m : ℝ) + (Fintype.card V : ℝ) := by
    exact_mod_cast hcardNat
  have hsplit :
      (∑ v : Fin m ⊕ V, (T.degree v : ℝ)) =
        (∑ j : Fin m, (T.degree (Sum.inl j) : ℝ)) +
          ∑ i : V, (T.degree (Sum.inr i) : ℝ) := by
    rw [Fintype.sum_sum_type]
  have hterm :
      (m : ℝ) ≤ ∑ j : Fin m, (T.degree (Sum.inl j) : ℝ) := by
    calc
      (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        exact_mod_cast hdegree j
  have hfree :
      (∑ i : V, ((T.degree (Sum.inr i) : ℝ) - 2)) =
        (∑ i : V, (T.degree (Sum.inr i) : ℝ)) -
          2 * (Fintype.card V : ℝ) := by
    simp [Finset.sum_sub_distrib, mul_comm]
  linarith only [hsum, hcard, hsplit, hterm, hfree]

/-- Deleting a degree-one free vertex preserves connectivity of the remaining
nerve: collapse that vertex to its unique neighbor. -/
private theorem nerve_connected_after_free_leaf_deletion {m k : ℕ}
    (D : Fin m → Set ℂ) (U : Fin k → Set ℂ)
    (s : Finset (Fin k)) (T : SimpleGraph (Fin m ⊕ s))
    (hT : T.Connected)
    (hsub : T ≤ nerveGraph (Sum.elim D (fun i : s => U i)))
    (i : s) :
    open Classical in
    T.degree (Sum.inr i) = 1 →
      (nerveGraph
        (Sum.elim D (fun a : s.erase (i : Fin k) => U a))).Connected := by
  classical
  intro hdegree
  let A := Fin m ⊕ s
  let B := Fin m ⊕ s.erase (i : Fin k)
  let a : A := Sum.inr i
  have hcard : (T.neighborFinset a).card = 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdegree
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hradj : T.Adj a r := by
    have hmem : r ∈ T.neighborFinset a := by
      rw [hr]
      simp
    simpa only [SimpleGraph.mem_neighborFinset] using hmem
  have huniq (v : A) (hv : T.Adj a v) : v = r := by
    have hmem : v ∈ T.neighborFinset a := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    rw [hr] at hmem
    exact Finset.mem_singleton.mp hmem
  have hrne : r ≠ a := by
    intro h
    exact (hsub hradj).1 h.symm
  let g : B → A :=
    Sum.map id
      (fun t => ⟨(t : Fin k), (Finset.mem_erase.mp t.property).2⟩)
  have hg : Function.Injective g := by
    intro u v huv
    cases u with
    | inl j =>
        cases v with
        | inl j' =>
            change (Sum.inl j : A) = Sum.inl j' at huv
            have hj : j = j' := Sum.inl.inj huv
            exact congrArg Sum.inl hj
        | inr t =>
            change (Sum.inl j : A) =
              Sum.inr
                (⟨(t : Fin k), (Finset.mem_erase.mp t.property).2⟩ : s) at huv
            cases huv
    | inr t =>
        cases v with
        | inl j =>
            change
              (Sum.inr
                (⟨(t : Fin k), (Finset.mem_erase.mp t.property).2⟩ : s) : A) =
                Sum.inl j at huv
            cases huv
        | inr t' =>
            have ht : (t : Fin k) = (t' : Fin k) :=
              congrArg (fun z : s => (z : Fin k)) (Sum.inr.inj huv)
            exact congrArg Sum.inr (Subtype.ext ht)
  have hga (w : B) : g w ≠ a := by
    intro h
    cases w with
    | inl j =>
        change (Sum.inl j : A) = Sum.inr i at h
        cases h
    | inr t =>
        have ht : (t : Fin k) = (i : Fin k) :=
          congrArg (fun z : s => (z : Fin k)) (Sum.inr.inj h)
        exact (Finset.mem_erase.mp t.property).1 ht
  have himage (v : A) (hv : v ≠ a) : ∃ w : B, g w = v := by
    cases v with
    | inl j =>
        exact ⟨Sum.inl j, rfl⟩
    | inr t =>
        have hti : (t : Fin k) ≠ (i : Fin k) := by
          intro h
          apply hv
          exact congrArg Sum.inr (Subtype.ext h)
        exact
          ⟨Sum.inr
            ⟨(t : Fin k), Finset.mem_erase.mpr ⟨hti, t.property⟩⟩, rfl⟩
  obtain ⟨r', hr'⟩ := himage r hrne
  let f : A → B := fun v =>
    if h : ∃ w : B, g w = v then Classical.choose h else r'
  have hfg (w : B) : f (g w) = w := by
    dsimp only [f]
    split
    · rename_i h
      exact hg (Classical.choose_spec h)
    · rename_i h
      exact (h ⟨w, rfl⟩).elim
  have hfimage (v : A) (hv : v ≠ a) : g (f v) = v := by
    dsimp only [f]
    split
    · rename_i h
      exact Classical.choose_spec h
    · rename_i h
      exact (h (himage v hv)).elim
  have hfa : f a = r' := by
    dsimp only [f]
    split
    · rename_i h
      obtain ⟨w, hw⟩ := h
      exact (hga w hw).elim
    · rfl
  have hfr : f r = r' := by
    rw [← hr', hfg]
  have hsets (w : B) :
      Sum.elim D (fun t : s.erase (i : Fin k) => U t) w =
        Sum.elim D (fun t : s => U t) (g w) := by
    cases w <;> rfl
  apply connected_of_map hT f
  · intro w
    exact ⟨g w, hfg w⟩
  · intro u v huv
    by_cases hu : u = a
    · have hv : v = r := huniq v (by simpa only [hu] using huv)
      rw [hu, hv, hfa, hfr]
    · by_cases hv : v = a
      · have hu' : u = r := huniq u (by simpa only [hv] using huv.symm)
        rw [hu', hv, hfr, hfa]
      · apply SimpleGraph.Adj.reachable
        change f u ≠ f v ∧ _
        refine ⟨?_, ?_⟩
        · intro heq
          apply (hsub huv).1
          calc
            u = g (f u) := (hfimage u hu).symm
            _ = g (f v) := congrArg g heq
            _ = v := hfimage v hv
        · rw [hsets, hsets, hfimage u hu, hfimage v hv]
          exact (hsub huv).2

/-- The remaining combinatorial selection problem: retain all terminal vertices
and enough pieces for a spanning tree with no free leaves. -/
private theorem exists_pruned_nerve_tree {m k : ℕ} (hm : 2 ≤ m)
    (D : Fin m → Set ℂ) (U : Fin k → Set ℂ)
    (hconn : (nerveGraph (Sum.elim D U)).Connected) :
    open Classical in
    ∃ (s : Finset (Fin k)) (T : SimpleGraph (Fin m ⊕ s)),
      T.IsTree ∧
      T ≤ nerveGraph (Sum.elim D (fun i : s => U i)) ∧
      (∀ j, 1 ≤ T.degree (Sum.inl j)) ∧
      (∀ i : s, 2 ≤ T.degree (Sum.inr i)) := by
  classical
  let P : Finset (Fin k) → Prop := fun s =>
    (nerveGraph (Sum.elim D (fun i : s => U i))).Connected
  have hfull : P Finset.univ := by
    let f : Fin m ⊕ Fin k → Fin m ⊕ (Finset.univ : Finset (Fin k)) :=
      Sum.map id (fun i => ⟨i, Finset.mem_univ i⟩)
    let g : Fin m ⊕ (Finset.univ : Finset (Fin k)) → Fin m ⊕ Fin k :=
      Sum.map id (fun i => (i : Fin k))
    have hgf : Function.LeftInverse g f := by
      intro v
      cases v <;> rfl
    have hf : Function.Surjective f := by
      intro v
      cases v with
      | inl j =>
          exact ⟨Sum.inl j, rfl⟩
      | inr i =>
          exact ⟨Sum.inr (i : Fin k), rfl⟩
    have hsets :
        ∀ v : Fin m ⊕ Fin k,
          (Sum.elim D (fun i : (Finset.univ : Finset (Fin k)) => U i)) (f v) =
            Sum.elim D U v := by
      intro v
      cases v <;> rfl
    change
      (nerveGraph
        (Sum.elim D (fun i : (Finset.univ : Finset (Fin k)) => U i))).Connected
    apply connected_of_map hconn f hf
    intro u v huv
    apply SimpleGraph.Adj.reachable
    change f u ≠ f v ∧ _
    refine ⟨fun h => huv.1 (hgf.injective h), ?_⟩
    simpa only [hsets] using huv.2
  have hex : ∃ a : ℕ, ∃ s : Finset (Fin k), P s ∧ s.card = a :=
    ⟨_, Finset.univ, hfull, rfl⟩
  obtain ⟨s, hs, hsize⟩ := Nat.find_spec hex
  have hmin (t : Finset (Fin k)) (ht : P t) : s.card ≤ t.card := by
    rw [hsize]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  have hsconn :
      (nerveGraph (Sum.elim D (fun i : s => U i))).Connected := hs
  obtain ⟨T, hsub, hT⟩ := hsconn.exists_isTree_le
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  have hj : j0 ≠ j1 := by
    intro he
    have heval := congrArg Fin.val he
    change (0 : ℕ) = 1 at heval
    omega
  letI : Nontrivial (Fin m ⊕ s) :=
    ⟨⟨Sum.inl j0, Sum.inl j1, fun h => hj (Sum.inl.inj h)⟩⟩
  have hpos (v : Fin m ⊕ s) : 1 ≤ T.degree v := by
    have hv := hT.connected.preconnected.degree_pos_of_nontrivial v
    omega
  refine ⟨s, T, hT, hsub, (fun j => hpos (Sum.inl j)), ?_⟩
  intro i
  by_contra hi
  have hdegree : T.degree (Sum.inr i) = 1 := by
    have hp := hpos (Sum.inr i)
    omega
  have hc : P (s.erase (i : Fin k)) :=
    nerve_connected_after_free_leaf_deletion D U s T hT.connected hsub i hdegree
  have hbound := hmin (s.erase (i : Fin k)) hc
  have hlt : (s.erase (i : Fin k)).card < s.card :=
    Finset.card_erase_lt_of_mem i.property
  omega

/-- Positive degree supplies an incident edge. -/
private theorem exists_adj_of_one_le_degree {W : Type*} [Fintype W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {v : W}
    (h : 1 ≤ T.degree v) :
    ∃ r, T.Adj v r := by
  classical
  have hc : 0 < (T.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hc
  exact ⟨r, by simpa using hr⟩

/-- Choosing the position at one incident intersection saves one diameter charge. -/
private theorem sum_adj_dist_le_degree_sub_one {W : Type*} [Fintype W]
    (T : SimpleGraph W) [DecidableRel T.Adj]
    (v r : W) (hr : T.Adj v r) (p : W → ℂ) (w : ℝ)
    (hdiam : ∀ x, T.Adj v x → dist (p r) (p x) ≤ w) :
    (∑ x : W, if T.Adj v x then dist (p r) (p x) else 0) ≤
      ((T.degree v : ℝ) - 1) * w := by
  classical
  let S := T.neighborFinset v
  have hrS : r ∈ S := by
    simpa only [S, SimpleGraph.mem_neighborFinset] using hr
  have hpos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨r, hrS⟩
  have hfilter : Finset.univ.filter (T.Adj v) = S := by
    ext x
    simp [S]
  have hcard :
      ((S.erase r).card : ℝ) = (T.degree v : ℝ) - 1 := by
    calc
      ((S.erase r).card : ℝ) = ((S.card - 1 : ℕ) : ℝ) := by
        rw [Finset.card_erase_of_mem hrS]
      _ = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      _ = (T.degree v : ℝ) - 1 := by
        simp only [S, SimpleGraph.card_neighborFinset_eq_degree]
  calc
    (∑ x : W, if T.Adj v x then dist (p r) (p x) else 0) =
        ∑ x ∈ S, dist (p r) (p x) := by
      rw [← Finset.sum_filter, hfilter]
    _ = ∑ x ∈ S.erase r, dist (p r) (p x) := by
      have he := Finset.sum_erase_add S (fun x => dist (p r) (p x)) hrS
      simpa only [dist_self, add_zero] using he.symm
    _ ≤ ∑ _x ∈ S.erase r, w := by
      apply Finset.sum_le_sum
      intro x hx
      apply hdiam x
      have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
      simpa only [S, SimpleGraph.mem_neighborFinset] using hxS
    _ = ((T.degree v : ℝ) - 1) * w := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hcard]

/-- Construction subproblem: select the necessary pieces and realize a connecting
tree, with no free leaves and with the incidence-based length estimate. -/
private theorem exists_pruned_tree_realization {m k : ℕ} (hm : 2 ≤ m)
    (D : Fin m → Set ℂ) (U : Fin k → Set ℂ) (w : Fin k → ℝ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hU : ∀ i, ∀ z ∈ U i, ‖z‖ ≤ 1)
    (hboundary : ∀ j i z, z ∈ D j → z ∈ U i → ‖z‖ = 1)
    (hw : ∀ i, 0 ≤ w i)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ w i)
    (hconn : (nerveGraph (Sum.elim D U)).Connected) :
    open Classical in
    ∃ (s : Finset (Fin k)) (T : SimpleGraph (Fin m ⊕ s))
      (n : ℕ) (N : Network m n),
      T.IsTree ∧
      (∀ j, 1 ≤ T.degree (Sum.inl j)) ∧
      (∀ i : s, 2 ≤ T.degree (Sum.inr i)) ∧
      N.Admissible (fun j => D j ∩ circleSet 1) ∧
      N.length ≤ ∑ i : s, ((T.degree (Sum.inr i) : ℝ) - 1) * w i := by
  classical
  obtain ⟨s, T, hT, hsub, hterm, hpiece⟩ :=
    exists_pruned_nerve_tree hm D U hconn
  let W := Fin m ⊕ s
  let C : W → Set ℂ := Sum.elim D (fun i : s => U i)
  have hnbr : ∀ v : W, ∃ r, T.Adj v r := by
    intro v
    cases v with
    | inl j =>
        exact exists_adj_of_one_le_degree T (hterm j)
    | inr i =>
        apply exists_adj_of_one_le_degree T
        have hi := hpiece i
        omega
  let q : W → W := fun v => Classical.choose (hnbr v)
  have hq (v : W) : T.Adj v (q v) :=
    Classical.choose_spec (hnbr v)
  let p : W → W → ℂ := fun u v =>
    Classical.epsilon (fun z : ℂ => z ∈ C u ∩ C v)
  have hp (u v : W) (huv : T.Adj u v) :
      p u v ∈ C u ∩ C v := by
    exact Classical.epsilon_spec ((hsub huv).2)
  have hpsymm (u v : W) : p u v = p v u := by
    have he :
        (fun z : ℂ => z ∈ C u ∩ C v) =
          (fun z : ℂ => z ∈ C v ∩ C u) := by
      funext z
      exact propext and_comm
    exact congrArg (fun f : ℂ → Prop => Classical.epsilon f) he
  have hno (j j' : Fin m) :
      ¬ T.Adj (Sum.inl j) (Sum.inl j') := by
    intro huv
    have hh := hsub huv
    have hjj : j ≠ j' := by
      intro he
      apply hh.1
      exact congrArg (fun a : Fin m => (Sum.inl a : W)) he
    obtain ⟨z, hz, hz'⟩ := hh.2
    exact Set.disjoint_left.mp (hdisj hjj) hz hz'
  have hpart (j : Fin m) (v : W) (hv : T.Adj (Sum.inl j) v) :
      p (Sum.inl j) v ∈ D j ∩ circleSet 1 := by
    have hpv := hp (Sum.inl j) v hv
    refine ⟨hpv.1, ?_⟩
    cases v with
    | inl j' =>
        exact (hno j j' hv).elim
    | inr i =>
        have he : ‖p (Sum.inl j) (Sum.inr i)‖ = 1 :=
          hboundary j (i : Fin k) _ hpv.1 hpv.2
        simpa only [circleSet, Metric.mem_sphere, dist_zero_right] using he
  let pos : s → ℂ := fun i => p (Sum.inr i) (q (Sum.inr i))
  let att : Fin m → W → ℂ := fun j v =>
    if T.Adj (Sum.inl j) v then p (Sum.inl j) v
    else p (Sum.inl j) (q (Sum.inl j))
  have hpos_mem (i : s) : pos i ∈ U i :=
    (hp (Sum.inr i) (q (Sum.inr i)) (hq (Sum.inr i))).1
  have hpos : ∀ i : s, ‖pos i‖ ≤ 1 := by
    intro i
    exact hU i _ (hpos_mem i)
  have hatt : ∀ j v, att j v ∈ D j ∩ circleSet 1 := by
    intro j v
    by_cases hv : T.Adj (Sum.inl j) v
    · simpa only [att, hv, ite_true] using hpart j v hv
    · simpa only [att, hv, ite_false] using hpart j (q (Sum.inl j)) (hq _)
  obtain ⟨N, hN, hNlen⟩ :=
    exists_network_of_fintype (Q := fun j => D j ∩ circleSet 1)
      T hT.connected pos att hpos hatt
  refine ⟨s, T, Fintype.card s, N, hT, hterm, hpiece, hN, ?_⟩
  let e : W → W → ℂ := fun u v => Sum.elim (fun j => att j v) pos u
  let c : W → W → ℝ := fun u v =>
    if T.Adj u v then
      Sum.elim (fun _ : Fin m => (0 : ℝ))
        (fun i : s => dist (pos i) (p u v)) u
    else 0
  have hedge (u v : W) :
      (if T.Adj u v then dist (e u v) (e v u) else 0) ≤
        c u v + c v u := by
    by_cases huv : T.Adj u v
    · have hvu : T.Adj v u := huv.symm
      simp only [c, huv, hvu, ite_true]
      cases u with
      | inl j =>
          cases v with
          | inl j' =>
              exact (hno j j' huv).elim
          | inr i =>
              change dist (att j (Sum.inr i)) (pos i) ≤
                0 + dist (pos i) (p (Sum.inr i) (Sum.inl j))
              have ha :
                  att j (Sum.inr i) = p (Sum.inl j) (Sum.inr i) := by
                simp only [att, huv, ite_true]
              rw [ha, zero_add, hpsymm (Sum.inr i) (Sum.inl j)]
              exact le_of_eq (dist_comm _ _)
      | inr i =>
          cases v with
          | inl j =>
              change dist (pos i) (att j (Sum.inr i)) ≤
                dist (pos i) (p (Sum.inr i) (Sum.inl j)) + 0
              have ha :
                  att j (Sum.inr i) = p (Sum.inl j) (Sum.inr i) := by
                simp only [att, hvu, ite_true]
              rw [ha, add_zero, hpsymm (Sum.inr i) (Sum.inl j)]
          | inr i' =>
              change dist (pos i) (pos i') ≤
                dist (pos i) (p (Sum.inr i) (Sum.inr i')) +
                  dist (pos i') (p (Sum.inr i') (Sum.inr i))
              calc
                dist (pos i) (pos i') ≤
                    dist (pos i) (p (Sum.inr i) (Sum.inr i')) +
                      dist (p (Sum.inr i) (Sum.inr i')) (pos i') :=
                  dist_triangle _ _ _
                _ = dist (pos i) (p (Sum.inr i) (Sum.inr i')) +
                    dist (pos i') (p (Sum.inr i') (Sum.inr i)) := by
                  rw [hpsymm (Sum.inr i') (Sum.inr i),
                    dist_comm (p (Sum.inr i) (Sum.inr i')) (pos i')]
    · have hvu : ¬ T.Adj v u := fun h => huv h.symm
      simp [c, huv, hvu]
  have hswap :
      (∑ u : W, ∑ v : W, c v u) =
        ∑ u : W, ∑ v : W, c u v := by
    rw [Finset.sum_comm]
  have hadd :
      (∑ u : W, ∑ v : W, (c u v + c v u)) =
        2 * (∑ u : W, ∑ v : W, c u v) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    ring
  have htotal :
      (1 / 2 : ℝ) *
          (∑ u : W, ∑ v : W,
            if T.Adj u v then dist (e u v) (e v u) else 0) ≤
        ∑ u : W, ∑ v : W, c u v := by
    have hb :
        (∑ u : W, ∑ v : W,
          if T.Adj u v then dist (e u v) (e v u) else 0) ≤
          ∑ u : W, ∑ v : W, (c u v + c v u) := by
      exact Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun v _ => hedge u v
    rw [hadd] at hb
    linarith only [hb]
  have hsumc :
      (∑ u : W, ∑ v : W, c u v) =
        ∑ i : s, ∑ v : W,
          if T.Adj (Sum.inr i) v then
            dist (pos i) (p (Sum.inr i) v) else 0 := by
    change (∑ u : Fin m ⊕ s, ∑ v : W, c u v) = _
    rw [Fintype.sum_sum_type]
    simp [c]
  have hinc (i : s) :
      (∑ v : W,
        if T.Adj (Sum.inr i) v then
          dist (pos i) (p (Sum.inr i) v) else 0) ≤
        ((T.degree (Sum.inr i) : ℝ) - 1) * w i := by
    refine sum_adj_dist_le_degree_sub_one T
      (Sum.inr i) (q (Sum.inr i)) (hq _)
      (p (Sum.inr i)) (w i) ?_
    intro v hv
    exact hdiam i _
      (hp (Sum.inr i) (q (Sum.inr i)) (hq _)).1 _
      (hp (Sum.inr i) v hv).1
  rw [hNlen]
  change (1 / 2 : ℝ) *
      (∑ u : W, ∑ v : W,
        if T.Adj u v then dist (e u v) (e v u) else 0) ≤ _
  calc
    (1 / 2 : ℝ) *
        (∑ u : W, ∑ v : W,
          if T.Adj u v then dist (e u v) (e v u) else 0) ≤
        ∑ u : W, ∑ v : W, c u v := htotal
    _ = ∑ i : s, ∑ v : W,
        if T.Adj (Sum.inr i) v then
          dist (pos i) (p (Sum.inr i) v) else 0 := hsumc
    _ ≤ ∑ i : s, ((T.degree (Sum.inr i) : ℝ) - 1) * w i :=
      Finset.sum_le_sum fun i _ => hinc i

/-- Finite combinatorial core. The charge of a selected cover piece is its
degree minus two in a minimal connecting tree; unused pieces have charge zero. -/
private theorem exists_network_charges_of_nerve {m k : ℕ} (hm : 2 ≤ m)
    (D : Fin m → Set ℂ) (U : Fin k → Set ℂ) (w : Fin k → ℝ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hU : ∀ i, ∀ z ∈ U i, ‖z‖ ≤ 1)
    (hboundary : ∀ j i z, z ∈ D j → z ∈ U i → ‖z‖ = 1)
    (hw : ∀ i, 0 ≤ w i)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ w i)
    (hconn : (nerveGraph (Sum.elim D U)).Connected) :
    ∃ (n : ℕ) (N : Network m n) (a : Fin k → ℝ),
      N.Admissible (fun j => D j ∩ circleSet 1) ∧
      (∀ i, 0 ≤ a i) ∧
      (∑ i, a i) ≤ (m : ℝ) - 2 ∧
      N.length ≤ (∑ i, w i) + ∑ i, a i * w i := by
  classical
  obtain ⟨s, T, n, N, hT, hterm, hpiece, hN, hlen⟩ :=
    exists_pruned_tree_realization hm D U w hdisj hU hboundary hw hdiam hconn
  let c : s → ℝ := fun i => (T.degree (Sum.inr i) : ℝ) - 2
  let a : Fin k → ℝ := fun i =>
    ∑ t : s, if (t : Fin k) = i then c t else 0
  have hc : ∀ i : s, 0 ≤ c i := by
    intro i
    have hi : (2 : ℝ) ≤ (T.degree (Sum.inr i) : ℝ) := by
      exact_mod_cast hpiece i
    dsimp only [c]
    linarith only [hi]
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    dsimp only [a]
    apply Finset.sum_nonneg
    intro t ht
    by_cases h : (t : Fin k) = i
    · simpa [h] using hc t
    · simp [h]
  have hasum : (∑ i : Fin k, a i) = ∑ t : s, c t := by
    dsimp only [a]
    rw [Finset.sum_comm]
    simp
  have hcsum : (∑ i : s, c i) ≤ (m : ℝ) - 2 := by
    simpa only [c] using tree_free_degree_surplus_le T hT hterm
  have hcost :
      (∑ i : Fin k, a i * w i) = ∑ t : s, c t * w t := by
    dsimp only [a]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have hweight : (∑ i : s, w i) ≤ ∑ i : Fin k, w i := by
    calc
      (∑ i : s, w i) = ∑ i ∈ s, w i := by
        refine Finset.sum_bij (fun i _ => (i : Fin k)) ?_ ?_ ?_ ?_
        · intro i hi
          exact i.property
        · intro i hi j hj hij
          exact Subtype.ext hij
        · intro i hi
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        · intro i hi
          rfl
      _ ≤ ∑ i : Fin k, w i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        intro i hi hnot
        exact hw i
  have hlen' :
      N.length ≤ (∑ i : s, w i) + ∑ i : s, c i * w i := by
    calc
      N.length ≤ ∑ i : s, ((T.degree (Sum.inr i) : ℝ) - 1) * w i := hlen
      _ = (∑ i : s, w i) + ∑ i : s, c i * w i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [c]
        ring
  refine ⟨n, N, a, hN, ha, ?_, ?_⟩
  · rw [hasum]
    exact hcsum
  · rw [hcost]
    linarith only [hlen', hweight]

/-- Let `D j` be disjoint compact connected sets outside the open unit disk and `I` a compact set of finite length in the
    closed unit disk such that everything together is connected. Then for every `ε > 0` there is a network that joins the
    sets `D j ∩ S¹` and is at most `ε` longer than `I`. -/
theorem exists_network_le {m : ℕ} (hm : 2 ≤ m) {D : Fin m → Set ℂ} (hD : ∀ j, IsCompact (D j))
    (hDc : ∀ j, IsConnected (D j)) (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hout : ∀ j, ∀ z ∈ D j, 1 ≤ ‖z‖) {I : Set ℂ} (hI : IsCompact I) (hIsub : ∀ z ∈ I, ‖z‖ ≤ 1)
    (hconn : IsConnected ((⋃ j, D j) ∪ I)) (hfin : H1 I ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (N : Network m n), N.Admissible (fun j => D j ∩ circleSet 1) ∧ N.length ≤ H1Real I + ε := by
  classical
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδε : δ * ((m : ℝ) + 1) = ε := by
    dsimp only [δ]
    exact div_mul_cancel₀ ε (ne_of_gt hden)
  obtain ⟨k, U, w, hUc, hUne, hUeq, hw0, hwδ, hdiam, hwsum⟩ :=
    (hasSmallCovers_of_H1 hI hfin) δ hδ
  have hUi : ∀ i, U i ⊆ I := by
    intro i z hz
    rw [← hUeq]
    exact Set.mem_iUnion.mpr ⟨i, hz⟩
  have hcover :
      (⋃ a : Fin m ⊕ Fin k, Sum.elim D U a) = (⋃ j, D j) ∪ I := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
      cases a with
      | inl j =>
          exact Or.inl (Set.mem_iUnion.mpr ⟨j, ha⟩)
      | inr i =>
          exact Or.inr (hUi i ha)
    · rintro (hz | hz)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨Sum.inl j, hj⟩
      · have hz' : z ∈ ⋃ i, U i := by
          rw [hUeq]
          exact hz
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz'
        exact Set.mem_iUnion.mpr ⟨Sum.inr i, hi⟩
  have hG : (nerveGraph (Sum.elim D U)).Connected := by
    apply nerveGraph_connected
    · intro a
      cases a with
      | inl j => exact (hD j).isClosed
      | inr i => exact (hUc i).isClosed
    · intro a
      cases a with
      | inl j => exact (hDc j).nonempty
      | inr i => exact hUne i
    · rw [hcover]
      exact hconn
  have hUinside : ∀ i, ∀ z ∈ U i, ‖z‖ ≤ 1 := by
    intro i z hz
    exact hIsub z (hUi i hz)
  have hboundary : ∀ j i z, z ∈ D j → z ∈ U i → ‖z‖ = 1 := by
    intro j i z hzD hzU
    exact le_antisymm (hIsub z (hUi i hzU)) (hout j z hzD)
  obtain ⟨n, N, a, hN, ha, hasum, hlen⟩ :=
    exists_network_charges_of_nerve hm D U w hdisj hUinside hboundary hw0 hdiam hG
  have hcharge : (∑ i, a i * w i) ≤ ((m : ℝ) - 2) * δ := by
    calc
      (∑ i, a i * w i) ≤ ∑ i, a i * δ :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hwδ i) (ha i)
      _ = (∑ i, a i) * δ := by rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) - 2) * δ :=
        mul_le_mul_of_nonneg_right hasum hδ.le
  refine ⟨n, N, hN, ?_⟩
  calc
    N.length ≤ (∑ i, w i) + ((m : ℝ) - 2) * δ := by
      linarith only [hlen, hcharge]
    _ ≤ H1Real I + δ + ((m : ℝ) - 2) * δ := by
      linarith only [hwsum]
    _ ≤ H1Real I + ε := by
      nlinarith only [hδε, hδ.le]

end MPSHorseshoe.Network
end
