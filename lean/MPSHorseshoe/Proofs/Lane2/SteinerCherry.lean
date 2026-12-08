/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Proofs.Lane2.PolygonalSeparation
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit

/-!
# Geometry and Combinatorics of Planar Circle Steiner Trees

100%-unconditional geometric and combinatorial engine for `CircleSteinerTree`:
1. Handshaking Lemma (`nSteiner_eq_sub_two`), two-leaf theorem for finite trees (`tree_has_two_leaves`),
   and path-length lower bound (`length_ge_dist_of_path`, base case `k = 2`);
2. Planar non-interleaving of vertex-disjoint tree paths (`planar_paths_non_interleaving`, via
   `polygonal_crosscut_separates`);
3. Non-full splitting at a degree-2 terminal (`nonfull_split_tree`, feeding `lem_4_1_nonfull_split`);
4. `120°` force-balance algebra, Maximum Principle (`steiner_has_neighbor_gt`), and existence of
   two vertex-disjoint consecutive cherries (`full_has_two_cherries`);
5. Complex Melzak–Ptolemy cherry contraction (`cherry_contraction`) preserving `IsFull`, `IsPlanar`,
   and the exact length identity `T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ_i : ℂ)`.
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

lemma unitPt_add_two_pi (θ : ℝ) : unitPt (θ + 2 * Real.pi) = unitPt θ := by
  unfold unitPt; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by
  cases w <;> rfl

/-! ### Section 1: Handshaking Lemma, Two Leaves, and Path-Length Lower Bound -/

lemma deg_eq_degree {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    [DecidableRel T.graph.Adj] (v : Fin (k + T.nSteiner)) :
    T.deg v = T.graph.degree v := by
  classical
  unfold CircleSteinerTree.deg SimpleGraph.degree
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

lemma tree_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    ∑ v : V, G.degree v = 2 * (Fintype.card V - 1) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  omega

lemma tree_degree_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ G.degree v := by
  have hEx : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨w, hw⟩ := hEx
  obtain ⟨p, _, _⟩ := hT.existsUnique_path v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ =>
    have hmem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 hadj
    exact Finset.card_pos.2 ⟨u, hmem⟩

lemma tree_has_two_leaves {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.degree v₁ = 1 ∧ G.degree v₂ = 1 := by
  let L : Finset V := Finset.univ.filter (fun v => G.degree v = 1)
  have hLcard : 2 ≤ L.card := by
    by_contra hlt
    push Not at hlt
    have hSum : ∑ v : V, G.degree v = (∑ v ∈ L, G.degree v) + ∑ v ∈ Finset.univ \ L, G.degree v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hLsum : ∑ v ∈ L, G.degree v = L.card := by
      calc ∑ v ∈ L, G.degree v = ∑ _v ∈ L, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.1 hv).2)
        _ = L.card := by simp
    have hRsum : 2 * (Finset.univ \ L).card ≤ ∑ v ∈ Finset.univ \ L, G.degree v := by
      calc 2 * (Finset.univ \ L).card = ∑ _v ∈ Finset.univ \ L, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ L, G.degree v := Finset.sum_le_sum (fun v hv => by
            have hge1 := tree_degree_pos hT hcard v
            have hne1 : G.degree v ≠ 1 := fun h1 => (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
            omega)
    have hCardSdiff : (Finset.univ \ L).card = Fintype.card V - L.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hTot := tree_sum_degree hT
    have hLle : L.card ≤ Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ L)
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < L.card)
  exact ⟨v₁, v₂, hne, (Finset.mem_filter.1 hv₁).2, (Finset.mem_filter.1 hv₂).2⟩

lemma nSteiner_eq_sub_two {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hFull : T.IsFull) : T.nSteiner = k - 2 := by
  classical
  have hSum := tree_sum_degree T.isTree
  rw [Fintype.card_fin] at hSum
  have hSplit : (∑ v : Fin (k + T.nSteiner), T.graph.degree v) =
      (∑ i : Fin k, T.graph.degree ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩) +
      (∑ j : Fin T.nSteiner, T.graph.degree ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) := by
    rw [Fin.sum_univ_add]
    congr 1
  have hTerm : (∑ i : Fin k, T.graph.degree ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩) = k := by
    calc _ = ∑ _i : Fin k, 1 := Finset.sum_congr rfl (fun i _ => by rw [← deg_eq_degree]; exact hFull.2.1 i)
      _ = k := by simp
  have hStein : (∑ j : Fin T.nSteiner, T.graph.degree ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) = 3 * T.nSteiner := by
    calc _ = ∑ _j : Fin T.nSteiner, 3 := Finset.sum_congr rfl (fun j _ => by
          rw [← deg_eq_degree]; exact (hFull.2.2 j).2.1)
      _ = 3 * T.nSteiner := by simp [mul_comm]
  have hk2 := S.hk
  omega

/-- Symmetric ordered dart set of a walk in a finite graph. -/
noncomputable def walkPairs {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, G.Walk u v → Finset (Fin n × Fin n)
  | _, _, SimpleGraph.Walk.nil => ∅
  | a, _, SimpleGraph.Walk.cons (v := b) _ q =>
      open Classical in insert (a, b) (insert (b, a) (walkPairs q))

lemma mem_walkPairs_support {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (p : G.Walk u v) {e : Fin n × Fin n},
      e ∈ walkPairs p → e.1 ∈ p.support ∧ e.2 ∈ p.support
  | _, _, SimpleGraph.Walk.nil, _, he => by simp [walkPairs] at he
  | a, _, SimpleGraph.Walk.cons (v := b) _ q, e, he => by
      classical
      simp only [walkPairs, Finset.mem_insert] at he
      rw [SimpleGraph.Walk.support_cons]
      rcases he with rfl | rfl | hq
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ q.start_mem_support⟩
      · exact ⟨List.mem_cons_of_mem _ q.start_mem_support, List.mem_cons_self⟩
      · have h := mem_walkPairs_support q hq
        exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩

lemma two_mul_dist_le_walkPairs {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    [DecidableRel T.graph.Adj] :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v), p.IsPath →
      2 * dist (T.pos u) (T.pos v) ≤
        ∑ e ∈ walkPairs p, if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0
  | u, _, SimpleGraph.Walk.nil, _ => by simp [walkPairs]
  | a, v, SimpleGraph.Walk.cons (v := b) hadj q, hp => by
      have hq : q.IsPath := hp.of_cons
      have haNot : a ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj q).1 hp |>.2
      have hne : a ≠ b := T.graph.ne_of_adj hadj
      have h1Not : (a, b) ∉ walkPairs q := fun h => haNot (mem_walkPairs_support q h).1
      have h2Not : (b, a) ∉ walkPairs q := fun h => haNot (mem_walkPairs_support q h).2
      have hpairNe : (a, b) ≠ (b, a) := fun h => hne (congrArg Prod.fst h)
      have hSum : (∑ e ∈ walkPairs (SimpleGraph.Walk.cons hadj q),
          if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0) =
          2 * dist (T.pos a) (T.pos b) +
          ∑ e ∈ walkPairs q, if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0 := by
        simp only [walkPairs]
        rw [Finset.sum_insert (by simp [hpairNe, h1Not]), Finset.sum_insert h2Not]
        simp only [hadj, hadj.symm, ↓reduceIte, dist_comm (T.pos b) (T.pos a)]
        ring
      rw [hSum]
      have hIH := two_mul_dist_le_walkPairs T q hq
      have htri := dist_triangle (T.pos a) (T.pos b) (T.pos v)
      linarith

lemma dist_le_length_of_tree {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (u v : Fin (k + T.nSteiner)) : dist (T.pos u) (T.pos v) ≤ T.length := by
  classical
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path u v
  have h1 := two_mul_dist_le_walkPairs T p hp
  have h2 : (∑ e ∈ walkPairs p, if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0) ≤
      ∑ e : Fin (k + T.nSteiner) × Fin (k + T.nSteiner),
        if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro e _ _
    split_ifs <;> [exact dist_nonneg; exact le_rfl]
  have h3 : (∑ e : Fin (k + T.nSteiner) × Fin (k + T.nSteiner),
        if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0) = 2 * T.length := by
    unfold CircleSteinerTree.length
    rw [Fintype.sum_prod_type]
    ring
  linarith

lemma master_base_k2 (W : ℝ → ℝ) (hW : AdmissibleW W)
    (S : CircleTerminals 2) (iMax : Fin 2) (hiMax : IsMaxGapIdx S iMax)
    (T : CircleSteinerTree S) :
    gapSumOmit W S iMax < T.length := by
  let iOther : Fin 2 := if iMax = 0 then 1 else 0
  have hne : iOther ≠ iMax := by fin_cases iMax <;> simp [iOther]
  have hErase : (Finset.univ : Finset (Fin 2)).erase iMax = {iOther} := by
    ext j; fin_cases iMax <;> fin_cases j <;> simp [iOther]
  have hGapSum : gapSumOmit W S iMax = W (halfGap S iOther) := by
    unfold gapSumOmit; rw [hErase, Finset.sum_singleton]
  have hPos : 0 < halfGap S iOther := halfGap_pos S iOther
  have hLe : halfGap S iOther ≤ Real.pi / 2 := halfGap_le_pi_div_two_of_ne_max S hiMax hne
  have hA2 : W (halfGap S iOther) < 2 * Real.sin (halfGap S iOther) := hW.2.2.2.1 _ hPos hLe
  have hDist : 2 * Real.sin (halfGap S iOther) =
      dist (T.pos ⟨0, by omega⟩) (T.pos ⟨1, by omega⟩) := by
    rw [T.pos_terminal ⟨0, by omega⟩, T.pos_terminal ⟨1, by omega⟩, dist_unitPt_eq]
    have hsin_eq : |Real.sin ((S.angle ⟨0, by omega⟩ - S.angle ⟨1, by omega⟩) / 2)| =
        Real.sin (halfGap S iOther) := by
      have h0 : halfGap S 0 = (S.angle 1 - S.angle 0) / 2 := by
        simp [halfGap]
      have h1 : halfGap S 1 = (S.angle 0 + 2 * Real.pi - S.angle 1) / 2 := by
        simp [halfGap]
      have hsin_nn : 0 ≤ Real.sin (halfGap S iOther) :=
        Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hPos, by linarith [Real.pi_pos]⟩
      have h01 : iMax = 0 ∨ iMax = 1 := by
        have := iMax.isLt; by_cases h : iMax.val = 0
        · left; exact Fin.ext h
        · right; exact Fin.ext (by omega)
      rcases h01 with rfl | rfl
      · simp only [iOther, ↓reduceIte] at hsin_nn ⊢
        have hEq : (S.angle ⟨0, by omega⟩ - S.angle ⟨1, by omega⟩) / 2 = halfGap S 1 - Real.pi := by
          change (S.angle 0 - S.angle 1) / 2 = _; rw [h1]; ring
        rw [hEq, Real.sin_sub_pi, abs_neg, abs_of_nonneg hsin_nn]
      · simp only [iOther, Fin.isValue, one_ne_zero, ↓reduceIte] at hsin_nn ⊢
        have hEq : (S.angle ⟨0, by omega⟩ - S.angle ⟨1, by omega⟩) / 2 = -halfGap S 0 := by
          change (S.angle 0 - S.angle 1) / 2 = _; rw [h0]; ring
        rw [hEq, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    rw [hsin_eq]
  have hLen := dist_le_length_of_tree T ⟨0, by omega⟩ ⟨1, by omega⟩
  linarith

/-! ### Section 2: Planar Non-Interleaving of Vertex-Disjoint Tree Paths -/

/-- Edge-only polygonal trace of a walk (empty for `nil`, union of closed segments for length `≥ 1`). -/
def walkEdgeTrace {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) :
    ∀ {u v : Fin (k + T.nSteiner)}, T.graph.Walk u v → Set ℂ
  | _, _, SimpleGraph.Walk.nil => ∅
  | a, _, SimpleGraph.Walk.cons (v := b) _ q => cSeg (T.pos a) (T.pos b) ∪ walkEdgeTrace T q

lemma start_mem_walkEdgeTrace {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v), 1 ≤ p.length →
      T.pos u ∈ walkEdgeTrace T p
  | _, _, SimpleGraph.Walk.nil, h => by simp at h
  | _, _, SimpleGraph.Walk.cons _ _, _ => Or.inl (left_mem_cSeg _ _)

lemma end_mem_walkEdgeTrace {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v), 1 ≤ p.length →
      T.pos v ∈ walkEdgeTrace T p
  | _, _, SimpleGraph.Walk.nil, h => by simp at h
  | _, _, SimpleGraph.Walk.cons _ SimpleGraph.Walk.nil, _ => Or.inl (right_mem_cSeg _ _)
  | _, _, SimpleGraph.Walk.cons _ (SimpleGraph.Walk.cons h' q'), _ =>
      Or.inr (end_mem_walkEdgeTrace T (SimpleGraph.Walk.cons h' q') (by simp))

lemma walkEdgeTrace_subset_closedDisk {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v), walkEdgeTrace T p ⊆ closedDisk 1
  | _, _, SimpleGraph.Walk.nil => Set.empty_subset _
  | a, _, SimpleGraph.Walk.cons (v := b) _ q => by
      refine Set.union_subset ?_ (walkEdgeTrace_subset_closedDisk T q)
      rintro z ⟨t, ht, rfl⟩
      simp only [closedDisk, Metric.mem_closedBall, dist_zero_right]
      calc ‖(1 - t) • T.pos a + t • T.pos b‖
          ≤ ‖(1 - t) • T.pos a‖ + ‖t • T.pos b‖ := norm_add_le _ _
        _ = (1 - t) * ‖T.pos a‖ + t * ‖T.pos b‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (T.pos_in_disk a) (by linarith [ht.2]))
            (mul_le_mul_of_nonneg_left (T.pos_in_disk b) ht.1)
        _ = 1 := by ring

lemma cSeg_isPreconnected (p q : ℂ) : IsPreconnected (cSeg p q) := by
  have hEq : cSeg p q = (fun t : ℝ => (1 - t) • p + t • q) '' Set.Icc (0 : ℝ) 1 := by
    ext z; simp [cSeg, eq_comm]
  rw [hEq]
  exact isPreconnected_Icc.image _
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn

lemma walkEdgeTrace_isPreconnected {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v), IsPreconnected (walkEdgeTrace T p)
  | _, _, SimpleGraph.Walk.nil => isPreconnected_empty
  | a, _, SimpleGraph.Walk.cons (v := b) _ SimpleGraph.Walk.nil => by
      simpa [walkEdgeTrace] using cSeg_isPreconnected (T.pos a) (T.pos b)
  | a, _, SimpleGraph.Walk.cons (v := b) _ (SimpleGraph.Walk.cons h' q') =>
      (cSeg_isPreconnected (T.pos a) (T.pos b)).union (T.pos b)
        (right_mem_cSeg _ _)
        (start_mem_walkEdgeTrace T (SimpleGraph.Walk.cons h' q') (by simp))
        (walkEdgeTrace_isPreconnected T (SimpleGraph.Walk.cons h' q'))

lemma walkEdgeTrace_disjoint_edge {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hPlanar : T.IsPlanar) {w z : Fin (k + T.nSteiner)} (hwz : T.graph.Adj w z) :
    ∀ {u v : Fin (k + T.nSteiner)} (p : T.graph.Walk u v),
      (∀ x ∈ p.support, x ≠ w ∧ x ≠ z) →
      Disjoint (walkEdgeTrace T p) (cSeg (T.pos w) (T.pos z))
  | _, _, SimpleGraph.Walk.nil, _ => Set.empty_disjoint _
  | a, _, SimpleGraph.Walk.cons (v := b) hadj q, hdisj => by
      refine Set.disjoint_union_left.2 ⟨?_, walkEdgeTrace_disjoint_edge T hPlanar hwz q (fun x hx =>
        hdisj x (List.mem_cons_of_mem _ hx))⟩
      have ha : a ≠ w ∧ a ≠ z := hdisj a List.mem_cons_self
      have hb : b ≠ w ∧ b ≠ z := hdisj b (List.mem_cons_of_mem _ q.start_mem_support)
      have hDisjSet : ({a, b} : Set (Fin (k + T.nSteiner))) ∩ {w, z} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_or]
        rintro (rfl | rfl) <;> [exact ha; exact hb]
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      exact hPlanar.1 a b w z hadj hwz hDisjSet t₁ ht₁ t₂ ht₂ heq

lemma walk_support_adj {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length),
      G.Adj (p.support.get ⟨i, by omega⟩) (p.support.get ⟨i + 1, hi⟩)
  | _, _, SimpleGraph.Walk.nil, i, hi => by simp at hi
  | a, _, SimpleGraph.Walk.cons (v := b) hadj q, 0, hi => by
      have h0 : (SimpleGraph.Walk.cons hadj q).support.get ⟨0, by omega⟩ = a := rfl
      have h1 : (SimpleGraph.Walk.cons hadj q).support.get ⟨1, hi⟩ = b := by
        cases q <;> rfl
      rw [h0, h1]; exact hadj
  | a, _, SimpleGraph.Walk.cons (v := b) hadj q, i + 1, hi => by
      have hlen : (SimpleGraph.Walk.cons hadj q).support.length = q.support.length + 1 := by
        simp [SimpleGraph.Walk.support_cons]
      exact walk_support_adj q i (by omega)

/-- **Planar Non-Interleaving of Vertex-Disjoint Tree Paths:**
    In any planar `CircleSteinerTree S`, if a walk `p` joins terminals `a, b` (`S.angle a < S.angle b`)
    and a walk `q` joins terminals `c, d` with `p.support` and `q.support` disjoint, then
    `c` and `d` cannot lie in opposite open arcs of `S¹ \ {a, b}`! -/
lemma planar_paths_non_interleaving {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hPlanar : T.IsPlanar)
    {a b c d : Fin k}
    (p : T.graph.Walk ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩
                      ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩)
    (q : T.graph.Walk ⟨c.val, Nat.lt_add_right T.nSteiner c.isLt⟩
                      ⟨d.val, Nat.lt_add_right T.nSteiner d.isLt⟩)
    (hDisj : ∀ x ∈ p.support, x ∉ q.support)
    (hab : S.angle a < S.angle b)
    (hc : S.angle a < S.angle c ∧ S.angle c < S.angle b)
    (hd : (S.angle b < S.angle d ∧ S.angle d < S.angle a + 2 * Real.pi) ∨
          (S.angle d < S.angle a)) : False := by
  have hab_ne : a ≠ b := fun h => by subst h; linarith
  have hcd_ne : c ≠ d := by
    intro h; subst h; rcases hd with hd | hd <;> linarith [hc.1, hc.2]
  have hWalkPos : ∀ {u v : Fin (k + T.nSteiner)} (w : T.graph.Walk u v), u ≠ v →
      1 ≤ w.length ∧ 2 ≤ w.support.length := fun w hne => by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_support]
  have hWalkHead : ∀ {u v : Fin (k + T.nSteiner)} (w : T.graph.Walk u v) (h : 0 < w.support.length),
      w.support[0]'h = u := fun w _ => by cases w <;> rfl
  have hab_v : (⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ : Fin (k + T.nSteiner)) ≠
      ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ := fun h => hab_ne (Fin.ext (congrArg (Fin.val : Fin (k + T.nSteiner) → ℕ) h))
  have hcd_v : (⟨c.val, Nat.lt_add_right T.nSteiner c.isLt⟩ : Fin (k + T.nSteiner)) ≠
      ⟨d.val, Nat.lt_add_right T.nSteiner d.isLt⟩ := fun h => hcd_ne (Fin.ext (congrArg (Fin.val : Fin (k + T.nSteiner) → ℕ) h))
  have hp_len : 2 ≤ p.support.length := (hWalkPos p hab_v).2
  have hq_len : 1 ≤ q.length := (hWalkPos q hcd_v).1
  let γ : List ℂ := p.support.map T.pos
  have hγLenEq : γ.length = p.support.length := List.length_map _
  have hγ_len : 2 ≤ γ.length := by rw [hγLenEq]; exact hp_len
  have hStart : γ.get ⟨0, by omega⟩ = unitPt (S.angle a) := by
    simp only [γ, List.get_eq_getElem, List.getElem_map]
    rw [hWalkHead p (by omega), T.pos_terminal a]
  have hEnd : γ.get ⟨γ.length - 1, by omega⟩ = unitPt (S.angle b) := by
    simp only [γ, List.get_eq_getElem, List.getElem_map, List.length_map]
    have hL : p.support[p.support.length - 1]'(by omega) = ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ := by
      have := p.getLast_support
      rw [List.getLast_eq_getElem] at this
      exact this
    rw [hL, T.pos_terminal b]
  have hβ2pi : S.angle b - S.angle a < 2 * Real.pi := by
    have h0 : S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤ S.angle a :=
      S.strictMono.monotone (Nat.zero_le a.val)
    have hlast : S.angle b ≤ S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
      S.strictMono.monotone (by change b.val ≤ k - 1; omega)
    linarith [S.span_lt]
  have hbd2pi : S.angle b - S.angle d < 2 * Real.pi := by
    have h0 : S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤ S.angle d :=
      S.strictMono.monotone (Nat.zero_le d.val)
    have hlast : S.angle b ≤ S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
      S.strictMono.monotone (by change b.val ≤ k - 1; omega)
    linarith [S.span_lt]
  let θ₂ : ℝ := if S.angle d < S.angle a then S.angle d + 2 * Real.pi else S.angle d
  have hθ2 : S.angle b < θ₂ ∧ θ₂ < S.angle a + 2 * Real.pi := by
    dsimp only [θ₂]
    split_ifs with hlt
    · constructor <;> linarith
    · rcases hd with hd | hd
      · exact hd
      · exact absurd hd hlt
  have huθ2 : unitPt θ₂ = unitPt (S.angle d) := by
    dsimp only [θ₂]
    split_ifs
    · exact unitPt_add_two_pi (S.angle d)
    · rfl
  refine polygonal_crosscut_separates γ hγ_len (S.angle a) (S.angle b) (by linarith) hβ2pi
    hStart hEnd ?_ ?_ (S.angle c) θ₂ hc hθ2 (walkEdgeTrace T q)
    (walkEdgeTrace_isPreconnected T q) (walkEdgeTrace_subset_closedDisk T q) ?_ ?_ ?_
  · intro i t ht
    have hi' : i.val + 1 < p.support.length := by have := i.isLt; omega
    have hadj := walk_support_adj p i.val hi'
    simp only [γ, List.get_eq_getElem, List.getElem_map]
    exact hPlanar.2 _ _ hadj t ht
  · intro i
    simp only [γ, List.get_eq_getElem, List.getElem_map]
    exact T.pos_in_disk _
  · intro i
    have hi' : i.val + 1 < p.support.length := by have := i.isLt; omega
    have hadj := walk_support_adj p i.val hi'
    simp only [γ, List.get_eq_getElem, List.getElem_map]
    refine walkEdgeTrace_disjoint_edge T hPlanar hadj q (fun x hx => ⟨?_, ?_⟩)
    · intro hEq; subst hEq; exact hDisj _ (List.get_mem p.support _) hx
    · intro hEq; subst hEq; exact hDisj _ (List.get_mem p.support _) hx
  · rw [← T.pos_terminal c]; exact start_mem_walkEdgeTrace T q hq_len
  · rw [huθ2, ← T.pos_terminal d]; exact end_mem_walkEdgeTrace T q hq_len

/-! ### Section 2b: Cyclic Shift of `CircleTerminals` and `CircleSteinerTree` -/

/-- Cyclically shift `S : CircleTerminals k` so that terminal `r` becomes index `0`,
    preserving every `unitPt`, every `halfGap`, and `gapSumOmit`! -/
noncomputable def shiftTerminals {k : ℕ} (S : CircleTerminals k) (r : Fin k) : CircleTerminals k where
  hk := S.hk
  angle := fun i =>
    if h : i.val + r.val < k then S.angle ⟨i.val + r.val, h⟩
    else S.angle ⟨i.val + r.val - k, by have := i.isLt; have := r.isLt; omega⟩ + 2 * Real.pi
  strictMono := by
    intro a b hab
    have hlt : a.val < b.val := hab
    have ha := a.isLt; have hb := b.isLt; have hr := r.isLt
    dsimp only
    split_ifs with h1 h2 h2
    · exact S.strictMono (by change a.val + r.val < b.val + r.val; omega)
    · have hle1 : S.angle ⟨a.val + r.val, h1⟩ ≤
          S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
        S.strictMono.monotone (by change a.val + r.val ≤ k - 1; omega)
      have hle2 : S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤
          S.angle ⟨b.val + r.val - k, by omega⟩ :=
        S.strictMono.monotone (Nat.zero_le _)
      linarith [S.span_lt]
    · omega
    · have := S.strictMono (show (⟨a.val + r.val - k, by omega⟩ : Fin k) < ⟨b.val + r.val - k, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
      linarith
  span_lt := by
    have hk := S.hk; have hr := r.isLt
    dsimp only
    by_cases hr0 : r.val = 0
    · have h1 : k - 1 + r.val < k := by omega
      have h2 : 0 + r.val < k := by omega
      have hEq1 : (⟨k - 1 + r.val, h1⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp [hr0])
      have hEq2 : (⟨0 + r.val, h2⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp [hr0])
      simp only [h1, h2, ↓reduceDIte, hEq1, hEq2]
      exact S.span_lt
    · have h1 : ¬(k - 1 + r.val < k) := by omega
      have h2 : 0 + r.val < k := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hlt : S.angle ⟨k - 1 + r.val - k, by omega⟩ < S.angle ⟨0 + r.val, h2⟩ :=
        S.strictMono (by change k - 1 + r.val - k < 0 + r.val; omega)
      linarith

lemma unitPt_shiftTerminals {k : ℕ} (S : CircleTerminals k) (r i : Fin k) :
    unitPt ((shiftTerminals S r).angle i) =
      unitPt (S.angle ⟨(i.val + r.val) % k, Nat.mod_lt _ (by have := S.hk; omega)⟩) := by
  have hi := i.isLt; have hr := r.isLt
  simp only [shiftTerminals]
  split_ifs with h
  · congr 2; exact Fin.ext (Nat.mod_eq_of_lt h).symm
  · rw [unitPt_add_two_pi]; congr 2
    apply Fin.ext
    have : (i.val + r.val) % k = i.val + r.val - k := by
      conv_lhs => rw [show i.val + r.val = (i.val + r.val - k) + k by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact this.symm

lemma halfGap_shiftTerminals {k : ℕ} (S : CircleTerminals k) (r i : Fin k) :
    halfGap (shiftTerminals S r) i =
      halfGap S ⟨(i.val + r.val) % k, Nat.mod_lt _ (by have := S.hk; omega)⟩ := by
  have hi := i.isLt; have hr := r.isLt; have hk := S.hk
  unfold halfGap
  simp only [shiftTerminals]
  by_cases h1 : i.val + 1 < k
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.val + 1 + r.val < k
    · have h2a : i.val + r.val < k := by omega
      have h2b : (i.val + r.val) % k + 1 < k := by rw [Nat.mod_eq_of_lt h2a]; omega
      simp only [h2, h2a, h2b, ↓reduceDIte]
      have hA : (⟨i.val + 1 + r.val, h2⟩ : Fin k) = ⟨(i.val + r.val) % k + 1, h2b⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt h2a]; omega)
      have hB : (⟨i.val + r.val, h2a⟩ : Fin k) = ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt h2a])
      rw [hA, hB]
    · by_cases h3 : i.val + r.val < k
      · have h3eq : i.val + r.val = k - 1 := by omega
        have hmod : (i.val + r.val) % k = k - 1 := by rw [Nat.mod_eq_of_lt h3, h3eq]
        have hnot : ¬((i.val + r.val) % k + 1 < k) := by omega
        simp only [h2, h3, hnot, ↓reduceDIte]
        have hA : (⟨i.val + 1 + r.val - k, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        have hB : (⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + r.val, h3⟩ := Fin.ext (Nat.mod_eq_of_lt h3)
        rw [hA, hB]
      · have hmod : (i.val + r.val) % k = i.val + r.val - k := by
          conv_lhs => rw [show i.val + r.val = (i.val + r.val - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt2 : (i.val + r.val) % k + 1 < k := by omega
        simp only [h2, h3, hlt2, ↓reduceDIte]
        have hA : (⟨i.val + 1 + r.val - k, by omega⟩ : Fin k) = ⟨(i.val + r.val) % k + 1, hlt2⟩ := Fin.ext (by simp; omega)
        have hB : (⟨i.val + r.val - k, by omega⟩ : Fin k) = ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp; omega)
        rw [hA, hB]; ring
  · have hiLast : i.val = k - 1 := by omega
    simp only [h1, ↓reduceDIte]
    by_cases hr0 : r.val = 0
    · have hmod : (i.val + r.val) % k = k - 1 := by rw [hiLast, hr0, add_zero, Nat.mod_eq_of_lt (by omega)]
      have hnot : ¬((i.val + r.val) % k + 1 < k) := by omega
      have hlt0 : 0 + r.val < k := by omega
      have hlti : i.val + r.val < k := by omega
      simp only [hnot, hlt0, hlti, ↓reduceDIte]
      have hA : (⟨0 + r.val, hlt0⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp [hr0])
      have hB : (⟨i.val + r.val, hlti⟩ : Fin k) = ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp; omega)
      rw [hA, hB]
    · have hmod : (i.val + r.val) % k = r.val - 1 := by
        rw [show i.val + r.val = (r.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hlt : (i.val + r.val) % k + 1 < k := by omega
      have hlt0 : 0 + r.val < k := by omega
      have hnoti : ¬(i.val + r.val < k) := by omega
      simp only [hlt, hlt0, hnoti, ↓reduceDIte]
      have hA : (⟨0 + r.val, hlt0⟩ : Fin k) = ⟨(i.val + r.val) % k + 1, hlt⟩ := Fin.ext (by simp; omega)
      have hB : (⟨i.val + r.val - k, by omega⟩ : Fin k) = ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp; omega)
      rw [hA, hB]; ring

/-- Vertex permutation on `Fin (k + n)` shifting terminals `0..k-1` cyclically by `r` and fixing Steiner indices `k..k+n-1`. -/
def shiftPerm {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (r : Fin k) : Fin (k + n) ≃ Fin (k + n) where
  toFun v :=
    if h : v.val < k then ⟨(v.val + r.val) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k n)⟩
    else v
  invFun v :=
    if h : v.val < k then ⟨(v.val + k - r.val) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k n)⟩
    else v
  left_inv v := by
    have hr := r.isLt
    by_cases hv : v.val < k
    · have h1 : (v.val + r.val) % k < k := Nat.mod_lt _ (by omega)
      simp only [hv, h1, ↓reduceDIte]
      apply Fin.ext; dsimp only
      by_cases hsum : v.val + r.val < k
      · rw [Nat.mod_eq_of_lt hsum]
        have hEq : v.val + r.val + k - r.val = v.val + k := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      · have hMod : (v.val + r.val) % k = v.val + r.val - k := by
          conv_lhs => rw [show v.val + r.val = (v.val + r.val - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hMod]
        have hEq : v.val + r.val - k + k - r.val = v.val := by omega
        rw [hEq, Nat.mod_eq_of_lt hv]
    · simp only [hv, ↓reduceDIte]
  right_inv v := by
    have hr := r.isLt
    by_cases hv : v.val < k
    · have h1 : (v.val + k - r.val) % k < k := Nat.mod_lt _ (by omega)
      simp only [hv, h1, ↓reduceDIte]
      apply Fin.ext; dsimp only
      by_cases hle : r.val ≤ v.val
      · have hMod : (v.val + k - r.val) % k = v.val - r.val := by
          have hSp : v.val + k - r.val = (v.val - r.val) + k := by omega
          rw [hSp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hMod]
        have hEq : v.val - r.val + r.val = v.val := by omega
        rw [hEq, Nat.mod_eq_of_lt hv]
      · have hMod : (v.val + k - r.val) % k = v.val + k - r.val := Nat.mod_eq_of_lt (by omega)
        rw [hMod]
        have hEq : v.val + k - r.val + r.val = v.val + k := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    · simp only [hv, ↓reduceDIte]

/-- Reindex a `CircleSteinerTree S` onto `shiftTerminals S r` with identical `length`, `IsFull`, `IsPlanar`, `IsMinimalPlanar`. -/
noncomputable def shiftTree {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k) :
    CircleSteinerTree (shiftTerminals S r) :=
  let perm := shiftPerm S.hk T.nSteiner r
  let G' : SimpleGraph (Fin (k + T.nSteiner)) :=
    { Adj := fun u v => T.graph.Adj (perm u) (perm v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => T.graph.loopless.irrefl (perm u) h⟩ }
  let eIso : T.graph ≃g G' :=
    { toEquiv := perm.symm
      map_rel_iff' := by intro u v; simp only [G', Equiv.apply_symm_apply] }
  { nSteiner := T.nSteiner
    graph := G'
    isTree := by
      rw [SimpleGraph.isTree_iff_existsUnique_path]
      have hT0 := (SimpleGraph.isTree_iff_existsUnique_path).1 T.isTree
      refine ⟨⟨eIso (Classical.choice hT0.1)⟩, fun a b => ?_⟩
      obtain ⟨p, hp, huniq⟩ := hT0.2 (eIso.symm a) (eIso.symm b)
      let p' : G'.Walk a b := (p.map eIso.toHom).copy (eIso.apply_symm_apply a) (eIso.apply_symm_apply b)
      have hp' : p'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
        exact hp.support_nodup.map eIso.injective
      refine ⟨p', hp', fun q hq => ?_⟩
      have h1 : q.map eIso.symm.toHom = p := huniq (q.map eIso.symm.toHom) (hq.map eIso.symm.injective)
      have h2 : p'.map eIso.symm.toHom = p := huniq (p'.map eIso.symm.toHom) (hp'.map eIso.symm.injective)
      have hM := congrArg SimpleGraph.Walk.support (h1.trans h2.symm)
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hM
      exact SimpleGraph.Walk.ext_support (List.map_injective_iff.2 eIso.symm.injective hM)
    pos := fun v => T.pos (perm v)
    pos_terminal := fun i => by
      simp only [perm, shiftPerm, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]
      rw [unitPt_shiftTerminals, ← T.pos_terminal ⟨(i.val + r.val) % k, Nat.mod_lt _ (by have := S.hk; omega)⟩]
    pos_in_disk := fun v => T.pos_in_disk (perm v) }

lemma shiftTree_length {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k) :
    (shiftTree T r).length = T.length := by
  classical
  unfold CircleSteinerTree.length shiftTree
  dsimp only
  congr 1
  let perm := shiftPerm S.hk T.nSteiner r
  calc (∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner),
          if T.graph.Adj (perm u) (perm v) then dist (T.pos (perm u)) (T.pos (perm v)) else 0)
      = ∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner),
          if T.graph.Adj (perm u) v then dist (T.pos (perm u)) (T.pos v) else 0 := by
        congr 1; ext u; exact Equiv.sum_comp perm (fun v => if T.graph.Adj (perm u) v then dist (T.pos (perm u)) (T.pos v) else 0)
    _ = ∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner),
          if T.graph.Adj u v then dist (T.pos u) (T.pos v) else 0 :=
        Equiv.sum_comp perm (fun u => ∑ v, if T.graph.Adj u v then dist (T.pos u) (T.pos v) else 0)

lemma shiftTerminals_gapSumOmit (W : ℝ → ℝ) {k : ℕ} (S : CircleTerminals k) (r iMax : Fin k)
    (hiMax : IsMaxGapIdx S iMax) :
    let iMax' : Fin k := ⟨(iMax.val + k - r.val) % k, Nat.mod_lt _ (by have := S.hk; omega)⟩
    IsMaxGapIdx (shiftTerminals S r) iMax' ∧
    gapSumOmit W (shiftTerminals S r) iMax' = gapSumOmit W S iMax := by
  have hk := S.hk; have hr := r.isLt; have hm := iMax.isLt
  let rotFin : Fin k ≃ Fin k :=
    { toFun := fun i => ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + k - r.val) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        have hi := i.isLt; apply Fin.ext; dsimp only
        by_cases h : i.val + r.val < k
        · rw [Nat.mod_eq_of_lt h]
          have hEq : i.val + r.val + k - r.val = i.val + k := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hMod : (i.val + r.val) % k = i.val + r.val - k := by
            conv_lhs => rw [show i.val + r.val = (i.val + r.val - k) + k by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hMod]
          have hEq : i.val + r.val - k + k - r.val = i.val := by omega
          rw [hEq, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        have hi := i.isLt; apply Fin.ext; dsimp only
        by_cases h : r.val ≤ i.val
        · have hMod : (i.val + k - r.val) % k = i.val - r.val := by
            have hSp : i.val + k - r.val = (i.val - r.val) + k := by omega
            rw [hSp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hMod]
          have hEq : i.val - r.val + r.val = i.val := by omega
          rw [hEq, Nat.mod_eq_of_lt hi]
        · have hMod : (i.val + k - r.val) % k = i.val + k - r.val := Nat.mod_eq_of_lt (by omega)
          rw [hMod]
          have hEq : i.val + k - r.val + r.val = i.val + k := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  let iMax' : Fin k := rotFin.symm iMax
  have hRotMax : rotFin iMax' = iMax := rotFin.apply_symm_apply iMax
  constructor
  · intro j
    rw [halfGap_shiftTerminals, halfGap_shiftTerminals]
    change halfGap S (rotFin j) ≤ halfGap S (rotFin iMax')
    rw [hRotMax]
    exact hiMax (rotFin j)
  · unfold gapSumOmit
    refine Finset.sum_bij (fun i _ => rotFin i) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hi).1 (rotFin.injective (h.trans hRotMax.symm)), Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ h; exact rotFin.injective h
    · intro j hj
      refine ⟨rotFin.symm j, Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj).1 ?_, Finset.mem_univ _⟩,
        rotFin.apply_symm_apply j⟩
      have h' : rotFin (rotFin.symm j) = rotFin iMax' := congrArg rotFin h
      rwa [rotFin.apply_symm_apply, hRotMax] at h'
    · intro i _; rw [halfGap_shiftTerminals]; rfl

lemma shiftTree_isPlanar {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k)
    (hP : T.IsPlanar) : (shiftTree T r).IsPlanar := by
  let perm := shiftPerm S.hk T.nSteiner r
  refine ⟨?_, ?_⟩
  · intro u v w z huv hwz hDisj t₁ ht₁ t₂ ht₂
    have hDisj' : ({perm u, perm v} : Set (Fin (k + T.nSteiner))) ∩ {perm w, perm z} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_or]
      rintro (rfl | rfl)
      · constructor
        · intro h; have hEq := perm.injective h; have hIn : u ∈ ({u, v} : Set _) ∩ {w, z} := by simp [hEq]
          rw [hDisj] at hIn; exact hIn
        · intro h; have hEq := perm.injective h; have hIn : u ∈ ({u, v} : Set _) ∩ {w, z} := by simp [hEq]
          rw [hDisj] at hIn; exact hIn
      · constructor
        · intro h; have hEq := perm.injective h; have hIn : v ∈ ({u, v} : Set _) ∩ {w, z} := by simp [hEq]
          rw [hDisj] at hIn; exact hIn
        · intro h; have hEq := perm.injective h; have hIn : v ∈ ({u, v} : Set _) ∩ {w, z} := by simp [hEq]
          rw [hDisj] at hIn; exact hIn
    exact hP.1 (perm u) (perm v) (perm w) (perm z) huv hwz hDisj' t₁ ht₁ t₂ ht₂
  · intro u v huv t ht
    exact hP.2 _ _ huv t ht

lemma shiftTree_isMinimalPlanar {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k)
    (hMin : T.IsMinimalPlanar) : (shiftTree T r).IsMinimalPlanar := by
  classical
  have hk := S.hk
  let perm := shiftPerm S.hk T.nSteiner r
  have hDegEq : ∀ v : Fin (k + (shiftTree T r).nSteiner), (shiftTree T r).deg v = T.deg (perm v) := by
    intro v
    unfold CircleSteinerTree.deg
    refine Finset.card_bij (fun w _ => perm w) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
    · intro w₁ _ w₂ _ h; exact perm.injective h
    · intro w hw
      exact ⟨perm.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        change T.graph.Adj (perm v) (perm (perm.symm w))
        simpa using (Finset.mem_filter.1 hw).2⟩, perm.apply_symm_apply w⟩
  refine ⟨shiftTree_isPlanar T r hMin.1, fun u v huv => hMin.2.1 _ _ huv, ?_, ?_⟩
  · intro i
    rw [hDegEq]
    simp only [perm, shiftPerm, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]
    exact hMin.2.2.1 ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
  · intro j
    let sj : Fin (k + (shiftTree T r).nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    have hpsj : perm sj = sj := Fin.ext (by simp [perm, shiftPerm, sj])
    have hSpec := hMin.2.2.2 j
    refine ⟨by change ‖T.pos (perm sj)‖ < 1; rw [hpsj]; exact hSpec.1,
            by rw [hDegEq, hpsj]; exact hSpec.2.1, ?_⟩
    have hSumEq : (∑ w ∈ Finset.univ.filter (fun w => (shiftTree T r).graph.Adj sj w),
        (1 / dist ((shiftTree T r).pos w) ((shiftTree T r).pos sj)) • ((shiftTree T r).pos w - (shiftTree T r).pos sj)) =
        ∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj sj w),
          (1 / dist (T.pos w) (T.pos sj)) • (T.pos w - T.pos sj) := by
      refine Finset.sum_bij (fun w _ => perm w) ?_ ?_ ?_ ?_
      · intro w hw
        have hadj : T.graph.Adj (perm sj) (perm w) := (Finset.mem_filter.1 hw).2
        rw [hpsj] at hadj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      · intro w₁ _ w₂ _ h; exact perm.injective h
      · intro w hw
        exact ⟨perm.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          change T.graph.Adj (perm sj) (perm (perm.symm w))
          rw [hpsj, perm.apply_symm_apply]; exact (Finset.mem_filter.1 hw).2⟩, perm.apply_symm_apply w⟩
      · intro w _; change (1 / dist (T.pos (perm w)) (T.pos (perm sj))) • (T.pos (perm w) - T.pos (perm sj)) = _; rw [hpsj]
    exact hSumEq.trans hSpec.2.2

lemma shiftTree_isFull {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k)
    (hF : T.IsFull) : (shiftTree T r).IsFull := by
  classical
  have hk := S.hk
  let perm := shiftPerm S.hk T.nSteiner r
  have hDegEq : ∀ v : Fin (k + (shiftTree T r).nSteiner), (shiftTree T r).deg v = T.deg (perm v) := by
    intro v; unfold CircleSteinerTree.deg
    refine Finset.card_bij (fun w _ => perm w) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
    · intro w₁ _ w₂ _ h; exact perm.injective h
    · intro w hw
      exact ⟨perm.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        change T.graph.Adj (perm v) (perm (perm.symm w)); simpa using (Finset.mem_filter.1 hw).2⟩, perm.apply_symm_apply w⟩
  refine ⟨fun u v huv => hF.1 _ _ huv, ?_, ?_⟩
  · intro i
    rw [hDegEq]; simp only [perm, shiftPerm, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]
    exact hF.2.1 ⟨(i.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
  · intro j
    let sj : Fin (k + (shiftTree T r).nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    have hpsj : perm sj = sj := Fin.ext (by simp [perm, shiftPerm, sj])
    have hSpec := hF.2.2 j
    refine ⟨by change ‖T.pos (perm sj)‖ < 1; rw [hpsj]; exact hSpec.1,
            by rw [hDegEq, hpsj]; exact hSpec.2.1, ?_⟩
    have hSumEq : (∑ w ∈ Finset.univ.filter (fun w => (shiftTree T r).graph.Adj sj w),
        (1 / dist ((shiftTree T r).pos w) ((shiftTree T r).pos sj)) • ((shiftTree T r).pos w - (shiftTree T r).pos sj)) =
        ∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj sj w),
          (1 / dist (T.pos w) (T.pos sj)) • (T.pos w - T.pos sj) := by
      refine Finset.sum_bij (fun w _ => perm w) ?_ ?_ ?_ ?_
      · intro w hw
        have hadj : T.graph.Adj (perm sj) (perm w) := (Finset.mem_filter.1 hw).2
        rw [hpsj] at hadj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      · intro w₁ _ w₂ _ h; exact perm.injective h
      · intro w hw
        exact ⟨perm.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          change T.graph.Adj (perm sj) (perm (perm.symm w))
          rw [hpsj, perm.apply_symm_apply]; exact (Finset.mem_filter.1 hw).2⟩, perm.apply_symm_apply w⟩
      · intro w _; change (1 / dist (T.pos (perm w)) (T.pos (perm sj))) • (T.pos (perm w) - T.pos (perm sj)) = _; rw [hpsj]
    exact hSumEq.trans hSpec.2.2

/-! ### Section 3: Non-Full Splitting at a Degree-2 Terminal -/

/-- Helper: deleting a vertex `v0` of degree `2` (with neighbors `u₁ ≠ u₂`) in a finite tree `G`
    splits `G` into two edge-disjoint subtrees `G₁` on `V₁ ∪ {v0}` and `G₂` on `V₂ ∪ {v0}`
    sharing only `v0` (where `v0` has degree `1` in each). -/
lemma tree_split_at_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (v0 : V) (hdeg : G.degree v0 = 2) :
    ∃ (u₁ u₂ : V) (P₁ P₂ : V → Prop),
      u₁ ≠ u₂ ∧ G.Adj v0 u₁ ∧ G.Adj v0 u₂ ∧
      P₁ v0 ∧ P₂ v0 ∧ P₁ u₁ ∧ ¬P₂ u₁ ∧ P₂ u₂ ∧ ¬P₁ u₂ ∧
      (∀ x, P₁ x ∨ P₂ x) ∧
      (∀ x, P₁ x ∧ P₂ x ↔ x = v0) ∧
      (∀ x y, G.Adj x y → (P₁ x ∧ P₁ y) ∨ (P₂ x ∧ P₂ y)) ∧
      (G.induce {x | P₁ x}).IsTree ∧
      (G.induce {x | P₂ x}).IsTree ∧
      (∀ x, P₁ x → G.Adj v0 x → x = u₁) ∧
      (∀ x, P₂ x → G.Adj v0 x → x = u₂) := by
  have hCard2 : (G.neighborFinset v0).card = 2 := hdeg
  obtain ⟨u₁, u₂, hne, hEqPair⟩ := Finset.card_eq_two.1 hCard2
  have hu₁ : G.Adj v0 u₁ := (SimpleGraph.mem_neighborFinset G v0 u₁).1 (by rw [hEqPair]; simp)
  have hu₂ : G.Adj v0 u₂ := (SimpleGraph.mem_neighborFinset G v0 u₂).1 (by rw [hEqPair]; simp)
  have hNbrOnly : ∀ w : V, G.Adj v0 w → w = u₁ ∨ w = u₂ := by
    intro w hw
    have : w ∈ ({u₁, u₂} : Finset V) := by rw [← hEqPair]; exact (SimpleGraph.mem_neighborFinset G v0 w).2 hw
    simpa using this
  -- Define `P₁ x := x = v0 ∨ (first step of unique path from v0 to x is u₁)` (equivalently `u₁ ∈ (unique path v0 → x).support`)!
  let pathV0 (x : V) : G.Walk v0 x := Classical.choose (hT.existsUnique_path v0 x)
  have hpathV0_spec (x : V) : (pathV0 x).IsPath ∧ ∀ q : G.Walk v0 x, q.IsPath → q = pathV0 x :=
    Classical.choose_spec (hT.existsUnique_path v0 x)
  let P₁ (x : V) : Prop := x = v0 ∨ u₁ ∈ (pathV0 x).support
  let P₂ (x : V) : Prop := x = v0 ∨ u₂ ∈ (pathV0 x).support
  -- Characterize the first step of `pathV0 x` for `x ≠ v0`:
  have hFirstStep : ∀ x : V, x ≠ v0 →
      (u₁ ∈ (pathV0 x).support ∧ u₂ ∉ (pathV0 x).support) ∨
      (u₂ ∈ (pathV0 x).support ∧ u₁ ∉ (pathV0 x).support) := by
    intro x hx
    cases hp : pathV0 x with
    | nil => exact absurd rfl hx
    | @cons _ w _ hadj q =>
      have hIsP : (SimpleGraph.Walk.cons hadj q).IsPath := by rw [← hp]; exact (hpathV0_spec x).1
      have hv0Not : v0 ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).1 hIsP).2
      have hqP : q.IsPath := hIsP.of_cons
      rcases hNbrOnly w hadj with hw1 | hw2
      · subst w
        left
        refine ⟨by simp [SimpleGraph.Walk.support_cons, q.start_mem_support], ?_⟩
        intro hmem
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hu2In
        · exact G.ne_of_adj hu₂ rfl
        · -- `q` reaches `u₂` without visiting `v0`, contradicting unique path `v0 → u₂`!
          let q' : G.Walk u₁ u₂ := q.takeUntil u₂ hu2In
          have hq'P : q'.IsPath := hqP.takeUntil hu2In
          have hv0Not' : v0 ∉ q'.support := fun hv => hv0Not (q.support_takeUntil_subset_support hu2In hv)
          let pA : G.Walk v0 u₂ := SimpleGraph.Walk.cons hu₂ SimpleGraph.Walk.nil
          let pB : G.Walk v0 u₂ := SimpleGraph.Walk.cons hu₁ q'
          have hpA : pA.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [pA, G.ne_of_adj hu₂]
          have hpB : pB.IsPath := (SimpleGraph.Walk.cons_isPath_iff hu₁ q').2 ⟨hq'P, hv0Not'⟩
          have hEq := (hT.existsUnique_path v0 u₂).unique hpA hpB
          have hLen := congrArg SimpleGraph.Walk.length hEq
          have hq'Pos : 1 ≤ q'.length := by
            cases q' with
            | nil => exact absurd rfl hne
            | cons _ _ => simp
          simp only [pA, pB, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hLen
          omega
      · subst w
        right
        refine ⟨by simp [SimpleGraph.Walk.support_cons, q.start_mem_support], ?_⟩
        intro hmem
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hu1In
        · exact G.ne_of_adj hu₁ rfl
        · let q' : G.Walk u₂ u₁ := q.takeUntil u₁ hu1In
          have hq'P : q'.IsPath := hqP.takeUntil hu1In
          have hv0Not' : v0 ∉ q'.support := fun hv => hv0Not (q.support_takeUntil_subset_support hu1In hv)
          let pA : G.Walk v0 u₁ := SimpleGraph.Walk.cons hu₁ SimpleGraph.Walk.nil
          let pB : G.Walk v0 u₁ := SimpleGraph.Walk.cons hu₂ q'
          have hpA : pA.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [pA, G.ne_of_adj hu₁]
          have hpB : pB.IsPath := (SimpleGraph.Walk.cons_isPath_iff hu₂ q').2 ⟨hq'P, hv0Not'⟩
          have hEq := (hT.existsUnique_path v0 u₁).unique hpA hpB
          have hLen := congrArg SimpleGraph.Walk.length hEq
          have hq'Pos : 1 ≤ q'.length := by
            cases q' with
            | nil => exact absurd rfl hne.symm
            | cons _ _ => simp
          simp only [pA, pB, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hLen
          omega
  -- Helper: if `x ≠ v0` and `G.Adj x y` with `y ≠ v0`, then `pathV0 x` and `pathV0 y` start with the same neighbor!
  have hSameSide : ∀ {x y : V}, G.Adj x y → (P₁ x ∧ P₁ y) ∨ (P₂ x ∧ P₂ y) := by
    intro x y hxy
    by_cases hx : x = v0
    · subst x
      rcases hNbrOnly y hxy with hy1 | hy2
      · subst y
        left; exact ⟨Or.inl rfl, Or.inr (by
          have hp : pathV0 u₁ = SimpleGraph.Walk.cons hu₁ SimpleGraph.Walk.nil :=
            ((hpathV0_spec u₁).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₁])).symm
          rw [hp]; simp)⟩
      · subst y
        right; exact ⟨Or.inl rfl, Or.inr (by
          have hp : pathV0 u₂ = SimpleGraph.Walk.cons hu₂ SimpleGraph.Walk.nil :=
            ((hpathV0_spec u₂).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₂])).symm
          rw [hp]; simp)⟩
    · by_cases hy : y = v0
      · subst y
        rcases hNbrOnly x hxy.symm with hx1 | hx2
        · subst x
          left; exact ⟨Or.inr (by
            have hp : pathV0 u₁ = SimpleGraph.Walk.cons hu₁ SimpleGraph.Walk.nil :=
              ((hpathV0_spec u₁).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₁])).symm
            rw [hp]; simp), Or.inl rfl⟩
        · subst x
          right; exact ⟨Or.inr (by
            have hp : pathV0 u₂ = SimpleGraph.Walk.cons hu₂ SimpleGraph.Walk.nil :=
              ((hpathV0_spec u₂).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₂])).symm
            rw [hp]; simp), Or.inl rfl⟩
      · -- Neither `x` nor `y` is `v0`. By uniqueness of paths, either `y ∈ (pathV0 x).support` or `x ∈ (pathV0 y).support`!
        have hSub : ∀ (a b : V) (hab : G.Adj a b), b ∉ (pathV0 a).support →
            (pathV0 b) = (pathV0 a).concat hab := by
          intro a b hab hbNot
          have hp : ((pathV0 a).concat hab).IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
            refine ⟨(hpathV0_spec a).1.support_nodup, List.nodup_singleton b, ?_⟩
            intro z hz w hw heq; simp only [List.mem_singleton] at hw; subst hw; subst heq; exact hbNot hz
          exact ((hpathV0_spec b).2 _ hp).symm
        by_cases hyIn : y ∈ (pathV0 x).support
        · -- Then `pathV0 y = (pathV0 x).takeUntil y hyIn`, so `pathV0 y` has the same first vertex as `pathV0 x`!
          have hpY : pathV0 y = (pathV0 x).takeUntil y hyIn :=
            ((hpathV0_spec y).2 _ ((hpathV0_spec x).1.takeUntil hyIn)).symm
          have hSubSupp : (pathV0 y).support ⊆ (pathV0 x).support := by
            rw [hpY]; exact (pathV0 x).support_takeUntil_subset_support hyIn
          rcases hFirstStep y hy with ⟨hu1, _⟩ | ⟨hu2, _⟩
          · left; exact ⟨Or.inr (hSubSupp hu1), Or.inr hu1⟩
          · right; exact ⟨Or.inr (hSubSupp hu2), Or.inr hu2⟩
        · have hpY := hSub x y hxy hyIn
          have hSubSupp : (pathV0 x).support ⊆ (pathV0 y).support := by
            rw [hpY, SimpleGraph.Walk.support_concat]; intro z hz; exact List.mem_append_left _ hz
          rcases hFirstStep x hx with ⟨hu1, _⟩ | ⟨hu2, _⟩
          · left; exact ⟨Or.inr hu1, Or.inr (hSubSupp hu1)⟩
          · right; exact ⟨Or.inr hu2, Or.inr (hSubSupp hu2)⟩
  -- Induced subgraphs on `{x | P₁ x}` and `{x | P₂ x}` are trees!
  have hInduceTree : ∀ (Q : V → Prop), Q v0 →
      (∀ x, Q x → ∀ z ∈ (pathV0 x).support, Q z) →
      (G.induce {x | Q x}).IsTree := by
    intro Q hQv0 hClosed
    rw [SimpleGraph.isTree_iff_existsUnique_path]
    refine ⟨⟨⟨v0, hQv0⟩⟩, fun a b => ?_⟩
    -- Every path in `G` between `a.1` and `b.1` stays inside `Q` (because `G` is a tree and both connect to `v0` inside `Q`)!
    obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path a.1 b.1
    have hpIn : ∀ z ∈ p.support, Q z := by
      -- The walk `(pathV0 a.1).reverse.append (pathV0 b.1)` stays inside `Q`, and its `toPath` is `p`!
      let w : G.Walk a.1 b.1 := (pathV0 a.1).reverse.append (pathV0 b.1)
      have hwIn : ∀ z ∈ w.support, Q z := by
        intro z hz
        have h1 : w.support ⊆ (pathV0 a.1).reverse.support ++ (pathV0 b.1).support := by
          dsimp only [w]; rw [SimpleGraph.Walk.support_append]
          intro t ht; simp only [List.mem_append] at ht ⊢
          rcases ht with ht | ht
          · exact Or.inl ht
          · exact Or.inr (List.mem_of_mem_tail ht)
        have h2 := h1 hz
        simp only [List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
        rcases h2 with h2 | h2
        · exact hClosed a.1 a.2 z h2
        · exact hClosed b.1 b.2 z h2
      have hpEq : p = w.toPath.1 := (huniq _ w.toPath.2).symm
      intro z hz
      rw [hpEq] at hz
      exact hwIn z (SimpleGraph.Walk.support_toPath_subset_support w hz)
    -- Lift `p` into `G.induce {x | Q x}`:
    have hLift : ∀ {x y : V} (r : G.Walk x y) (hx : Q x) (hy : Q y),
        (∀ z ∈ r.support, Q z) →
        ∃ r' : (G.induce {x | Q x}).Walk ⟨x, hx⟩ ⟨y, hy⟩,
          r'.support.map Subtype.val = r.support := by
      intro x y r
      induction r with
      | nil => intro hx hy _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x1 x2 x3 hadj r' ih =>
        intro hx hy hrIn
        have hx2 : Q x2 := hrIn x2 (List.mem_cons_of_mem _ r'.start_mem_support)
        obtain ⟨q', hq'⟩ := ih hx2 hy (fun z hz => hrIn z (List.mem_cons_of_mem _ hz))
        have hadj' : (G.induce {x | Q x}).Adj ⟨x1, hx⟩ ⟨x2, hx2⟩ := hadj
        exact ⟨SimpleGraph.Walk.cons hadj' q', by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hq']⟩
    obtain ⟨p', hp'Supp⟩ := hLift p a.2 b.2 hpIn
    have hp'IsP : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val (by rw [hp'Supp]; exact hp.support_nodup)
    refine ⟨p', hp'IsP, fun q hq => ?_⟩
    let emb : G.induce {x | Q x} →g G := SimpleGraph.Embedding.induce {x | Q x} |>.toHom
    have hqMap : (q.map emb).IsPath := hq.map Subtype.val_injective
    have hp'Map : (p'.map emb).IsPath := hp'IsP.map Subtype.val_injective
    have hEq1 : q.map emb = p := huniq _ hqMap
    have hEq2 : p'.map emb = p := huniq _ hp'Map
    have hM := congrArg SimpleGraph.Walk.support (hEq1.trans hEq2.symm)
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hM
    exact SimpleGraph.Walk.ext_support (List.map_injective_iff.2 Subtype.val_injective hM)
  -- Verify `P₁` and `P₂` are closed along `pathV0`:
  have hClosed1 : ∀ x, P₁ x → ∀ z ∈ (pathV0 x).support, P₁ z := by
    intro x hx z hz
    by_cases hzv : z = v0
    · exact Or.inl hzv
    · have hpZ : pathV0 z = (pathV0 x).takeUntil z hz :=
        ((hpathV0_spec z).2 _ ((hpathV0_spec x).1.takeUntil hz)).symm
      have hSub : (pathV0 z).support ⊆ (pathV0 x).support := by
        rw [hpZ]; exact (pathV0 x).support_takeUntil_subset_support hz
      rcases hx with hxv | hu1
      · subst x
        have hnil : pathV0 v0 = SimpleGraph.Walk.nil :=
          ((hpathV0_spec v0).2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil] at hz; simp at hz; exact absurd hz hzv
      · rcases hFirstStep z hzv with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inr h1
        · have hxNe : x ≠ v0 := fun h => by
            subst x
            have hnil : pathV0 v0 = SimpleGraph.Walk.nil :=
              ((hpathV0_spec v0).2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
            rw [hnil] at hu1; simp at hu1; exact G.ne_of_adj hu₁ hu1.symm
          rcases hFirstStep x hxNe with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
          · exact absurd (hSub h2) hnot2
          · exact absurd hu1 hnot1
  have hClosed2 : ∀ x, P₂ x → ∀ z ∈ (pathV0 x).support, P₂ z := by
    intro x hx z hz
    by_cases hzv : z = v0
    · exact Or.inl hzv
    · have hpZ : pathV0 z = (pathV0 x).takeUntil z hz :=
        ((hpathV0_spec z).2 _ ((hpathV0_spec x).1.takeUntil hz)).symm
      have hSub : (pathV0 z).support ⊆ (pathV0 x).support := by
        rw [hpZ]; exact (pathV0 x).support_takeUntil_subset_support hz
      rcases hx with hxv | hu2
      · subst x
        have hnil : pathV0 v0 = SimpleGraph.Walk.nil :=
          ((hpathV0_spec v0).2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil] at hz; simp at hz; exact absurd hz hzv
      · rcases hFirstStep z hzv with ⟨h1, _⟩ | ⟨h2, _⟩
        · have hxNe : x ≠ v0 := fun h => by
            subst x
            have hnil : pathV0 v0 = SimpleGraph.Walk.nil :=
              ((hpathV0_spec v0).2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
            rw [hnil] at hu2; simp at hu2; exact G.ne_of_adj hu₂ hu2.symm
          rcases hFirstStep x hxNe with ⟨_, hnot2⟩ | ⟨_, hnot1⟩
          · exact absurd hu2 hnot2
          · exact absurd (hSub h1) hnot1
        · exact Or.inr h2
  have hu1_p : pathV0 u₁ = SimpleGraph.Walk.cons hu₁ SimpleGraph.Walk.nil :=
    ((hpathV0_spec u₁).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₁])).symm
  have hu2_p : pathV0 u₂ = SimpleGraph.Walk.cons hu₂ SimpleGraph.Walk.nil :=
    ((hpathV0_spec u₂).2 _ (by rw [SimpleGraph.Walk.isPath_def]; simp [G.ne_of_adj hu₂])).symm
  refine ⟨u₁, u₂, P₁, P₂, hne, hu₁, hu₂, Or.inl rfl, Or.inl rfl,
    Or.inr (by rw [hu1_p]; simp), ?_, Or.inr (by rw [hu2_p]; simp), ?_,
    ?_, ?_, fun _ _ h => hSameSide h,
    hInduceTree P₁ (Or.inl rfl) hClosed1, hInduceTree P₂ (Or.inl rfl) hClosed2, ?_, ?_⟩
  · rintro (h | h)
    · exact G.ne_of_adj hu₁ h.symm
    · rw [hu1_p] at h; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact G.ne_of_adj hu₂ h.symm
      · exact hne h.symm
  · rintro (h | h)
    · exact G.ne_of_adj hu₂ h.symm
    · rw [hu2_p] at h; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact G.ne_of_adj hu₁ h.symm
      · exact hne h
  · intro x
    by_cases hx : x = v0
    · exact Or.inl (Or.inl hx)
    · rcases hFirstStep x hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hx
      have h1' : u₁ ∈ (pathV0 x).support := h1.resolve_left hx
      have h2' : u₂ ∈ (pathV0 x).support := h2.resolve_left hx
      rcases hFirstStep x hx with ⟨_, hn2⟩ | ⟨_, hn1⟩
      · exact hn2 h2'
      · exact hn1 h1'
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro x hx hadj
    rcases hNbrOnly x hadj with rfl | rfl
    · rfl
    · rcases hx with h | h
      · exact absurd h.symm (G.ne_of_adj hu₂)
      · rw [hu2_p] at h; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact absurd h.symm (G.ne_of_adj hu₁)
        · exact absurd h hne
  · intro x hx hadj
    rcases hNbrOnly x hadj with rfl | rfl
    · rcases hx with h | h
      · exact absurd h.symm (G.ne_of_adj hu₁)
      · rw [hu1_p] at h; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact absurd h.symm (G.ne_of_adj hu₂)
        · exact absurd h.symm hne
    · rfl

/-! ### Section 4: `120°` Force Balance, Maximum Principle, and Vertex-Disjoint Cherries -/

/-- Exact complex cube-root constants `ω = e^{iπ/3}` and `ω² = e^{i 2π/3}`. -/
noncomputable def omega3 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
noncomputable def omega3Sq : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
noncomputable def omega3Inv : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩
noncomputable def omega3SqInv : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

lemma norm_omega3 : ‖omega3‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [omega3]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / 2 : ℝ) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by nlinarith
  rw [h1, Real.sqrt_one]

lemma unit_sum_zero_cases {u₁ u₂ u₃ : ℂ}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (hsum : u₁ + u₂ + u₃ = 0) :
    u₂ = omega3Sq * u₁ ∨ u₂ = omega3SqInv * u₁ := by
  have hu1_ne : u₁ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  set z : ℂ := u₂ / u₁
  have hz_norm : ‖z‖ = 1 := by simp [z, h1, h2]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz_norm, one_pow, Complex.normSq_apply] at this
    nlinarith
  have h1z_eq : 1 + z = -u₃ / u₁ := by
    dsimp only [z]; field_simp; linear_combination hsum
  have h1z_norm : ‖1 + z‖ = 1 := by
    rw [h1z_eq, norm_div, norm_neg, h3, h1, div_one]
  have h1z_sq : (1 + z.re) ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm (1 + z)
    rw [h1z_norm, one_pow, Complex.normSq_apply] at this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at this
    nlinarith
  have hz_re : z.re = -1 / 2 := by linarith
  have hz_im_sq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz_im_sq with him | him
  · left
    have hzEq : z = omega3Sq := Complex.ext hz_re him
    dsimp only [z] at hzEq
    exact (div_eq_iff hu1_ne).1 hzEq
  · right
    have hzEq : z = omega3SqInv := Complex.ext hz_re him
    dsimp only [z] at hzEq
    exact (div_eq_iff hu1_ne).1 hzEq

/-- **120° Force-Balance Maximum Principle:** at any Steiner vertex with 3 unit edge vectors
    summing to `0`, for every nonzero direction `e : ℂ` (real inner product `Re(· * conj e)`),
    at least one neighbor has strictly larger projection along `e`! -/
lemma unit_sum_zero_exists_pos_proj {u₁ u₂ u₃ e : ℂ}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (hsum : u₁ + u₂ + u₃ = 0) (he : e ≠ 0) :
    0 < (u₁ * starRingEnd ℂ e).re ∨
    0 < (u₂ * starRingEnd ℂ e).re ∨
    0 < (u₃ * starRingEnd ℂ e).re := by
  by_contra h
  push Not at h
  have hrsum : (u₁ * starRingEnd ℂ e).re + (u₂ * starRingEnd ℂ e).re + (u₃ * starRingEnd ℂ e).re = 0 := by
    have h0 : (u₁ + u₂ + u₃) * starRingEnd ℂ e = 0 := by rw [hsum, zero_mul]
    have := congrArg Complex.re h0
    simp only [add_mul, Complex.add_re, Complex.zero_re] at this
    exact this
  have hr1 : (u₁ * starRingEnd ℂ e).re = 0 := by linarith [h.1, h.2.1, h.2.2]
  have hr2 : (u₂ * starRingEnd ℂ e).re = 0 := by linarith [h.1, h.2.1, h.2.2]
  have hu1e_ne : u₁ * starRingEnd ℂ e ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.1 (by linarith)) (by simp [he])
  have him1 : (u₁ * starRingEnd ℂ e).im = 0 := by
    rcases unit_sum_zero_cases h1 h2 h3 hsum with hu2 | hu2
    · have hmul : (u₂ * starRingEnd ℂ e).re =
          (-1 / 2) * (u₁ * starRingEnd ℂ e).re - (Real.sqrt 3 / 2) * (u₁ * starRingEnd ℂ e).im := by
        rw [hu2, mul_assoc]; simp [omega3Sq]
      rw [hr1, hr2] at hmul
      have h3pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      nlinarith
    · have hmul : (u₂ * starRingEnd ℂ e).re =
          (-1 / 2) * (u₁ * starRingEnd ℂ e).re + (Real.sqrt 3 / 2) * (u₁ * starRingEnd ℂ e).im := by
        rw [hu2, mul_assoc]; simp [omega3SqInv]
      rw [hr1, hr2] at hmul
      have h3pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      nlinarith
  exact hu1e_ne (Complex.ext hr1 him1)

/-- At every Steiner vertex `s` of a `CircleSteinerTree` with `120°` force balance and nonzero edges,
    for every nonzero direction `e : ℂ`, there exists a neighbor `w ~ s` with strictly larger
    projection `Re(pos w * conj e) > Re(pos s * conj e)`. -/
lemma steiner_has_neighbor_gt {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hNe : ∀ u v, T.graph.Adj u v → T.pos u ≠ T.pos v)
    {s : Fin (k + T.nSteiner)}
    (hDeg : T.deg s = 3)
    (hBal : (open Classical in ∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj s w),
      (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s)) = 0)
    (e : ℂ) (he : e ≠ 0) :
    ∃ w : Fin (k + T.nSteiner), T.graph.Adj s w ∧
      (T.pos s * starRingEnd ℂ e).re < (T.pos w * starRingEnd ℂ e).re := by
  classical
  have hCard3 : (Finset.univ.filter (fun w => T.graph.Adj s w)).card = 3 := hDeg
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, hEq3⟩ := Finset.card_eq_three.1 hCard3
  have hw1 : T.graph.Adj s w₁ := (Finset.mem_filter.1 (by rw [hEq3]; simp)).2
  have hw2 : T.graph.Adj s w₂ := (Finset.mem_filter.1 (by rw [hEq3]; simp)).2
  have hw3 : T.graph.Adj s w₃ := (Finset.mem_filter.1 (by rw [hEq3]; simp)).2
  let u (w : Fin (k + T.nSteiner)) : ℂ := (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s)
  have hu_norm : ∀ w, T.graph.Adj s w → ‖u w‖ = 1 := by
    intro w hw
    have hd : 0 < dist (T.pos w) (T.pos s) := dist_pos.2 (hNe s w hw).symm
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd), ← Complex.dist_eq,
      one_div_mul_cancel (ne_of_gt hd)]
  have hSum0 : u w₁ + u w₂ + u w₃ = 0 := by
    rw [hEq3, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at hBal
    dsimp only [u]; linear_combination hBal
  have hProj := unit_sum_zero_exists_pos_proj (hu_norm w₁ hw1) (hu_norm w₂ hw2) (hu_norm w₃ hw3) hSum0 he
  have hToPos : ∀ w, T.graph.Adj s w → 0 < (u w * starRingEnd ℂ e).re →
      (T.pos s * starRingEnd ℂ e).re < (T.pos w * starRingEnd ℂ e).re := by
    intro w hw hpos
    have hd : 0 < dist (T.pos w) (T.pos s) := dist_pos.2 (hNe s w hw).symm
    dsimp only [u] at hpos
    rw [Complex.real_smul, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_mul, Complex.sub_re] at hpos
    have hmul : 0 < (T.pos w * starRingEnd ℂ e).re - (T.pos s * starRingEnd ℂ e).re :=
      pos_of_mul_pos_right hpos (le_of_lt (div_pos one_pos hd))
    linarith
  rcases hProj with h | h | h
  · exact ⟨w₁, hw1, hToPos w₁ hw1 h⟩
  · exact ⟨w₂, hw2, hToPos w₂ hw2 h⟩
  · exact ⟨w₃, hw3, hToPos w₃ hw3 h⟩

/-- Helper: in any finite tree `G`, if a vertex `x` has degree `1`, then no simple path between
    two vertices `u ≠ x` and `v ≠ x` ever visits `x`. -/
lemma leaf_not_mem_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x u v : V} (hdeg : G.degree x = 1) (hxu : u ≠ x) (hxv : v ≠ x)
    (p : G.Walk u v) (hp : p.IsPath) : x ∉ p.support := by
  induction p with
  | nil => simp [hxu.symm]
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (rfl | hxIn)
    · exact hxu rfl
    · by_cases hbx : b = x
      · subst hbx
        cases q with
        | nil => exact hxv rfl
        | @cons _ d _ hadj2 q' =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          have had : a ≠ d := fun h => hnodup.1 (Or.inr (by rw [h]; exact q'.start_mem_support))
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.1 hdeg
          have ha_mem : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).2 hadj.symm
          have hd_mem : d ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b d).2 hadj2
          rw [hw0, Finset.mem_singleton] at ha_mem hd_mem
          exact had (ha_mem.trans hd_mem.symm)
      · exact ih hbx hxv hp.of_cons hxIn

/-- **Non-Full Tree Splitting at Terminal `0` (`nonfull_split_tree_zero`):**
    If `k ≥ 3`, `T : CircleSteinerTree S` is `IsMinimalPlanar`, and terminal `0` has degree `2`,
    then `T` splits into two smaller minimal planar trees `T₁ : CircleSteinerTree S₁`
    and `T₂ : CircleSteinerTree S₂` (`2 ≤ k₁, k₂ < k`, `k₁ + k₂ = k + 1`) with
    `T.length = T₁.length + T₂.length` and `S₂ \ {0}` strictly inside the first gap `(0, 1)` of `S₁`! -/
lemma nonfull_split_tree_zero {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hMin : T.IsMinimalPlanar)
    (hpDeg : T.deg ⟨0, by omega⟩ = 2) :
    ∃ (k₁ k₂ : ℕ) (S₁ : CircleTerminals k₁) (S₂ : CircleTerminals k₂)
      (T₁ : CircleSteinerTree S₁) (T₂ : CircleSteinerTree S₂),
      k₁ < k ∧ k₂ < k ∧ k₁ + k₂ = k + 1 ∧
      T₁.IsMinimalPlanar ∧ T₂.IsMinimalPlanar ∧
      T.length = T₁.length + T₂.length ∧
      ∃ (ι₁ : Fin k₁ → Fin k) (ι₂ : Fin k₂ → Fin k),
        Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
        (∀ i, S₁.angle i = S.angle (ι₁ i)) ∧
        (∀ j, S₂.angle j = S.angle (ι₂ j)) ∧
        Set.range ι₁ ∪ Set.range ι₂ = Set.univ ∧
        Set.range ι₁ ∩ Set.range ι₂ = {ι₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩} ∧
        (∀ j : Fin k₂, ι₂ j ≠ ι₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ →
          S₁.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ < S₂.angle j ∧
          S₂.angle j < S₁.angle ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩) := by
  classical
  let p : Fin k := ⟨0, by omega⟩
  let vp : Fin (k + T.nSteiner) := ⟨0, by omega⟩
  have hvpDeg : T.graph.degree vp = 2 := by rw [← deg_eq_degree]; exact hpDeg
  obtain ⟨u₁, u₂, P₁, P₂, huNe, huv1, huv2, hP1vp, hP2vp, hP1u1, hNP2u1, hP2u2, hNP1u2,
      hCover, hInter, hEdgeSide, hTree1, hTree2, hNbr1, hNbr2⟩ :=
    tree_split_at_deg_two T.isTree vp hvpDeg
  -- Helper: build a `CircleTerminals` and `CircleSteinerTree` on any side `P` of the split!
  have hBuildSide : ∀ (P : Fin (k + T.nSteiner) → Prop) (uNbr : Fin (k + T.nSteiner)),
      P vp → P uNbr → T.graph.Adj vp uNbr →
      (∀ x, P x → T.graph.Adj vp x → x = uNbr) →
      (∀ x y, P x → x ≠ vp → T.graph.Adj x y → P y) →
      (T.graph.induce {v | P v}).IsTree →
      ∃ (kP : ℕ) (SP : CircleTerminals kP) (TP : CircleSteinerTree SP)
        (ιP : Fin kP ↪o Fin k) (embV : Fin (kP + TP.nSteiner) ≃ {v | P v}),
        (∀ i : Fin k, i ∈ Set.range ιP ↔ P ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩) ∧
        (∀ i : Fin kP, SP.angle i = S.angle (ιP i)) ∧
        (∀ i : Fin kP, (embV ⟨i.val, Nat.lt_add_right TP.nSteiner i.isLt⟩).1 =
          ⟨(ιP i).val, Nat.lt_add_right T.nSteiner (ιP i).isLt⟩) ∧
        (∀ v w, TP.graph.Adj v w ↔ T.graph.Adj (embV v).1 (embV w).1) ∧
        (∀ v, TP.pos v = T.pos (embV v).1) ∧
        TP.IsMinimalPlanar := by
    intro P uNbr hPvp hPu huv hNbrP hClosedP hTreeP
    let sT : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => P ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩)
    let sS : Finset (Fin T.nSteiner) :=
      Finset.univ.filter (fun j : Fin T.nSteiner => P ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)
    have hsT_ge2 : 2 ≤ sT.card := by
      have hpMem : p ∈ sT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hPvp⟩
      by_contra hlt
      push Not at hlt
      have hsT_eq : sT = {p} := by
        have h1 : sT.card = 1 := by have := Finset.card_pos.2 ⟨p, hpMem⟩; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        have : p = a := by simpa [ha] using hpMem
        rw [ha, this]
      let GP := T.graph.induce {v | P v}
      have hCardV : 2 ≤ Fintype.card {v | P v} := by
        have hne_sub : (⟨vp, hPvp⟩ : {v | P v}) ≠ ⟨uNbr, hPu⟩ :=
          fun h => T.graph.ne_of_adj huv (congrArg Subtype.val h)
        exact Fintype.one_lt_card_iff.2 ⟨⟨vp, hPvp⟩, ⟨uNbr, hPu⟩, hne_sub⟩
      have hDegVP : GP.degree ⟨vp, hPvp⟩ = 1 := by
        have hEq : GP.neighborFinset ⟨vp, hPvp⟩ = {⟨uNbr, hPu⟩} := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · intro hx; exact hNbrP x.1 x.2 hx
          · intro hx; change T.graph.Adj vp x.1; rw [hx]; exact huv
        simp [SimpleGraph.degree, hEq]
      have hDegOther : ∀ x : {v | P v}, x ≠ ⟨vp, hPvp⟩ → GP.degree x = 3 := by
        intro x hxNe
        have hx1 : x.1 ≠ vp := fun h => hxNe (Subtype.ext h)
        have hxStein : k ≤ x.1.val := by
          by_contra hltK
          push Not at hltK
          let i : Fin k := ⟨x.1.val, hltK⟩
          have hiMem : i ∈ sT := Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩
          rw [hsT_eq, Finset.mem_singleton] at hiMem
          exact hx1 (Fin.ext (by simpa [vp, i, p] using congrArg Fin.val hiMem))
        let j : Fin T.nSteiner := ⟨x.1.val - k, by have := x.1.isLt; omega⟩
        have hxEqJ : x.1 = ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ := Fin.ext (by simp [j]; omega)
        have hDegT : T.graph.degree x.1 = 3 := by
          rw [← deg_eq_degree, hxEqJ]; exact (hMin.2.2.2 j).2.1
        have hCardEq : (GP.neighborFinset x).card = (T.graph.neighborFinset x.1).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            exact (SimpleGraph.mem_neighborFinset T.graph x.1 y.1).2
              ((SimpleGraph.mem_neighborFinset GP x y).1 hy)
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            have hadj : T.graph.Adj x.1 w := (SimpleGraph.mem_neighborFinset T.graph x.1 w).1 hw
            have hwP : P w := hClosedP x.1 w x.2 hx1 hadj
            exact ⟨⟨w, hwP⟩, (SimpleGraph.mem_neighborFinset GP x ⟨w, hwP⟩).2 hadj, rfl⟩
        rw [SimpleGraph.degree, hCardEq, ← SimpleGraph.degree]; exact hDegT
      have hSum := tree_sum_degree hTreeP
      have hSumEval : ∑ x : {v | P v}, GP.degree x = 1 + 3 * (Fintype.card {v | P v} - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨vp, hPvp⟩ : {v | P v})), hDegVP]
        have hRest : ∑ x ∈ Finset.univ.erase (⟨vp, hPvp⟩ : {v | P v}), GP.degree x =
            ∑ _x ∈ Finset.univ.erase (⟨vp, hPvp⟩ : {v | P v}), 3 :=
          Finset.sum_congr rfl (fun x hx => hDegOther x (Finset.mem_erase.1 hx).1)
        rw [hRest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          smul_eq_mul, mul_comm]
      dsimp only [GP] at hSumEval
      omega
    let kP := sT.card
    let nS := sS.card
    let ιP : Fin kP ↪o Fin k := sT.orderEmbOfFin rfl
    let ιS : Fin nS ↪o Fin T.nSteiner := sS.orderEmbOfFin rfl
    have hιP_mem : ∀ i : Fin kP, P ⟨(ιP i).val, Nat.lt_add_right T.nSteiner (ιP i).isLt⟩ := fun i =>
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem sT rfl i)).2
    have hιS_mem : ∀ j : Fin nS, P ⟨k + (ιS j).val, Nat.add_lt_add_left (ιS j).isLt k⟩ := fun j =>
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem sS rfl j)).2
    let SP : CircleTerminals kP :=
      { hk := hsT_ge2
        angle := fun i => S.angle (ιP i)
        strictMono := S.strictMono.comp ιP.strictMono
        span_lt := by
          have h0 : S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤
              S.angle (ιP ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hsT_ge2⟩) :=
            S.strictMono.monotone (Nat.zero_le _)
          have hlast : S.angle (ιP ⟨kP - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hsT_ge2) Nat.zero_lt_one⟩) ≤
              S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
            S.strictMono.monotone (by change (ιP _).val ≤ k - 1; omega)
          linarith [S.span_lt] }
    let toSub (x : Fin (kP + nS)) : {v | P v} :=
      if h : x.val < kP then
        ⟨⟨(ιP ⟨x.val, h⟩).val, Nat.lt_add_right T.nSteiner (ιP ⟨x.val, h⟩).isLt⟩, hιP_mem ⟨x.val, h⟩⟩
      else
        ⟨⟨k + (ιS ⟨x.val - kP, by omega⟩).val, Nat.add_lt_add_left (ιS ⟨x.val - kP, by omega⟩).isLt k⟩,
          hιS_mem ⟨x.val - kP, by omega⟩⟩
    have hToSub_inj : Function.Injective toSub := by
      intro x y hxy
      have hv := congrArg (fun z : {v | P v} => z.1.val) hxy
      simp only [toSub] at hv
      split_ifs at hv with hx hy hy
      · have hEq : ιP ⟨x.val, hx⟩ = ιP ⟨y.val, hy⟩ := Fin.ext hv
        exact Fin.ext (congrArg (Fin.val : Fin kP → ℕ) (ιP.injective hEq))
      · have h1 := (ιP ⟨x.val, hx⟩).isLt; dsimp only at hv; omega
      · have h1 := (ιP ⟨y.val, hy⟩).isLt; dsimp only at hv; omega
      · dsimp only at hv
        have hEq : ιS ⟨x.val - kP, by omega⟩ = ιS ⟨y.val - kP, by omega⟩ := Fin.ext (by omega)
        have := congrArg (Fin.val : Fin nS → ℕ) (ιS.injective hEq); simp at this; exact Fin.ext (by omega)
    have hToSub_surj : Function.Surjective toSub := by
      intro ⟨v, hvP⟩
      by_cases hv : v.val < k
      · have hiMem : (⟨v.val, hv⟩ : Fin k) ∈ sT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvP⟩
        have hRange := Finset.range_orderEmbOfFin sT rfl
        have : (⟨v.val, hv⟩ : Fin k) ∈ Set.range ιP := by rw [hRange]; exact hiMem
        obtain ⟨i, hi⟩ := this
        refine ⟨⟨i.val, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
        simp only [toSub, i.isLt, ↓reduceDIte]
        exact congrArg Fin.val hi
      · let j : Fin T.nSteiner := ⟨v.val - k, by have := v.isLt; omega⟩
        have hjEq : (⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + T.nSteiner)) = v :=
          Fin.ext (by simp [j]; omega)
        have hjMem : j ∈ sS := Finset.mem_filter.2 ⟨Finset.mem_univ _, hjEq.symm ▸ hvP⟩
        have hRange := Finset.range_orderEmbOfFin sS rfl
        have : j ∈ Set.range ιS := by rw [hRange]; exact hjMem
        obtain ⟨j', hj'⟩ := this
        refine ⟨⟨kP + j'.val, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
        simp only [toSub, show ¬(kP + j'.val < kP) by omega, ↓reduceDIte]
        have hsub : (⟨kP + j'.val - kP, by omega⟩ : Fin nS) = j' := Fin.ext (by simp)
        rw [hsub, hj']; simp [j]; omega
    let embV : Fin (kP + nS) ≃ {v | P v} := Equiv.ofBijective toSub ⟨hToSub_inj, hToSub_surj⟩
    let GP_fin : SimpleGraph (Fin (kP + nS)) :=
      { Adj := fun a b => T.graph.Adj (embV a).1 (embV b).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => T.graph.loopless.irrefl (embV a).1 h⟩ }
    let eIso : (T.graph.induce {v | P v}) ≃g GP_fin :=
      { toEquiv := embV.symm
        map_rel_iff' := by intro a b; simp only [GP_fin, Equiv.apply_symm_apply]; rfl }
    have hTreeFin : GP_fin.IsTree := by
      rw [SimpleGraph.isTree_iff_existsUnique_path]
      have hT0 := (SimpleGraph.isTree_iff_existsUnique_path).1 hTreeP
      refine ⟨⟨eIso (Classical.choice hT0.1)⟩, fun a b => ?_⟩
      obtain ⟨r, hr, huniq⟩ := hT0.2 (eIso.symm a) (eIso.symm b)
      let r' : GP_fin.Walk a b := (r.map eIso.toHom).copy (eIso.apply_symm_apply a) (eIso.apply_symm_apply b)
      have hr' : r'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
        exact hr.support_nodup.map eIso.injective
      refine ⟨r', hr', fun q hq => ?_⟩
      have h1 : q.map eIso.symm.toHom = r := huniq (q.map eIso.symm.toHom) (hq.map eIso.symm.injective)
      have h2 : r'.map eIso.symm.toHom = r := huniq (r'.map eIso.symm.toHom) (hr'.map eIso.symm.injective)
      have hM := congrArg SimpleGraph.Walk.support (h1.trans h2.symm)
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hM
      exact SimpleGraph.Walk.ext_support (List.map_injective_iff.2 eIso.symm.injective hM)
    let TP : CircleSteinerTree SP :=
      { nSteiner := nS
        graph := GP_fin
        isTree := hTreeFin
        pos := fun v => T.pos (embV v).1
        pos_terminal := fun i => by
          have he : (embV ⟨i.val, Nat.lt_add_right nS i.isLt⟩).1 =
              ⟨(ιP i).val, Nat.lt_add_right T.nSteiner (ιP i).isLt⟩ := by
            change (toSub ⟨i.val, Nat.lt_add_right nS i.isLt⟩).1 = _
            dsimp only [toSub]; rw [dite_eq_left i.isLt]
          rw [he, T.pos_terminal (ιP i)]
        pos_in_disk := fun v => T.pos_in_disk (embV v).1 }
    have hTP_min : TP.IsMinimalPlanar := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro a b c d hab hcd hDisj t₁ ht₁ t₂ ht₂
        have hDisj' : ({(embV a).1, (embV b).1} : Set (Fin (k + T.nSteiner))) ∩ {(embV c).1, (embV d).1} = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_or]
          have hmem : ∀ u v : Fin (kP + nS), (embV u).1 = (embV v).1 → u = v := fun u v h =>
            embV.injective (Subtype.ext h)
          rintro (rfl | rfl)
          · constructor
            · intro heq; have hEq := hmem _ _ heq; have hIn : a ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
            · intro heq; have hEq := hmem _ _ heq; have hIn : a ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
          · constructor
            · intro heq; have hEq := hmem _ _ heq; have hIn : b ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
            · intro heq; have hEq := hmem _ _ heq; have hIn : b ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
        exact hMin.1.1 _ _ _ _ hab hcd hDisj' t₁ ht₁ t₂ ht₂
      · intro a b hab t ht; exact hMin.1.2 _ _ hab t ht
      · intro a b hab; exact hMin.2.1 _ _ hab
      · intro i
        let vi : Fin (kP + nS) := ⟨i.val, Nat.lt_add_right nS i.isLt⟩
        have hvi : (embV vi).1 = ⟨(ιP i).val, Nat.lt_add_right T.nSteiner (ιP i).isLt⟩ := by
          change (toSub vi).1 = _; dsimp only [toSub, vi]; rw [dite_eq_left i.isLt]
        have hcard : 2 ≤ Fintype.card (Fin (kP + nS)) := by rw [Fintype.card_fin]; omega
        have hge1 : 1 ≤ TP.deg vi := by rw [deg_eq_degree]; exact tree_degree_pos TP.isTree hcard vi
        have hle2 : TP.deg vi ≤ 2 := by
          have hleT : TP.deg vi ≤ T.deg (embV vi).1 := by
            unfold CircleSteinerTree.deg
            refine Finset.card_le_card_of_injOn (fun w => (embV w).1) ?_ ?_
            · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
            · intro w₁ _ w₂ _ h; exact embV.injective (Subtype.ext h)
          rw [hvi] at hleT
          exact le_trans hleT (hMin.2.2.1 (ιP i)).2
        exact ⟨hge1, hle2⟩
      · intro j
        have hjLt : j.val < nS := j.isLt
        let sj : Fin (kP + nS) := ⟨kP + j.val, Nat.add_lt_add_left hjLt kP⟩
        have hsj : (embV sj).1 = ⟨k + (ιS j).val, Nat.add_lt_add_left (ιS j).isLt k⟩ := by
          change (toSub sj).1 = _
          dsimp only [toSub, sj]
          rw [dite_eq_right (fun h => absurd h (by omega))]
          have hsub : (⟨kP + j.val - kP, by omega⟩ : Fin nS) = j := Fin.ext (by simp)
          rw [hsub]
        have hsj_ne_vp : (embV sj).1 ≠ vp := by
          rw [hsj]; intro h; have := congrArg Fin.val h; simp [vp] at this; omega
        have hSpec := hMin.2.2.2 (ιS j)
        refine ⟨by change ‖T.pos (embV sj).1‖ < 1; rw [hsj]; exact hSpec.1, ?_, ?_⟩
        · have hBij : (Finset.univ.filter (fun w => TP.graph.Adj sj w)).card =
              (Finset.univ.filter (fun w => T.graph.Adj (embV sj).1 w)).card := by
            refine Finset.card_bij (fun w _ => (embV w).1) ?_ ?_ ?_
            · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
            · intro w₁ _ w₂ _ h; exact embV.injective (Subtype.ext h)
            · intro w hw
              have hadj : T.graph.Adj (embV sj).1 w := (Finset.mem_filter.1 hw).2
              have hwP : P w := hClosedP (embV sj).1 w (embV sj).2 hsj_ne_vp hadj
              refine ⟨embV.symm ⟨w, hwP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change T.graph.Adj (embV sj).1 (embV (embV.symm ⟨w, hwP⟩)).1; simpa using hadj
              · simp
          change (Finset.univ.filter (fun w => TP.graph.Adj sj w)).card = 3
          rw [hBij, hsj]; exact hSpec.2.1
        · have hSumEq : (∑ w ∈ Finset.univ.filter (fun w => TP.graph.Adj sj w),
              (1 / dist (TP.pos w) (TP.pos sj)) • (TP.pos w - TP.pos sj)) =
              ∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj (embV sj).1 w),
                (1 / dist (T.pos w) (T.pos (embV sj).1)) • (T.pos w - T.pos (embV sj).1) := by
            refine Finset.sum_bij (fun w _ => (embV w).1) ?_ ?_ ?_ ?_
            · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩
            · intro w₁ _ w₂ _ h; exact embV.injective (Subtype.ext h)
            · intro w hw
              have hadj : T.graph.Adj (embV sj).1 w := (Finset.mem_filter.1 hw).2
              have hwP : P w := hClosedP (embV sj).1 w (embV sj).2 hsj_ne_vp hadj
              exact ⟨embV.symm ⟨w, hwP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [TP, GP_fin] using hadj⟩, by simp⟩
            · intro w _; rfl
          rw [hSumEq, hsj]; exact hSpec.2.2
    refine ⟨kP, SP, TP, ιP, embV, ?_, fun _ => rfl, ?_, fun _ _ => Iff.rfl, fun _ => rfl, hTP_min⟩
    · intro i
      rw [show Set.range ιP = (sT : Set (Fin k)) from Finset.range_orderEmbOfFin sT rfl]
      simp [sT]
    · intro i
      change (toSub ⟨i.val, Nat.lt_add_right nS i.isLt⟩).1 = _
      dsimp only [toSub]; rw [dite_eq_left i.isLt]
  have hClosed1 : ∀ x y, P₁ x → x ≠ vp → T.graph.Adj x y → P₁ y := by
    intro x y hx1 hxv hxy
    rcases hEdgeSide x y hxy with ⟨_, hy1⟩ | ⟨hx2, _⟩
    · exact hy1
    · exact absurd ((hInter x).1 ⟨hx1, hx2⟩) hxv
  have hClosed2 : ∀ x y, P₂ x → x ≠ vp → T.graph.Adj x y → P₂ y := by
    intro x y hx2 hxv hxy
    rcases hEdgeSide x y hxy with ⟨hx1, _⟩ | ⟨_, hy2⟩
    · exact absurd ((hInter x).1 ⟨hx1, hx2⟩) hxv
    · exact hy2
  obtain ⟨k₁, S₁, T₁, ι₁, emb₁, hR₁, hAng₁, hEmbTerm₁, hAdj₁, hPos₁, hMin₁⟩ :=
    hBuildSide P₁ u₁ hP1vp hP1u1 huv1 hNbr1 hClosed1 hTree1
  obtain ⟨k₂, S₂, T₂, ι₂, emb₂, hR₂, hAng₂, hEmbTerm₂, hAdj₂, hPos₂, hMin₂⟩ :=
    hBuildSide P₂ u₂ hP2vp hP2u2 huv2 hNbr2 hClosed2 hTree2
  have hUnion : Set.range ι₁ ∪ Set.range ι₂ = Set.univ := by
    ext i; simp only [Set.mem_union, Set.mem_univ, iff_true, hR₁, hR₂]
    exact hCover ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩
  have hInterT : Set.range ι₁ ∩ Set.range ι₂ = {p} := by
    ext i; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, hR₁, hR₂]
    rw [hInter]; constructor
    · intro h; exact Fin.ext (by simpa [vp, p] using congrArg Fin.val h)
    · rintro rfl; rfl
  have hkSum : k₁ + k₂ = k + 1 := by
    have h1 : (Finset.univ.image ι₁).card = k₁ := by
      rw [Finset.card_image_of_injective _ ι₁.injective, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image ι₂).card = k₂ := by
      rw [Finset.card_image_of_injective _ ι₂.injective, Finset.card_univ, Fintype.card_fin]
    have hU : Finset.univ.image ι₁ ∪ Finset.univ.image ι₂ = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      have : i ∈ Set.range ι₁ ∪ Set.range ι₂ := by rw [hUnion]; trivial
      simpa [Set.mem_range] using this
    have hI : Finset.univ.image ι₁ ∩ Finset.univ.image ι₂ = {p} := by
      ext i; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      have : i ∈ Set.range ι₁ ∩ Set.range ι₂ ↔ i = p := by rw [hInterT, Set.mem_singleton_iff]
      simpa [Set.mem_range] using this
    have hCard := Finset.card_union_add_card_inter (Finset.univ.image ι₁) (Finset.univ.image ι₂)
    rw [h1, h2, hU, hI, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hCard
    omega
  have hk₁lt : k₁ < k := by have := S₂.hk; omega
  have hk₂lt : k₂ < k := by have := S₁.hk; omega
  -- Since `p = ⟨0, _⟩ ∈ range ι₁` and `ι₁` is strictly monotone, `ι₁ ⟨0, _⟩ = p`, and similarly `ι₂ ⟨0, _⟩ = p`!
  have hι1_zero : ι₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ = p := by
    obtain ⟨i0, hi0⟩ : p ∈ Set.range ι₁ := by rw [hR₁]; exact hP1vp
    have hle : (ι₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩).val ≤ (ι₁ i0).val :=
      ι₁.monotone (Nat.zero_le _)
    rw [hi0] at hle; exact Fin.ext (by simp [p] at hle ⊢; omega)
  have hι2_zero : ι₂ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ = p := by
    obtain ⟨j0, hj0⟩ : p ∈ Set.range ι₂ := by rw [hR₂]; exact hP2vp
    have hle : (ι₂ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩).val ≤ (ι₂ j0).val :=
      ι₂.monotone (Nat.zero_le _)
    rw [hj0] at hle; exact Fin.ext (by simp [p] at hle ⊢; omega)
  -- Verify `T.length = T₁.length + T₂.length`!
  have hLenEq : T.length = T₁.length + T₂.length := by
    unfold CircleSteinerTree.length
    have hSumSplit : ∀ f : Fin (k + T.nSteiner) × Fin (k + T.nSteiner) → ℝ,
        (∀ x y, ¬T.graph.Adj x y → f (x, y) = 0) →
        (∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner), f (u, v)) =
        (∑ u : Fin (k₁ + T₁.nSteiner), ∑ v : Fin (k₁ + T₁.nSteiner), f ((emb₁ u).1, (emb₁ v).1)) +
        (∑ u : Fin (k₂ + T₂.nSteiner), ∑ v : Fin (k₂ + T₂.nSteiner), f ((emb₂ u).1, (emb₂ v).1)) := by
      intro f hf0
      let E1 : Finset (Fin (k + T.nSteiner) × Fin (k + T.nSteiner)) :=
        Finset.univ.filter (fun e => T.graph.Adj e.1 e.2 ∧ P₁ e.1 ∧ P₁ e.2)
      let E2 : Finset (Fin (k + T.nSteiner) × Fin (k + T.nSteiner)) :=
        Finset.univ.filter (fun e => T.graph.Adj e.1 e.2 ∧ P₂ e.1 ∧ P₂ e.2)
      have hDisjE : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.1 he1).2
        have h2 := (Finset.mem_filter.1 he2).2
        exact T.graph.ne_of_adj h1.1 (((hInter e.1).1 ⟨h1.2.1, h2.2.1⟩).trans ((hInter e.2).1 ⟨h1.2.2, h2.2.2⟩).symm)
      have hLHS : (∑ u, ∑ v, f (u, v)) = ∑ e ∈ E1 ∪ E2, f e := by
        rw [← Fintype.sum_prod_type]; symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ heNot; by_contra hne0
        have hadj : T.graph.Adj e.1 e.2 := by by_contra hn; exact hne0 (hf0 e.1 e.2 hn)
        rcases hEdgeSide e.1 e.2 hadj with h1 | h2
        · exact heNot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, h1⟩))
        · exact heNot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, h2⟩))
      have hE1 : (∑ e ∈ E1, f e) = ∑ u, ∑ v, f ((emb₁ u).1, (emb₁ v).1) := by
        symm
        rw [← Fintype.sum_prod_type (f := fun x : Fin (k₁ + T₁.nSteiner) × Fin (k₁ + T₁.nSteiner) => f ((emb₁ x.1).1, (emb₁ x.2).1))]
        have hSub : ∑ x : Fin (k₁ + T₁.nSteiner) × Fin (k₁ + T₁.nSteiner), f ((emb₁ x.1).1, (emb₁ x.2).1) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (k₁ + T₁.nSteiner) × Fin (k₁ + T₁.nSteiner) =>
              T.graph.Adj (emb₁ x.1).1 (emb₁ x.2).1), f ((emb₁ x.1).1, (emb₁ x.2).1) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx; exact hf0 _ _ (fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        rw [hSub]
        refine Finset.sum_bij (fun x _ => ((emb₁ x.1).1, (emb₁ x.2).1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2, (emb₁ x.1).2, (emb₁ x.2).2⟩
        · intro x₁ _ x₂ _ h
          exact Prod.ext (emb₁.injective (Subtype.ext (congrArg Prod.fst h))) (emb₁.injective (Subtype.ext (congrArg Prod.snd h)))
        · intro e he; have h := (Finset.mem_filter.1 he).2
          exact ⟨(emb₁.symm ⟨e.1, h.2.1⟩, emb₁.symm ⟨e.2, h.2.2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h.1⟩, by simp⟩
      have hE2 : (∑ e ∈ E2, f e) = ∑ u, ∑ v, f ((emb₂ u).1, (emb₂ v).1) := by
        symm
        rw [← Fintype.sum_prod_type (f := fun x : Fin (k₂ + T₂.nSteiner) × Fin (k₂ + T₂.nSteiner) => f ((emb₂ x.1).1, (emb₂ x.2).1))]
        have hSub : ∑ x : Fin (k₂ + T₂.nSteiner) × Fin (k₂ + T₂.nSteiner), f ((emb₂ x.1).1, (emb₂ x.2).1) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (k₂ + T₂.nSteiner) × Fin (k₂ + T₂.nSteiner) =>
              T.graph.Adj (emb₂ x.1).1 (emb₂ x.2).1), f ((emb₂ x.1).1, (emb₂ x.2).1) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx; exact hf0 _ _ (fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        rw [hSub]
        refine Finset.sum_bij (fun x _ => ((emb₂ x.1).1, (emb₂ x.2).1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2, (emb₂ x.1).2, (emb₂ x.2).2⟩
        · intro x₁ _ x₂ _ h
          exact Prod.ext (emb₂.injective (Subtype.ext (congrArg Prod.fst h))) (emb₂.injective (Subtype.ext (congrArg Prod.snd h)))
        · intro e he; have h := (Finset.mem_filter.1 he).2
          exact ⟨(emb₂.symm ⟨e.1, h.2.1⟩, emb₂.symm ⟨e.2, h.2.2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h.1⟩, by simp⟩
      rw [hLHS, Finset.sum_union hDisjE, hE1, hE2]
    have hMain := hSumSplit (fun e => if T.graph.Adj e.1 e.2 then dist (T.pos e.1) (T.pos e.2) else 0)
      (fun x y hn => by simp [hn])
    have h1 : (∑ u : Fin (k₁ + T₁.nSteiner), ∑ v : Fin (k₁ + T₁.nSteiner),
        if T.graph.Adj (emb₁ u).1 (emb₁ v).1 then dist (T.pos (emb₁ u).1) (T.pos (emb₁ v).1) else 0) =
        ∑ u : Fin (k₁ + T₁.nSteiner), ∑ v : Fin (k₁ + T₁.nSteiner),
          if T₁.graph.Adj u v then dist (T₁.pos u) (T₁.pos v) else 0 := by
      congr 1; ext u; congr 1; ext v; simp [hAdj₁, hPos₁]
    have h2 : (∑ u : Fin (k₂ + T₂.nSteiner), ∑ v : Fin (k₂ + T₂.nSteiner),
        if T.graph.Adj (emb₂ u).1 (emb₂ v).1 then dist (T.pos (emb₂ u).1) (T.pos (emb₂ v).1) else 0) =
        ∑ u : Fin (k₂ + T₂.nSteiner), ∑ v : Fin (k₂ + T₂.nSteiner),
          if T₂.graph.Adj u v then dist (T₂.pos u) (T₂.pos v) else 0 := by
      congr 1; ext u; congr 1; ext v; simp [hAdj₂, hPos₂]
    rw [h1, h2] at hMain; linarith
  -- Non-interleaving in linear order `0 < ... < k - 1` (ZERO `% k` wraparound!!):
  have hDisjPaths : ∀ (a b : Fin k₁) (c d : Fin k₂),
      (ι₁ a ≠ p ∧ ι₁ b ≠ p) ∨ (ι₂ c ≠ p ∧ ι₂ d ≠ p) →
      ∃ (pa : T.graph.Walk ⟨(ι₁ a).val, Nat.lt_add_right T.nSteiner (ι₁ a).isLt⟩
                           ⟨(ι₁ b).val, Nat.lt_add_right T.nSteiner (ι₁ b).isLt⟩)
        (pb : T.graph.Walk ⟨(ι₂ c).val, Nat.lt_add_right T.nSteiner (ι₂ c).isLt⟩
                           ⟨(ι₂ d).val, Nat.lt_add_right T.nSteiner (ι₂ d).isLt⟩),
        ∀ x ∈ pa.support, x ∉ pb.support := by
    intro a b c d hNotBothP
    let embH1 : T₁.graph →g T.graph := ⟨fun v => (emb₁ v).1, fun h => (hAdj₁ _ _).1 h⟩
    let embH2 : T₂.graph →g T.graph := ⟨fun v => (emb₂ v).1, fun h => (hAdj₂ _ _).1 h⟩
    obtain ⟨pa0, hpa0, _⟩ := T₁.isTree.existsUnique_path
      ⟨a.val, Nat.lt_add_right T₁.nSteiner a.isLt⟩ ⟨b.val, Nat.lt_add_right T₁.nSteiner b.isLt⟩
    obtain ⟨pb0, hpb0, _⟩ := T₂.isTree.existsUnique_path
      ⟨c.val, Nat.lt_add_right T₂.nSteiner c.isLt⟩ ⟨d.val, Nat.lt_add_right T₂.nSteiner d.isLt⟩
    let pa := (pa0.map embH1).copy (hEmbTerm₁ a) (hEmbTerm₁ b)
    let pb := (pb0.map embH2).copy (hEmbTerm₂ c) (hEmbTerm₂ d)
    refine ⟨pa, pb, fun x hxa hxb => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hxa hxb
    obtain ⟨v1, hv1, rfl⟩ := hxa
    obtain ⟨v2, hv2, hvEq⟩ := hxb
    change (emb₂ v2).1 = (emb₁ v1).1 at hvEq
    have hP2v1 : P₂ (emb₁ v1).1 := by rw [← hvEq]; exact (emb₂ v2).2
    have hEqVP : (emb₁ v1).1 = vp := (hInter _).1 ⟨(emb₁ v1).2, hP2v1⟩
    have hEqVP2 : (emb₂ v2).1 = vp := hvEq.trans hEqVP
    rcases hNotBothP with ⟨haNe, hbNe⟩ | ⟨hcNe, hdNe⟩
    · have hDeg1 : T₁.graph.degree v1 = 1 := by
        have hEq : T₁.graph.neighborFinset v1 = {emb₁.symm ⟨u₁, hP1u1⟩} := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hw; exact emb₁.injective (Subtype.ext (by simp [hNbr1 _ (emb₁ w).2 (hEqVP ▸ (hAdj₁ v1 w).1 hw)]))
          · rintro rfl; exact (hAdj₁ v1 _).2 (by simpa [hEqVP] using huv1)
        simp [SimpleGraph.degree, hEq]
      have haNeV : ⟨a.val, Nat.lt_add_right T₁.nSteiner a.isLt⟩ ≠ v1 := fun h => by
        have h1 : (emb₁ ⟨a.val, Nat.lt_add_right T₁.nSteiner a.isLt⟩).1 = vp := h ▸ hEqVP
        rw [hEmbTerm₁ a] at h1; exact haNe (Fin.ext (by simpa [vp, p] using congrArg Fin.val h1))
      have hbNeV : ⟨b.val, Nat.lt_add_right T₁.nSteiner b.isLt⟩ ≠ v1 := fun h => by
        have h1 : (emb₁ ⟨b.val, Nat.lt_add_right T₁.nSteiner b.isLt⟩).1 = vp := h ▸ hEqVP
        rw [hEmbTerm₁ b] at h1; exact hbNe (Fin.ext (by simpa [vp, p] using congrArg Fin.val h1))
      exact leaf_not_mem_path hDeg1 haNeV hbNeV pa0 hpa0 hv1
    · have hDeg2 : T₂.graph.degree v2 = 1 := by
        have hEq : T₂.graph.neighborFinset v2 = {emb₂.symm ⟨u₂, hP2u2⟩} := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hw; exact emb₂.injective (Subtype.ext (by simp [hNbr2 _ (emb₂ w).2 (hEqVP2 ▸ (hAdj₂ v2 w).1 hw)]))
          · rintro rfl; exact (hAdj₂ v2 _).2 (by simpa [hEqVP2] using huv2)
        simp [SimpleGraph.degree, hEq]
      have hcNeV : ⟨c.val, Nat.lt_add_right T₂.nSteiner c.isLt⟩ ≠ v2 := fun h => by
        have h1 : (emb₂ ⟨c.val, Nat.lt_add_right T₂.nSteiner c.isLt⟩).1 = vp := h ▸ hEqVP2
        rw [hEmbTerm₂ c] at h1; exact hcNe (Fin.ext (by simpa [vp, p] using congrArg Fin.val h1))
      have hdNeV : ⟨d.val, Nat.lt_add_right T₂.nSteiner d.isLt⟩ ≠ v2 := fun h => by
        have h1 : (emb₂ ⟨d.val, Nat.lt_add_right T₂.nSteiner d.isLt⟩).1 = vp := h ▸ hEqVP2
        rw [hEmbTerm₂ d] at h1; exact hdNe (Fin.ext (by simpa [vp, p] using congrArg Fin.val h1))
      exact leaf_not_mem_path hDeg2 hcNeV hdNeV pb0 hpb0 hv2
  -- Directly prove: no `0 < a < c < b` (`a, b ∈ S₁, c ∈ S₂`) and no `0 < c < a < d` (`c, d ∈ S₂, a ∈ S₁`)!
  have hNoACB : ∀ (a b : Fin k₁) (c : Fin k₂),
      0 < (ι₁ a).val → (ι₁ a).val < (ι₂ c).val → (ι₂ c).val < (ι₁ b).val → False := by
    intro a b c ha0 hac hcb
    have haNe : ι₁ a ≠ p := fun h => by have := congrArg Fin.val h; simp [p] at this; omega
    have hbNe : ι₁ b ≠ p := fun h => by have := congrArg Fin.val h; simp [p] at this; omega
    obtain ⟨pa, pb, hDisj⟩ := hDisjPaths a b c ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ (Or.inl ⟨haNe, hbNe⟩)
    exact planar_paths_non_interleaving T hMin.1 pa pb hDisj
      (S.strictMono (by change (ι₁ a).val < (ι₁ b).val; omega))
      ⟨S.strictMono hac, S.strictMono hcb⟩
      (Or.inr (by rw [hι2_zero]; exact S.strictMono ha0))
  have hNoCAD : ∀ (c d : Fin k₂) (a : Fin k₁),
      0 < (ι₂ c).val → (ι₂ c).val < (ι₁ a).val → (ι₁ a).val < (ι₂ d).val → False := by
    intro c d a hc0 hca had
    have hcNe : ι₂ c ≠ p := fun h => by have := congrArg Fin.val h; simp [p] at this; omega
    have hdNe : ι₂ d ≠ p := fun h => by have := congrArg Fin.val h; simp [p] at this; omega
    obtain ⟨pa, pb, hDisj⟩ := hDisjPaths ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ a c d (Or.inr ⟨hcNe, hdNe⟩)
    have hlt2pi : S.angle (ι₂ d) < S.angle (ι₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩) + 2 * Real.pi := by
      rw [hι1_zero]
      have hL : S.angle (ι₂ d) ≤ S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
        S.strictMono.monotone (by change (ι₂ d).val ≤ k - 1; omega)
      linarith [S.span_lt]
    exact planar_paths_non_interleaving T hMin.1 pa pb hDisj
      (by rw [hι1_zero]; exact S.strictMono (by change 0 < (ι₁ a).val; omega))
      ⟨by rw [hι1_zero]; exact S.strictMono hc0, S.strictMono hca⟩
      (Or.inl ⟨S.strictMono had, hlt2pi⟩)
  -- Therefore EITHER `∀ j ≠ 0, (ι₂ j).val < (ι₁ 1).val` OR `∀ i ≠ 0, (ι₁ i).val < (ι₂ 1).val`!
  have hNeIJ : ∀ (i : Fin k₁) (j : Fin k₂), 0 < i.val → 0 < j.val → (ι₁ i).val ≠ (ι₂ j).val := by
    intro i j hi hj hEq
    have hIn : ι₁ i ∈ Set.range ι₁ ∩ Set.range ι₂ := ⟨⟨i, rfl⟩, ⟨j, (Fin.ext hEq).symm⟩⟩
    rw [hInterT, Set.mem_singleton_iff] at hIn
    have := ι₁.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ : Fin k₁) < i from hi)
    rw [hι1_zero, hIn] at this; exact lt_irrefl _ this
  let i1 : Fin k₁ := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩
  let j1 : Fin k₂ := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₂.hk⟩
  rcases lt_or_gt_of_ne (hNeIJ i1 j1 (by simp [i1]) (by simp [j1])) with hlt | hgt
  · -- `(ι₁ 1).val < (ι₂ 1).val`, so ALL `i ≠ 0` have `(ι₁ i).val < (ι₂ 1).val`: SWAP `(S₂, S₁)`!
    have hAll : ∀ i : Fin k₁, ι₁ i ≠ p → (ι₁ i).val < (ι₂ j1).val := by
      intro i hi
      have hi0 : 0 < i.val := by
        by_contra h0; have hiVal : i.val = 0 := by omega
        exact hi (by rw [show i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ from Fin.ext hiVal, hι1_zero])
      by_contra hge; push Not at hge
      have hgt' : (ι₂ j1).val < (ι₁ i).val := lt_of_le_of_ne hge (hNeIJ i j1 hi0 (by simp [j1])).symm
      have hi1_pos : 0 < (ι₁ i1).val := by
        have := ι₁.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ : Fin k₁) < i1 by simp [i1])
        rw [hι1_zero] at this; exact this
      exact hNoACB i1 i j1 hi1_pos hlt hgt'
    refine ⟨k₂, k₁, S₂, S₁, T₂, T₁, hk₂lt, hk₁lt, by omega, hMin₂, hMin₁, by linarith,
      ι₂, ι₁, ι₂.injective, ι₁.injective, hAng₂, hAng₁, by rw [Set.union_comm]; exact hUnion,
      by rw [Set.inter_comm, hι2_zero]; exact hInterT, ?_⟩
    intro i hi
    rw [hι2_zero] at hi
    have hi0 : 0 < i.val := by
      by_contra h0; have hiVal : i.val = 0 := by omega
      exact hi (by rw [show i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ from Fin.ext hiVal, hι1_zero])
    rw [hAng₂, hAng₁, hAng₂, hι2_zero]
    refine ⟨S.strictMono (by
      have := ι₁.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ : Fin k₁) < i from hi0)
      rw [hι1_zero] at this; exact this), S.strictMono (hAll i hi)⟩
  · -- `(ι₂ 1).val < (ι₁ 1).val`, so ALL `j ≠ 0` have `(ι₂ j).val < (ι₁ 1).val`: KEEP `(S₁, S₂)`!
    have hAll : ∀ j : Fin k₂, ι₂ j ≠ p → (ι₂ j).val < (ι₁ i1).val := by
      intro j hj
      have hj0 : 0 < j.val := by
        by_contra h0; have hjVal : j.val = 0 := by omega
        exact hj (by rw [show j = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ from Fin.ext hjVal, hι2_zero])
      by_contra hge; push Not at hge
      have hgt' : (ι₁ i1).val < (ι₂ j).val := lt_of_le_of_ne hge (hNeIJ i1 j (by simp [i1]) hj0)
      have hj1_pos : 0 < (ι₂ j1).val := by
        have := ι₂.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ : Fin k₂) < j1 by simp [j1])
        rw [hι2_zero] at this; exact this
      exact hNoCAD j1 j i1 hj1_pos hgt hgt'
    refine ⟨k₁, k₂, S₁, S₂, T₁, T₂, hk₁lt, hk₂lt, hkSum, hMin₁, hMin₂, hLenEq,
      ι₁, ι₂, ι₁.injective, ι₂.injective, hAng₁, hAng₂, hUnion, by rw [hι1_zero]; exact hInterT, ?_⟩
    intro j hj
    rw [hι1_zero] at hj
    have hj0 : 0 < j.val := by
      by_contra h0; have hjVal : j.val = 0 := by omega
      exact hj (by rw [show j = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ from Fin.ext hjVal, hι2_zero])
    rw [hAng₁, hAng₂, hAng₁, hι1_zero]
    refine ⟨S.strictMono (by
      have := ι₂.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ : Fin k₂) < j from hj0)
      rw [hι2_zero] at this; exact this), S.strictMono (hAll j hj)⟩

/-- Wrapper combining `shiftTree`, `nonfull_split_tree_zero`, and `lem_4_1_nonfull_split_proof`
    for ANY degree-2 terminal `p : Fin k`! -/
lemma nonfull_split_step (W : ℝ → ℝ) (hW_mono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hMin : T.IsMinimalPlanar)
    (p : Fin k) (hpDeg : T.deg ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ = 2)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    ∃ (k₁ k₂ : ℕ) (S₁ : CircleTerminals k₁) (S₂ : CircleTerminals k₂)
      (T₁ : CircleSteinerTree S₁) (T₂ : CircleSteinerTree S₂)
      (iMax₁ : Fin k₁) (iMax₂ : Fin k₂),
      k₁ < k ∧ k₂ < k ∧
      T₁.IsMinimalPlanar ∧ T₂.IsMinimalPlanar ∧
      IsMaxGapIdx S₁ iMax₁ ∧ IsMaxGapIdx S₂ iMax₂ ∧
      T.length = T₁.length + T₂.length ∧
      gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ := by
  let S' := shiftTerminals S p
  let T' := shiftTree T p
  have hMin' : T'.IsMinimalPlanar := shiftTree_isMinimalPlanar T p hMin
  have hLen' : T'.length = T.length := shiftTree_length T p
  obtain ⟨hiMax', hGapEq⟩ := shiftTerminals_gapSumOmit W S p iMax hiMax
  have hpDeg' : T'.deg ⟨0, by omega⟩ = 2 := by
    classical
    unfold CircleSteinerTree.deg at hpDeg ⊢
    let perm := shiftPerm S.hk T.nSteiner p
    have hPerm0 : perm ⟨0, by omega⟩ = ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ := by
      simp [perm, shiftPerm, show (0 : ℕ) < k by omega, Nat.mod_eq_of_lt p.isLt]
    have hBij : (Finset.univ.filter (fun w => T'.graph.Adj ⟨0, by omega⟩ w)).card =
        (Finset.univ.filter (fun w => T.graph.Adj ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ w)).card := by
      refine Finset.card_bij (fun w _ => perm w) ?_ ?_ ?_
      · intro w hw
        have hadj : T.graph.Adj (perm ⟨0, by omega⟩) (perm w) := (Finset.mem_filter.1 hw).2
        rw [hPerm0] at hadj; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      · intro w₁ _ w₂ _ h; exact perm.injective h
      · intro w hw
        have hadj : T.graph.Adj ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ w := (Finset.mem_filter.1 hw).2
        refine ⟨perm.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, perm.apply_symm_apply w⟩
        change T.graph.Adj (perm ⟨0, by omega⟩) (perm (perm.symm w))
        rw [hPerm0, perm.apply_symm_apply]; exact hadj
    rw [hBij]; exact hpDeg
  obtain ⟨k₁, k₂, S₁, S₂, T₁, T₂, hk₁, hk₂, hSum, hMin₁, hMin₂, hLenSplit,
      ι₁, ι₂, hInj₁, hInj₂, hAng₁, hAng₂, hU, hI, hBox⟩ :=
    nonfull_split_tree_zero hk3 S' T' hMin' hpDeg'
  obtain ⟨iMax₁, _, hiMax₁⟩ := Finset.exists_max_image Finset.univ (halfGap S₁)
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩, Finset.mem_univ _⟩
  obtain ⟨iMax₂, _, hiMax₂⟩ := Finset.exists_max_image Finset.univ (halfGap S₂)
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩, Finset.mem_univ _⟩
  have hMax1 : IsMaxGapIdx S₁ iMax₁ := fun j => hiMax₁ j (Finset.mem_univ j)
  have hMax2 : IsMaxGapIdx S₂ iMax₂ := fun j => hiMax₂ j (Finset.mem_univ j)
  have hSplitGap := lem_4_1_nonfull_split_proof W hW_mono S' S₁ S₂ hk3 hk₁ hk₂ hSum
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩
    (by simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk)])
    ⟨ι₁, ι₂, hInj₁, hInj₂, hAng₁, hAng₂, hU, hI, fun j hj => by
      have h1 : (0 : ℕ) + 1 < k₁ := Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk
      simpa [h1] using hBox j hj⟩
    ⟨(iMax.val + k - p.val) % k, Nat.mod_lt _ (by omega)⟩ hiMax' iMax₁ hMax1 iMax₂ hMax2
  refine ⟨k₁, k₂, S₁, S₂, T₁, T₂, iMax₁, iMax₂, hk₁, hk₂, hMin₁, hMin₂, hMax1, hMax2,
    by linarith, by linarith⟩

/-! ### Section 5: Existence of Vertex-Disjoint Consecutive Cherries (`k = 3` and `k ≥ 4`) -/

/-- A consecutive cherry at gap `i : Fin k` is a Steiner vertex `s` (`j : Fin T.nSteiner`)
    adjacent to terminals `i` and `(i + 1) % k` (plus a third neighbor `w`). -/
def IsConsecCherry {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (i : Fin k) (j : Fin T.nSteiner) : Prop :=
  let s : Fin (k + T.nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
  let iNext : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk)⟩
  T.graph.Adj s ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ ∧
  T.graph.Adj s ⟨iNext.val, Nat.lt_add_right T.nSteiner iNext.isLt⟩

lemma full_k3_all_cherries (S : CircleTerminals 3) (T : CircleSteinerTree S) (hFull : T.IsFull) :
    ∃ j : Fin T.nSteiner, ∀ i : Fin 3, IsConsecCherry T i j := by
  classical
  have hnS : T.nSteiner = 1 := by have := nSteiner_eq_sub_two T hFull; omega
  let j0 : Fin T.nSteiner := ⟨0, by omega⟩
  let s : Fin (3 + T.nSteiner) := ⟨3 + 0, by omega⟩
  refine ⟨j0, fun i => ?_⟩
  -- Every terminal `a : Fin 3` has degree `1` in `T`, and since `T` is a connected tree with `3` terminals
  -- of degree `1` and `1` Steiner vertex `s` of degree `3`, `s` MUST be adjacent to ALL 3 terminals!
  have hAdjAll : ∀ a : Fin 3, T.graph.Adj s ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ := by
    intro a
    have hdegS : (T.graph.neighborFinset s).card = 3 := by
      rw [← SimpleGraph.degree, ← deg_eq_degree]; exact (hFull.2.2 j0).2.1
    have hSub : T.graph.neighborFinset s ⊆ Finset.univ.erase s := by
      intro x hx
      exact Finset.mem_erase.2 ⟨(T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 hx)).symm, Finset.mem_univ _⟩
    have hCardE : (Finset.univ.erase s : Finset (Fin (3 + T.nSteiner))).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hEq := Finset.eq_of_subset_of_card_le hSub (by rw [hdegS, hCardE])
    have haNe : (⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ : Fin (3 + T.nSteiner)) ≠ s := by
      intro h; have := congrArg Fin.val h; simp [s] at this; have := a.isLt; omega
    have hmem : (⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ : Fin (3 + T.nSteiner)) ∈ T.graph.neighborFinset s := by
      rw [hEq]; exact Finset.mem_erase.2 ⟨haNe, Finset.mem_univ _⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).1 hmem
  exact ⟨hAdjAll i, hAdjAll ⟨(i.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩⟩

/-- For any full planar Steiner tree on `k ≥ 4` terminals, the `(k - 2)`-vertex Steiner subtree
    has at least two distinct leaves, yielding two vertex-disjoint (hence non-adjacent!)
    consecutive cherries `(i₁, j₁)` and `(i₂, j₂)`! -/
lemma full_has_two_cherries {k : ℕ} (hk4 : 4 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar) :
    ∃ (i₁ i₂ : Fin k) (j₁ j₂ : Fin T.nSteiner),
      j₁ ≠ j₂ ∧ i₁ ≠ i₂ ∧ (i₁.val + 1) % k ≠ i₂.val ∧ (i₂.val + 1) % k ≠ i₁.val ∧
      IsConsecCherry T i₁ j₁ ∧ IsConsecCherry T i₂ j₂ := by
  classical
  have hnS : T.nSteiner = k - 2 := nSteiner_eq_sub_two T hFull
  let GS : SimpleGraph (Fin T.nSteiner) :=
    { Adj := fun a b => T.graph.Adj ⟨k + a.val, Nat.add_lt_add_left a.isLt k⟩
                                    ⟨k + b.val, Nat.add_lt_add_left b.isLt k⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => T.graph.loopless.irrefl _ h⟩ }
  -- Prove `GS.IsTree` (no simple path between two Steiner vertices can visit a degree-1 terminal!):
  have hGSTree : GS.IsTree := by
    rw [SimpleGraph.isTree_iff_existsUnique_path]
    refine ⟨⟨⟨0, by omega⟩⟩, fun a b => ?_⟩
    let sa : Fin (k + T.nSteiner) := ⟨k + a.val, Nat.add_lt_add_left a.isLt k⟩
    let sb : Fin (k + T.nSteiner) := ⟨k + b.val, Nat.add_lt_add_left b.isLt k⟩
    obtain ⟨p, hp, huniq⟩ := T.isTree.existsUnique_path sa sb
    have hpIn : ∀ v ∈ p.support, k ≤ v.val := by
      intro v hv
      by_contra hlt
      push Not at hlt
      let i : Fin k := ⟨v.val, hlt⟩
      have hdeg1 : T.graph.degree v = 1 := by
        rw [← deg_eq_degree, show v = ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ from rfl]
        exact hFull.2.1 i
      have hneA : sa ≠ v := fun h => by have := congrArg Fin.val h; simp [sa] at this; omega
      have hneB : sb ≠ v := fun h => by have := congrArg Fin.val h; simp [sb] at this; omega
      exact leaf_not_mem_path hdeg1 hneA hneB p hp hv
    have hLift : ∀ {x y : Fin (k + T.nSteiner)} (r : T.graph.Walk x y)
        (hx : k ≤ x.val) (hy : k ≤ y.val),
        (∀ z ∈ r.support, k ≤ z.val) →
        ∃ r' : GS.Walk ⟨x.val - k, by have := x.isLt; omega⟩ ⟨y.val - k, by have := y.isLt; omega⟩,
          r'.support.map (fun j : Fin T.nSteiner => (⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + T.nSteiner))) =
            r.support := by
      intro x y r
      induction r with
      | nil =>
        intro hx hy _
        refine ⟨SimpleGraph.Walk.nil, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact Fin.ext (by simp; omega)
      | @cons x1 x2 x3 hadj r' ih =>
        intro hx hy hrIn
        have hx2 : k ≤ x2.val := hrIn x2 (List.mem_cons_of_mem _ r'.start_mem_support)
        obtain ⟨q', hq'⟩ := ih hx2 hy (fun z hz => hrIn z (List.mem_cons_of_mem _ hz))
        have hadj' : GS.Adj ⟨x1.val - k, by have := x1.isLt; omega⟩ ⟨x2.val - k, by have := x2.isLt; omega⟩ := by
          change T.graph.Adj ⟨k + (x1.val - k), _⟩ ⟨k + (x2.val - k), _⟩
          have h1 : (⟨k + (x1.val - k), by have := x1.isLt; omega⟩ : Fin (k + T.nSteiner)) = x1 := Fin.ext (by simp; omega)
          have h2 : (⟨k + (x2.val - k), by have := x2.isLt; omega⟩ : Fin (k + T.nSteiner)) = x2 := Fin.ext (by simp; omega)
          rw [h1, h2]; exact hadj
        refine ⟨SimpleGraph.Walk.cons hadj' q', ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.map_cons, hq', List.cons.injEq, and_true]
        exact Fin.ext (by simp; omega)
    obtain ⟨p0, hp0⟩ := hLift p (by simp [sa]) (by simp [sb]) hpIn
    let p' : GS.Walk a b := p0.copy (Fin.ext (by simp [sa])) (Fin.ext (by simp [sb]))
    have hp'Supp : p'.support.map (fun j : Fin T.nSteiner => (⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + T.nSteiner))) =
        p.support := by rw [SimpleGraph.Walk.support_copy]; exact hp0
    have hp'IsP : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map _ (by rw [hp'Supp]; exact hp.support_nodup)
    let emb : GS →g T.graph := ⟨fun j => ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩, fun h => h⟩
    have hEmbInj : Function.Injective emb := fun x y h => Fin.ext (by have := congrArg Fin.val h; simp [emb] at this; omega)
    refine ⟨p', hp'IsP, fun q hq => ?_⟩
    have h1 : q.map emb = p := huniq _ (hq.map hEmbInj)
    have h2 : p'.map emb = p := huniq _ (hp'IsP.map hEmbInj)
    have hSupp : q.support = p'.support :=
      List.map_injective_iff.2 hEmbInj
        (by simpa [SimpleGraph.Walk.support_map] using congrArg SimpleGraph.Walk.support (h1.trans h2.symm))
    exact SimpleGraph.Walk.ext_support hSupp
  -- By `tree_has_two_leaves`, `GS` has two distinct leaves `j₁ ≠ j₂`!
  have hCardS : 2 ≤ Fintype.card (Fin T.nSteiner) := by rw [Fintype.card_fin]; omega
  obtain ⟨j₁, j₂, hjNe, hDeg1, hDeg2⟩ := tree_has_two_leaves hGSTree hCardS
  -- Helper: any leaf `j` of `GS` is a consecutive cherry at some `i : Fin k`!
  have hLeafCherry : ∀ j : Fin T.nSteiner, GS.degree j = 1 → ∃ i : Fin k, IsConsecCherry T i j := by
    intro j hjDeg
    let sj : Fin (k + T.nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    let nbrAll := T.graph.neighborFinset sj
    let nbrTerm := nbrAll.filter (fun v => v.val < k)
    let nbrStein := nbrAll.filter (fun v => ¬(v.val < k))
    have hAllCard : nbrAll.card = 3 := by
      rw [← SimpleGraph.degree, ← deg_eq_degree]; exact (hFull.2.2 j).2.1
    have hSteinCard : nbrStein.card = 1 := by
      have hBij : nbrStein.card = (GS.neighborFinset j).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val - k, by have := v.isLt; omega⟩) ?_ ?_ ?_
        · intro v hv
          have hv1 := (Finset.mem_filter.1 hv)
          have hadj : T.graph.Adj sj v := (SimpleGraph.mem_neighborFinset _ _ _).1 hv1.1
          have hvGe : k ≤ v.val := Nat.le_of_not_lt hv1.2
          have hvEq : (⟨k + (v.val - k), by have := v.isLt; omega⟩ : Fin (k + T.nSteiner)) = v :=
            Fin.ext (by simp; omega)
          exact (SimpleGraph.mem_neighborFinset GS j _).2 (by change T.graph.Adj sj _; rw [hvEq]; exact hadj)
        · intro v₁ hv₁ v₂ hv₂ h
          have h1 : k ≤ v₁.val := Nat.le_of_not_lt (Finset.mem_filter.1 hv₁).2
          have h2 : k ≤ v₂.val := Nat.le_of_not_lt (Finset.mem_filter.1 hv₂).2
          have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
        · intro b hb
          have hadj : T.graph.Adj sj ⟨k + b.val, Nat.add_lt_add_left b.isLt k⟩ :=
            (SimpleGraph.mem_neighborFinset GS j b).1 hb
          refine ⟨⟨k + b.val, Nat.add_lt_add_left b.isLt k⟩,
            Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hadj, by simp⟩, Fin.ext (by simp)⟩
      rw [hBij]; exact hjDeg
    have hPart : nbrTerm.card + nbrStein.card = nbrAll.card := by
      have hDisj : Disjoint nbrTerm nbrStein := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
      have hUnion : nbrTerm ∪ nbrStein = nbrAll := by
        ext v; simp only [nbrTerm, nbrStein, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hv : v.val < k <;> [exact Or.inl ⟨h, hv⟩; exact Or.inr ⟨h, hv⟩]⟩
      rw [← Finset.card_union_of_disjoint hDisj, hUnion]
    have hTermCard : nbrTerm.card = 2 := by omega
    obtain ⟨va, vb, hvNe, hTermPair⟩ := Finset.card_eq_two.1 hTermCard
    have hva : va ∈ nbrTerm := by rw [hTermPair]; simp
    have hvb : vb ∈ nbrTerm := by rw [hTermPair]; simp
    have hvaLt : va.val < k := (Finset.mem_filter.1 hva).2
    have hvbLt : vb.val < k := (Finset.mem_filter.1 hvb).2
    have hvaAdj : T.graph.Adj sj va := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_filter.1 hva).1
    have hvbAdj : T.graph.Adj sj vb := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_filter.1 hvb).1
    -- Also grab the unique Steiner neighbor `vw` of `sj`!
    obtain ⟨vw, hvwEq⟩ := Finset.card_eq_one.1 hSteinCard
    have hAllOnly : ∀ x, T.graph.Adj sj x → x = va ∨ x = vb ∨ x = vw := by
      intro x hx
      by_cases hxLt : x.val < k
      · have : x ∈ ({va, vb} : Finset _) := by rw [← hTermPair]; exact Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hx, hxLt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · have : x ∈ ({vw} : Finset _) := by rw [← hvwEq]; exact Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hx, hxLt⟩
        simp only [Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
    -- Let `a, b : Fin k` be the ordered terminal pair (`a.val < b.val`)!
    let a0 : Fin k := ⟨va.val, hvaLt⟩
    let b0 : Fin k := ⟨vb.val, hvbLt⟩
    have hab0Ne : a0 ≠ b0 := fun h => hvNe (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    let a : Fin k := if a0.val < b0.val then a0 else b0
    let b : Fin k := if a0.val < b0.val then b0 else a0
    have habVal : (a.val = va.val ∧ b.val = vb.val) ∨ (a.val = vb.val ∧ b.val = va.val) := by
      dsimp only [a, b, a0, b0]; split_ifs <;> simp
    have habLt : a.val < b.val := by
      dsimp only [a, b]; split_ifs with h
      · exact h
      · have : a0.val ≠ b0.val := fun h' => hab0Ne (Fin.ext h'); omega
    have haAdj : T.graph.Adj sj ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ := by
      dsimp only [a]; split_ifs <;> [exact hvaAdj; exact hvbAdj]
    have hbAdj : T.graph.Adj sj ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ := by
      dsimp only [b]; split_ifs <;> [exact hvbAdj; exact hvaAdj]
    -- Show `b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = k - 1)` using `planar_paths_non_interleaving`!
    have hConsec : b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = k - 1) := by
      by_contra hNot
      push Not at hNot
      have hMid : a.val + 1 < b.val := by omega
      have hOut : 0 < a.val ∨ b.val + 1 < k := by
        by_contra h0; push Not at h0
        have := b.isLt; exact hNot.2 (by omega) (by omega)
      let c : Fin k := ⟨a.val + 1, by have := b.isLt; omega⟩
      let d : Fin k := if h : 0 < a.val then ⟨0, by omega⟩ else ⟨k - 1, by omega⟩
      let vc : Fin (k + T.nSteiner) := ⟨c.val, Nat.lt_add_right T.nSteiner c.isLt⟩
      let vd : Fin (k + T.nSteiner) := ⟨d.val, Nat.lt_add_right T.nSteiner d.isLt⟩
      let p : T.graph.Walk ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩
                           ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ :=
        SimpleGraph.Walk.cons haAdj.symm (SimpleGraph.Walk.cons hbAdj SimpleGraph.Walk.nil)
      obtain ⟨q, hq, _⟩ := T.isTree.existsUnique_path vc vd
      -- Check `p.support = [a, sj, b]` is disjoint from `q.support`!
      have hcVal : vc.val = a.val + 1 := rfl
      have hdVal : (0 < a.val ∧ vd.val = 0) ∨ (a.val = 0 ∧ vd.val = k - 1 ∧ b.val + 1 < k) := by
        by_cases h0 : 0 < a.val
        · left; refine ⟨h0, ?_⟩; change (if h : 0 < a.val then (⟨0, _⟩ : Fin k) else _).val = 0; rw [dite_eq_left h0]
        · right; refine ⟨by omega, ?_, by rcases hOut with h | h <;> omega⟩
          change (if h : 0 < a.val then _ else (⟨k - 1, _⟩ : Fin k)).val = k - 1; rw [dite_eq_right h0]
      have hcNeA : vc ≠ va := fun h => by
        have hv : vc.val = va.val := congrArg Fin.val h
        rcases habVal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hcNeB : vc ≠ vb := fun h => by
        have hv : vc.val = vb.val := congrArg Fin.val h
        rcases habVal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hdNeA : vd ≠ va := fun h => by
        have hv : vd.val = va.val := congrArg Fin.val h
        rcases hdVal with ⟨h0, hdv⟩ | ⟨h0, hdv, hbk⟩ <;> rcases habVal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hdNeB : vd ≠ vb := fun h => by
        have hv : vd.val = vb.val := congrArg Fin.val h
        rcases hdVal with ⟨h0, hdv⟩ | ⟨h0, hdv, hbk⟩ <;> rcases habVal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hvaNotQ : va ∉ q.support :=
        leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 a0) hcNeA hdNeA q hq
      have hvbNotQ : vb ∉ q.support :=
        leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 b0) hcNeB hdNeB q hq
      have hsjNotQ : sj ∉ q.support := by
        intro hsjIn
        -- Since `vc ≠ sj` and `vd ≠ sj`, `q` visits two distinct neighbors of `sj`!
        have hvcNeS : vc ≠ sj := fun h => by have := congrArg Fin.val h; simp [vc, sj] at this; have := c.isLt; omega
        have hvdNeS : vd ≠ sj := fun h => by have := congrArg Fin.val h; simp [vd, sj] at this; have := d.isLt; omega
        -- Split `q` at `sj`: `q1 = q.takeUntil sj hsjIn` (`vc → sj`, length `≥ 1`) and `q2 = q.dropUntil sj hsjIn` (`sj → vd`, length `≥ 1`)!
        let q1 := q.takeUntil sj hsjIn
        let q2 := q.dropUntil sj hsjIn
        have hqEq : q1.append q2 = q := SimpleGraph.Walk.take_spec q hsjIn
        have hWalkStep : ∀ {u v : Fin (k + T.nSteiner)} (w : T.graph.Walk u v), u ≠ v →
            ∃ x, T.graph.Adj u x ∧ x ∈ w.support ∧ x ≠ u := fun w hne => by
          cases w with
          | nil => exact absurd rfl hne
          | @cons _ x _ hadj r' => exact ⟨x, hadj, List.mem_cons_of_mem _ r'.start_mem_support, (T.graph.ne_of_adj hadj).symm⟩
        have hq1_last : ∃ x1, T.graph.Adj x1 sj ∧ x1 ∈ q1.support ∧ x1 ≠ sj := by
          obtain ⟨x1, hadj, hx1InR, hne⟩ := hWalkStep q1.reverse hvcNeS.symm
          exact ⟨x1, hadj.symm, by simpa [SimpleGraph.Walk.support_reverse] using hx1InR, hne⟩
        have hq2_first : ∃ x2, T.graph.Adj sj x2 ∧ x2 ∈ q2.support ∧ x2 ≠ sj :=
          hWalkStep q2 hvdNeS.symm
        obtain ⟨x1, hx1Adj, hx1In, hx1NeS⟩ := hq1_last
        obtain ⟨x2, hx2Adj, hx2In, hx2NeS⟩ := hq2_first
        have hx1InQ : x1 ∈ q.support := q.support_takeUntil_subset_support hsjIn hx1In
        have hx2InQ : x2 ∈ q.support := q.support_dropUntil_subset_support hsjIn hx2In
        have hx1Ne2 : x1 ≠ x2 := by
          intro hEq; subst hEq
          have hS : q.support = q1.support ++ q2.support.tail := by
            rw [← hqEq, SimpleGraph.Walk.support_append]
          have hx1Tail : x1 ∈ q2.support.tail := by
            have hq2_cons : q2.support = sj :: q2.support.tail := walk_support_eq_cons q2
            rw [hq2_cons, List.mem_cons] at hx2In
            rcases hx2In with rfl | htl
            · exact absurd rfl hx1NeS
            · exact htl
          have hnodup := hq.support_nodup
          rw [hS, List.nodup_append] at hnodup
          exact hnodup.2.2 x1 hx1In x1 hx1Tail rfl
        rcases hAllOnly x1 hx1Adj.symm with rfl | rfl | rfl
        · exact hvaNotQ hx1InQ
        · exact hvbNotQ hx1InQ
        · rcases hAllOnly x2 hx2Adj with rfl | rfl | rfl
          · exact hvaNotQ hx2InQ
          · exact hvbNotQ hx2InQ
          · exact hx1Ne2 rfl
      have hDisjPQ : ∀ x ∈ p.support, x ∉ q.support := by
        intro x hx
        simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · dsimp only [a]; split_ifs <;> [exact hvaNotQ; exact hvbNotQ]
        · exact hsjNotQ
        · dsimp only [b]; split_ifs <;> [exact hvbNotQ; exact hvaNotQ]
      have hdSide : (S.angle b < S.angle d ∧ S.angle d < S.angle a + 2 * Real.pi) ∨ S.angle d < S.angle a := by
        dsimp only [d]; split_ifs with ha0Pos
        · exact Or.inr (S.strictMono ha0Pos)
        · have hbLtLast : b.val < k - 1 := by omega
          have h0Le : S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤ S.angle a := S.strictMono.monotone (Nat.zero_le _)
          exact Or.inl ⟨S.strictMono hbLtLast, by linarith [S.span_lt]⟩
      exact planar_paths_non_interleaving T hPlanar p q hDisjPQ (S.strictMono habLt)
        ⟨S.strictMono (by change a.val < a.val + 1; omega), S.strictMono hMid⟩ hdSide
    rcases hConsec with h1 | ⟨ha0', hbk⟩
    · refine ⟨a, haAdj, ?_⟩
      have hVal : (a.val + 1) % k = b.val := by rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega
      have hV : (⟨(a.val + 1) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩ : Fin (k + T.nSteiner)) =
          ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ := Fin.ext hVal
      rw [hV]; exact hbAdj
    · refine ⟨b, hbAdj, ?_⟩
      have hVal : (b.val + 1) % k = a.val := by rw [show b.val + 1 = k by omega, Nat.mod_self]; omega
      have hV : (⟨(b.val + 1) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩ : Fin (k + T.nSteiner)) =
          ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ := Fin.ext hVal
      rw [hV]; exact haAdj
  obtain ⟨i₁, hc₁⟩ := hLeafCherry j₁ hDeg1
  obtain ⟨i₂, hc₂⟩ := hLeafCherry j₂ hDeg2
  -- Show `{i₁, next(i₁)}` and `{i₂, next(i₂)}` are disjoint (since every terminal has degree `1` in `T` and `j₁ ≠ j₂`)!
  have hTermDisj : ∀ a b : Fin k,
      T.graph.Adj ⟨k + j₁.val, Nat.add_lt_add_left j₁.isLt k⟩ ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ →
      T.graph.Adj ⟨k + j₂.val, Nat.add_lt_add_left j₂.isLt k⟩ ⟨b.val, Nat.lt_add_right T.nSteiner b.isLt⟩ →
      a ≠ b := by
    intro a b ha hb hEq; subst hEq
    have hdeg1 : (T.graph.neighborFinset ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩).card = 1 := by
      rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hFull.2.1 a
    obtain ⟨w0, hw0⟩ := Finset.card_eq_one.1 hdeg1
    have h1 : (⟨k + j₁.val, Nat.add_lt_add_left j₁.isLt k⟩ : Fin (k + T.nSteiner)) ∈
        T.graph.neighborFinset ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 ha.symm
    have h2 : (⟨k + j₂.val, Nat.add_lt_add_left j₂.isLt k⟩ : Fin (k + T.nSteiner)) ∈
        T.graph.neighborFinset ⟨a.val, Nat.lt_add_right T.nSteiner a.isLt⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).2 hb.symm
    rw [hw0, Finset.mem_singleton] at h1 h2
    have := congrArg Fin.val (h1.trans h2.symm); simp at this
    exact hjNe (Fin.ext (by omega))
  refine ⟨i₁, i₂, j₁, j₂, hjNe,
    hTermDisj i₁ i₂ hc₁.1 hc₂.1,
    fun h => hTermDisj ⟨(i₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩ i₂ hc₁.2 hc₂.1 (Fin.ext h),
    fun h => hTermDisj i₁ ⟨(i₂.val + 1) % k, Nat.mod_lt _ (by omega)⟩ hc₁.1 hc₂.2 (Fin.ext h.symm),
    hc₁, hc₂⟩

/-! ### Section 6: Complex Melzak–Ptolemy Cherry Contraction -/

/-- First half of Melzak–Ptolemy cherry algebra: extracts `w`, exact orientation `u₂ = ω² u₁`,
    universal half-plane bound, and Ptolemy identity. -/
private lemma cherry_ptolemy_orient {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull)
    (j₀ : Fin T.nSteiner) (hCherry : IsConsecCherry T ⟨0, by omega⟩ j₀)
    (hψ_le : halfGap S ⟨0, by omega⟩ ≤ Real.pi / 2) :
    let v0 : Fin (k + T.nSteiner) := ⟨0, by omega⟩
    let v1 : Fin (k + T.nSteiner) := ⟨1, by omega⟩
    let s : Fin (k + T.nSteiner) := ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩
    let ψ : ℝ := halfGap S ⟨0, by omega⟩
    let μ : ℝ := (S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2
    let rot : ℂ → ℂ := fun z => z * unitPt (-μ)
    let s' : ℂ := rot (T.pos s)
    let a0' : ℂ := unitPt (-ψ)
    let a1' : ℂ := unitPt ψ
    let d₁ : ℝ := dist a0' s'
    let d₂ : ℝ := dist a1' s'
    let u₁ : ℂ := (1 / d₁) • (a0' - s')
    let u₂ : ℂ := (1 / d₂) • (a1' - s')
    ∃ w : Fin (k + T.nSteiner),
      let w' : ℂ := rot (T.pos w)
      let d₃ : ℝ := dist w' s'
      let u₃ : ℂ := (1 / d₃) • (w' - s')
      T.graph.Adj s w ∧ w ≠ v0 ∧ w ≠ v1 ∧ w ≠ s ∧
      (∀ x, T.graph.Adj s x ↔ x = v0 ∨ x = v1 ∨ x = w) ∧
      0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧ u₁ + u₂ + u₃ = 0 ∧
      u₂ = omega3Sq * u₁ ∧ s'.re < Real.cos ψ ∧
      (∀ v : Fin (k + T.nSteiner), v ≠ v0 → v ≠ v1 → (rot (T.pos v)).re < Real.cos ψ) ∧
      ((rhoTri ψ : ℂ) - s' = -((d₁ + d₂ : ℝ) : ℂ) * u₃) ∧
      ((rhoTri ψ : ℂ) - s' = ((d₁ + d₂ : ℝ) : ℂ) * (omega3 * u₁)) := by
  classical
  intro v0 v1 s ψ μ
  have hψ_pos : 0 < ψ := halfGap_pos S ⟨0, by omega⟩
  have hψ_eq : ψ = (S.angle ⟨1, by omega⟩ - S.angle ⟨0, by omega⟩) / 2 := by
    simp only [ψ, halfGap, show (0 : ℕ) + 1 < k by omega, ↓reduceDIte]
  have h0_eq : S.angle ⟨0, by omega⟩ - μ = -ψ := by dsimp only [μ]; linarith
  have h1_eq : S.angle ⟨1, by omega⟩ - μ = ψ := by dsimp only [μ]; linarith
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
  -- Find the unique 3rd neighbor `w` of `s`:
  have hs0 : T.graph.Adj s v0 := hCherry.1
  have hs1 : T.graph.Adj s v1 := by
    have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [IsConsecCherry, hmod, v1, s] using hCherry.2
  have hv01_ne : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
  have hCard3 : (T.graph.neighborFinset s).card = 3 := by
    rw [← SimpleGraph.degree, ← deg_eq_degree]; exact (hFull.2.2 j₀).2.1
  have h0Mem : v0 ∈ T.graph.neighborFinset s := (SimpleGraph.mem_neighborFinset _ _ _).2 hs0
  have h1Mem : v1 ∈ T.graph.neighborFinset s := (SimpleGraph.mem_neighborFinset _ _ _).2 hs1
  have hCard1 : ((T.graph.neighborFinset s).erase v0 |>.erase v1).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hv01_ne.symm, h1Mem⟩),
        Finset.card_erase_of_mem h0Mem, hCard3]
  obtain ⟨w, hwEq⟩ := Finset.card_eq_one.1 hCard1
  have hwIn : w ∈ ((T.graph.neighborFinset s).erase v0).erase v1 := by rw [hwEq]; simp
  have hwNe1 : w ≠ v1 := (Finset.mem_erase.1 hwIn).1
  have hwNe0 : w ≠ v0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hwIn).2).1
  have hsw : T.graph.Adj s w := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 (Finset.mem_erase.1 hwIn).2).2
  have hwNeS : w ≠ s := (T.graph.ne_of_adj hsw).symm
  have hNbrs : ∀ x, T.graph.Adj s x ↔ x = v0 ∨ x = v1 ∨ x = w := by
    intro x
    constructor
    · intro hx
      by_cases h0 : x = v0
      · exact Or.inl h0
      · by_cases h1 : x = v1
        · exact Or.inr (Or.inl h1)
        · have : x ∈ ({w} : Finset _) := by
            rw [← hwEq]
            exact Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨h0, (SimpleGraph.mem_neighborFinset _ _ _).2 hx⟩⟩
          exact Or.inr (Or.inr (Finset.mem_singleton.1 this))
    · rintro (rfl | rfl | rfl) <;> assumption
  have hFilterEq : Finset.univ.filter (fun x => T.graph.Adj s x) = {v0, v1, w} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hNbrs]
  -- Rotate by `unitPt (-μ)` (an isometry of `ℂ`):
  let rot (z : ℂ) : ℂ := z * unitPt (-μ)
  have hRotNorm : ∀ z : ℂ, ‖rot z‖ = ‖z‖ := fun z => by simp [rot, norm_unitPt]
  have hRotDist : ∀ a b : ℂ, dist (rot a) (rot b) = dist a b := fun a b => by
    rw [Complex.dist_eq, Complex.dist_eq, show rot a - rot b = rot (a - b) by dsimp only [rot]; ring, hRotNorm]
  have hRotMul : ∀ z : ℂ, rot z * unitPt μ = z := fun z => by
    dsimp only [rot]; rw [mul_assoc, ← unitPt_add, neg_add_cancel]
    have : unitPt 0 = 1 := Complex.ext (by simp [unitPt]) (by simp [unitPt])
    rw [this, mul_one]
  have hRotV0 : rot (T.pos v0) = unitPt (-ψ) := by
    dsimp only [rot]; rw [T.pos_terminal ⟨0, by omega⟩, ← unitPt_add, show S.angle ⟨0, by omega⟩ + -μ = -ψ by linarith]
  have hRotV1 : rot (T.pos v1) = unitPt ψ := by
    dsimp only [rot]; rw [T.pos_terminal ⟨1, by omega⟩, ← unitPt_add, show S.angle ⟨1, by omega⟩ + -μ = ψ by linarith]
  have hRotTermLt : ∀ i : Fin k, 2 ≤ i.val → (rot (T.pos ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩)).re < Real.cos ψ := by
    intro i hi
    rw [T.pos_terminal i]
    have hEq : rot (unitPt (S.angle i)) = unitPt (S.angle i - μ) := by
      dsimp only [rot]; rw [← unitPt_add, sub_eq_add_neg]
    rw [hEq]
    simp only [unitPt]
    have hlt1 : ψ < S.angle i - μ := by
      have := S.strictMono (show (⟨1, by omega⟩ : Fin k) < i by exact hi)
      linarith
    have hlt2 : S.angle i - μ < 2 * Real.pi - ψ := by
      have hle : S.angle i ≤ S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
        S.strictMono.monotone (by change i.val ≤ k - 1; omega)
      linarith [S.span_lt]
    by_cases hpi : S.angle i - μ ≤ Real.pi
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hψ_pos) hpi hlt1
    · push Not at hpi
      rw [← Real.cos_two_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hψ_pos) (by linarith) (by linarith)
  -- Set up rotated unit vectors `u₁, u₂, u₃`:
  set s' : ℂ := rot (T.pos s)
  set w' : ℂ := rot (T.pos w)
  set a0' : ℂ := unitPt (-ψ)
  set a1' : ℂ := unitPt ψ
  set d₁ : ℝ := dist a0' s'
  set d₂ : ℝ := dist a1' s'
  set d₃ : ℝ := dist w' s'
  have hd1_pos : 0 < d₁ := by
    dsimp only [d₁, s']; rw [← hRotV0, hRotDist]; exact dist_pos.2 (hFull.1 s v0 hs0).symm
  have hd2_pos : 0 < d₂ := by
    dsimp only [d₂, s']; rw [← hRotV1, hRotDist]; exact dist_pos.2 (hFull.1 s v1 hs1).symm
  have hd3_pos : 0 < d₃ := by
    dsimp only [d₃, w', s']; rw [hRotDist]; exact dist_pos.2 (hFull.1 s w hsw).symm
  set u₁ : ℂ := (1 / d₁) • (a0' - s')
  set u₂ : ℂ := (1 / d₂) • (a1' - s')
  set u₃ : ℂ := (1 / d₃) • (w' - s')
  have hu1_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd1_pos),
      ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hd1_pos)]
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd2_pos),
      ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hd2_pos)]
  have hu3_norm : ‖u₃‖ = 1 := by
    dsimp only [u₃]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd3_pos),
      ← Complex.dist_eq, one_div_mul_cancel (ne_of_gt hd3_pos)]
  have hu_sum : u₁ + u₂ + u₃ = 0 := by
    have hBal := (hFull.2.2 j₀).2.2
    change (∑ x ∈ Finset.univ.filter (fun x => T.graph.Adj s x),
      (1 / dist (T.pos x) (T.pos s)) • (T.pos x - T.pos s)) = 0 at hBal
    rw [hFilterEq, Finset.sum_insert (by simp [hv01_ne, hwNe0.symm]),
        Finset.sum_insert (by simp [hwNe1.symm]), Finset.sum_singleton] at hBal
    have hMul : ((1 / dist (T.pos v0) (T.pos s)) • (T.pos v0 - T.pos s) +
        ((1 / dist (T.pos v1) (T.pos s)) • (T.pos v1 - T.pos s) +
         (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s))) * unitPt (-μ) = 0 := by
      rw [hBal, zero_mul]
    have hd1E : dist (T.pos v0) (T.pos s) = d₁ := by dsimp only [d₁, s']; rw [← hRotV0, hRotDist]
    have hd2E : dist (T.pos v1) (T.pos s) = d₂ := by dsimp only [d₂, s']; rw [← hRotV1, hRotDist]
    have hd3E : dist (T.pos w) (T.pos s) = d₃ := by dsimp only [d₃, w', s']; rw [hRotDist]
    rw [hd1E, hd2E, hd3E] at hMul
    have hRewrite : ∀ (c : ℝ) (x : ℂ), (c • (x - T.pos s)) * unitPt (-μ) = c • (rot x - s') := by
      intro c x; simp only [rot, s', Complex.real_smul]; ring
    rw [add_mul, add_mul, hRewrite, hRewrite, hRewrite, hRotV0, hRotV1] at hMul
    dsimp only [u₁, u₂, u₃, a0', a1', w']; linear_combination hMul
  -- Exact cross-product formula: `Im((a1' - s') * conj(a0' - s')) = 2 sin ψ (cos ψ - s'.re)`!
  have hCrossIm : ((a1' - s') * starRingEnd ℂ (a0' - s')).im = 2 * Real.sin ψ * (Real.cos ψ - s'.re) := by
    simp only [a0', a1', unitPt, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have hCrossUnit : ((a1' - s') * starRingEnd ℂ (a0' - s')).im = d₁ * d₂ * (u₂ * starRingEnd ℂ u₁).im := by
    have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
      dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
    have ha1 : a1' - s' = (d₂ : ℂ) * u₂ := by
      dsimp only [u₂]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (ne_of_gt hd2_pos), Complex.ofReal_one, one_mul]
    rw [ha0, ha1, map_mul, Complex.conj_ofReal]
    have hEq : ((d₂ : ℂ) * u₂) * ((d₁ : ℂ) * starRingEnd ℂ u₁) = ((d₁ * d₂ : ℝ) : ℂ) * (u₂ * starRingEnd ℂ u₁) := by
      push_cast; ring
    rw [hEq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  -- Helper: `(T.pos v * starRingEnd ℂ (unitPt μ)).re = (rot (T.pos v)).re`!
  have hConjEq : starRingEnd ℂ (unitPt μ) = unitPt (-μ) := by
    apply Complex.ext <;> simp [unitPt, Real.cos_neg, Real.sin_neg]
  -- Prove `u₂ = omega3Sq * u₁` by ruling out `u₂ = omega3SqInv * u₁` via Maximum Principle!
  have hOrient : u₂ = omega3Sq * u₁ := by
    rcases unit_sum_zero_cases hu1_norm hu2_norm hu3_norm hu_sum with h | hBad
    · exact h
    · exfalso
      -- Compute `(u₂ * conj u₁).im = -√3 / 2 < 0`, so `cos ψ < s'.re`:
      have hImNeg : (u₂ * starRingEnd ℂ u₁).im = -(Real.sqrt 3 / 2) := by
        rw [hBad, mul_assoc]
        have h1 : u₁ * starRingEnd ℂ u₁ = 1 := by
          rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
        rw [h1, mul_one]; rfl
      have hsReGt : Real.cos ψ < s'.re := by
        rw [hCrossUnit, hImNeg] at hCrossIm
        have hneg : d₁ * d₂ * (-(Real.sqrt 3 / 2)) < 0 := by
          have : (0 : ℝ) < d₁ * d₂ * (Real.sqrt 3 / 2) := by positivity
          linarith
        nlinarith
      -- Inward equilateral apex `f' = cos ψ - √3 sin ψ` satisfies `f' - s' = -(d₁ + d₂) u₃`:
      let f' : ℂ := ⟨Real.cos ψ - Real.sqrt 3 * Real.sin ψ, 0⟩
      have hfEq : f' - a0' = (a1' - a0') * omega3 := by
        apply Complex.ext <;>
          simp only [f', a0', a1', omega3, unitPt, Real.cos_neg, Real.sin_neg,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring
      have hPtolBad : f' - s' = -((d₁ + d₂ : ℝ) : ℂ) * u₃ := by
        have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
          dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
        have ha1 : a1' - s' = (d₂ : ℂ) * u₂ := by
          dsimp only [u₂]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (ne_of_gt hd2_pos), Complex.ofReal_one, one_mul]
        have hAlg1 : (1 : ℂ) - omega3 = omega3Inv := by apply Complex.ext <;> (simp [omega3, omega3Inv]; try ring)
        have hAlg2 : omega3SqInv * omega3 = omega3Inv := by
          apply Complex.ext <;> simp [omega3SqInv, omega3, omega3Inv]
          · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
          · ring
        have hAlg3 : (1 : ℂ) + omega3SqInv = omega3Inv := by apply Complex.ext <;> (simp [omega3SqInv, omega3Inv]; try ring)
        calc f' - s' = (a0' - s') + (f' - a0') := by ring
          _ = (a0' - s') + ((a1' - s') - (a0' - s')) * omega3 := by rw [hfEq]; ring
          _ = (d₁ : ℂ) * ((1 - omega3) * u₁) + (d₂ : ℂ) * ((omega3SqInv * omega3) * u₁) := by
              rw [ha0, ha1, hBad]; ring
          _ = ((d₁ + d₂ : ℝ) : ℂ) * (omega3Inv * u₁) := by rw [hAlg1, hAlg2]; push_cast; ring
          _ = ((d₁ + d₂ : ℝ) : ℂ) * (u₁ + u₂) := by rw [hBad, ← hAlg3]; ring
          _ = -((d₁ + d₂ : ℝ) : ℂ) * u₃ := by linear_combination ((d₁ + d₂ : ℝ) : ℂ) * hu_sum
      have hu3Pos : 0 < u₃.re := by
        have hRe := congrArg Complex.re hPtolBad
        simp only [f', Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hRe
        have h3pos : (0 : ℝ) < Real.sqrt 3 * Real.sin ψ := by positivity
        nlinarith
      have hwGtS : s'.re < w'.re := by
        have hwEq3 : w' - s' = (d₃ : ℂ) * u₃ := by
          dsimp only [u₃]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (ne_of_gt hd3_pos), Complex.ofReal_one, one_mul]
        have hRe := congrArg Complex.re hwEq3
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
        nlinarith
      -- Maximize `(rot (T.pos v)).re` over `V_rest := univ \ {v0, v1, s}` (which contains `w`!):
      let Vrest : Finset (Fin (k + T.nSteiner)) := Finset.univ.filter (fun v => v ≠ v0 ∧ v ≠ v1 ∧ v ≠ s)
      have hwMemR : w ∈ Vrest := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwNe0, hwNe1, hwNeS⟩
      obtain ⟨vmax, hvmaxMem, hvmaxGe⟩ := Finset.exists_max_image Vrest (fun v => (rot (T.pos v)).re) ⟨w, hwMemR⟩
      have hvmaxGtCos : Real.cos ψ < (rot (T.pos vmax)).re := lt_trans hsReGt (lt_of_lt_of_le hwGtS (hvmaxGe w hwMemR))
      have hvmaxGtS : s'.re < (rot (T.pos vmax)).re := lt_of_lt_of_le hwGtS (hvmaxGe w hwMemR)
      have hvmaxNe := (Finset.mem_filter.1 hvmaxMem).2
      by_cases hvLt : vmax.val < k
      · have hge2 : 2 ≤ vmax.val := by
          by_contra hlt2; push Not at hlt2
          interval_cases h : vmax.val
          · exact hvmaxNe.1 (Fin.ext h)
          · exact hvmaxNe.2.1 (Fin.ext h)
        have := hRotTermLt ⟨vmax.val, hvLt⟩ hge2
        linarith
      · let jmax : Fin T.nSteiner := ⟨vmax.val - k, by have := vmax.isLt; omega⟩
        have hEqJ : (⟨k + jmax.val, Nat.add_lt_add_left jmax.isLt k⟩ : Fin (k + T.nSteiner)) = vmax :=
          Fin.ext (by simp [jmax]; omega)
        have hSpec := hFull.2.2 jmax
        rw [hEqJ] at hSpec
        have huNe : unitPt μ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPt]; norm_num)
        obtain ⟨z, hzAdj, hzGt⟩ := steiner_has_neighbor_gt T hFull.1 hSpec.2.1 hSpec.2.2 (unitPt μ) huNe
        rw [hConjEq] at hzGt
        have hzMemR : z ∈ Vrest := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rintro rfl; change (rot (T.pos vmax)).re < (rot (T.pos v0)).re at hzGt; rw [hRotV0] at hzGt; simp [a0', unitPt, Real.cos_neg] at hzGt; linarith
          · rintro rfl; change (rot (T.pos vmax)).re < (rot (T.pos v1)).re at hzGt; rw [hRotV1] at hzGt; simp [a1', unitPt] at hzGt; linarith
          · rintro rfl; change (rot (T.pos vmax)).re < s'.re at hzGt; linarith
        linarith [hvmaxGe z hzMemR]
  -- From `hOrient : u₂ = omega3Sq * u₁`, deduce `s'.re < cos ψ`, exact Ptolemy, and universal half-plane bound!
  have hsReLt : s'.re < Real.cos ψ := by
    have hImPos : (u₂ * starRingEnd ℂ u₁).im = Real.sqrt 3 / 2 := by
      rw [hOrient, mul_assoc]
      have h1 : u₁ * starRingEnd ℂ u₁ = 1 := by
        rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
      rw [h1, mul_one]; rfl
    rw [hCrossUnit, hImPos] at hCrossIm
    have hpos : 0 < d₁ * d₂ * (Real.sqrt 3 / 2) := by positivity
    nlinarith
  have hAllLt : ∀ v : Fin (k + T.nSteiner), v ≠ v0 → v ≠ v1 → (rot (T.pos v)).re < Real.cos ψ := by
    by_contra hEx
    push Not at hEx
    let Vrest : Finset (Fin (k + T.nSteiner)) := Finset.univ.filter (fun v => v ≠ v0 ∧ v ≠ v1 ∧ v ≠ s)
    obtain ⟨vBad, hv0, hv1, hvGe⟩ := hEx
    have hvBadNeS : vBad ≠ s := fun h => by subst h; change Real.cos ψ ≤ s'.re at hvGe; linarith
    have hvBadMem : vBad ∈ Vrest := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0, hv1, hvBadNeS⟩
    obtain ⟨vmax, hvmaxMem, hvmaxGe⟩ := Finset.exists_max_image Vrest (fun v => (rot (T.pos v)).re) ⟨vBad, hvBadMem⟩
    have hvmaxGeCos : Real.cos ψ ≤ (rot (T.pos vmax)).re := le_trans hvGe (hvmaxGe vBad hvBadMem)
    have hvmaxNe := (Finset.mem_filter.1 hvmaxMem).2
    by_cases hvLt : vmax.val < k
    · have hge2 : 2 ≤ vmax.val := by
        by_contra hlt2; push Not at hlt2
        interval_cases h : vmax.val
        · exact hvmaxNe.1 (Fin.ext h)
        · exact hvmaxNe.2.1 (Fin.ext h)
      linarith [hRotTermLt ⟨vmax.val, hvLt⟩ hge2]
    · let jmax : Fin T.nSteiner := ⟨vmax.val - k, by have := vmax.isLt; omega⟩
      have hEqJ : (⟨k + jmax.val, Nat.add_lt_add_left jmax.isLt k⟩ : Fin (k + T.nSteiner)) = vmax :=
        Fin.ext (by simp [jmax]; omega)
      have hSpec := hFull.2.2 jmax
      rw [hEqJ] at hSpec
      have huNe : unitPt μ ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPt]; norm_num)
      obtain ⟨z, _, hzGt⟩ := steiner_has_neighbor_gt T hFull.1 hSpec.2.1 hSpec.2.2 (unitPt μ) huNe
      rw [hConjEq] at hzGt
      have hzMemR : z ∈ Vrest := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · rintro rfl; change (rot (T.pos vmax)).re < (rot (T.pos v0)).re at hzGt; rw [hRotV0] at hzGt; simp [a0', unitPt, Real.cos_neg] at hzGt; linarith
        · rintro rfl; change (rot (T.pos vmax)).re < (rot (T.pos v1)).re at hzGt; rw [hRotV1] at hzGt; simp [a1', unitPt] at hzGt; linarith
        · rintro rfl; change (rot (T.pos vmax)).re < s'.re at hzGt; linarith
      linarith [hvmaxGe z hzMemR]
  -- Exact 6-line Complex Ptolemy Identity for the outward equilateral apex `e' = (rhoTri ψ : ℂ)`:
  set e' : ℂ := (rhoTri ψ : ℂ)
  have heEq : e' - a0' = (a1' - a0') * omega3Inv := by
    apply Complex.ext <;>
      simp only [e', rhoTri, a0', a1', omega3Inv, unitPt, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;> ring
  have hPtol : e' - s' = -((d₁ + d₂ : ℝ) : ℂ) * u₃ := by
    have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
      dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
    have ha1 : a1' - s' = (d₂ : ℂ) * u₂ := by
      dsimp only [u₂]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (ne_of_gt hd2_pos), Complex.ofReal_one, one_mul]
    have hAlg1 : (1 : ℂ) - omega3Inv = omega3 := by apply Complex.ext <;> (simp [omega3, omega3Inv]; try ring)
    have hAlg2 : omega3Sq * omega3Inv = omega3 := by
      apply Complex.ext <;> simp [omega3Sq, omega3Inv, omega3]
      · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
      · ring
    have hAlg3 : (1 : ℂ) + omega3Sq = omega3 := by apply Complex.ext <;> (simp [omega3Sq, omega3]; try ring)
    calc e' - s' = (a0' - s') + (e' - a0') := by ring
      _ = (a0' - s') + ((a1' - s') - (a0' - s')) * omega3Inv := by rw [heEq]; ring
      _ = (d₁ : ℂ) * ((1 - omega3Inv) * u₁) + (d₂ : ℂ) * ((omega3Sq * omega3Inv) * u₁) := by
          rw [ha0, ha1, hOrient]; ring
      _ = ((d₁ + d₂ : ℝ) : ℂ) * (omega3 * u₁) := by rw [hAlg1, hAlg2]; push_cast; ring
      _ = ((d₁ + d₂ : ℝ) : ℂ) * (u₁ + u₂) := by rw [hOrient, ← hAlg3]; ring
      _ = -((d₁ + d₂ : ℝ) : ℂ) * u₃ := by linear_combination ((d₁ + d₂ : ℝ) : ℂ) * hu_sum
  have hPtolOmega : e' - s' = ((d₁ + d₂ : ℝ) : ℂ) * (omega3 * u₁) := by
    have hAlg3 : (1 : ℂ) + omega3Sq = omega3 := by apply Complex.ext <;> (simp [omega3Sq, omega3]; try ring)
    rw [hPtol]
    have : -u₃ = u₁ + u₂ := by linear_combination -hu_sum
    have : -u₃ = omega3 * u₁ := by rw [this, hOrient, ← hAlg3]; ring
    linear_combination ((d₁ + d₂ : ℝ) : ℂ) * this
  exact ⟨w, hsw, hwNe0, hwNe1, hwNeS, hNbrs, hd1_pos, hd2_pos, hd3_pos,
    hu1_norm, hu2_norm, hu3_norm, hu_sum, hOrient, hsReLt, hAllLt, hPtol, hPtolOmega⟩

/-- Complex algebra for a consecutive cherry at `(0, 1)` of `S : CircleTerminals k` (`k ≥ 3`):
    builds the unique circle exit point `p' = unitPt ϑ` (`-ψ < ϑ < ψ`) on `(s', e')` with
    `d₁ + d₂ + d₃ = dist w' p' + dist p' e'`, collinearity, and cone separation. -/
private lemma cherry_ptolemy_exit {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull)
    (j₀ : Fin T.nSteiner) (hCherry : IsConsecCherry T ⟨0, by omega⟩ j₀)
    (hψ_le : halfGap S ⟨0, by omega⟩ ≤ Real.pi / 2) :
    let v0 : Fin (k + T.nSteiner) := ⟨0, by omega⟩
    let v1 : Fin (k + T.nSteiner) := ⟨1, by omega⟩
    let s : Fin (k + T.nSteiner) := ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩
    let ψ : ℝ := halfGap S ⟨0, by omega⟩
    let μ : ℝ := (S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2
    ∃ (w : Fin (k + T.nSteiner)) (ϑ tStar : ℝ),
      T.graph.Adj s w ∧ w ≠ v0 ∧ w ≠ v1 ∧ w ≠ s ∧
      (∀ x, T.graph.Adj s x ↔ x = v0 ∨ x = v1 ∨ x = w) ∧
      -ψ < ϑ ∧ ϑ < ψ ∧ 0 < tStar ∧ tStar < 1 ∧
      (let p : ℂ := unitPt (μ + ϑ)
       let e : ℂ := (rhoTri ψ : ℂ) * unitPt μ
       p = (1 - tStar) • T.pos s + tStar • e ∧
       (1 / dist p (T.pos w)) • (p - T.pos w) = (1 / dist (T.pos s) (T.pos w)) • (T.pos s - T.pos w) ∧
       dist (T.pos s) (T.pos v0) + dist (T.pos s) (T.pos v1) + dist (T.pos s) (T.pos w) =
         dist (T.pos w) p + dist (unitPt ϑ) (rhoTri ψ : ℂ) ∧
       (∀ v : Fin (k + T.nSteiner), v ≠ v0 → v ≠ v1 → (T.pos v * unitPt (-μ)).re < Real.cos ψ) ∧
       (let s' := T.pos s * unitPt (-μ)
        let w' := T.pos w * unitPt (-μ)
        let p' := p * unitPt (-μ)
        (∀ z' : ℂ, (∃ t ∈ Set.Icc (0 : ℝ) 1, z' = (1 - t) • s' + t • p') →
          0 ≤ ((z' - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im ∧
          0 ≤ ((unitPt ψ - s') * starRingEnd ℂ (z' - s')).im) ∧
        ((w' - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im < 0)) := by
  classical
  intro v0 v1 s ψ μ
  have hψ_pos : 0 < ψ := halfGap_pos S ⟨0, by omega⟩
  have hψ_eq : ψ = (S.angle ⟨1, by omega⟩ - S.angle ⟨0, by omega⟩) / 2 := by
    simp only [ψ, halfGap, show (0 : ℕ) + 1 < k by omega, ↓reduceDIte]
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
  let rot : ℂ → ℂ := fun z => z * unitPt (-μ)
  have hRotNorm : ∀ z : ℂ, ‖rot z‖ = ‖z‖ := fun z => by dsimp only [rot]; rw [norm_mul, norm_unitPt, mul_one]
  have hRotDist : ∀ a b : ℂ, dist (rot a) (rot b) = dist a b := fun a b => by
    rw [Complex.dist_eq, Complex.dist_eq, show rot a - rot b = rot (a - b) by dsimp only [rot]; ring, hRotNorm]
  have hRotMul : ∀ z : ℂ, rot z * unitPt μ = z := fun z => by
    dsimp only [rot]; rw [mul_assoc, ← unitPt_add, neg_add_cancel]
    have : unitPt 0 = 1 := Complex.ext (by simp [unitPt]) (by simp [unitPt])
    rw [this, mul_one]
  set s' : ℂ := rot (T.pos s)
  set a0' : ℂ := unitPt (-ψ)
  set a1' : ℂ := unitPt ψ
  set d₁ : ℝ := dist a0' s'
  set d₂ : ℝ := dist a1' s'
  set u₁ : ℂ := (1 / d₁) • (a0' - s')
  set u₂ : ℂ := (1 / d₂) • (a1' - s')
  have hRotV0 : rot (T.pos v0) = a0' := by
    dsimp only [rot, a0']; rw [T.pos_terminal ⟨0, by omega⟩, ← unitPt_add, show S.angle ⟨0, by omega⟩ + -μ = -ψ by dsimp only [μ]; linarith]
  have hRotV1 : rot (T.pos v1) = a1' := by
    dsimp only [rot, a1']; rw [T.pos_terminal ⟨1, by omega⟩, ← unitPt_add, show S.angle ⟨1, by omega⟩ + -μ = ψ by dsimp only [μ]; linarith]
  obtain ⟨w, hsw, hwNe0, hwNe1, hwNeS, hNbrs, hd1_pos, hd2_pos, hd3_pos,
      hu1_norm, hu2_norm, hu3_norm, hu_sum, hOrient, hsReLt, hAllLt, hPtol, hPtolOmega⟩ :=
    cherry_ptolemy_orient hk3 S T hFull j₀ hCherry hψ_le
  set w' : ℂ := rot (T.pos w)
  set d₃ : ℝ := dist w' s'
  set u₃ : ℂ := (1 / d₃) • (w' - s')
  set e' : ℂ := (rhoTri ψ : ℂ)
  change 0 < d₃ at hd3_pos
  change ‖u₃‖ = 1 at hu3_norm
  change u₁ + u₂ + u₃ = 0 at hu_sum
  change u₂ = omega3Sq * u₁ at hOrient
  change s'.re < Real.cos ψ at hsReLt
  change e' - s' = -((d₁ + d₂ : ℝ) : ℂ) * u₃ at hPtol
  change e' - s' = ((d₁ + d₂ : ℝ) : ℂ) * (omega3 * u₁) at hPtolOmega
  -- Find the unique circle crossing `p' = (1 - tStar) • s' + tStar • e'` (`0 < tStar < 1`, `‖p'‖ = 1`):
  have hsNormLt : ‖s'‖ < 1 := by
    dsimp only [s']; rw [hRotNorm]; exact (hFull.2.2 j₀).1
  have heNormGt : 1 < ‖e'‖ := by
    have hrho := rhoTri_gt_one hψ_pos hψ_le
    dsimp only [e']; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hrho
  have hContN : ContinuousOn (fun t : ℝ => ‖(1 - t) • s' + t • e'‖) (Set.Icc 0 1) :=
    ((((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).norm).continuousOn
  have hVal0 : ‖(1 - (0 : ℝ)) • s' + (0 : ℝ) • e'‖ = ‖s'‖ := by simp
  have hVal1 : ‖(1 - (1 : ℝ)) • s' + (1 : ℝ) • e'‖ = ‖e'‖ := by simp
  have h1Mem : (1 : ℝ) ∈ Set.Icc (‖(1 - (0 : ℝ)) • s' + (0 : ℝ) • e'‖) (‖(1 - (1 : ℝ)) • s' + (1 : ℝ) • e'‖) := by
    rw [hVal0, hVal1]; exact ⟨le_of_lt hsNormLt, le_of_lt heNormGt⟩
  obtain ⟨tStar, htStarIcc, hpNorm⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hContN h1Mem
  dsimp only at hpNorm
  have htStar0 : 0 < tStar := lt_of_le_of_ne htStarIcc.1 (fun h => by rw [← h, hVal0] at hpNorm; linarith)
  have htStar1 : tStar < 1 := lt_of_le_of_ne htStarIcc.2 (fun h => by rw [h, hVal1] at hpNorm; linarith)
  set p' : ℂ := (1 - tStar) • s' + tStar • e'
  -- Prove `Real.cos ψ < p'.re` via chord crossing `q'` on `(s', e')` with `q'.re = Real.cos ψ` and `‖q'‖ < 1`!
  have hpReGt : Real.cos ψ < p'.re := by
    have heRe : e'.re = Real.cos ψ + Real.sqrt 3 * Real.sin ψ := by
      rw [show e'.re = rhoTri ψ from Complex.ofReal_re _]; rfl
    have h3sPos : 0 < Real.sqrt 3 * Real.sin ψ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hsin_pos
    have hdenPos : 0 < e'.re - s'.re := by linarith
    let tq : ℝ := (Real.cos ψ - s'.re) / (e'.re - s'.re)
    have htq0 : 0 < tq := div_pos (by linarith) hdenPos
    have htq1 : tq < 1 := (div_lt_one hdenPos).2 (by linarith)
    let q' : ℂ := (1 - tq) • s' + tq • e'
    have hqSub : q' - s' = (tq : ℂ) * (e' - s') := by dsimp only [q']; simp only [Complex.real_smul]; push_cast; ring
    have hqRe : q'.re = Real.cos ψ := by
      have h1 : q'.re - s'.re = tq * (e'.re - s'.re) := by
        have := congrArg Complex.re hqSub
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
        exact this
      dsimp only [tq] at h1
      rw [div_mul_cancel₀ _ (ne_of_gt hdenPos)] at h1; linarith
    -- Show `-sin ψ < q'.im < sin ψ`:
    have hqImGt : -Real.sin ψ < q'.im := by
      have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
        dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
      have hIm1 : ((a0' - s') * starRingEnd ℂ (e' - s')).im = -(d₁ * (d₁ + d₂) * (Real.sqrt 3 / 2)) := by
        rw [ha0, hPtolOmega, map_mul, map_mul, Complex.conj_ofReal]
        have h1 : u₁ * starRingEnd ℂ u₁ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
        have h2 : ((d₁ : ℂ) * u₁) * (((d₁ + d₂ : ℝ) : ℂ) * (starRingEnd ℂ omega3 * starRingEnd ℂ u₁)) =
            ((d₁ * (d₁ + d₂) : ℝ) : ℂ) * starRingEnd ℂ omega3 := by
          calc _ = ((d₁ * (d₁ + d₂) : ℝ) : ℂ) * (starRingEnd ℂ omega3 * (u₁ * starRingEnd ℂ u₁)) := by push_cast; ring
            _ = _ := by rw [h1, mul_one]
        rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        simp [omega3]
      have hIm2 : ((a0' - s') * starRingEnd ℂ (q' - s')).im = (Real.cos ψ - s'.re) * (-Real.sin ψ - q'.im) := by
        have hdecomp : a0' - s' = (q' - s') + (a0' - q') := by ring
        rw [hdecomp, add_mul, Complex.add_im]
        have hself : ((q' - s') * starRingEnd ℂ (q' - s')).im = 0 := by rw [Complex.mul_conj]; simp
        rw [hself, zero_add]
        simp only [a0', unitPt, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.conj_re, Complex.conj_im, hqRe, sub_self, zero_mul, zero_add]
        ring
      have hImScale : ((a0' - s') * starRingEnd ℂ (q' - s')).im = tq * ((a0' - s') * starRingEnd ℂ (e' - s')).im := by
        rw [hqSub, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (a0' - s') (tq : ℂ), mul_assoc,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hImScale, hIm1] at hIm2
      have hProdPos : 0 < tq * (d₁ * (d₁ + d₂) * (Real.sqrt 3 / 2)) := by positivity
      have hProdNeg : (Real.cos ψ - s'.re) * (-Real.sin ψ - q'.im) < 0 := by linarith
      have hFacNeg : -Real.sin ψ - q'.im < 0 := by
        by_contra hnn; push Not at hnn
        have := mul_nonneg (show 0 ≤ Real.cos ψ - s'.re by linarith) hnn
        linarith
      linarith
    have hqImLt : q'.im < Real.sin ψ := by
      have ha1 : a1' - s' = (d₂ : ℂ) * u₂ := by
        dsimp only [u₂]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd2_pos), Complex.ofReal_one, one_mul]
      have hIm1 : ((a1' - s') * starRingEnd ℂ (e' - s')).im = d₂ * (d₁ + d₂) * (Real.sqrt 3 / 2) := by
        rw [ha1, hOrient, hPtolOmega, map_mul, map_mul, Complex.conj_ofReal]
        have h1 : u₁ * starRingEnd ℂ u₁ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
        have h2 : omega3Sq * starRingEnd ℂ omega3 = omega3 := by
          apply Complex.ext <;> simp [omega3Sq, omega3]
          · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
          · ring
        have h3 : ((d₂ : ℂ) * (omega3Sq * u₁)) * (((d₁ + d₂ : ℝ) : ℂ) * (starRingEnd ℂ omega3 * starRingEnd ℂ u₁)) =
            ((d₂ * (d₁ + d₂) : ℝ) : ℂ) * omega3 := by
          calc _ = ((d₂ * (d₁ + d₂) : ℝ) : ℂ) * ((omega3Sq * starRingEnd ℂ omega3) * (u₁ * starRingEnd ℂ u₁)) := by
                push_cast; ring
            _ = _ := by rw [h1, h2, mul_one]
        rw [h3, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        simp [omega3]
      have hIm2 : ((a1' - s') * starRingEnd ℂ (q' - s')).im = (Real.cos ψ - s'.re) * (Real.sin ψ - q'.im) := by
        have hdecomp : a1' - s' = (q' - s') + (a1' - q') := by ring
        rw [hdecomp, add_mul, Complex.add_im]
        have hself : ((q' - s') * starRingEnd ℂ (q' - s')).im = 0 := by rw [Complex.mul_conj]; simp
        rw [hself, zero_add]
        simp only [a1', unitPt, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.conj_re, Complex.conj_im, hqRe, sub_self, zero_mul, zero_add]
        ring
      have hImScale : ((a1' - s') * starRingEnd ℂ (q' - s')).im = tq * ((a1' - s') * starRingEnd ℂ (e' - s')).im := by
        rw [hqSub, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (a1' - s') (tq : ℂ), mul_assoc,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hImScale, hIm1] at hIm2
      have hpos : 0 < tq * (d₂ * (d₁ + d₂) * (Real.sqrt 3 / 2)) := by positivity
      have hProdPos : 0 < (Real.cos ψ - s'.re) * (Real.sin ψ - q'.im) := by linarith
      have hFacPos : 0 < Real.sin ψ - q'.im := by
        by_contra hnp; push Not at hnp
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ Real.cos ψ - s'.re by linarith) hnp
        linarith
      linarith
    have hqNormLt : ‖q'‖ < 1 := by
      have hsq : ‖q'‖ ^ 2 < 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hqRe]
        have hcs := Real.cos_sq_add_sin_sq ψ
        have hqSq : q'.im * q'.im < Real.sin ψ ^ 2 := by
          have h1 : |q'.im| < Real.sin ψ := abs_lt.2 ⟨hqImGt, hqImLt⟩
          have h2 : |q'.im| ^ 2 < Real.sin ψ ^ 2 := pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
          rwa [sq_abs, sq] at h2
        linarith [show Real.cos ψ * Real.cos ψ = Real.cos ψ ^ 2 from (sq _).symm]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    -- Since `‖s'‖ < 1` and `‖q'‖ < 1`, convexity of `‖·‖` shows every point on `[s', q']` has `‖·‖ < 1`, so `tq < tStar`!
    have htqLt : tq < tStar := by
      by_contra hle; push Not at hle
      let r : ℝ := tStar / tq
      have hr0 : 0 ≤ r := div_nonneg (le_of_lt htStar0) (le_of_lt htq0)
      have hr1 : r ≤ 1 := (div_le_one htq0).2 hle
      have hpComb : p' = (1 - r) • s' + r • q' := by
        dsimp only [p', q', r]; simp only [Complex.real_smul]; push_cast
        have htqNe : (tq : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt htq0
        field_simp; ring
      have hle1 : ‖p'‖ < 1 := by
        rw [hpComb]
        calc ‖(1 - r) • s' + r • q'‖
            ≤ ‖(1 - r) • s'‖ + ‖r • q'‖ := norm_add_le _ _
          _ = (1 - r) * ‖s'‖ + r * ‖q'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg hr0]
          _ < (1 - r) * 1 + r * 1 := by
              have h1 : (1 - r) * ‖s'‖ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hsNormLt) (by linarith)
              have h2 : r * ‖q'‖ < r * 1 := mul_lt_mul_of_pos_left hqNormLt (div_pos htStar0 htq0)
              linarith
          _ = 1 := by ring
      linarith
    have hpReEq : p'.re = s'.re + tStar * (e'.re - s'.re) := by
      dsimp only [p']; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    have hqReEq : Real.cos ψ = s'.re + tq * (e'.re - s'.re) := by
      dsimp only [tq]; rw [div_mul_cancel₀ _ (ne_of_gt hdenPos)]; ring
    have hmul : tq * (e'.re - s'.re) < tStar * (e'.re - s'.re) := mul_lt_mul_of_pos_right htqLt hdenPos
    linarith
  -- Extract `ϑ = Complex.arg p'` with `-ψ < ϑ < ψ` and `unitPt ϑ = p'`!
  set ϑ : ℝ := Complex.arg p'
  have hpUnit : unitPt ϑ = p' := by
    apply Complex.ext
    · simp only [unitPt, ϑ, Complex.cos_arg (norm_ne_zero_iff.1 (by linarith)), hpNorm, div_one]
    · simp only [unitPt, ϑ, Complex.sin_arg, hpNorm, div_one]
  have hcos_nn : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ_le⟩
  have hpRePos : 0 < p'.re := lt_of_le_of_lt hcos_nn hpReGt
  have hϑ_lt_pi2 : ϑ < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.2 (Or.inl hpRePos)
  have hϑ_gt_npi2 : -(Real.pi / 2) < ϑ := Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hpRePos)
  have hcosϑ : Real.cos ψ < Real.cos ϑ := by
    have : Real.cos ϑ = p'.re := by have := congrArg Complex.re hpUnit; simpa [unitPt] using this
    linarith
  have hϑ_lt : ϑ < ψ := by
    by_contra hge; push Not at hge
    have := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hψ_pos) (by linarith [Real.pi_pos]) hge
    linarith
  have hϑ_gt : -ψ < ϑ := by
    by_contra hle; push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hψ_pos) (by linarith [Real.pi_pos]) (by linarith : ψ ≤ -ϑ)
    rw [Real.cos_neg] at this; linarith
  -- Unrotate back to `p = unitPt (μ + ϑ)` and verify ALL 5 conclusions!
  refine ⟨w, ϑ, tStar, hsw, hwNe0, hwNe1, hwNeS, hNbrs, hϑ_gt, hϑ_lt, htStar0, htStar1, ?_, ?_, ?_, hAllLt, ?_, ?_⟩
  · -- `unitPt (μ + ϑ) = (1 - tStar) • T.pos s + tStar • (rhoTri ψ * unitPt μ)`:
    have h1 : unitPt (μ + ϑ) = p' * unitPt μ := by rw [← hpUnit, unitPt_add, mul_comm]
    rw [h1]
    dsimp only [p', s', e', rot]
    simp only [Complex.real_smul, add_mul, mul_assoc]
    have hu : unitPt (-μ) * unitPt μ = 1 := by
      rw [← unitPt_add, neg_add_cancel]; exact Complex.ext (by simp [unitPt]) (by simp [unitPt])
    rw [hu, mul_one]
  · -- Exact collinearity `(1 / dist p (pos w)) • (p - pos w) = (1 / dist (pos s) (pos w)) • (pos s - pos w)`:
    have hp'Eq : p' - w' = -((d₃ + tStar * (d₁ + d₂) : ℝ) : ℂ) * u₃ := by
      have hwEq3 : s' - w' = -(d₃ : ℂ) * u₃ := by
        have h : w' - s' = (d₃ : ℂ) * u₃ := by
          dsimp only [u₃]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (ne_of_gt hd3_pos), Complex.ofReal_one, one_mul]
        linear_combination -h
      have hpSub : p' - s' = (tStar : ℂ) * (e' - s') := by dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
      calc p' - w' = (s' - w') + (p' - s') := by ring
        _ = -(d₃ : ℂ) * u₃ + (tStar : ℂ) * (-((d₁ + d₂ : ℝ) : ℂ) * u₃) := by rw [hwEq3, hpSub, hPtol]
        _ = -((d₃ + tStar * (d₁ + d₂) : ℝ) : ℂ) * u₃ := by push_cast; ring
    have hdWP : dist (unitPt (μ + ϑ)) (T.pos w) = d₃ + tStar * (d₁ + d₂) := by
      rw [← hRotDist]
      have hrotP : rot (unitPt (μ + ϑ)) = p' := by
        dsimp only [rot]; rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring, hpUnit]
      rw [hrotP, Complex.dist_eq, hp'Eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu3_norm, mul_one]
    have hdSW : dist (T.pos s) (T.pos w) = d₃ := by rw [← hRotDist, dist_comm]
    rw [hdWP, hdSW]
    have hRotBack : ∀ z : ℂ, rot z = 0 → z = 0 := fun z hz => by rw [← hRotMul z, hz, zero_mul]
    apply sub_eq_zero.1; apply hRotBack
    have hEqR : rot ((1 / (d₃ + tStar * (d₁ + d₂))) • (unitPt (μ + ϑ) - T.pos w) -
        (1 / d₃) • (T.pos s - T.pos w)) =
        (1 / (d₃ + tStar * (d₁ + d₂))) • (p' - w') - (1 / d₃) • (s' - w') := by
      have hrotP : rot (unitPt (μ + ϑ)) = p' := by
        dsimp only [rot]; rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring, hpUnit]
      dsimp only [rot, s', w'] at hrotP ⊢
      simp only [Complex.real_smul]
      linear_combination ((1 / (d₃ + tStar * (d₁ + d₂)) : ℝ) : ℂ) * hrotP
    rw [hEqR, hp'Eq]
    have hwEq3 : s' - w' = -(d₃ : ℂ) * u₃ := by
      have h : w' - s' = (d₃ : ℂ) * u₃ := by
        dsimp only [u₃]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd3_pos), Complex.ofReal_one, one_mul]
      linear_combination -h
    rw [hwEq3]
    simp only [Complex.real_smul]; push_cast
    have hne1 : (d₃ + tStar * (d₁ + d₂) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < d₃ + tStar * (d₁ + d₂)).ne'
    have hne2 : (d₃ : ℂ) ≠ 0 := by exact_mod_cast hd3_pos.ne'
    field_simp; ring
  · -- Exact length identity `d₁ + d₂ + d₃ = dist (pos w) p + dist (unitPt ϑ) (rhoTri ψ)`:
    have h1 : dist (T.pos s) (T.pos v0) = d₁ := by rw [← hRotDist, hRotV0, dist_comm]
    have h2 : dist (T.pos s) (T.pos v1) = d₂ := by rw [← hRotDist, hRotV1, dist_comm]
    have h3 : dist (T.pos s) (T.pos w) = d₃ := by rw [← hRotDist, dist_comm]
    have h4 : dist (T.pos w) (unitPt (μ + ϑ)) = d₃ + tStar * (d₁ + d₂) := by
      rw [dist_comm, ← hRotDist]
      have hrotP : rot (unitPt (μ + ϑ)) = p' := by
        dsimp only [rot]; rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring, hpUnit]
      have hp'Eq : p' - w' = -((d₃ + tStar * (d₁ + d₂) : ℝ) : ℂ) * u₃ := by
        have hwEq3 : s' - w' = -(d₃ : ℂ) * u₃ := by
          have h : w' - s' = (d₃ : ℂ) * u₃ := by
            dsimp only [u₃]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
              mul_one_div_cancel (ne_of_gt hd3_pos), Complex.ofReal_one, one_mul]
          linear_combination -h
        have hpSub : p' - s' = (tStar : ℂ) * (e' - s') := by dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
        calc p' - w' = (s' - w') + (p' - s') := by ring
          _ = -(d₃ : ℂ) * u₃ + (tStar : ℂ) * (-((d₁ + d₂ : ℝ) : ℂ) * u₃) := by rw [hwEq3, hpSub, hPtol]
          _ = -((d₃ + tStar * (d₁ + d₂) : ℝ) : ℂ) * u₃ := by push_cast; ring
      rw [hrotP, Complex.dist_eq, hp'Eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu3_norm, mul_one]
    have h5 : dist (unitPt ϑ) (rhoTri ψ : ℂ) = (1 - tStar) * (d₁ + d₂) := by
      rw [hpUnit, Complex.dist_eq]
      have hsub : p' - e' = ((1 - tStar : ℝ) : ℂ) * (s' - e') := by dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
      have hse : s' - e' = ((d₁ + d₂ : ℝ) : ℂ) * u₃ := by linear_combination -hPtol
      rw [hsub, hse, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos (by positivity), hu3_norm, mul_one]
    rw [h1, h2, h3, h4, h5]; ring
  · -- Every point on `[s', p']` lies in the closed `120°` cone `{0 ≤ Im1, 0 ≤ Im2}`:
    intro z' ⟨t, ht, hzEq⟩
    have hrotP : unitPt (μ + ϑ) * unitPt (-μ) = p' := by
      rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring, hpUnit]
    rw [hrotP] at hzEq
    have hzSub : z' - s' = ((t * tStar : ℝ) : ℂ) * (e' - s') := by
      rw [hzEq]; dsimp only [p']; simp only [Complex.real_smul]; push_cast; ring
    have htt0 : 0 ≤ t * tStar := mul_nonneg ht.1 (le_of_lt htStar0)
    have h1 : 0 ≤ ((z' - s') * starRingEnd ℂ (a0' - s')).im := by
      have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
        dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
      rw [hzSub, hPtolOmega, ha0, map_mul, Complex.conj_ofReal]
      have h1u : u₁ * starRingEnd ℂ u₁ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
      have hProd : (((t * tStar : ℝ) : ℂ) * (((d₁ + d₂ : ℝ) : ℂ) * (omega3 * u₁))) * ((d₁ : ℂ) * starRingEnd ℂ u₁) =
          (((t * tStar) * (d₁ + d₂) * d₁ : ℝ) : ℂ) * omega3 := by
        calc _ = (((t * tStar) * (d₁ + d₂) * d₁ : ℝ) : ℂ) * (omega3 * (u₁ * starRingEnd ℂ u₁)) := by push_cast; ring
          _ = _ := by rw [h1u, mul_one]
      rw [hProd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp only [omega3]; positivity
    have h2 : 0 ≤ ((a1' - s') * starRingEnd ℂ (z' - s')).im := by
      have ha1 : a1' - s' = (d₂ : ℂ) * u₂ := by
        dsimp only [u₂]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd2_pos), Complex.ofReal_one, one_mul]
      rw [hzSub, hPtolOmega, ha1, hOrient, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      have h1u : u₁ * starRingEnd ℂ u₁ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
      have h2o : omega3Sq * starRingEnd ℂ omega3 = omega3 := by
        apply Complex.ext <;> simp [omega3Sq, omega3]
        · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
        · ring
      have hProd : ((d₂ : ℂ) * (omega3Sq * u₁)) * (((t * tStar : ℝ) : ℂ) * (((d₁ + d₂ : ℝ) : ℂ) * (starRingEnd ℂ omega3 * starRingEnd ℂ u₁))) =
          (((t * tStar) * (d₁ + d₂) * d₂ : ℝ) : ℂ) * omega3 := by
        calc _ = (((t * tStar) * (d₁ + d₂) * d₂ : ℝ) : ℂ) * ((omega3Sq * starRingEnd ℂ omega3) * (u₁ * starRingEnd ℂ u₁)) := by push_cast; ring
          _ = _ := by rw [h1u, h2o, mul_one]
      rw [hProd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp only [omega3]; positivity
    exact ⟨h1, h2⟩
  · -- `((w' - s') * conj(a0' - s')).im < 0`:
    have ha0 : a0' - s' = (d₁ : ℂ) * u₁ := by
      dsimp only [u₁]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_one_div_cancel (ne_of_gt hd1_pos), Complex.ofReal_one, one_mul]
    have hAlg3 : (1 : ℂ) + omega3Sq = omega3 := by apply Complex.ext <;> (simp [omega3Sq, omega3]; try ring)
    have hwEq : w' - s' = -((d₃ : ℂ) * (omega3 * u₁)) := by
      have hwEq3 : w' - s' = (d₃ : ℂ) * u₃ := by
        dsimp only [u₃]; rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_one_div_cancel (ne_of_gt hd3_pos), Complex.ofReal_one, one_mul]
      have hu3Eq : u₃ = -(omega3 * u₁) := by
        have : u₃ = -(u₁ + u₂) := by linear_combination hu_sum
        rw [this, hOrient, ← hAlg3]; ring
      rw [hwEq3, hu3Eq]; ring
    rw [hwEq, ha0, map_mul, Complex.conj_ofReal]
    have h1u : u₁ * starRingEnd ℂ u₁ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu1_norm]; norm_num
    have hProd : -((d₃ : ℂ) * (omega3 * u₁)) * ((d₁ : ℂ) * starRingEnd ℂ u₁) =
        ((-(d₃ * d₁) : ℝ) : ℂ) * omega3 := by
      calc _ = ((-(d₃ * d₁) : ℝ) : ℂ) * (omega3 * (u₁ * starRingEnd ℂ u₁)) := by push_cast; ring
        _ = _ := by rw [h1u, mul_one]
    rw [hProd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp only [omega3]
    have : 0 < d₃ * d₁ * (Real.sqrt 3 / 2) := by positivity
    linarith

/-- Helper for `cherry_contraction_zero`: no remaining edge `[u, v]` (`u, v ∉ {v0, v1, s, w}`)
    intersects the new edge `[w, p]`. -/
private lemma cherry_red_no_crossing {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (j₀ : Fin T.nSteiner) (hCherry : IsConsecCherry T ⟨0, by omega⟩ j₀)
    (hψ_le : halfGap S ⟨0, by omega⟩ ≤ Real.pi / 2)
    (w : Fin (k + T.nSteiner)) (ϑ : ℝ)
    (hsw : T.graph.Adj ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ w)
    (hwNe0 : w ≠ ⟨0, by omega⟩) (hwNe1 : w ≠ ⟨1, by omega⟩)
    (hwNeS : w ≠ ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩)
    (hNbrs : ∀ x, T.graph.Adj ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ x ↔
      x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = w)
    (hϑ_gt : -halfGap S ⟨0, by omega⟩ < ϑ) (hϑ_lt : ϑ < halfGap S ⟨0, by omega⟩)
    (hCollin : (1 / dist (unitPt ((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2 + ϑ)) (T.pos w)) •
        (unitPt ((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2 + ϑ) - T.pos w) =
      (1 / dist (T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩) (T.pos w)) •
        (T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ - T.pos w))
    (hAllLt : ∀ v : Fin (k + T.nSteiner), v ≠ ⟨0, by omega⟩ → v ≠ ⟨1, by omega⟩ →
      (T.pos v * unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2))).re <
        Real.cos (halfGap S ⟨0, by omega⟩))
    (hConeSeg : ∀ z' : ℂ,
      (∃ t ∈ Set.Icc (0 : ℝ) 1,
        z' = (1 - t) • (T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
                unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2))) +
             t • (unitPt ((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2 + ϑ) *
                unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2)))) →
      0 ≤ ((z' - T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
              unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2))) *
            starRingEnd ℂ (unitPt (-halfGap S ⟨0, by omega⟩) -
              T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
              unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2)))).im ∧
      0 ≤ ((unitPt (halfGap S ⟨0, by omega⟩) -
              T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
              unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2))) *
            starRingEnd ℂ (z' - T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
              unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2)))).im)
    (hwProj : ((T.pos w * unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2)) -
                T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
                unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2))) *
              starRingEnd ℂ (unitPt (-halfGap S ⟨0, by omega⟩) -
                T.pos ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩ *
                unitPt (-((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2)))).im < 0)
    (u v : Fin (k + T.nSteiner)) (huv : T.graph.Adj u v)
    (hu0 : u ≠ ⟨0, by omega⟩) (hu1 : u ≠ ⟨1, by omega⟩) (huS : u ≠ ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩) (huW : u ≠ w)
    (hv0 : v ≠ ⟨0, by omega⟩) (hv1 : v ≠ ⟨1, by omega⟩) (hvS : v ≠ ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩) (hvW : v ≠ w)
    (s₁ : ℝ) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (s₂ : ℝ) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1)
    (hInt : (1 - s₁) • T.pos w + s₁ • unitPt ((S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2 + ϑ) =
      (1 - s₂) • T.pos u + s₂ • T.pos v) : False := by
  classical
  let v0 : Fin (k + T.nSteiner) := ⟨0, by omega⟩
  let v1 : Fin (k + T.nSteiner) := ⟨1, by omega⟩
  let s : Fin (k + T.nSteiner) := ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩
  let ψ : ℝ := halfGap S ⟨0, by omega⟩
  let μ : ℝ := (S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2
  let p : ℂ := unitPt (μ + ϑ)
  have hψ_pos : 0 < ψ := halfGap_pos S ⟨0, by omega⟩
  have hψ_eq : ψ = (S.angle ⟨1, by omega⟩ - S.angle ⟨0, by omega⟩) / 2 := by
    simp only [ψ, halfGap, show (0 : ℕ) + 1 < k by omega, ↓reduceDIte]
  have hs1 : T.graph.Adj s v1 := by
    have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [IsConsecCherry, hmod, v1, s] using hCherry.2
  have hψ_le' : ψ ≤ Real.pi / 2 := hψ_le
  have hϑ_gt' : -ψ < ϑ := hϑ_gt
  have hϑ_lt' : ϑ < ψ := hϑ_lt
  have hrotP : p * unitPt (-μ) = unitPt ϑ := by
    dsimp only [p]; rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring]
  have hpReGt : Real.cos ψ < (p * unitPt (-μ)).re := by
    rw [hrotP]; simp only [unitPt]
    by_cases hϑ0 : 0 ≤ ϑ
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hϑ0 (by linarith [hψ_le', Real.pi_pos]) hϑ_lt'
    · push Not at hϑ0
      rw [← Real.cos_neg ϑ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hψ_le', Real.pi_pos]) (by linarith [hϑ_gt'])
  let z : ℂ := (1 - s₁) • T.pos w + s₁ • p
  let s' : ℂ := T.pos s * unitPt (-μ)
  let w' : ℂ := T.pos w * unitPt (-μ)
  let p' : ℂ := p * unitPt (-μ)
  let z' : ℂ := z * unitPt (-μ)
  have hInt' : (1 - s₁) • T.pos w + s₁ • p = (1 - s₂) • T.pos u + s₂ • T.pos v := hInt
  have hzx : z' = (1 - s₂) • (T.pos u * unitPt (-μ)) + s₂ • (T.pos v * unitPt (-μ)) := by
    dsimp only [z', z]; rw [hInt']; simp only [Complex.real_smul]; ring
  have hzReLt : z'.re < Real.cos ψ := by
    have huLt : (T.pos u * unitPt (-μ)).re < Real.cos ψ := hAllLt u hu0 hu1
    have hvLt : (T.pos v * unitPt (-μ)).re < Real.cos ψ := hAllLt v hv0 hv1
    rw [hzx, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h1 : (1 - s₂) * (T.pos u * unitPt (-μ)).re ≤ (1 - s₂) * Real.cos ψ :=
      mul_le_mul_of_nonneg_left (le_of_lt huLt) (by linarith [hs₂.2])
    by_cases hs20 : s₂ = 0
    · rw [hs20]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact huLt
    · have h2 : s₂ * (T.pos v * unitPt (-μ)).re < s₂ * Real.cos ψ :=
        mul_lt_mul_of_pos_left hvLt (lt_of_le_of_ne hs₂.1 (Ne.symm hs20))
      linarith
  have hdWS_pos : 0 < dist (T.pos s) (T.pos w) := dist_pos.2 (hFull.1 s w hsw)
  have hdWP_pos : 0 < dist p (T.pos w) := by
    by_contra h0; push Not at h0
    have hpeq : p = T.pos w := dist_eq_zero.1 (le_antisymm h0 dist_nonneg)
    have h1 := congrArg (fun a => (a * unitPt (-μ)).re) hpeq
    have hwLt : (T.pos w * unitPt (-μ)).re < Real.cos ψ := hAllLt w hwNe0 hwNe1
    linarith
  let lam : ℝ := dist (T.pos s) (T.pos w) / dist p (T.pos w)
  have hlam0 : 0 < lam := div_pos hdWS_pos hdWP_pos
  have hColS : T.pos s - T.pos w = lam • (p - T.pos w) := by
    have h1 := congrArg (fun a : ℂ => dist (T.pos s) (T.pos w) • a) hCollin
    rw [smul_smul, smul_smul, mul_one_div_cancel (ne_of_gt hdWS_pos), one_smul, mul_one_div] at h1
    exact h1.symm
  have hlam1 : lam < 1 := by
    by_contra hge; push Not at hge
    have hinv0 : 0 < 1 / lam := div_pos one_pos hlam0
    have hinv1 : 1 / lam ≤ 1 := (div_le_one hlam0).2 hge
    have hpCombW : p = (1 - 1 / lam) • T.pos w + (1 / lam) • T.pos s := by
      have h1 := congrArg (fun a : ℂ => (1 / lam) • a) hColS
      rw [smul_smul, one_div_mul_cancel (ne_of_gt hlam0), one_smul] at h1
      have h2 : p - T.pos w = (1 / lam) • (T.pos s - T.pos w) := h1.symm
      have h3 : p = (1 / lam) • (T.pos s - T.pos w) + T.pos w := eq_add_of_sub_eq h2
      rw [h3]; simp only [Complex.real_smul]; push_cast; ring
    have hpRe : (p * unitPt (-μ)).re =
        (1 - 1 / lam) * (T.pos w * unitPt (-μ)).re + (1 / lam) * (T.pos s * unitPt (-μ)).re := by
      rw [hpCombW]; simp only [add_mul, Complex.add_re, Complex.real_smul, mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hwLt : (T.pos w * unitPt (-μ)).re < Real.cos ψ := hAllLt w hwNe0 hwNe1
    have hsLt : (T.pos s * unitPt (-μ)).re < Real.cos ψ := hAllLt s (T.graph.ne_of_adj hCherry.1) (T.graph.ne_of_adj hs1)
    have h1 : (1 - 1 / lam) * (T.pos w * unitPt (-μ)).re ≤ (1 - 1 / lam) * Real.cos ψ :=
      mul_le_mul_of_nonneg_left (le_of_lt hwLt) (by linarith)
    have h2 : (1 / lam) * (T.pos s * unitPt (-μ)).re < (1 / lam) * Real.cos ψ :=
      mul_lt_mul_of_pos_left hsLt hinv0
    linarith
  have hsOnWP : T.pos s = (1 - lam) • T.pos w + lam • p := by
    have h1 : T.pos s = lam • (p - T.pos w) + T.pos w := eq_add_of_sub_eq hColS
    rw [h1]; simp only [Complex.real_smul]; push_cast; ring
  by_cases hs1Le : s₁ ≤ lam
  · let r : ℝ := s₁ / lam
    have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs₁.1 (le_of_lt hlam0), (div_le_one hlam0).2 hs1Le⟩
    have hzWS : (1 - r) • T.pos w + r • T.pos s = (1 - s₂) • T.pos u + s₂ • T.pos v := by
      rw [← hInt', hsOnWP]; dsimp only [r]; simp only [Complex.real_smul]; push_cast
      have hlamNe : (lam : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlam0
      field_simp; ring
    have hDisjT : ({w, s} : Set (Fin (k + T.nSteiner))) ∩ {u, v} = ∅ := by
      ext a; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_or]
      rintro (rfl | rfl)
      · exact ⟨huW.symm, hvW.symm⟩
      · exact ⟨huS.symm, hvS.symm⟩
    exact hPlanar.1 w s u v hsw.symm huv hDisjT r hrIcc s₂ hs₂ hzWS
  · push Not at hs1Le
    let r : ℝ := (s₁ - lam) / (1 - lam)
    have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith [hs₁.2])⟩
    have hzSP : z' = (1 - r) • s' + r • p' := by
      have h1 : z = (1 - r) • T.pos s + r • p := by
        dsimp only [z, r]; rw [hsOnWP]; simp only [Complex.real_smul]; push_cast
        have hne : (1 - lam : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - lam : ℝ) ≠ 0)
        field_simp; ring
      dsimp only [z', s', p']; rw [h1]; simp only [Complex.real_smul]; ring
    let f1 : ℂ → ℝ := fun a' => ((a' - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im
    let f2 : ℂ → ℝ := fun a' => ((unitPt ψ - s') * starRingEnd ℂ (a' - s')).im
    let Cone : Set ℂ := {a' : ℂ | 0 ≤ f1 a' ∧ 0 ≤ f2 a' ∧ a'.re ≤ Real.cos ψ}
    have hc1 : Continuous f1 := Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const)
    have hc2 : Continuous f2 := Complex.continuous_im.comp (continuous_const.mul (Complex.continuous_conj.comp (continuous_id.sub continuous_const)))
    have hConeClosed : IsClosed Cone :=
      (isClosed_Ici.preimage hc1).inter ((isClosed_Ici.preimage hc2).inter (isClosed_Iic.preimage Complex.continuous_re))
    have hConeOpen : IsOpen {a' : ℂ | 0 < f1 a' ∧ 0 < f2 a' ∧ a'.re < Real.cos ψ} :=
      (isOpen_Ioi.preimage hc1).inter ((isOpen_Ioi.preimage hc2).inter (isOpen_Iio.preimage Complex.continuous_re))
    have hzInCone : z' ∈ Cone := by
      obtain ⟨h1, h2⟩ := hConeSeg z' ⟨r, hrIcc, hzSP⟩
      exact ⟨h1, h2, le_of_lt hzReLt⟩
    have hwNotCone : w' ∉ Cone := fun hwC => by linarith [hwC.1, hwProj]
    obtain ⟨q0, hq0, _⟩ := T.isTree.existsUnique_path w u
    have hq0_noV0 : v0 ∉ q0.support :=
      leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 ⟨0, by omega⟩) hwNe0 hu0 q0 hq0
    have hq0_noV1 : v1 ∉ q0.support :=
      leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 ⟨1, by omega⟩) hwNe1 hu1 q0 hq0
    have hq0_noS : s ∉ q0.support := by
      intro hsIn
      let q1 := q0.takeUntil s hsIn
      let q2 := q0.dropUntil s hsIn
      have hWalkStep : ∀ {a b : Fin (k + T.nSteiner)} (wl : T.graph.Walk a b), a ≠ b →
          ∃ y, T.graph.Adj a y ∧ y ∈ wl.support ∧ y ≠ a := fun wl hne => by
        cases wl with
        | nil => exact absurd rfl hne
        | @cons _ y _ hadj r' => exact ⟨y, hadj, List.mem_cons_of_mem _ r'.start_mem_support, (T.graph.ne_of_adj hadj).symm⟩
      obtain ⟨b, hadj, hbIn2, hbNeS⟩ := hWalkStep q2 huS.symm
      have hbInQ0 : b ∈ q0.support := q0.support_dropUntil_subset_support hsIn hbIn2
      rcases (hNbrs b).1 hadj with hb | hb | hb
      · subst b; exact hq0_noV0 hbInQ0
      · subst b; exact hq0_noV1 hbInQ0
      · subst b
        have hspec := SimpleGraph.Walk.take_spec q0 hsIn
        have hS : q0.support = q1.support ++ q2.support.tail := by
          rw [← hspec, SimpleGraph.Walk.support_append]
        have hwInTail : w ∈ q2.support.tail := by
          have hq2_cons : q2.support = s :: q2.support.tail := walk_support_eq_cons q2
          rw [hq2_cons, List.mem_cons] at hbIn2
          rcases hbIn2 with rfl | htl
          · exact absurd rfl hwNeS
          · exact htl
        have hnodup := hq0.support_nodup
        rw [hS, List.nodup_append] at hnodup
        exact hnodup.2.2 w q1.start_mem_support w hwInTail rfl
    have hq0_len : 1 ≤ q0.length := by
      cases q0 with
      | nil => exact absurd rfl huW.symm
      | cons _ _ => simp
    let K0 : Set ℂ := walkEdgeTrace T q0 ∪ cSeg (T.pos u) (T.pos v)
    have hK0_conn : IsPreconnected K0 :=
      (walkEdgeTrace_isPreconnected T q0).union (T.pos u)
        (end_mem_walkEdgeTrace T q0 hq0_len) (left_mem_cSeg _ _) (cSeg_isPreconnected _ _)
    let K' : Set ℂ := (fun a : ℂ => a * unitPt (-μ)) '' K0
    have hK'_conn : IsPreconnected K' := hK0_conn.image _ (continuous_id.mul continuous_const).continuousOn
    have hwInK' : w' ∈ K' := ⟨T.pos w, Or.inl (start_mem_walkEdgeTrace T q0 hq0_len), rfl⟩
    have hzInK' : z' ∈ K' := ⟨z, Or.inr ⟨s₂, hs₂, hInt'⟩, rfl⟩
    have hMeetFr : (K' ∩ frontier Cone).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hCover : K' ⊆ interior Cone ∪ Coneᶜ := by
        intro a' ha'
        by_cases haC : a' ∈ Cone
        · left; by_contra hNotInt
          have hInFr : a' ∈ K' ∩ frontier Cone := ⟨ha', subset_closure haC, hNotInt⟩
          rw [hEmpty] at hInFr; exact hInFr
        · exact Or.inr haC
      have hInt1 : (K' ∩ interior Cone).Nonempty := by
        refine ⟨z', hzInK', ?_⟩
        by_contra hNotInt
        have hInFr : z' ∈ K' ∩ frontier Cone := ⟨hzInK', subset_closure hzInCone, hNotInt⟩
        rw [hEmpty] at hInFr; exact hInFr
      have hInt2 : (K' ∩ Coneᶜ).Nonempty := ⟨w', hwInK', hwNotCone⟩
      obtain ⟨a', _, haInt, haComp⟩ := hK'_conn (interior Cone) Coneᶜ isOpen_interior hConeClosed.isOpen_compl hCover hInt1 hInt2
      exact haComp (interior_subset haInt)
    obtain ⟨u', hu'K', hu'Fr⟩ := hMeetFr
    have hu'Cone : u' ∈ Cone := by rw [← hConeClosed.closure_eq]; exact hu'Fr.1
    have hu'NotOpen : ¬(0 < f1 u' ∧ 0 < f2 u' ∧ u'.re < Real.cos ψ) := fun h =>
      hu'Fr.2 (interior_maximal (s := Cone) (t := {a' : ℂ | 0 < f1 a' ∧ 0 < f2 a' ∧ a'.re < Real.cos ψ})
        (fun a ha => ⟨le_of_lt ha.1, le_of_lt ha.2.1, le_of_lt ha.2.2⟩) hConeOpen h)
    obtain ⟨pt, hptK0, rfl⟩ := hu'K'
    have hEdgeOfK0 : ∃ (a b : Fin (k + T.nSteiner)),
        T.graph.Adj a b ∧ a ≠ v0 ∧ a ≠ v1 ∧ a ≠ s ∧ b ≠ v0 ∧ b ≠ v1 ∧ b ≠ s ∧
        pt ∈ cSeg (T.pos a) (T.pos b) := by
      rcases hptK0 with hQ | hUV
      · have hExt : ∀ {u1 u2 : Fin (k + T.nSteiner)} (wl : T.graph.Walk u1 u2),
            (∀ x ∈ wl.support, x ≠ v0 ∧ x ≠ v1 ∧ x ≠ s) → pt ∈ walkEdgeTrace T wl →
            ∃ a b, T.graph.Adj a b ∧ a ≠ v0 ∧ a ≠ v1 ∧ a ≠ s ∧ b ≠ v0 ∧ b ≠ v1 ∧ b ≠ s ∧
              pt ∈ cSeg (T.pos a) (T.pos b) := by
          intro u1 u2 wl
          induction wl with
          | nil => intro _ hptE; exact False.elim hptE
          | @cons a1 b1 c1 hadj r' ih =>
            intro hrIn hptE
            rcases hptE with hSeg | hTail
            · have ha := hrIn a1 List.mem_cons_self
              have hb := hrIn b1 (List.mem_cons_of_mem _ r'.start_mem_support)
              exact ⟨a1, b1, hadj, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hSeg⟩
            · exact ih (fun x hx => hrIn x (List.mem_cons_of_mem _ hx)) hTail
        exact hExt q0 (fun x hx => ⟨fun h => hq0_noV0 (h ▸ hx), fun h => hq0_noV1 (h ▸ hx),
          fun h => hq0_noS (h ▸ hx)⟩) hQ
      · exact ⟨u, v, huv, hu0, hu1, huS, hv0, hv1, hvS, hUV⟩
    obtain ⟨aE, bE, habE, ha0, ha1, haS, hb0, hb1, hbS, tE, htE, hptEq⟩ := hEdgeOfK0
    have hptReLt : (pt * unitPt (-μ)).re < Real.cos ψ := by
      have hA : (T.pos aE * unitPt (-μ)).re < Real.cos ψ := hAllLt aE ha0 ha1
      have hB : (T.pos bE * unitPt (-μ)).re < Real.cos ψ := hAllLt bE hb0 hb1
      rw [hptEq, add_mul, Complex.add_re, Complex.real_smul, Complex.real_smul,
        mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have h1 : (1 - tE) * (T.pos aE * unitPt (-μ)).re ≤ (1 - tE) * Real.cos ψ :=
        mul_le_mul_of_nonneg_left (le_of_lt hA) (by linarith [htE.2])
      by_cases ht0 : tE = 0
      · rw [ht0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hA
      · have h2 : tE * (T.pos bE * unitPt (-μ)).re < tE * Real.cos ψ :=
          mul_lt_mul_of_pos_left hB (lt_of_le_of_ne htE.1 (Ne.symm ht0))
        linarith
    let pt' : ℂ := pt * unitPt (-μ)
    have hpt'ReLt : pt'.re < Real.cos ψ := hptReLt
    have hEq0 : f1 pt' = 0 ∨ f2 pt' = 0 := by
      by_contra hBoth; push Not at hBoth
      exact hu'NotOpen ⟨lt_of_le_of_ne hu'Cone.1 (Ne.symm hBoth.1),
        lt_of_le_of_ne hu'Cone.2.1 (Ne.symm hBoth.2), hptReLt⟩
    have hsReLt : s'.re < Real.cos ψ := hAllLt s (T.graph.ne_of_adj hCherry.1) (T.graph.ne_of_adj hs1)
    have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
    have hRotV0 : T.pos v0 * unitPt (-μ) = unitPt (-ψ) := by
      rw [T.pos_terminal ⟨0, by omega⟩, ← unitPt_add, show S.angle ⟨0, by omega⟩ + -μ = -ψ by dsimp only [μ]; linarith]
    have hRotV1 : T.pos v1 * unitPt (-μ) = unitPt ψ := by
      rw [T.pos_terminal ⟨1, by omega⟩, ← unitPt_add, show S.angle ⟨1, by omega⟩ + -μ = ψ by dsimp only [μ]; linarith]
    have hCrossPos : 0 < 2 * Real.sin ψ * (Real.cos ψ - s'.re) := mul_pos (by linarith) (by linarith)
    rcases hEq0 with hf1 | hf2
    · let r0 : ℝ := (pt'.re - s'.re) / (Real.cos ψ - s'.re)
      have huCol : pt' - s' = r0 • (unitPt (-ψ) - s') := by
        have hIm : ((pt' - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im = 0 := hf1
        simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.conj_re, Complex.conj_im] at hIm
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, unitPt, Real.cos_neg]
          dsimp only [r0]; rw [div_mul_cancel₀ _ (by linarith)]
        · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, unitPt, Real.sin_neg]
          dsimp only [r0]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by linarith)]; linarith
      have hr0_le1 : r0 ≤ 1 := (div_le_one (by linarith)).2 (le_of_lt (by linarith))
      have hr0_ge0 : 0 ≤ r0 := by
        have h2 : 0 ≤ ((unitPt ψ - s') * starRingEnd ℂ (pt' - s')).im := hu'Cone.2.1
        rw [huCol, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
          mul_comm (unitPt ψ - s') (r0 : ℂ), mul_assoc, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at h2
        have hCross : ((unitPt ψ - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im =
            2 * Real.sin ψ * (Real.cos ψ - s'.re) := by
          simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.sub_re,
            Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
        rw [hCross] at h2
        exact nonneg_of_mul_nonneg_left h2 hCrossPos
      have huSeg0 : (1 - r0) • T.pos s + r0 • T.pos v0 = (1 - tE) • T.pos aE + tE • T.pos bE := by
        rw [← hptEq]
        have h1 : ((1 - r0) • T.pos s + r0 • T.pos v0) * unitPt (-μ) = pt' := by
          simp only [add_mul, Complex.real_smul, mul_assoc, hRotV0]
          have : pt' = s' + (r0 : ℂ) * (unitPt (-ψ) - s') := by
            rw [← Complex.real_smul, ← huCol]; ring
          rw [this]; dsimp only [s']; push_cast; ring
        have huNe : unitPt (-μ) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPt]; norm_num)
        exact mul_right_cancel₀ huNe h1
      have hDisj0 : ({s, v0} : Set (Fin (k + T.nSteiner))) ∩ {aE, bE} = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_or]
        rintro (rfl | rfl)
        · exact ⟨haS.symm, hbS.symm⟩
        · exact ⟨ha0.symm, hb0.symm⟩
      exact hPlanar.1 s v0 aE bE hCherry.1 habE hDisj0 r0 ⟨hr0_ge0, hr0_le1⟩ tE htE huSeg0
    · let r1 : ℝ := (pt'.re - s'.re) / (Real.cos ψ - s'.re)
      have huCol : pt' - s' = r1 • (unitPt ψ - s') := by
        have hIm : ((unitPt ψ - s') * starRingEnd ℂ (pt' - s')).im = 0 := hf2
        simp only [unitPt, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, Complex.conj_re, Complex.conj_im] at hIm
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, unitPt]
          dsimp only [r1]; rw [div_mul_cancel₀ _ (by linarith)]
        · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, unitPt]
          dsimp only [r1]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by linarith)]; linarith
      have hr1_le1 : r1 ≤ 1 := (div_le_one (by linarith)).2 (le_of_lt (by linarith))
      have hr1_ge0 : 0 ≤ r1 := by
        have h1 : 0 ≤ ((pt' - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im := hu'Cone.1
        rw [huCol, Complex.real_smul, mul_assoc, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at h1
        have hCross : ((unitPt ψ - s') * starRingEnd ℂ (unitPt (-ψ) - s')).im =
            2 * Real.sin ψ * (Real.cos ψ - s'.re) := by
          simp only [unitPt, Real.cos_neg, Real.sin_neg, Complex.mul_im, Complex.sub_re,
            Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
        rw [hCross] at h1
        exact nonneg_of_mul_nonneg_left h1 hCrossPos
      have huSeg1 : (1 - r1) • T.pos s + r1 • T.pos v1 = (1 - tE) • T.pos aE + tE • T.pos bE := by
        rw [← hptEq]
        have h1 : ((1 - r1) • T.pos s + r1 • T.pos v1) * unitPt (-μ) = pt' := by
          simp only [add_mul, Complex.real_smul, mul_assoc, hRotV1]
          have : pt' = s' + (r1 : ℂ) * (unitPt ψ - s') := by
            rw [← Complex.real_smul, ← huCol]; ring
          rw [this]; dsimp only [s']; push_cast; ring
        have huNe : unitPt (-μ) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPt]; norm_num)
        exact mul_right_cancel₀ huNe h1
      have hDisj1 : ({s, v1} : Set (Fin (k + T.nSteiner))) ∩ {aE, bE} = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_or]
        rintro (rfl | rfl)
        · exact ⟨haS.symm, hbS.symm⟩
        · exact ⟨ha1.symm, hb1.symm⟩
      exact hPlanar.1 s v1 aE bE hs1 habE hDisj1 r1 ⟨hr1_ge0, hr1_le1⟩ tE htE huSeg1

/-- **Melzak–Ptolemy Cherry Contraction at Gap `0` (`cherry_contraction_zero`):**
    Contracts a consecutive cherry `(0, 1)` (with `ψ = halfGap S 0 ≤ π/2`) of a full planar
    `CircleSteinerTree S` (`k ≥ 3`) into a full planar `CircleSteinerTree S_red` on `k - 1`
    terminals, with exact exit angle `ϑ ∈ (-ψ, ψ)`, exact gap formulas, and exact length identity
    `T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ : ℂ)`! -/
lemma cherry_contraction_zero {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (j₀ : Fin T.nSteiner) (hCherry : IsConsecCherry T ⟨0, by omega⟩ j₀)
    (hψ_le : halfGap S ⟨0, by omega⟩ ≤ Real.pi / 2) :
    let ψ : ℝ := halfGap S ⟨0, by omega⟩
    ∃ (S_red : CircleTerminals (k - 1)) (T_red : CircleSteinerTree S_red) (ϑ : ℝ),
      -ψ < ϑ ∧ ϑ < ψ ∧
      T_red.IsFull ∧ T_red.IsPlanar ∧
      T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ : ℂ) ∧
      halfGap S_red ⟨0, by omega⟩ = halfGap S ⟨1, by omega⟩ + (ψ - ϑ) / 2 ∧
      halfGap S_red ⟨k - 2, by omega⟩ = halfGap S ⟨k - 1, by omega⟩ + (ψ + ϑ) / 2 ∧
      (∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
        halfGap S_red t = halfGap S ⟨t.val + 1, by omega⟩) := by
  classical
  intro ψ
  have hψ_pos : 0 < ψ := halfGap_pos S ⟨0, by omega⟩
  have hψ_eq : ψ = (S.angle ⟨1, by omega⟩ - S.angle ⟨0, by omega⟩) / 2 := by
    simp only [ψ, halfGap, show (0 : ℕ) + 1 < k by omega, ↓reduceDIte]
  let μ : ℝ := (S.angle ⟨0, by omega⟩ + S.angle ⟨1, by omega⟩) / 2
  let v0 : Fin (k + T.nSteiner) := ⟨0, by omega⟩
  let v1 : Fin (k + T.nSteiner) := ⟨1, by omega⟩
  let s : Fin (k + T.nSteiner) := ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩
  obtain ⟨w, ϑ, tStar, hsw, hwNe0, hwNe1, hwNeS, hNbrs, hϑ_gt, hϑ_lt, htStar0, htStar1,
      hpComb, hCollin, hLenId, hAllLt, hConeSeg, hwProj⟩ :=
    cherry_ptolemy_exit hk3 S T hFull j₀ hCherry hψ_le
  let p : ℂ := unitPt (μ + ϑ)
  let e : ℂ := (rhoTri ψ : ℂ) * unitPt μ
  have hAngle0 : S.angle ⟨0, by omega⟩ < μ + ϑ := by dsimp only [μ]; linarith
  have hAngle1 : μ + ϑ < S.angle ⟨1, by omega⟩ := by dsimp only [μ]; linarith
  -- 1. Build `S_red : CircleTerminals (k - 1)`:
  let S_red : CircleTerminals (k - 1) :=
    { hk := by omega
      angle := fun t => if h : t.val = 0 then μ + ϑ else S.angle ⟨t.val + 1, by have := t.isLt; omega⟩
      strictMono := by
        intro a b hab
        have hlt : a.val < b.val := hab
        dsimp only
        split_ifs with ha hb hb
        · omega
        · have h1 : S.angle ⟨1, by omega⟩ ≤ S.angle ⟨b.val + 1, by have := b.isLt; omega⟩ :=
            S.strictMono.monotone (by change 1 ≤ b.val + 1; omega)
          linarith
        · omega
        · exact S.strictMono (by change a.val + 1 < b.val + 1; omega)
      span_lt := by
        dsimp only
        by_cases hk3eq : k = 3
        · subst hk3eq
          simp only [show ¬((1 : ℕ) = 0) by norm_num, ↓reduceDIte]
          have hSp := S.span_lt
          have : S.angle ⟨2, by norm_num⟩ < S.angle ⟨0, by norm_num⟩ + 2 * Real.pi := hSp
          linarith
        · have hnot0 : ¬(k - 1 - 1 = 0) := by omega
          simp only [hnot0, ↓reduceDIte]
          have hEq : (⟨k - 1 - 1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hEq]; linarith [S.span_lt] }
  -- Verify the 3 exact gap identities of `S_red`:
  have hGap0 : halfGap S_red ⟨0, by omega⟩ = halfGap S ⟨1, by omega⟩ + (ψ - ϑ) / 2 := by
    unfold halfGap
    simp only [S_red, show (0 : ℕ) + 1 < k - 1 by omega, ↓reduceDIte,
      show ¬((0 : ℕ) + 1 = 0) by norm_num]
    by_cases h1lt : 1 + 1 < k
    · simp only [h1lt, ↓reduceDIte]
      dsimp only [μ]; linarith
    · omega
  have hGapLast : halfGap S_red ⟨k - 2, by omega⟩ = halfGap S ⟨k - 1, by omega⟩ + (ψ + ϑ) / 2 := by
    unfold halfGap
    have hnotR : ¬(k - 2 + 1 < k - 1) := by omega
    have hnotS : ¬(k - 1 + 1 < k) := by omega
    have hnot0 : ¬(k - 2 = 0) := by omega
    simp only [S_red, hnotR, hnotS, ↓reduceDIte, hnot0]
    have hEq : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hEq]; dsimp only [μ]; linarith
  have hGapMid : ∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
      halfGap S_red t = halfGap S ⟨t.val + 1, by omega⟩ := by
    intro t ht0 htLt
    unfold halfGap
    have h1 : t.val + 1 < k - 1 := by omega
    have h2 : t.val + 1 + 1 < k := by omega
    have hne0 : ¬(t.val = 0) := by omega
    have hne1 : ¬(t.val + 1 = 0) := by omega
    simp only [S_red, h1, h2, hne0, hne1, ↓reduceDIte]
  -- 2. Build the reduced tree `T_red : CircleSteinerTree S_red` with `nSteiner := T.nSteiner - 1`!
  -- Vertex map `oldOf : Fin ((k - 1) + (T.nSteiner - 1)) → Fin (k + T.nSteiner)`:
  --   `0` → `s` (represents the new terminal `p`, connected ONLY to `w`!),
  --   `t` (`1 ≤ t < k - 1`) → terminal `t + 1` of `S` (`2 ≤ t + 1 < k`),
  --   `k - 1 + j'` (`j' < T.nSteiner - 1`) → Steiner vertex `k + (j₀.succAbove j')` of `T`!
  have hnS_pos : 1 ≤ T.nSteiner := by have := nSteiner_eq_sub_two T hFull; omega
  let nS' : ℕ := T.nSteiner - 1
  have hnSEq : nS' + 1 = T.nSteiner := by omega
  let embS : Fin nS' → Fin T.nSteiner := fun j' => (Fin.cast hnSEq.symm j₀).succAbove j' |> Fin.cast hnSEq
  have hEmbS_inj : Function.Injective embS := fun a b h =>
    Fin.succAbove_right_injective (Fin.cast_injective hnSEq h)
  have hEmbS_ne : ∀ j' : Fin nS', embS j' ≠ j₀ := by
    intro j' h
    have := congrArg (Fin.cast hnSEq.symm) h
    simp only [embS, Fin.cast_cast, Fin.cast_eq_self] at this
    exact Fin.succAbove_ne _ _ this
  have hEmbS_surj : ∀ j : Fin T.nSteiner, j ≠ j₀ → ∃ j' : Fin nS', embS j' = j := by
    intro j hj
    have hj' : Fin.cast hnSEq.symm j ≠ Fin.cast hnSEq.symm j₀ := fun h => hj (Fin.cast_injective hnSEq.symm h)
    obtain ⟨j', hjEq⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨j', by dsimp only [embS]; rw [hjEq, Fin.cast_cast, Fin.cast_eq_self]⟩
  -- Map `oldOf` sends `0` to `s`, `1..k-2` to `2..k-1`, and `k-1..` to `k + embS j'` (all of `V \ {v0, v1}`!)
  let oldOf (x : Fin ((k - 1) + nS')) : Fin (k + T.nSteiner) :=
    if h0 : x.val = 0 then s
    else if h1 : x.val < k - 1 then ⟨x.val + 1, by omega⟩
    else ⟨k + (embS ⟨x.val - (k - 1), by have := x.isLt; omega⟩).val,
      Nat.add_lt_add_left (embS ⟨x.val - (k - 1), by have := x.isLt; omega⟩).isLt k⟩
  have hOld_ne0 : ∀ x, oldOf x ≠ v0 := by
    intro x; dsimp only [oldOf]; split_ifs with h0 h1
    · intro h; have := congrArg Fin.val h; simp [s, v0] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0] at this
    · intro h; have := congrArg Fin.val h; simp [v0] at this; omega
  have hOld_ne1 : ∀ x, oldOf x ≠ v1 := by
    intro x; dsimp only [oldOf]; split_ifs with h0 h1
    · intro h; have := congrArg Fin.val h; simp [s, v1] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1] at this; omega
  have hOld_inj : Function.Injective oldOf := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    dsimp only [oldOf] at hv
    split_ifs at hv with hx0 hy0 hy1 hy0 hx1 hy1 hx1 hy1
    · exact Fin.ext (hx0.trans hy0.symm)
    · simp [s] at hv; omega
    · simp [s] at hv
      exact absurd (Fin.ext (by omega) : embS ⟨y.val - (k - 1), by have := y.isLt; omega⟩ = j₀) (hEmbS_ne _)
    · simp [s] at hv; omega
    · dsimp only at hv; exact Fin.ext (by omega)
    · dsimp only at hv; omega
    · simp [s] at hv
      exact absurd (Fin.ext (by omega) : embS ⟨x.val - (k - 1), by have := x.isLt; omega⟩ = j₀) (hEmbS_ne _)
    · dsimp only at hv; omega
    · dsimp only at hv
      have hE : embS ⟨x.val - (k - 1), by have := x.isLt; omega⟩ =
          embS ⟨y.val - (k - 1), by have := y.isLt; omega⟩ := Fin.ext (by omega)
      have := congrArg (Fin.val : Fin nS' → ℕ) (hEmbS_inj hE); simp at this; exact Fin.ext (by omega)
  have hOld_surj : ∀ v : Fin (k + T.nSteiner), v ≠ v0 → v ≠ v1 → ∃ x, oldOf x = v := by
    intro v hv0 hv1
    by_cases hvs : v = s
    · subst hvs; exact ⟨⟨0, by omega⟩, by simp [oldOf]⟩
    · by_cases hvk : v.val < k
      · have hv2 : 2 ≤ v.val := by
          by_contra hlt2; push Not at hlt2
          interval_cases h : v.val
          · exact hv0 (Fin.ext h)
          · exact hv1 (Fin.ext h)
        refine ⟨⟨v.val - 1, by omega⟩, Fin.ext ?_⟩
        simp only [oldOf, show ¬(v.val - 1 = 0) by omega, show v.val - 1 < k - 1 by omega, ↓reduceDIte]
        omega
      · let j : Fin T.nSteiner := ⟨v.val - k, by have := v.isLt; omega⟩
        have hjNe : j ≠ j₀ := fun h => hvs (Fin.ext (by have := congrArg Fin.val h; simp [j, s] at this ⊢; omega))
        obtain ⟨j', hj'⟩ := hEmbS_surj j hjNe
        refine ⟨⟨k - 1 + j'.val, by omega⟩, Fin.ext ?_⟩
        simp only [oldOf, show ¬(k - 1 + j'.val = 0) by omega, show ¬(k - 1 + j'.val < k - 1) by omega, ↓reduceDIte]
        have hsub : (⟨k - 1 + j'.val - (k - 1), by omega⟩ : Fin nS') = j' := Fin.ext (by simp)
        rw [hsub, hj']; simp [j]; omega
  -- Notice `oldOf` is a BIJECTION `Fin ((k - 1) + nS') ≃ {v | v ≠ v0 ∧ v ≠ v1}`!
  let embV : Fin ((k - 1) + nS') ≃ {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1} :=
    Equiv.ofBijective (fun x => ⟨oldOf x, hOld_ne0 x, hOld_ne1 x⟩)
      ⟨fun a b h => hOld_inj (congrArg Subtype.val h), fun ⟨v, hv0, hv1⟩ => by
        obtain ⟨x, hx⟩ := hOld_surj v hv0 hv1; exact ⟨x, Subtype.ext hx⟩⟩
  let G_red : SimpleGraph (Fin ((k - 1) + nS')) :=
    { Adj := fun a b => T.graph.Adj (oldOf a) (oldOf b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => T.graph.loopless.irrefl _ h⟩ }
  have hs0 : T.graph.Adj s v0 := hCherry.1
  have hs1 : T.graph.Adj s v1 := by
    have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [IsConsecCherry, hmod, v1, s] using hCherry.2
  -- Deleting the two degree-1 leaves `v0, v1` from tree `T.graph` leaves a tree `T.graph.induce {v | v ≠ v0 ∧ v ≠ v1}`!
  have hSubTree : (T.graph.induce {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1}).IsTree := by
    rw [SimpleGraph.isTree_iff_existsUnique_path]
    refine ⟨⟨⟨s, (T.graph.ne_of_adj hs0), (T.graph.ne_of_adj hs1)⟩⟩, fun a b => ?_⟩
    obtain ⟨r, hr, huniq⟩ := T.isTree.existsUnique_path a.1 b.1
    have hrIn : ∀ z ∈ r.support, z ≠ v0 ∧ z ≠ v1 := by
      intro z hz
      constructor
      · rintro rfl; exact leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 ⟨0, by omega⟩) a.2.1 b.2.1 r hr hz
      · rintro rfl; exact leaf_not_mem_path (by rw [← deg_eq_degree]; exact hFull.2.1 ⟨1, by omega⟩) a.2.2 b.2.2 r hr hz
    have hLift : ∀ {x y : Fin (k + T.nSteiner)} (q : T.graph.Walk x y)
        (hx : x ≠ v0 ∧ x ≠ v1) (hy : y ≠ v0 ∧ y ≠ v1),
        (∀ z ∈ q.support, z ≠ v0 ∧ z ≠ v1) →
        ∃ q' : (T.graph.induce {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1}).Walk ⟨x, hx⟩ ⟨y, hy⟩,
          q'.support.map Subtype.val = q.support := by
      intro x y q
      induction q with
      | nil => intro hx hy _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x1 x2 x3 hadj q' ih =>
        intro hx hy hqIn
        have hx2 := hqIn x2 (List.mem_cons_of_mem _ q'.start_mem_support)
        obtain ⟨r', hr'⟩ := ih hx2 hy (fun z hz => hqIn z (List.mem_cons_of_mem _ hz))
        have hadj' : (T.graph.induce {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1}).Adj ⟨x1, hx⟩ ⟨x2, hx2⟩ := hadj
        exact ⟨SimpleGraph.Walk.cons hadj' r', by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hr']⟩
    obtain ⟨r', hr'Supp⟩ := hLift r a.2 b.2 hrIn
    have hr'IsP : r'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map Subtype.val (by rw [hr'Supp]; exact hr.support_nodup)
    let embH : T.graph.induce {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1} →g T.graph :=
      SimpleGraph.Embedding.induce _ |>.toHom
    refine ⟨r', hr'IsP, fun q hq => ?_⟩
    have h1 : q.map embH = r := huniq (q.map embH) (hq.map Subtype.val_injective)
    have h2 : r'.map embH = r := huniq (r'.map embH) (hr'IsP.map Subtype.val_injective)
    have hM := congrArg SimpleGraph.Walk.support (h1.trans h2.symm)
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hM
    exact SimpleGraph.Walk.ext_support (List.map_injective_iff.2 Subtype.val_injective hM)
  let eIso : (T.graph.induce {v : Fin (k + T.nSteiner) | v ≠ v0 ∧ v ≠ v1}) ≃g G_red :=
    { toEquiv := embV.symm
      map_rel_iff' := by
        intro a b; simp only [G_red]
        have h1 : oldOf (embV.symm a) = a.1 := congrArg Subtype.val (embV.apply_symm_apply a)
        have h2 : oldOf (embV.symm b) = b.1 := congrArg Subtype.val (embV.apply_symm_apply b)
        rw [h1, h2]; rfl }
  have hGredTree : G_red.IsTree := by
    rw [SimpleGraph.isTree_iff_existsUnique_path]
    have hT0 := (SimpleGraph.isTree_iff_existsUnique_path).1 hSubTree
    refine ⟨⟨eIso (Classical.choice hT0.1)⟩, fun a b => ?_⟩
    obtain ⟨r, hr, huniq⟩ := hT0.2 (eIso.symm a) (eIso.symm b)
    let r' : G_red.Walk a b := (r.map eIso.toHom).copy (eIso.apply_symm_apply a) (eIso.apply_symm_apply b)
    have hr' : r'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
      exact hr.support_nodup.map eIso.injective
    refine ⟨r', hr', fun q hq => ?_⟩
    have h1 : q.map eIso.symm.toHom = r := huniq (q.map eIso.symm.toHom) (hq.map eIso.symm.injective)
    have h2 : r'.map eIso.symm.toHom = r := huniq (r'.map eIso.symm.toHom) (hr'.map eIso.symm.injective)
    have hM := congrArg SimpleGraph.Walk.support (h1.trans h2.symm)
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map] at hM
    exact SimpleGraph.Walk.ext_support (List.map_injective_iff.2 eIso.symm.injective hM)
  let T_red : CircleSteinerTree S_red :=
    { nSteiner := nS'
      graph := G_red
      isTree := hGredTree
      pos := fun x => if x.val = 0 then p else T.pos (oldOf x)
      pos_terminal := fun t => by
        dsimp only [S_red]
        split_ifs with ht0
        · rfl
        · have h1 : oldOf ⟨t.val, Nat.lt_add_right nS' t.isLt⟩ = ⟨t.val + 1, by have := t.isLt; omega⟩ := by
            simp only [oldOf, ht0, t.isLt, ↓reduceDIte]
          rw [h1, T.pos_terminal ⟨t.val + 1, by have := t.isLt; omega⟩]
      pos_in_disk := fun x => by
        split_ifs
        · simp [p, norm_unitPt]
        · exact T.pos_in_disk _ }
  -- Find `xw : Fin ((k - 1) + nS')` with `oldOf xw = w`!
  let z0 : Fin ((k - 1) + nS') := ⟨0, by omega⟩
  let z0T : Fin (k - 1) := ⟨0, by omega⟩
  obtain ⟨xw, hxw⟩ := hOld_surj w hwNe0 hwNe1
  have hxwNe0 : xw ≠ z0 := fun h => hwNeS (by rw [← hxw, h]; rfl)
  have hZeroNbr : ∀ x, T_red.graph.Adj z0 x ↔ x = xw := by
    intro x
    change T.graph.Adj s (oldOf x) ↔ x = xw
    rw [hNbrs]
    constructor
    · rintro (h | h | h)
      · exact absurd h (hOld_ne0 x)
      · exact absurd h (hOld_ne1 x)
      · exact hOld_inj (h.trans hxw.symm)
    · rintro rfl; exact Or.inr (Or.inr hxw)
  have hpNeW : p ≠ T.pos w := by
    intro hEq
    have h1 : (p * unitPt (-μ)).re = (T.pos w * unitPt (-μ)).re := congrArg (fun z => (z * unitPt (-μ)).re) hEq
    have h2 : (T.pos w * unitPt (-μ)).re < Real.cos ψ := hAllLt w hwNe0 hwNe1
    have hrotP : p * unitPt (-μ) = unitPt ϑ := by
      dsimp only [p]; rw [← unitPt_add, show μ + ϑ + -μ = ϑ by ring]
    have h3 : Real.cos ψ < (p * unitPt (-μ)).re := by
      rw [hrotP]; simp only [unitPt]
      by_cases hϑ0 : 0 ≤ ϑ
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi hϑ0 (by linarith [Real.pi_pos]) hϑ_lt
      · push Not at hϑ0
        rw [← Real.cos_neg ϑ]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    linarith
  -- Verify `T_red.IsFull`!
  have hTredFull : T_red.IsFull := by
    refine ⟨?_, ?_, ?_⟩
    · -- Adjacent vertices have distinct positions:
      intro a b hab
      by_cases ha0 : a.val = 0
      · obtain rfl : a = z0 := Fin.ext ha0
        have hbEq : b = xw := (hZeroNbr b).1 hab
        rw [hbEq]
        simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h), hxw]
        exact hpNeW
      · by_cases hb0 : b.val = 0
        · obtain rfl : b = z0 := Fin.ext hb0
          have haEq : a = xw := (hZeroNbr a).1 hab.symm
          rw [haEq]
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h), hxw]
          exact hpNeW.symm
        · simp only [T_red, ha0, hb0, ↓reduceIte]
          exact hFull.1 _ _ hab
    · -- Every terminal of `S_red` has degree `1`:
      intro t
      by_cases ht0 : t.val = 0
      · obtain rfl : t = z0T := Fin.ext ht0
        unfold CircleSteinerTree.deg
        have hF : Finset.univ.filter (fun x => T_red.graph.Adj z0 x) = {xw} := by
          ext x; simp [hZeroNbr]
        change (Finset.univ.filter (fun x => T_red.graph.Adj z0 x)).card = 1
        rw [hF, Finset.card_singleton]
      · let vt : Fin ((k - 1) + nS') := ⟨t.val, Nat.lt_add_right nS' t.isLt⟩
        have hOldT : oldOf vt = ⟨t.val + 1, by have := t.isLt; omega⟩ := by
          simp only [oldOf, vt, ht0, t.isLt, ↓reduceDIte]
        have hBij : (Finset.univ.filter (fun x => T_red.graph.Adj vt x)).card =
            (Finset.univ.filter (fun y => T.graph.Adj (oldOf vt) y)).card := by
          refine Finset.card_bij (fun x _ => oldOf x) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
          · intro x₁ _ x₂ _ h; exact hOld_inj h
          · intro y hy
            have hadj : T.graph.Adj (oldOf vt) y := (Finset.mem_filter.1 hy).2
            have hyNe0 : y ≠ v0 := by
              rintro rfl
              have hdeg := hFull.2.1 ⟨0, by omega⟩
              have hCard1 : (T.graph.neighborFinset v0).card = 1 := by rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hdeg
              obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
              have h1 : s ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hCherry.1.symm
              have h2 : oldOf vt ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm
              rw [hu, Finset.mem_singleton] at h1 h2
              have := congrArg Fin.val (h2.trans h1.symm); rw [hOldT] at this; simp [s] at this; have := t.isLt; omega
            have hyNe1 : y ≠ v1 := by
              rintro rfl
              have hdeg := hFull.2.1 ⟨1, by omega⟩
              have hCard1 : (T.graph.neighborFinset v1).card = 1 := by rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hdeg
              obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
              have h1 : s ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 (by
                have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
                simpa [IsConsecCherry, hmod, v1, s] using hCherry.2.symm)
              have h2 : oldOf vt ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm
              rw [hu, Finset.mem_singleton] at h1 h2
              have := congrArg Fin.val (h2.trans h1.symm); rw [hOldT] at this; simp [s] at this; have := t.isLt; omega
            obtain ⟨x, hx⟩ := hOld_surj y hyNe0 hyNe1
            exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by change T.graph.Adj (oldOf vt) (oldOf x); rw [hx]; exact hadj⟩, hx⟩
        change (Finset.univ.filter (fun x => T_red.graph.Adj vt x)).card = 1
        rw [hBij, hOldT]; exact hFull.2.1 ⟨t.val + 1, by have := t.isLt; omega⟩
    · -- Every Steiner vertex `j' : Fin nS'` of `T_red` has `‖pos‖ < 1`, `deg = 3`, and `120°` force balance!
      intro j'
      have hj'Lt : j'.val < nS' := j'.isLt
      let sj' : Fin ((k - 1) + nS') := ⟨(k - 1) + j'.val, Nat.add_lt_add_left hj'Lt (k - 1)⟩
      have hsj'Ne0 : ¬(sj'.val = 0) := by simp [sj']; omega
      have hOldS : oldOf sj' = ⟨k + (embS j').val, Nat.add_lt_add_left (embS j').isLt k⟩ := by
        simp only [oldOf, sj', hsj'Ne0, show ¬((k - 1) + j'.val < k - 1) by omega, ↓reduceDIte]
        have hsub : (⟨(k - 1) + j'.val - (k - 1), by omega⟩ : Fin nS') = j' := Fin.ext (by simp)
        rw [hsub]
      have hSpec := hFull.2.2 (embS j')
      have hNoV01 : ∀ y, T.graph.Adj (oldOf sj') y → y ≠ v0 ∧ y ≠ v1 := by
        intro y hadj
        constructor
        · rintro rfl
          have hCard1 : (T.graph.neighborFinset v0).card = 1 := by
            rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hFull.2.1 ⟨0, by omega⟩
          obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
          have h1 : s ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hCherry.1.symm
          have h2 : oldOf sj' ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm
          rw [hu, Finset.mem_singleton] at h1 h2
          have := congrArg Fin.val (h2.trans h1.symm); rw [hOldS] at this; simp [s] at this
          exact hEmbS_ne j' (Fin.ext (by omega))
        · rintro rfl
          have hCard1 : (T.graph.neighborFinset v1).card = 1 := by
            rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hFull.2.1 ⟨1, by omega⟩
          obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
          have h1 : s ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 (by
            have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
            simpa [IsConsecCherry, hmod, v1, s] using hCherry.2.symm)
          have h2 : oldOf sj' ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm
          rw [hu, Finset.mem_singleton] at h1 h2
          have := congrArg Fin.val (h2.trans h1.symm); rw [hOldS] at this; simp [s] at this
          exact hEmbS_ne j' (Fin.ext (by omega))
      refine ⟨by change ‖T_red.pos sj'‖ < 1; simp only [T_red, hsj'Ne0, ↓reduceIte, hOldS]; exact hSpec.1, ?_, ?_⟩
      · have hBij : (Finset.univ.filter (fun x => T_red.graph.Adj sj' x)).card =
            (Finset.univ.filter (fun y => T.graph.Adj (oldOf sj') y)).card := by
          refine Finset.card_bij (fun x _ => oldOf x) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
          · intro x₁ _ x₂ _ h; exact hOld_inj h
          · intro y hy
            have hadj : T.graph.Adj (oldOf sj') y := (Finset.mem_filter.1 hy).2
            obtain ⟨hy0, hy1⟩ := hNoV01 y hadj
            obtain ⟨x, hx⟩ := hOld_surj y hy0 hy1
            exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by change T.graph.Adj (oldOf sj') (oldOf x); rw [hx]; exact hadj⟩, hx⟩
        change (Finset.univ.filter (fun x => T_red.graph.Adj sj' x)).card = 3
        rw [hBij, hOldS]; exact hSpec.2.1
      · have hSumEq : (∑ x ∈ Finset.univ.filter (fun x => T_red.graph.Adj sj' x),
            (1 / dist (T_red.pos x) (T_red.pos sj')) • (T_red.pos x - T_red.pos sj')) =
            ∑ y ∈ Finset.univ.filter (fun y => T.graph.Adj (oldOf sj') y),
              (1 / dist (T.pos y) (T.pos (oldOf sj'))) • (T.pos y - T.pos (oldOf sj')) := by
          refine Finset.sum_bij (fun x _ => oldOf x) ?_ ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
          · intro x₁ _ x₂ _ h; exact hOld_inj h
          · intro y hy
            have hadj : T.graph.Adj (oldOf sj') y := (Finset.mem_filter.1 hy).2
            obtain ⟨hy0, hy1⟩ := hNoV01 y hadj
            obtain ⟨x, hx⟩ := hOld_surj y hy0 hy1
            exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by change T.graph.Adj (oldOf sj') (oldOf x); rw [hx]; exact hadj⟩, hx⟩
          · intro x hx
            simp only [T_red, hsj'Ne0, ↓reduceIte]
            by_cases hx0 : x.val = 0
            · obtain rfl : x = z0 := Fin.ext hx0
              have hsjEqW : sj' = xw := (hZeroNbr sj').1 (Finset.mem_filter.1 hx).2.symm
              rw [hsjEqW, hxw]
              simp only [z0, oldOf, ↓reduceDIte, ↓reduceIte]
              exact hCollin
            · simp only [hx0, ↓reduceIte]
        rw [hSumEq, hOldS]; exact hSpec.2.2
  -- Verify exact length identity `T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ : ℂ)`!
  have hLenFinal : T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ : ℂ) := by
    -- Compare double sums: `2 * T.length` minus the 6 pairs touching `{s, v0}`, `{s, v1}`, `{s, w}` equals
    -- `2 * T_red.length` minus the 2 pairs `{0, xw}`!
    let fT (a b : Fin (k + T.nSteiner)) : ℝ := if T.graph.Adj a b then dist (T.pos a) (T.pos b) else 0
    let fR (a b : Fin ((k - 1) + nS')) : ℝ := if T_red.graph.Adj a b then dist (T_red.pos a) (T_red.pos b) else 0
    -- Partition `Fin (k + T.nSteiner) × Fin (k + T.nSteiner)` into:
    -- `E_keep`: pairs `(a, b)` with `a, b ∉ {v0, v1}` and `{a, b} ≠ {s, w}`
    -- `E_drop`: the 6 pairs `(s, v0), (v0, s), (s, v1), (v1, s), (s, w), (w, s)`
    -- Notice EVERY OTHER pair touching `v0` or `v1` has `¬Adj` (since `v0` and `v1` have degree `1` in `T`, only neighbor `s`!)!
    have hOnlyS0 : ∀ x, T.graph.Adj v0 x → x = s := by
      intro x hx
      have hCard1 : (T.graph.neighborFinset v0).card = 1 := by
        rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hFull.2.1 ⟨0, by omega⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
      have h1 : s ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hCherry.1.symm
      have h2 : x ∈ T.graph.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).2 hx
      rw [hu, Finset.mem_singleton] at h1 h2; exact h2.trans h1.symm
    have hOnlyS1 : ∀ x, T.graph.Adj v1 x → x = s := by
      intro x hx
      have hCard1 : (T.graph.neighborFinset v1).card = 1 := by
        rw [← SimpleGraph.degree, ← deg_eq_degree]; exact hFull.2.1 ⟨1, by omega⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hCard1
      have h1 : s ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 (by
        have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [IsConsecCherry, hmod, v1, s] using hCherry.2.symm)
      have h2 : x ∈ T.graph.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).2 hx
      rw [hu, Finset.mem_singleton] at h1 h2; exact h2.trans h1.symm
    have hSumT : (∑ u, ∑ v, fT u v) =
        2 * (dist (T.pos s) (T.pos v0) + dist (T.pos s) (T.pos v1) + dist (T.pos s) (T.pos w)) +
        ∑ x : Fin ((k - 1) + nS'), ∑ y : Fin ((k - 1) + nS'),
          if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y) := by
      -- Peel off `v0`, `v1`, and `s` from the double sum!
      have hInV0 : ∀ v, fT v0 v = if v = s then dist (T.pos s) (T.pos v0) else 0 := by
        intro v; dsimp only [fT]; split_ifs with h1 h2 h2
        · subst h2; rw [dist_comm]
        · exact absurd (hOnlyS0 v h1) h2
        · subst h2; exact absurd hCherry.1.symm h1
        · rfl
      have hInV1 : ∀ v, fT v1 v = if v = s then dist (T.pos s) (T.pos v1) else 0 := by
        intro v; dsimp only [fT]; split_ifs with h1 h2 h2
        · subst h2; rw [dist_comm]
        · exact absurd (hOnlyS1 v h1) h2
        · subst h2
          have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
          have hAdj1 : T.graph.Adj s v1 := by simpa [IsConsecCherry, hmod, v1, s] using hCherry.2
          exact absurd hAdj1.symm h1
        · rfl
      have hInS : ∀ v, fT s v =
          (if v = v0 then dist (T.pos s) (T.pos v0) else 0) +
          (if v = v1 then dist (T.pos s) (T.pos v1) else 0) +
          (if v = w then dist (T.pos s) (T.pos w) else 0) := by
        intro v
        have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
        dsimp only [fT]
        by_cases h0 : v = v0
        · subst v
          rw [ite_eq_left hCherry.1, ite_eq_left rfl, ite_eq_right hv01, ite_eq_right hwNe0.symm]; ring
        · by_cases h1 : v = v1
          · subst v
            rw [ite_eq_left hs1, ite_eq_right hv01.symm, ite_eq_left rfl, ite_eq_right hwNe1.symm]; ring
          · by_cases h2 : v = w
            · subst v
              rw [ite_eq_left hsw, ite_eq_right hwNe0, ite_eq_right hwNe1, ite_eq_left rfl]; ring
            · have hnot : ¬T.graph.Adj s v := fun ha => by rcases (hNbrs v).1 ha with rfl | rfl | rfl <;> contradiction
              rw [ite_eq_right hnot, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; ring
      have hSym : ∀ u v, fT u v = fT v u := fun u v => by
        dsimp only [fT]; by_cases h : T.graph.Adj u v
        · simp [h, h.symm, dist_comm]
        · have h' : ¬T.graph.Adj v u := fun ha => h ha.symm
          simp [h, h']
      -- Split outer sum `Fin (k + T.nSteiner)` into `{v0, v1, s}` and the rest!
      have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
      have hsNe0 : s ≠ v0 := T.graph.ne_of_adj hCherry.1
      have hsNe1 : s ≠ v1 := T.graph.ne_of_adj (by
        have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [IsConsecCherry, hmod, v1, s] using hCherry.2)
      let rest : Finset (Fin (k + T.nSteiner)) := ((Finset.univ.erase v0).erase v1).erase s
      have hOuter : ∀ g : Fin (k + T.nSteiner) → ℝ,
          (∑ u, g u) = g v0 + g v1 + g s + ∑ u ∈ rest, g u := by
        intro g
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hv01.symm, Finset.mem_univ v1⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hsNe1, Finset.mem_erase.2 ⟨hsNe0, Finset.mem_univ s⟩⟩)]
        ring
      have hRow0 : (∑ v, fT v0 v) = dist (T.pos s) (T.pos v0) := by simp [hInV0]
      have hRow1 : (∑ v, fT v1 v) = dist (T.pos s) (T.pos v1) := by simp [hInV1]
      have hRowS : (∑ v, fT s v) = dist (T.pos s) (T.pos v0) + dist (T.pos s) (T.pos v1) + dist (T.pos s) (T.pos w) := by
        simp [hInS, Finset.sum_add_distrib]
      have hRowRest : ∀ u ∈ rest, (∑ v, fT u v) =
          (if u = w then dist (T.pos s) (T.pos w) else 0) + ∑ v ∈ rest, fT u v := by
        intro u hu
        rw [hOuter (fT u)]
        have huNeS : u ≠ s := (Finset.mem_erase.1 hu).1
        have huNe1 : u ≠ v1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
        have huNe0 : u ≠ v0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2).1
        rw [hSym u v0, hInV0 u, ite_eq_right huNeS, hSym u v1, hInV1 u, ite_eq_right huNeS,
            hSym u s, hInS u, ite_eq_right huNe0, ite_eq_right huNe1]; ring
      have hwMemRest : w ∈ rest :=
        Finset.mem_erase.2 ⟨hwNeS, Finset.mem_erase.2 ⟨hwNe1, Finset.mem_erase.2 ⟨hwNe0, Finset.mem_univ w⟩⟩⟩
      rw [hOuter (fun u => ∑ v, fT u v), hRow0, hRow1, hRowS,
          Finset.sum_congr rfl hRowRest, Finset.sum_add_distrib, Finset.sum_ite_eq' rest w,
          ite_eq_left hwMemRest]
      -- Match `∑ u ∈ rest, ∑ v ∈ rest, fT u v` with `∑ x, ∑ y, if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y)`!
      have hRestBij : (∑ u ∈ rest, ∑ v ∈ rest, fT u v) =
          ∑ x : Fin ((k - 1) + nS'), ∑ y : Fin ((k - 1) + nS'),
            if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y) := by
        have hRHS : (∑ x : Fin ((k - 1) + nS'), ∑ y : Fin ((k - 1) + nS'),
            if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y)) =
            ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ y ∈ Finset.univ.erase ⟨0, by omega⟩, fT (oldOf x) (oldOf y) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS')))]
          simp only [↓reduceIte, true_or, Finset.sum_const_zero, zero_add]
          apply Finset.sum_congr rfl
          intro x hx
          have hx0 : x.val ≠ 0 := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS')))]
          simp only [hx0, or_true, ↓reduceIte, zero_add]
          apply Finset.sum_congr rfl
          intro y hy
          have hy0 : y.val ≠ 0 := fun h => (Finset.mem_erase.1 hy).1 (Fin.ext h)
          simp only [hy0, or_self, ↓reduceIte]
        rw [hRHS]
        symm
        refine Finset.sum_bij (fun x _ => oldOf x) ?_ ?_ ?_ ?_
        · intro x hx
          have hxNeS : oldOf x ≠ s := fun h => (Finset.mem_erase.1 hx).1 (hOld_inj (by simpa [oldOf] using h))
          exact Finset.mem_erase.2 ⟨hxNeS, Finset.mem_erase.2 ⟨hOld_ne1 x, Finset.mem_erase.2 ⟨hOld_ne0 x, Finset.mem_univ _⟩⟩⟩
        · intro x₁ _ x₂ _ h; exact hOld_inj h
        · intro u hu
          have huNeS : u ≠ s := (Finset.mem_erase.1 hu).1
          have huNe1 : u ≠ v1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
          have huNe0 : u ≠ v0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2).1
          obtain ⟨x, hx⟩ := hOld_surj u huNe0 huNe1
          exact ⟨x, Finset.mem_erase.2 ⟨fun h => huNeS (by rw [← hx, h]; simp [oldOf]), Finset.mem_univ _⟩, hx⟩
        · intro x _
          refine Finset.sum_bij (fun y _ => oldOf y) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro y hy
            have hyNeS : oldOf y ≠ s := fun h => (Finset.mem_erase.1 hy).1 (hOld_inj (by simpa [oldOf] using h))
            exact Finset.mem_erase.2 ⟨hyNeS, Finset.mem_erase.2 ⟨hOld_ne1 y, Finset.mem_erase.2 ⟨hOld_ne0 y, Finset.mem_univ _⟩⟩⟩
          · intro y₁ _ y₂ _ h; exact hOld_inj h
          · intro u hu
            have huNeS : u ≠ s := (Finset.mem_erase.1 hu).1
            have huNe1 : u ≠ v1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
            have huNe0 : u ≠ v0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).2).1
            obtain ⟨y, hy⟩ := hOld_surj u huNe0 huNe1
            exact ⟨y, Finset.mem_erase.2 ⟨fun h => huNeS (by rw [← hy, h]; simp [oldOf]), Finset.mem_univ _⟩, hy⟩
      rw [hRestBij]; ring
    have hSumR : (∑ x, ∑ y, fR x y) =
        2 * dist (T.pos w) p +
        ∑ x : Fin ((k - 1) + nS'), ∑ y : Fin ((k - 1) + nS'),
          if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y) := by
      have hIn0 : ∀ y, fR ⟨0, by omega⟩ y = if y = xw then dist (T.pos w) p else 0 := by
        intro y; dsimp only [fR]; rw [hZeroNbr]
        split_ifs with h
        · subst y; simp [T_red, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h), hxw, dist_comm]
        · rfl
      have hSymR : ∀ x y, fR x y = fR y x := fun x y => by
        dsimp only [fR]; by_cases h : T_red.graph.Adj x y
        · simp [h, h.symm, dist_comm]
        · have h' : ¬T_red.graph.Adj y x := fun ha => h ha.symm
          simp [h, h']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS')))]
      have hRow0 : (∑ y, fR ⟨0, by omega⟩ y) = dist (T.pos w) p := by simp [hIn0]
      rw [hRow0]
      have hRowRest : ∀ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ((k - 1) + nS')),
          (∑ y, fR x y) = (if x = xw then dist (T.pos w) p else 0) +
            ∑ y ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ((k - 1) + nS')), fT (oldOf x) (oldOf y) := by
        intro x hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS'))),
            hSymR x ⟨0, by omega⟩, hIn0 x]
        congr 1; apply Finset.sum_congr rfl; intro y hy
        have hx0 : ¬(x.val = 0) := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
        have hy0 : ¬(y.val = 0) := fun h => (Finset.mem_erase.1 hy).1 (Fin.ext h)
        simp only [fR, fT, T_red, hx0, hy0, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl hRowRest, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_erase.2 ⟨hxwNe0, Finset.mem_univ _⟩)]
      have hEqTail : (∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ((k - 1) + nS')),
            ∑ y ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ((k - 1) + nS')), fT (oldOf x) (oldOf y)) =
          ∑ x : Fin ((k - 1) + nS'), ∑ y : Fin ((k - 1) + nS'),
            if x.val = 0 ∨ y.val = 0 then 0 else fT (oldOf x) (oldOf y) := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS')))]
        simp only [↓reduceIte, true_or, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro x hx
        have hx0 : ¬(x.val = 0) := fun h => (Finset.mem_erase.1 hx).1 (Fin.ext h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ((k - 1) + nS')))]
        simp only [hx0, or_true, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro y hy
        have hy0 : ¬(y.val = 0) := fun h => (Finset.mem_erase.1 hy).1 (Fin.ext h)
        simp only [hy0, or_self, ↓reduceIte]
      rw [hEqTail]; ring
    unfold CircleSteinerTree.length
    change (1 / 2 : ℝ) * (∑ u, ∑ v, fT u v) = (1 / 2 : ℝ) * (∑ x, ∑ y, fR x y) + dist (unitPt ϑ) (rhoTri ψ : ℂ)
    rw [hSumT, hSumR]
    linarith
  -- Verify `T_red.IsPlanar`!
  have hTredPlanar : T_red.IsPlanar := by
    refine ⟨?_, ?_⟩
    · -- Non-crossing edges:
      intro a b c d hab hcd hDisj t₁ ht₁ t₂ ht₂ hEq
      -- Case 1: none of `a, b, c, d` is `0`: directly from `hPlanar.1`!
      by_cases hAny0 : a.val = 0 ∨ b.val = 0 ∨ c.val = 0 ∨ d.val = 0
      · -- WLOG edge `{a, b}` is `{0, xw}` and `{c, d}` avoids `{0, xw}`!
        have hSymCase : ∀ (x y : Fin ((k - 1) + nS')),
            T_red.graph.Adj x y →
            x ≠ ⟨0, by omega⟩ → y ≠ ⟨0, by omega⟩ → x ≠ xw → y ≠ xw →
            ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
              (1 - s₁) • T.pos w + s₁ • p = (1 - s₂) • T.pos (oldOf x) + s₂ • T.pos (oldOf y) → False :=
          fun x y hxy hx0 hy0 hxw' hyw' s₁ hs₁ s₂ hs₂ hInt =>
            cherry_red_no_crossing hk3 S T hFull hPlanar j₀ hCherry hψ_le w ϑ
              hsw hwNe0 hwNe1 hwNeS hNbrs hϑ_gt hϑ_lt hCollin hAllLt hConeSeg hwProj
              (oldOf x) (oldOf y) hxy (hOld_ne0 x) (hOld_ne1 x)
              (fun h => hx0 (hOld_inj (by rw [h]; rfl))) (fun h => hxw' (hOld_inj (h.trans hxw.symm)))
              (hOld_ne0 y) (hOld_ne1 y)
              (fun h => hy0 (hOld_inj (by rw [h]; rfl))) (fun h => hyw' (hOld_inj (h.trans hxw.symm)))
              s₁ hs₁ s₂ hs₂ hInt
        -- Dispatch the 4 cases of `hAny0`:
        have hNotIn : ∀ u : Fin ((k - 1) + nS'), u ∈ ({a, b} : Set _) → u ∈ ({c, d} : Set _) → False := fun u h1 h2 => by
          have : u ∈ ({a, b} : Set _) ∩ {c, d} := ⟨h1, h2⟩
          rw [hDisj] at this; exact this
        rcases hAny0 with ha0 | hb0 | hc0 | hd0
        · obtain rfl : a = z0 := Fin.ext ha0
          have hbEq : b = xw := (hZeroNbr b).1 hab
          have hc0 : c ≠ z0 := fun h => hNotIn _ (Or.inl rfl) (Or.inl h.symm)
          have hd0 : d ≠ z0 := fun h => hNotIn _ (Or.inl rfl) (Or.inr h.symm)
          have hcw : c ≠ xw := fun h => hNotIn _ (Or.inr hbEq.symm) (Or.inl h.symm)
          have hdw : d ≠ xw := fun h => hNotIn _ (Or.inr hbEq.symm) (Or.inr h.symm)
          rw [hbEq] at hEq
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h),
            show ¬(c.val = 0) from fun h => hc0 (Fin.ext h), show ¬(d.val = 0) from fun h => hd0 (Fin.ext h), hxw] at hEq
          exact hSymCase c d hcd hc0 hd0 hcw hdw (1 - t₁) ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ t₂ ht₂
            (by rw [← hEq]; simp only [sub_sub_cancel]; abel)
        · obtain rfl : b = z0 := Fin.ext hb0
          have haEq : a = xw := (hZeroNbr a).1 hab.symm
          have hc0 : c ≠ z0 := fun h => hNotIn _ (Or.inr rfl) (Or.inl h.symm)
          have hd0 : d ≠ z0 := fun h => hNotIn _ (Or.inr rfl) (Or.inr h.symm)
          have hcw : c ≠ xw := fun h => hNotIn _ (Or.inl haEq.symm) (Or.inl h.symm)
          have hdw : d ≠ xw := fun h => hNotIn _ (Or.inl haEq.symm) (Or.inr h.symm)
          rw [haEq] at hEq
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h),
            show ¬(c.val = 0) from fun h => hc0 (Fin.ext h), show ¬(d.val = 0) from fun h => hd0 (Fin.ext h), hxw] at hEq
          exact hSymCase c d hcd hc0 hd0 hcw hdw t₁ ht₁ t₂ ht₂ hEq
        · obtain rfl : c = z0 := Fin.ext hc0
          have hdEq : d = xw := (hZeroNbr d).1 hcd
          have ha0 : a ≠ z0 := fun h => hNotIn _ (Or.inl h.symm) (Or.inl rfl)
          have hb0 : b ≠ z0 := fun h => hNotIn _ (Or.inr h.symm) (Or.inl rfl)
          have haw : a ≠ xw := fun h => hNotIn _ (Or.inl h.symm) (Or.inr hdEq.symm)
          have hbw : b ≠ xw := fun h => hNotIn _ (Or.inr h.symm) (Or.inr hdEq.symm)
          rw [hdEq] at hEq
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h),
            show ¬(a.val = 0) from fun h => ha0 (Fin.ext h), show ¬(b.val = 0) from fun h => hb0 (Fin.ext h), hxw] at hEq
          exact hSymCase a b hab ha0 hb0 haw hbw (1 - t₂) ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ t₁ ht₁
            (by rw [hEq]; simp only [sub_sub_cancel]; abel)
        · obtain rfl : d = z0 := Fin.ext hd0
          have hcEq : c = xw := (hZeroNbr c).1 hcd.symm
          have ha0 : a ≠ z0 := fun h => hNotIn _ (Or.inl h.symm) (Or.inr rfl)
          have hb0 : b ≠ z0 := fun h => hNotIn _ (Or.inr h.symm) (Or.inr rfl)
          have haw : a ≠ xw := fun h => hNotIn _ (Or.inl h.symm) (Or.inl hcEq.symm)
          have hbw : b ≠ xw := fun h => hNotIn _ (Or.inr h.symm) (Or.inl hcEq.symm)
          rw [hcEq] at hEq
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h),
            show ¬(a.val = 0) from fun h => ha0 (Fin.ext h), show ¬(b.val = 0) from fun h => hb0 (Fin.ext h), hxw] at hEq
          exact hSymCase a b hab ha0 hb0 haw hbw t₂ ht₂ t₁ ht₁ hEq.symm
      · push Not at hAny0
        have hDisjT : ({oldOf a, oldOf b} : Set (Fin (k + T.nSteiner))) ∩ {oldOf c, oldOf d} = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_or]
          rintro (rfl | rfl)
          · constructor
            · intro h; have hEq := hOld_inj h; have hIn : a ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
            · intro h; have hEq := hOld_inj h; have hIn : a ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
          · constructor
            · intro h; have hEq := hOld_inj h; have hIn : b ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
            · intro h; have hEq := hOld_inj h; have hIn : b ∈ ({a, b} : Set _) ∩ {c, d} := by simp [hEq]
              rw [hDisj] at hIn; exact hIn
        simp only [T_red, hAny0.1, hAny0.2.1, hAny0.2.2.1, hAny0.2.2.2, ↓reduceIte] at hEq
        exact hPlanar.1 _ _ _ _ hab hcd hDisjT t₁ ht₁ t₂ ht₂ hEq
    · -- Open edges strictly inside `B_1(0)`:
      have hSegLt : ∀ {u1 u2 : ℂ} {t : ℝ}, ‖u1‖ ≤ 1 → ‖u2‖ ≤ 1 → u1 ≠ u2 → t ∈ Set.Ioo (0 : ℝ) 1 →
          ‖(1 - t) • u1 + t • u2‖ < 1 := by
        intro u1 u2 t hu1 hu2 hne ht
        have hId : ‖(1 - t) • u1 + t • u2‖ ^ 2 =
            (1 - t) * ‖u1‖ ^ 2 + t * ‖u2‖ ^ 2 - t * (1 - t) * ‖u1 - u2‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
              Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero]
          ring
        have h1 : ‖u1‖ ^ 2 ≤ 1 := by
          have := mul_le_mul hu1 hu1 (norm_nonneg u1) zero_le_one; nlinarith
        have h2 : ‖u2‖ ^ 2 ≤ 1 := by
          have := mul_le_mul hu2 hu2 (norm_nonneg u2) zero_le_one; nlinarith
        have hDiffPos : 0 < ‖u1 - u2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
        have ht1t : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
        have hTermPos : 0 < t * (1 - t) * ‖u1 - u2‖ ^ 2 := mul_pos ht1t hDiffPos
        have hComb : (1 - t) * ‖u1‖ ^ 2 + t * ‖u2‖ ^ 2 ≤ 1 := by
          have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - t by linarith [ht.2])
          have hb := mul_le_mul_of_nonneg_left h2 (le_of_lt ht.1)
          linarith
        have hSq : ‖(1 - t) • u1 + t • u2‖ ^ 2 < 1 ^ 2 := by rw [hId]; linarith
        exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hSq
      intro a b hab t ht
      by_cases ha0 : a.val = 0
      · obtain rfl : a = z0 := Fin.ext ha0
        have hbEq : b = xw := (hZeroNbr b).1 hab
        rw [hbEq]
        simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h), hxw]
        exact hSegLt (le_of_eq (norm_unitPt _)) (T.pos_in_disk w) hpNeW ht
      · by_cases hb0 : b.val = 0
        · obtain rfl : b = z0 := Fin.ext hb0
          have haEq : a = xw := (hZeroNbr a).1 hab.symm
          rw [haEq]
          simp only [T_red, z0, ↓reduceIte, show ¬(xw.val = 0) from fun h => hxwNe0 (Fin.ext h), hxw]
          exact hSegLt (T.pos_in_disk w) (le_of_eq (norm_unitPt _)) hpNeW.symm ht
        · simp only [T_red, ha0, hb0, ↓reduceIte]
          exact hPlanar.2 _ _ hab t ht
  exact ⟨S_red, T_red, ϑ, hϑ_gt, hϑ_lt, hTredFull, hTredPlanar, hLenFinal, hGap0, hGapLast, hGapMid⟩

/-- **Melzak–Ptolemy Cherry Contraction at ANY Consecutive Cherry `i : Fin k`:**
    Shifts cherry `i` to `0` via `shiftTree T i` and applies `cherry_contraction_zero`,
    returning `S_red : CircleTerminals (k - 1)`, `T_red : CircleSteinerTree S_red`, and `ϑ ∈ (-ψ_i, ψ_i)`
    with `T_red.IsFull`, `T_red.IsPlanar`, `T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ_i : ℂ)`,
    and exact gap formulas relative to `S' := shiftTerminals S i`! -/
lemma cherry_contraction {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (i : Fin k) (j₀ : Fin T.nSteiner) (hCherry : IsConsecCherry T i j₀)
    (hψ_le : halfGap S i ≤ Real.pi / 2) :
    let ψ : ℝ := halfGap S i
    let S' : CircleTerminals k := shiftTerminals S i
    ∃ (S_red : CircleTerminals (k - 1)) (T_red : CircleSteinerTree S_red) (ϑ : ℝ),
      -ψ < ϑ ∧ ϑ < ψ ∧
      T_red.IsFull ∧ T_red.IsPlanar ∧
      T.length = T_red.length + dist (unitPt ϑ) (rhoTri ψ : ℂ) ∧
      halfGap S_red ⟨0, by omega⟩ = halfGap S' ⟨1, by omega⟩ + (ψ - ϑ) / 2 ∧
      halfGap S_red ⟨k - 2, by omega⟩ = halfGap S' ⟨k - 1, by omega⟩ + (ψ + ϑ) / 2 ∧
      (∀ t : Fin (k - 1), 0 < t.val → t.val < k - 2 →
        halfGap S_red t = halfGap S' ⟨t.val + 1, by omega⟩) := by
  intro ψ S'
  let T' : CircleSteinerTree S' := shiftTree T i
  have hFull' : T'.IsFull := shiftTree_isFull T i hFull
  have hPlanar' : T'.IsPlanar := shiftTree_isPlanar T i hPlanar
  have hLen' : T'.length = T.length := shiftTree_length T i
  have hGap0' : halfGap S' ⟨0, by omega⟩ = ψ := by
    rw [halfGap_shiftTerminals]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  have hCherry' : IsConsecCherry T' ⟨0, by omega⟩ j₀ := by
    unfold IsConsecCherry at hCherry ⊢
    have h0 : (⟨(0 + i.val) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩ : Fin (k + T.nSteiner)) =
        ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    have h1 : (⟨((0 + 1) % k + i.val) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩ : Fin (k + T.nSteiner)) =
        ⟨(i.val + 1) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩ := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt (show 1 < k by omega), add_comm]
    refine ⟨?_, ?_⟩
    · change T.graph.Adj (shiftPerm S.hk T.nSteiner i ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩)
          (shiftPerm S.hk T.nSteiner i ⟨0, by omega⟩)
      simp only [shiftPerm, Equiv.coe_fn_mk, show ¬(k + j₀.val < k) by omega, show (0 : ℕ) < k by omega, ↓reduceDIte, h0]
      exact hCherry.1
    · change T.graph.Adj (shiftPerm S.hk T.nSteiner i ⟨k + j₀.val, Nat.add_lt_add_left j₀.isLt k⟩)
          (shiftPerm S.hk T.nSteiner i ⟨(0 + 1) % k, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right k T.nSteiner)⟩)
      simp only [shiftPerm, Equiv.coe_fn_mk, show ¬(k + j₀.val < k) by omega,
        show (0 + 1) % k < k from Nat.mod_lt _ (by omega), ↓reduceDIte, h1]
      exact hCherry.2
  obtain ⟨S_red, T_red, ϑ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    cherry_contraction_zero hk3 S' T' hFull' hPlanar' j₀ hCherry' (by rw [hGap0']; exact hψ_le)
  rw [hGap0'] at h1 h2 h5 h6 h7
  rw [hLen'] at h5
  exact ⟨S_red, T_red, ϑ, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Lane2

end MPSHorseshoe
end
