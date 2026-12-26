/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MPSHorseshoe.Planar.Covers

/-!
# The graph of the pieces, and length bounds for three and four points

If a connected set is a finite union of closed pieces, then the graph of the pieces (two pieces are joined when
they meet) is connected. Paths in this graph give, up to `ε`, a tripod for three points of the set and one of the
three pairings for four points, inside the length of the set.
-/

@[expose] public section

namespace MPSHorseshoe.Planar

/-- Graph of the pieces: `i` and `j` are joined when `U i` and `U j` meet. -/
def nerveGraph {α ι : Type*} (U : ι → Set α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (U i ∩ U j).Nonempty
  symm.symm := fun i j h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩
  loopless.irrefl := fun i h => h.1 rfl

theorem nerveGraph_connected {α ι : Type*} [TopologicalSpace α] [Finite ι] {U : ι → Set α}
    (hcl : ∀ i, IsClosed (U i)) (hne : ∀ i, (U i).Nonempty) (hconn : IsConnected (⋃ i, U i)) :
    (nerveGraph U).Connected := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have hreach : ∀ i j, (nerveGraph U).Reachable i j := by
    intro i j
    by_contra hij
    let A : Set α := ⋃ k : {k : ι // (nerveGraph U).Reachable i k}, U k.val
    let B : Set α := ⋃ k : {k : ι // ¬ (nerveGraph U).Reachable i k}, U k.val
    have hAcl : IsClosed A :=
      isClosed_iUnion_of_finite fun k => hcl k.val
    have hBcl : IsClosed B :=
      isClosed_iUnion_of_finite fun k => hcl k.val
    have hdisj : ∀ x, x ∈ A → x ∈ B → False := by
      intro x hxA hxB
      rcases Set.mem_iUnion.mp hxA with ⟨k, hxk⟩
      rcases Set.mem_iUnion.mp hxB with ⟨l, hxl⟩
      have hkl : k.val ≠ l.val := by
        intro h
        apply l.property
        simpa only [h] using k.property
      have hadj : (nerveGraph U).Adj k.val l.val :=
        ⟨hkl, ⟨x, hxk, hxl⟩⟩
      exact l.property (k.property.trans hadj.reachable)
    have hcover : (⋃ k, U k) ⊆ Bᶜ ∪ Aᶜ := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl (fun hxB => hdisj x hxA hxB)
      · exact Or.inr hxA
    rcases hne i with ⟨x, hx⟩
    rcases hne j with ⟨y, hy⟩
    have hii : (nerveGraph U).Reachable i i := ⟨.nil⟩
    have hxA : x ∈ A :=
      Set.mem_iUnion.mpr ⟨⟨i, hii⟩, hx⟩
    have hyB : y ∈ B :=
      Set.mem_iUnion.mpr ⟨⟨j, hij⟩, hy⟩
    have hxS : x ∈ ⋃ k, U k := Set.mem_iUnion.mpr ⟨i, hx⟩
    have hyS : y ∈ ⋃ k, U k := Set.mem_iUnion.mpr ⟨j, hy⟩
    obtain ⟨z, hzS, hzB, hzA⟩ :=
      hconn.isPreconnected Bᶜ Aᶜ hBcl.isOpen_compl hAcl.isOpen_compl hcover
        ⟨x, hxS, fun hxB => hdisj x hxA hxB⟩
        ⟨y, hyS, fun hyA => hdisj y hyA hyB⟩
    rcases Set.mem_iUnion.mp hzS with ⟨k, hzk⟩
    by_cases hk : (nerveGraph U).Reachable i k
    · exact hzA (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hzk⟩)
    · exact hzB (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hzk⟩)
  haveI : Nonempty ι := by
    rcases hconn.nonempty with ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact ⟨i⟩
  constructor
  all_goals first | exact hreach | infer_instance

/-- A walk in the nerve bounds the distance between points in its endpoint pieces by the sum of its
vertex weights, counted with multiplicity. -/
theorem nerveGraph_walk_distance_le_sum
    {α ι : Type*} {d : α → α → ℝ} {K : Set α}
    {U : ι → Set α} {w : ι → ℝ}
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z)
    (hUK : ∀ i, U i ⊆ K)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    {i j : ι} (p : (nerveGraph U).Walk i j) :
    ∀ x ∈ U i, ∀ y ∈ U j, d x y ≤ (p.support.map w).sum := by
  induction p with
  | nil =>
      intro x hx y hy
      simpa [SimpleGraph.Walk.support] using hdiam _ x hx y hy
  | @cons i j k hij p ih =>
      intro x hx y hy
      rcases hij.2 with ⟨z, hzi, hzj⟩
      have hxz : d x z ≤ w i := hdiam i x hx z hzi
      have hzy : d z y ≤ (p.support.map w).sum := ih z hzj y hy
      have hxyz : d x y ≤ d x z + d z y :=
        htri x (hUK i hx) z (hUK i hzi) y (hUK k hy)
      have hbound : d x y ≤ w i + (p.support.map w).sum :=
        hxyz.trans (add_le_add hxz hzy)
      simpa [SimpleGraph.Walk.support] using hbound

/-- Splitting a walk at a specified vertex costs at most one extra copy of that vertex's weight. -/
theorem nerveGraph_walk_split_distance_le_sum
    {α ι : Type*} {d : α → α → ℝ} {K : Set α}
    {U : ι → Set α} {w : ι → ℝ}
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z)
    (hUK : ∀ i, U i ⊆ K)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    {i j : ι} (p : (nerveGraph U).Walk i j) :
    ∀ k ∈ p.support, ∀ a ∈ U i, ∀ b ∈ U j, ∀ X ∈ U k,
      d a X + d b X ≤ (p.support.map w).sum + w k := by
  induction p with
  | @nil i =>
      intro k hk a ha b hb X hX
      have hki : k = i := by
        simpa [SimpleGraph.Walk.support] using hk
      subst k
      have haX := hdiam i a ha X hX
      have hbX := hdiam i b hb X hX
      simpa [SimpleGraph.Walk.support] using add_le_add haX hbX
  | @cons i j l hij p ih =>
      intro k hk a ha b hb X hX
      have hk' : k = i ∨ k ∈ p.support := by
        simpa only [SimpleGraph.Walk.support_cons, List.mem_cons] using hk
      rcases hk' with hki | hk
      · subst k
        have haX : d a X ≤ w i := hdiam i a ha X hX
        have hbX : d b X ≤ ((SimpleGraph.Walk.cons hij p).support.map w).sum := by
          calc
            d b X = d X b := hsymm b X
            _ ≤ _ :=
              nerveGraph_walk_distance_le_sum htri hUK hdiam
                (.cons hij p) X hX b hb
        linarith
      · rcases hij.2 with ⟨z, hzi, hzj⟩
        have htail := ih k hk z hzj b hb X hX
        have hstep : d a X ≤ d a z + d z X :=
          htri a (hUK i ha) z (hUK i hzi) X (hUK k hX)
        have haz : d a z ≤ w i := hdiam i a ha z hzi
        have hbound :
            d a X + d b X ≤ w i + (p.support.map w).sum + w k := by
          linarith
        simpa [SimpleGraph.Walk.support] using hbound

/-- Two marked vertices on a walk come in one of the two possible orders, with one extra weight per mark. -/
theorem nerveGraph_walk_two_split_distance_le_sum
    {α ι : Type*} {d : α → α → ℝ} {K : Set α}
    {U : ι → Set α} {w : ι → ℝ}
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z)
    (hUK : ∀ i, U i ⊆ K)
    (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d x y ≤ w i)
    {i j : ι} (p : (nerveGraph U).Walk i j) :
    ∀ x ∈ p.support, ∀ y ∈ p.support,
      ∀ a ∈ U i, ∀ b ∈ U j, ∀ X ∈ U x, ∀ Y ∈ U y,
        (d a Y + d Y X + d b X ≤ (p.support.map w).sum + w x + w y) ∨
        (d a X + d X Y + d b Y ≤ (p.support.map w).sum + w x + w y) := by
  induction p with
  | @nil i =>
      intro x hx y hy a ha b hb X hX Y hY
      have hxi : x = i := by
        simpa [SimpleGraph.Walk.support] using hx
      have hyi : y = i := by
        simpa [SimpleGraph.Walk.support] using hy
      subst x
      subst y
      left
      have haY := hdiam i a ha Y hY
      have hYX := hdiam i Y hY X hX
      have hbX := hdiam i b hb X hX
      simpa [SimpleGraph.Walk.support] using
        add_le_add (add_le_add haY hYX) hbX
  | @cons i j k hij p ih =>
      intro x hx y hy a ha b hb X hX Y hY
      by_cases hyi : y = i
      · subst y
        left
        have haY : d a Y ≤ w i := hdiam i a ha Y hY
        have hsplit :=
          nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam
            (.cons hij p) x hx Y hY b hb X hX
        linarith
      · by_cases hxi : x = i
        · subst x
          right
          have haX : d a X ≤ w i := hdiam i a ha X hX
          have hsplit :=
            nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam
              (.cons hij p) y hy X hX b hb Y hY
          linarith
        · have hx' : x ∈ p.support := by
            have hh : x = i ∨ x ∈ p.support := by
              simpa only [SimpleGraph.Walk.support_cons, List.mem_cons] using hx
            exact hh.resolve_left hxi
          have hy' : y ∈ p.support := by
            have hh : y = i ∨ y ∈ p.support := by
              simpa only [SimpleGraph.Walk.support_cons, List.mem_cons] using hy
            exact hh.resolve_left hyi
          rcases hij.2 with ⟨z, hzi, hzj⟩
          have haz : d a z ≤ w i := hdiam i a ha z hzi
          rcases ih x hx' y hy' z hzj b hb X hX Y hY with hleft | hright
          · left
            have hstep : d a Y ≤ d a z + d z Y :=
              htri a (hUK i ha) z (hUK i hzi) Y (hUK y hY)
            have hbound :
                d a Y + d Y X + d b X ≤
                  w i + (p.support.map w).sum + w x + w y := by
              linarith
            simpa [SimpleGraph.Walk.support] using hbound
          · right
            have hstep : d a X ≤ d a z + d z X :=
              htri a (hUK i ha) z (hUK i hzi) X (hUK x hX)
            have hbound :
                d a X + d X Y + d b Y ≤
                  w i + (p.support.map w).sum + w x + w y := by
              linarith
            simpa [SimpleGraph.Walk.support] using hbound

/-- The final vertex belongs to the support of a walk. -/
theorem walk_end_mem_support
    {ι : Type*} {G : SimpleGraph ι} {i j : ι} (p : G.Walk i j) :
    j ∈ p.support := by
  induction p with
  | nil =>
      simp [SimpleGraph.Walk.support]
  | @cons i j k hij p ih =>
      change k ∈ i :: p.support
      exact List.mem_cons.mpr (Or.inr ih)

/-- A simple walk ending in a set has a simple initial segment whose only vertex in that set is its endpoint. -/
theorem walk_first_hit
    {ι : Type*} {G : SimpleGraph ι} {S : Set ι} {i j : ι}
    (p : G.Walk i j) :
    p.support.Nodup → j ∈ S →
      ∃ x ∈ S, ∃ q : G.Walk i x,
        q.support.Nodup ∧ q.support ⊆ p.support ∧
          ∀ v ∈ q.support, v ∈ S → v = x := by
  classical
  induction p with
  | nil =>
      intro hp hj
      refine ⟨_, hj, .nil, ?_, ?_, ?_⟩
      · simp [SimpleGraph.Walk.support]
      · intro v hv
        exact hv
      · intro v hv hvS
        simpa [SimpleGraph.Walk.support] using hv
  | @cons i j k hij p ih =>
      intro hp hk
      have hp' : (i :: p.support).Nodup := by
        simpa only [SimpleGraph.Walk.support_cons] using hp
      rcases List.nodup_cons.mp hp' with ⟨hi, hpn⟩
      by_cases hiS : i ∈ S
      · refine ⟨i, hiS, .nil, ?_, ?_, ?_⟩
        · simp [SimpleGraph.Walk.support]
        · intro v hv
          have hvi : v = i := by
            simpa [SimpleGraph.Walk.support] using hv
          subst v
          simp [SimpleGraph.Walk.support]
        · intro v hv hvS
          simpa [SimpleGraph.Walk.support] using hv
      · rcases ih hpn hk with ⟨x, hx, q, hq, hsub, hfirst⟩
        refine ⟨x, hx, .cons hij q, ?_, ?_, ?_⟩
        · change (i :: q.support).Nodup
          exact List.nodup_cons.mpr ⟨fun hv => hi (hsub hv), hq⟩
        · intro v hv
          change v ∈ i :: q.support at hv
          change v ∈ i :: p.support
          rcases List.mem_cons.mp hv with hvi | hvq
          · exact List.mem_cons.mpr (Or.inl hvi)
          · exact List.mem_cons.mpr (Or.inr (hsub hvq))
        · intro v hv hvS
          change v ∈ i :: q.support at hv
          rcases List.mem_cons.mp hv with hvi | hvq
          · exact (hiS (hvi ▸ hvS)).elim
          · exact hfirst v hvq hvS

/-- A weighted sum over a list without repetitions equals the corresponding finite-set sum. -/
theorem list_map_sum_eq_finset_sum
    {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (s : List ι) :
    s.Nodup → (s.map w).sum = ∑ i ∈ s.toFinset, w i := by
  induction s with
  | nil =>
      intro hs
      simp
  | cons i s ih =>
      intro hs
      rcases List.nodup_cons.mp hs with ⟨hi, hs⟩
      simp [hi, ih hs]

/-- Two simple vertex lists meeting only at a designated vertex cost at most the total weight plus that vertex. -/
theorem list_pair_sum_le_total_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t : List ι) (hs : s.Nodup) (ht : t.Nodup) {x : ι}
    (hxt : x ∈ t) (hint : ∀ v ∈ t, v ∈ s → v = x) :
    (s.map w).sum + (t.map w).sum ≤ (∑ i, w i) + w x := by
  let S : Finset ι := s.toFinset
  let T : Finset ι := t.toFinset
  have hd : Disjoint S (T.erase x) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvS hvT
    rcases Finset.mem_erase.mp hvT with ⟨hvne, hvT⟩
    have hvs : v ∈ s := by
      simpa only [S, List.mem_toFinset] using hvS
    have hvt : v ∈ t := by
      simpa only [T, List.mem_toFinset] using hvT
    exact hvne (hint v hvt hvs)
  have hbound :
      (∑ v ∈ S, w v) + (∑ v ∈ T.erase x, w v) ≤ ∑ v, w v := by
    calc
      (∑ v ∈ S, w v) + (∑ v ∈ T.erase x, w v) =
          ∑ v ∈ S ∪ T.erase x, w v := (Finset.sum_union hd).symm
      _ ≤ ∑ v, w v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (by intro v hv hvnot; exact hw v)
  have hxT : x ∈ T := by
    simpa only [T, List.mem_toFinset] using hxt
  have hsumT :
      (∑ v ∈ T, w v) = w x + (∑ v ∈ T.erase x, w v) := by
    calc
      (∑ v ∈ T, w v) = ∑ v ∈ insert x (T.erase x), w v := by
        rw [Finset.insert_erase hxT]
      _ = w x + (∑ v ∈ T.erase x, w v) :=
        Finset.sum_insert (by simp)
  rw [list_map_sum_eq_finset_sum w s hs, list_map_sum_eq_finset_sum w t ht]
  change (∑ v ∈ S, w v) + (∑ v ∈ T, w v) ≤ (∑ v, w v) + w x
  rw [hsumT]
  linarith

/-- Two finite subsets of a common cover, meeting only at one vertex, cost at most one extra weight. -/
theorem finset_pair_sum_le_cover_add
    {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S T V : Finset ι) (hS : S ⊆ V) (hT : T ⊆ V) {x : ι}
    (hxT : x ∈ T) (hint : ∀ v ∈ T, v ∈ S → v = x) :
    (∑ v ∈ S, w v) + (∑ v ∈ T, w v) ≤ (∑ v ∈ V, w v) + w x := by
  have hd : Disjoint S (T.erase x) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvS hvT
    rcases Finset.mem_erase.mp hvT with ⟨hvne, hvT⟩
    exact hvne (hint v hvT hvS)
  have hsub : S ∪ T.erase x ⊆ V := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hS hv
    · exact hT (Finset.mem_erase.mp hv).2
  have hbound :
      (∑ v ∈ S, w v) + (∑ v ∈ T.erase x, w v) ≤ ∑ v ∈ V, w v := by
    calc
      (∑ v ∈ S, w v) + (∑ v ∈ T.erase x, w v) =
          ∑ v ∈ S ∪ T.erase x, w v := (Finset.sum_union hd).symm
      _ ≤ ∑ v ∈ V, w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (by intro v hv hvnot; exact hw v)
  have hsumT :
      (∑ v ∈ T, w v) = w x + (∑ v ∈ T.erase x, w v) := by
    calc
      (∑ v ∈ T, w v) = ∑ v ∈ insert x (T.erase x), w v := by
        rw [Finset.insert_erase hxT]
      _ = w x + (∑ v ∈ T.erase x, w v) :=
        Finset.sum_insert (by simp)
  rw [hsumT]
  linarith

/-- Three simple lists attached successively at single vertices cost at most two extra weights. -/
theorem list_triple_sum_le_total_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s t r : List ι) (hs : s.Nodup) (ht : t.Nodup) (hr : r.Nodup)
    {x y : ι} (hxt : x ∈ t) (hyr : y ∈ r)
    (hint : ∀ v ∈ t, v ∈ s → v = x)
    (hsecond : ∀ v ∈ r, v ∈ s ∨ v ∈ t → v = y) :
    (s.map w).sum + (t.map w).sum + (r.map w).sum ≤
      (∑ i, w i) + w x + w y := by
  let S : Finset ι := s.toFinset
  let T : Finset ι := t.toFinset
  let R : Finset ι := r.toFinset
  have hxT : x ∈ T := by
    simpa only [T, List.mem_toFinset] using hxt
  have hyR : y ∈ R := by
    simpa only [R, List.mem_toFinset] using hyr
  have hST :
      (∑ v ∈ S, w v) + (∑ v ∈ T, w v) ≤
        (∑ v ∈ S ∪ T, w v) + w x := by
    apply finset_pair_sum_le_cover_add w hw S T (S ∪ T)
      (by intro v hv; exact Finset.mem_union.mpr (Or.inl hv))
      (by intro v hv; exact Finset.mem_union.mpr (Or.inr hv)) hxT
    simpa only [S, T, List.mem_toFinset] using hint
  have hSTR :
      (∑ v ∈ S ∪ T, w v) + (∑ v ∈ R, w v) ≤
        (∑ v, w v) + w y := by
    apply finset_pair_sum_le_cover_add w hw (S ∪ T) R Finset.univ
      (Finset.subset_univ _) (Finset.subset_univ _) hyR
    intro v hvr hvst
    apply hsecond v
    · simpa only [R, List.mem_toFinset] using hvr
    · simpa only [Finset.mem_union, S, T, List.mem_toFinset] using hvst
  rw [list_map_sum_eq_finset_sum w s hs, list_map_sum_eq_finset_sum w t ht,
    list_map_sum_eq_finset_sum w r hr]
  change (∑ v ∈ S, w v) + (∑ v ∈ T, w v) + (∑ v ∈ R, w v) ≤
    (∑ v, w v) + w x + w y
  linarith

/-- Three points of a connected set: up to `ε`, the set is at least as long as a tripod with centre in the set. -/
theorem exists_tripod {α : Type*} [TopologicalSpace α] [T2Space α] {d : α → α → ℝ} {K : Set α} {L : ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z)
    (hconn : IsConnected K) (hcov : HasSmallCovers d K L)
    {a b c : α} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ K, d a X + d b X + d c X ≤ L + ε := by
  classical
  obtain ⟨n, U, w, hcompact, hne, hcover, hwn, hws, hdiam, hsum⟩ :=
    hcov (ε / 4) (by linarith)
  have hUK : ∀ i, U i ⊆ K := by
    intro i z hz
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨i, hz⟩
  have haU : a ∈ ⋃ i, U i := by
    rwa [hcover]
  have hbU : b ∈ ⋃ i, U i := by
    rwa [hcover]
  have hcU : c ∈ ⋃ i, U i := by
    rwa [hcover]
  obtain ⟨ia, hia⟩ := Set.mem_iUnion.mp haU
  obtain ⟨ib, hib⟩ := Set.mem_iUnion.mp hbU
  obtain ⟨ic, hic⟩ := Set.mem_iUnion.mp hcU
  have hgraph : (nerveGraph U).Connected :=
    nerveGraph_connected (fun i => (hcompact i).isClosed) hne (by rwa [hcover])
  rcases hgraph with ⟨hreach, _⟩
  obtain ⟨rab⟩ := hreach ia ib
  let P : (nerveGraph U).Walk ia ib := (rab.toPath : (nerveGraph U).Walk ia ib)
  have hP : P.support.Nodup := by
    exact (SimpleGraph.Walk.isPath_def P).mp rab.toPath.property
  obtain ⟨rcb⟩ := hreach ic ib
  let C : (nerveGraph U).Walk ic ib := (rcb.toPath : (nerveGraph U).Walk ic ib)
  have hC : C.support.Nodup := by
    exact (SimpleGraph.Walk.isPath_def C).mp rcb.toPath.property
  obtain ⟨x, hx, Q, hQ, hQsub, hfirst⟩ :=
    walk_first_hit (S := {v | v ∈ P.support}) C hC (walk_end_mem_support P)
  have hpaths :
      (P.support.map w).sum + (Q.support.map w).sum ≤ (∑ i, w i) + w x :=
    list_pair_sum_le_total_add w hwn P.support Q.support hP hQ
      (walk_end_mem_support Q) hfirst
  obtain ⟨X, hX⟩ := hne x
  have htwo :
      d a X + d b X ≤ (P.support.map w).sum + w x :=
    nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam
      P x hx a hia b hib X hX
  have hthird : d c X ≤ (Q.support.map w).sum :=
    nerveGraph_walk_distance_le_sum htri hUK hdiam Q c hic X hX
  refine ⟨X, hUK x hX, ?_⟩
  have hxw : w x ≤ ε / 4 := hws x
  linarith

/-- Four points of a connected set: up to `ε`, the set is at least as long as a tree with two branch points in the
    set that joins the four points in one of the three possible pairings. -/
theorem exists_pairing {α : Type*} [TopologicalSpace α] [T2Space α] {d : α → α → ℝ} {K : Set α} {L : ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, d x z ≤ d x y + d y z)
    (hconn : IsConnected K) (hcov : HasSmallCovers d K L)
    {a b p q : α} (ha : a ∈ K) (hb : b ∈ K) (hp : p ∈ K) (hq : q ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ K, ∃ X ∈ K,
      (d a Y + d Y p + d Y X + d b X + d X q ≤ L + ε) ∨
      (d a Y + d b Y + d Y X + d X p + d X q ≤ L + ε) ∨
      (d a Y + d Y q + d Y X + d b X + d X p ≤ L + ε) := by
  classical
  obtain ⟨n, U, w, hcompact, hne, hcover, hwn, hws, hdiam, hsum⟩ :=
    hcov (ε / 5) (by linarith)
  have hUK : ∀ i, U i ⊆ K := by
    intro i z hz
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨i, hz⟩
  have haU : a ∈ ⋃ i, U i := by
    rwa [hcover]
  have hbU : b ∈ ⋃ i, U i := by
    rwa [hcover]
  have hpU : p ∈ ⋃ i, U i := by
    rwa [hcover]
  have hqU : q ∈ ⋃ i, U i := by
    rwa [hcover]
  obtain ⟨ia, hia⟩ := Set.mem_iUnion.mp haU
  obtain ⟨ib, hib⟩ := Set.mem_iUnion.mp hbU
  obtain ⟨ip, hip⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨iq, hiq⟩ := Set.mem_iUnion.mp hqU
  have hgraph : (nerveGraph U).Connected :=
    nerveGraph_connected (fun i => (hcompact i).isClosed) hne (by rwa [hcover])
  rcases hgraph with ⟨hreach, _⟩
  obtain ⟨rab⟩ := hreach ia ib
  let P : (nerveGraph U).Walk ia ib := (rab.toPath : (nerveGraph U).Walk ia ib)
  have hP : P.support.Nodup := by
    exact (SimpleGraph.Walk.isPath_def P).mp rab.toPath.property
  obtain ⟨rpb⟩ := hreach ip ib
  let C : (nerveGraph U).Walk ip ib := (rpb.toPath : (nerveGraph U).Walk ip ib)
  have hC : C.support.Nodup := by
    exact (SimpleGraph.Walk.isPath_def C).mp rpb.toPath.property
  obtain ⟨x, hx, Q, hQ, hQsub, hfirst⟩ :=
    walk_first_hit (S := {v | v ∈ P.support}) C hC (walk_end_mem_support P)
  obtain ⟨rqb⟩ := hreach iq ib
  let D : (nerveGraph U).Walk iq ib := (rqb.toPath : (nerveGraph U).Walk iq ib)
  have hD : D.support.Nodup := by
    exact (SimpleGraph.Walk.isPath_def D).mp rqb.toPath.property
  obtain ⟨y, hy, R, hR, hRsub, hsecond⟩ :=
    walk_first_hit (S := {v | v ∈ P.support ∨ v ∈ Q.support}) D hD
      (Or.inl (walk_end_mem_support P))
  have hpaths :
      (P.support.map w).sum + (Q.support.map w).sum + (R.support.map w).sum ≤
        (∑ i, w i) + w x + w y :=
    list_triple_sum_le_total_add w hwn P.support Q.support R.support hP hQ hR
      (walk_end_mem_support Q) (walk_end_mem_support R) hfirst hsecond
  obtain ⟨X, hX⟩ := hne x
  obtain ⟨Y, hY⟩ := hne y
  have hpdist : d X p ≤ (Q.support.map w).sum := by
    rw [hsymm X p]
    exact nerveGraph_walk_distance_le_sum htri hUK hdiam Q p hip X hX
  have hqdist : d Y q ≤ (R.support.map w).sum := by
    rw [hsymm Y q]
    exact nerveGraph_walk_distance_le_sum htri hUK hdiam R q hiq Y hY
  have hxw : w x ≤ ε / 5 := hws x
  have hyw : w y ≤ ε / 5 := hws y
  rcases hy with hyP | hyQ
  · rcases nerveGraph_walk_two_split_distance_le_sum hsymm htri hUK hdiam
      P x hx y hyP a hia b hib X hX Y hY with hleft | hright
    · refine ⟨Y, hUK y hY, X, hUK x hX, Or.inr (Or.inr ?_)⟩
      linarith
    · refine ⟨X, hUK x hX, Y, hUK y hY, Or.inl ?_⟩
      linarith
  · have htwo :
        d a X + d b X ≤ (P.support.map w).sum + w x :=
      nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam
        P x hx a hia b hib X hX
    have hbranch :
        d p Y + d X Y ≤ (Q.support.map w).sum + w y :=
      nerveGraph_walk_split_distance_le_sum hsymm htri hUK hdiam
        Q y hyQ p hip X hX Y hY
    refine ⟨X, hUK x hX, Y, hUK y hY, Or.inr (Or.inl ?_)⟩
    rw [hsymm Y p]
    linarith

end MPSHorseshoe.Planar
end
