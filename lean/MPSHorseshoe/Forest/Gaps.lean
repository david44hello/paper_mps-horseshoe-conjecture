/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.Auxiliary
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit

/-!
# Gap assignment (Theorem 6.5) by Hall's marriage theorem

Cut the circle at the omitted gap and at some of the other gaps. The terminal sets join the pieces, so there are at
least as many non-root gaps over the chosen gaps as there are chosen gaps. This is Hall's condition.
-/

@[expose] public section

namespace MPSHorseshoe.Forest

/-- In a forest whose incidence graph is a tree, `m = 1 + ∑ (k_i - 1)`. -/
theorem tree_count {m r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) {owner : (i : Fin r) → Fin (k i) → Fin m}
    (hinj : ∀ i, Function.Injective (owner i)) (h : (incidenceGraph owner).IsTree) :
    m = 1 + ∑ i, (k i - 1) := by
  classical
  have hedge : (incidenceGraph owner).edgeFinset.card = ∑ i : Fin r, k i := by
    have hcard :
        (Finset.univ : Finset (Σ i : Fin r, Fin (k i))).card =
          (incidenceGraph owner).edgeFinset.card := by
      refine Finset.card_bij
        (fun p _ => s(Sum.inl (owner p.1 p.2), Sum.inr p.1)) ?_ ?_ ?_
      · intro p _
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl ⟨p.1, p.2, rfl, rfl⟩
      · intro p _ q _ hpq
        rcases p with ⟨i, ℓ⟩
        rcases q with ⟨j, t⟩
        have hij : owner i ℓ = owner j t ∧ i = j := by
          simpa [Sym2.eq_iff] using hpq
        rcases hij with ⟨ho, hij⟩
        cases hij
        have hℓ : ℓ = t := hinj i ho
        cases hℓ
        rfl
      · intro e he
        revert he
        refine Sym2.inductionOn e ?_
        intro u v huv
        have hadj : (incidenceGraph owner).Adj u v := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using huv
        rcases hadj with (⟨i, ℓ, rfl, rfl⟩ | ⟨i, ℓ, rfl, rfl⟩)
        · exact ⟨⟨i, ℓ⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨i, ℓ⟩, Finset.mem_univ _, Sym2.eq_swap⟩
    simpa only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin] using hcard.symm
  have hsum : (∑ i : Fin r, (k i - 1)) + r = ∑ i : Fin r, k i := by
    calc
      (∑ i : Fin r, (k i - 1)) + r =
          ∑ i : Fin r, ((k i - 1) + 1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ i : Fin r, k i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (hk i)
  have htree := h.card_edgeFinset
  rw [hedge] at htree
  simp only [Fintype.card_sum, Fintype.card_fin] at htree
  omega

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
    (ne_of_lt hlt) (F.owner_injective i heq)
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

/-- Consecutive-terminal owner intervals that cross a specified inter-arc gap. -/
private noncomputable def gapNeighbors {m r : ℕ} (F : PlanarArcForest m r)
    (j : Fin (m - 1)) : Finset (Σ i : Fin r, Fin (F.k i - 1)) := by
  classical
  exact Finset.univ.filter fun p =>
    (F.term_owner p.1
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le (F.k p.1) 1)⟩).val ≤ j.val ∧
    j.val < (F.term_owner p.1
      ⟨p.2.val + 1, Nat.add_lt_of_lt_sub p.2.isLt⟩).val

/-- A nonempty finite graph in which every pair is reachable has at least `n - 1` edges. -/
private lemma block_graph_card_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n)
    (hconn : ∀ u v, G.Reachable u v) :
    n ≤ G.edgeFinset.card + 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : G.Connected := by
    constructor <;> first | exact hconn | infer_instance
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin,
    SimpleGraph.card_edgeSet] using hc.card_vert_le_card_edgeSet_add_one

/-- After a surjective identification of arc vertices, consecutive owners supply at least
    one fewer nonconstant transitions than there are resulting vertices. -/
private lemma incidence_block_count {m r n : ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, 1 ≤ k i)
    (owner : (i : Fin r) → Fin (k i) → Fin m)
    (h : (incidenceGraph owner).IsTree)
    (b : Fin m → Fin n) (hb : Function.Surjective b) :
    n ≤ ((Finset.univ : Finset (Σ i : Fin r, Fin (k i - 1))).filter
      (fun p =>
        b (owner p.1
          ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le (k p.1) 1)⟩) ≠
        b (owner p.1
          ⟨p.2.val + 1, Nat.add_lt_of_lt_sub p.2.isLt⟩))).card + 1 := by
  classical
  by_cases hn : n = 0
  · subst n
    exact Nat.zero_le _
  let L : (Σ i : Fin r, Fin (k i - 1)) → Fin n := fun p =>
    b (owner p.1
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le (k p.1) 1)⟩)
  let R : (Σ i : Fin r, Fin (k i - 1)) → Fin n := fun p =>
    b (owner p.1
      ⟨p.2.val + 1, Nat.add_lt_of_lt_sub p.2.isLt⟩)
  let C : Finset (Σ i : Fin r, Fin (k i - 1)) :=
    Finset.univ.filter fun p => L p ≠ R p
  change n ≤ C.card + 1
  -- Each nonconstant transition supplies an undirected edge of the block graph.
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        ∃ p ∈ C, (u = L p ∧ v = R p) ∨ (u = R p ∧ v = L p)
      symm.symm := by
        rintro u v ⟨p, hp, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩
        · exact ⟨p, hp, Or.inr ⟨hv, hu⟩⟩
        · exact ⟨p, hp, Or.inl ⟨hv, hu⟩⟩
      loopless.irrefl := by
        rintro u ⟨p, hp, hp'⟩
        have hne : L p ≠ R p := (Finset.mem_filter.mp hp).2
        rcases hp' with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hne (hu.symm.trans hv)
        · exact hne (hv.symm.trans hu) }
  have hstep : ∀ (i : Fin r) (t : Fin (k i - 1)),
      G.Reachable (L ⟨i, t⟩) (R ⟨i, t⟩) := by
    intro i t
    by_cases he : L ⟨i, t⟩ = R ⟨i, t⟩
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      exact ⟨⟨i, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
        Or.inl ⟨rfl, rfl⟩⟩
  let first : (i : Fin r) → Fin (k i) := fun i =>
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hk i)⟩
  -- Consecutive transitions connect all owners of an individual terminal set.
  have hchain : ∀ (i : Fin r) (a : ℕ) (ha : a < k i),
      G.Reachable (b (owner i (first i))) (b (owner i ⟨a, ha⟩)) := by
    intro i a
    induction a with
    | zero =>
      intro ha
      exact SimpleGraph.Reachable.refl _
    | succ a ih =>
      intro ha
      have hap : a < k i := by omega
      have hat : a < k i - 1 := by omega
      exact (ih hap).trans (hstep i ⟨a, hat⟩)
  -- Map a terminal-set vertex to the block of its first owner.
  let f : Fin m ⊕ Fin r → Fin n :=
    Sum.elim b (fun i => b (owner i (first i)))
  have hadj : ∀ u v, (incidenceGraph owner).Adj u v →
      G.Reachable (f u) (f v) := by
    intro u v huv
    rcases huv with (⟨i, ℓ, rfl, rfl⟩ | ⟨i, ℓ, rfl, rfl⟩)
    · exact (hchain i ℓ.val ℓ.isLt).symm
    · exact hchain i ℓ.val ℓ.isLt
  have hwalk : ∀ {u v}, (incidenceGraph owner).Walk u v →
      G.Reachable (f u) (f v) := by
    intro u v w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons huv w ih => exact (hadj _ _ huv).trans ih
  have hconn : ∀ u v, G.Reachable u v := by
    intro u v
    obtain ⟨a, ha⟩ := hb u
    obtain ⟨c, hc⟩ := hb v
    obtain ⟨w, _⟩ :=
      (h.existsUnique_path (Sum.inl a) (Sum.inl c)).exists
    have hw := hwalk w
    change G.Reachable (b a) (b c) at hw
    simpa only [ha, hc] using hw
  -- Several transitions may give the same edge, so only an upper bound is needed.
  have hedge : G.edgeFinset ⊆ C.image (fun p => s(L p, R p)) := by
    intro e he
    revert he
    refine Sym2.inductionOn e ?_
    intro u v he
    have huv : G.Adj u v := by
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
    obtain ⟨p, hp, hp'⟩ := huv
    rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, hp, Sym2.eq_swap⟩
  have hcard : G.edgeFinset.card ≤ C.card := by
    calc
      G.edgeFinset.card ≤ (C.image (fun p => s(L p, R p))).card :=
        Finset.card_le_card hedge
      _ ≤ C.card := Finset.card_image_le
  exact (block_graph_card_bound G (Nat.pos_of_ne_zero hn) hconn).trans
    (Nat.add_le_add_right hcard 1)

/-- Hall's cut-count inequality for intervals between consecutive terminal owners. -/
private lemma gap_hall {m r : ℕ} (F : PlanarArcForest m r)
    (J : Finset (Fin (m - 1))) :
    J.card ≤ (J.biUnion (gapNeighbors F)).card := by
  classical
  have hm : 2 ≤ m := F.hm
  -- The block of an arc is the number of selected gaps strictly preceding it.
  let b : Fin m → Fin (J.card + 1) := fun a =>
    ⟨(J.filter fun j => j.val < a.val).card,
      Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  have hstep : ∀ a : Fin (m - 1),
      (b ⟨a.val + 1, by omega⟩).val ≤ (b ⟨a.val, by omega⟩).val + 1 := by
    intro a
    change (J.filter fun j => j.val < a.val + 1).card ≤
      (J.filter fun j => j.val < a.val).card + 1
    have hsub :
        (J.filter fun j => j.val < a.val + 1) ⊆
          insert a (J.filter fun j => j.val < a.val) := by
      intro j hj
      obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp hj
      by_cases he : j = a
      · exact Finset.mem_insert.mpr (Or.inl he)
      · have hne : j.val ≠ a.val := fun hv => he (Fin.ext hv)
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hj, by omega⟩))
    calc
      (J.filter fun j => j.val < a.val + 1).card ≤
          (insert a (J.filter fun j => j.val < a.val)).card :=
        Finset.card_le_card hsub
      _ = (J.filter fun j => j.val < a.val).card + 1 :=
        Finset.card_insert_of_notMem (by simp)
  have hlast : (b ⟨m - 1, by omega⟩).val = J.card := by
    change (J.filter fun j => j.val < m - 1).card = J.card
    have hfilter : (J.filter fun j => j.val < m - 1) = J :=
      Finset.filter_eq_self.mpr (fun j _ => j.isLt)
    rw [hfilter]
  -- A sequence starting at zero and increasing by at most one cannot skip a block.
  have hcover : ∀ (a : ℕ) (ha : a < m) (t : ℕ),
      t ≤ (b ⟨a, ha⟩).val → ∃ c : Fin m, (b c).val = t := by
    intro a
    induction a with
    | zero =>
      intro ha t ht
      have hz : (b ⟨0, ha⟩).val = 0 := by simp [b]
      exact ⟨⟨0, ha⟩, by omega⟩
    | succ a ih =>
      intro ha t ht
      have hprev : a < m := by omega
      by_cases hle : t ≤ (b ⟨a, hprev⟩).val
      · exact ih hprev t hle
      · have hs := hstep ⟨a, by omega⟩
        change (b ⟨a + 1, ha⟩).val ≤ (b ⟨a, hprev⟩).val + 1 at hs
        exact ⟨⟨a + 1, ha⟩, by omega⟩
  have hb : Function.Surjective b := by
    intro t
    have ht : t.val ≤ (b ⟨m - 1, by omega⟩).val := by
      rw [hlast]
      omega
    obtain ⟨a, ha⟩ := hcover (m - 1) (by omega) t.val ht
    exact ⟨a, Fin.ext ha⟩
  let C : Finset (Σ i : Fin r, Fin (F.k i - 1)) :=
    Finset.univ.filter fun p =>
      b (F.term_owner p.1
        ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le (F.k p.1) 1)⟩) ≠
      b (F.term_owner p.1
        ⟨p.2.val + 1, Nat.add_lt_of_lt_sub p.2.isLt⟩)
  -- A change of block between consecutive owners crosses one of the selected gaps.
  have hC : C ⊆ J.biUnion (gapNeighbors F) := by
    intro p hp
    let u : Fin (F.k p.1) :=
      ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.sub_le (F.k p.1) 1)⟩
    let v : Fin (F.k p.1) :=
      ⟨p.2.val + 1, Nat.add_lt_of_lt_sub p.2.isLt⟩
    have hp' : b (F.term_owner p.1 u) ≠ b (F.term_owner p.1 v) :=
      (Finset.mem_filter.mp hp).2
    have huv : (F.term_owner p.1 u).val < (F.term_owner p.1 v).val :=
      term_owner_strictMono F p.1
        (show u < v by change p.2.val < p.2.val + 1; omega)
    by_contra hnot
    have hcross : ∀ j ∈ J,
        ¬((F.term_owner p.1 u).val ≤ j.val ∧
          j.val < (F.term_owner p.1 v).val) := by
      intro j hj hc
      apply hnot
      refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
      simp only [gapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    apply hp'
    apply Fin.ext
    change (J.filter fun j => j.val < (F.term_owner p.1 u).val).card =
      (J.filter fun j => j.val < (F.term_owner p.1 v).val).card
    have hfilters :
        (J.filter fun j => j.val < (F.term_owner p.1 u).val) =
          (J.filter fun j => j.val < (F.term_owner p.1 v).val) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hlt⟩
        exact ⟨hj, lt_trans hlt huv⟩
      · rintro ⟨hj, hlt⟩
        refine ⟨hj, ?_⟩
        have hc := hcross j hj
        omega
    exact congrArg Finset.card hfilters
  have hn : J.card + 1 ≤ C.card + 1 :=
    incidence_block_count (k := F.k)
      (fun i => by have := F.hk i; omega) F.term_owner F.isTree b hb
  have hc := Finset.card_le_card hC
  omega

/-- **Theorem 6.5 (1).** -/
theorem forest_bijection {m r : ℕ} (F : PlanarArcForest m r) :
    (∃ e : Fin (m - 1) ≃ Σ i : Fin r, Fin (F.k i - 1),
      ∀ j : Fin (m - 1),
        F.compGapLeft (e j).1 (e j).2 ≤ F.gapLeft j ∧
        F.gapRight j ≤ F.compGapRight (e j).1 (e j).2) := by
  classical
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (gapNeighbors F)).mp
      (gap_hall F)
  have hcount : m = 1 + ∑ i : Fin r, (F.k i - 1) :=
    tree_count (fun i => by have := F.hk i; omega) F.owner_injective F.isTree
  have hc :
      Fintype.card (Fin (m - 1)) =
        Fintype.card (Σ i : Fin r, Fin (F.k i - 1)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  have hsurj : Function.Surjective f := by
    have himage :
        Finset.univ.image f = (Finset.univ : Finset (Σ i : Fin r, Fin (F.k i - 1))) := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hf]
      simpa only [Finset.card_univ] using hc.ge
    intro p
    have hp : p ∈ Finset.univ.image f := by
      rw [himage]
      exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    exact ⟨j, hj⟩
  refine ⟨Equiv.ofBijective f ⟨hf, hsurj⟩, ?_⟩
  intro j
  change F.compGapLeft (f j).1 (f j).2 ≤ F.gapLeft j ∧
    F.gapRight j ≤ F.compGapRight (f j).1 (f j).2
  have hj := hmem j
  simp only [gapNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  constructor
  · change F.term (f j).1 ⟨(f j).2.val, _⟩ ≤ F.arcR ⟨j.val, _⟩
    apply le_trans (F.term_in_arc _ _).2
    apply arcR_mono F
    exact hj.1
  · change F.arcL ⟨j.val + 1, _⟩ ≤ F.term (f j).1 ⟨(f j).2.val + 1, _⟩
    refine le_trans ?_ (F.term_in_arc _ _).1
    apply arcL_mono F
    exact Nat.succ_le_of_lt hj.2

/-! ### Part (2): sums of gaps -/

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
  obtain ⟨e, he⟩ := forest_bijection F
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

/-- The terminals of a tree can be numbered from any start angle: there is a cyclic renumbering `σ` with the same
    points, the same half-gaps, and all angles in `[x, x + 2π)`. -/
theorem exists_window {k : ℕ} (S : CircleTerminals k) (x : ℝ) :
    ∃ (S' : CircleTerminals k) (σ : Fin k ≃ Fin k),
      (∀ ℓ, x ≤ S'.angle ℓ ∧ S'.angle ℓ < x + 2 * Real.pi) ∧
      (∀ ℓ, ∃ z : ℤ, S'.angle ℓ = S.angle (σ ℓ) + 2 * Real.pi * z) ∧
      (∀ ℓ, halfGap S' ℓ = halfGap S (σ ℓ)) := by
  classical
  have hk := S.hk
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by
    dsimp [p]
    positivity
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have ha0 : a.val = 0 := rfl
  have hbval : b.val = k - 1 := rfl
  -- First translate the entire ordered list so that its first angle is in the window.
  let z : ℤ := -⌊(S.angle a - x) / p⌋
  let y : Fin k → ℝ := fun j => S.angle j + p * (z : ℝ)
  have hy_mono : StrictMono y := by
    intro u v huv
    dsimp only [y]
    linarith only [S.strictMono huv]
  have hy_first : x ≤ y a ∧ y a < x + p := by
    have hl :
        ((⌊(S.angle a - x) / p⌋ : ℤ) : ℝ) ≤ (S.angle a - x) / p :=
      Int.floor_le _
    have hh :
        (S.angle a - x) / p < ((⌊(S.angle a - x) / p⌋ : ℤ) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hl' := (le_div_iff₀ hp).mp hl
    have hh' := (div_lt_iff₀ hp).mp hh
    dsimp only [y, z]
    simp only [Int.cast_neg]
    constructor <;> nlinarith
  have hy_span : y b < y a + p := by
    have hs : S.angle b < S.angle a + p := S.span_lt
    dsimp only [y]
    linarith
  have hy_min : ∀ j : Fin k, y a ≤ y j := by
    intro j
    apply hy_mono.monotone
    change a.val ≤ j.val
    omega
  have hy_max : ∀ j : Fin k, y j ≤ y b := by
    intro j
    apply hy_mono.monotone
    change j.val ≤ b.val
    omega
  have hy_wrap : ∀ j t : Fin k, y j - p < y t := by
    intro j t
    have hj := hy_max j
    have ht := hy_min t
    linarith
  -- The angles above the right endpoint form a final segment, beginning at `q`.
  let C : ℕ → Prop := fun n => ∀ j : Fin k, n ≤ j.val → x + p ≤ y j
  have hex : ∃ n, C n := by
    refine ⟨k, ?_⟩
    intro j hj
    omega
  let q : ℕ := Nat.find hex
  have hq : q ≤ k := by
    apply Nat.find_min' hex
    intro j hj
    omega
  have hupper : ∀ j : Fin k, q ≤ j.val → x + p ≤ y j :=
    Nat.find_spec hex
  have hlower : ∀ j : Fin k, j.val < q → y j < x + p := by
    intro j hj
    by_contra hnot
    have hc : C j.val := by
      intro t ht
      exact le_trans (le_of_not_gt hnot)
        (hy_mono.monotone (show j ≤ t from ht))
    have hmin : q ≤ j.val := Nat.find_min' hex hc
    omega
  -- Rotate the final segment to the front, using subtraction rather than modular notation.
  let f : Fin k → Fin k := fun ℓ =>
    if h : ℓ.val + q < k then ⟨ℓ.val + q, h⟩
    else ⟨ℓ.val + q - k, by omega⟩
  let g : Fin k → Fin k := fun j =>
    if h : q ≤ j.val then ⟨j.val - q, by omega⟩
    else ⟨j.val + k - q, by omega⟩
  have hgf : ∀ ℓ, g (f ℓ) = ℓ := by
    intro ℓ
    dsimp only [f]
    split_ifs with h
    · have hh : q ≤ ℓ.val + q := by omega
      simp only [g, Fin.val_mk, hh, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · have hh : ¬q ≤ ℓ.val + q - k := by omega
      simp only [g, Fin.val_mk, hh, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
  have hfg : ∀ j, f (g j) = j := by
    intro j
    dsimp only [g]
    split_ifs with h
    · have hh : j.val - q + q < k := by omega
      simp only [f, Fin.val_mk, hh, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · have hh : ¬(j.val + k - q + q < k) := by omega
      simp only [f, Fin.val_mk, hh, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
  let σ : Fin k ≃ Fin k :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg }
  have hσlo : ∀ ℓ : Fin k, ℓ.val + q < k → (σ ℓ).val = ℓ.val + q := by
    intro ℓ h
    change (f ℓ).val = _
    simp only [f, h, ↓reduceDIte, Fin.val_mk]
  have hσhi : ∀ ℓ : Fin k, ¬(ℓ.val + q < k) → (σ ℓ).val = ℓ.val + q - k := by
    intro ℓ h
    change (f ℓ).val = _
    simp only [f, h, ↓reduceDIte, Fin.val_mk]
  let A : Fin k → ℝ := fun ℓ =>
    if ℓ.val + q < k then y (σ ℓ) - p else y (σ ℓ)
  have hA_mono : StrictMono A := by
    intro u v huv
    have huv' : u.val < v.val := huv
    dsimp only [A]
    split_ifs with hu hv hv
    · have hs : σ u < σ v := by
        change (σ u).val < (σ v).val
        rw [hσlo u hu, hσlo v hv]
        omega
      linarith [hy_mono hs]
    · exact hy_wrap (σ u) (σ v)
    · omega
    · have hs : σ u < σ v := by
        change (σ u).val < (σ v).val
        rw [hσhi u hu, hσhi v hv]
        omega
      exact hy_mono hs
  have hA_span : A b < A a + p := by
    dsimp only [A]
    split_ifs with hb ha ha
    · linarith [hy_wrap (σ b) (σ a)]
    · omega
    · have hs : σ b < σ a := by
        change (σ b).val < (σ a).val
        rw [hσhi b hb, hσlo a ha]
        omega
      linarith [hy_mono hs]
    · linarith [hy_wrap (σ b) (σ a)]
  have hA_window : ∀ ℓ : Fin k, x ≤ A ℓ ∧ A ℓ < x + p := by
    intro ℓ
    by_cases hℓ : ℓ.val + q < k
    · have hc : q ≤ (σ ℓ).val := by
        rw [hσlo ℓ hℓ]
        omega
      have hlo := hupper (σ ℓ) hc
      have hhi := hy_wrap (σ ℓ) a
      simp only [A, hℓ, ↓reduceIte]
      constructor <;> linarith [hy_first.2]
    · have hc : (σ ℓ).val < q := by
        rw [hσhi ℓ hℓ]
        omega
      simp only [A, hℓ, ↓reduceIte]
      exact ⟨le_trans hy_first.1 (hy_min _), hlower _ hc⟩
  let S' : CircleTerminals k :=
    { hk := S.hk
      angle := A
      strictMono := hA_mono
      span_lt := hA_span }
  refine ⟨S', σ, ?_, ?_, ?_⟩
  · exact hA_window
  · intro ℓ
    by_cases hℓ : ℓ.val + q < k
    · refine ⟨z - 1, ?_⟩
      change A ℓ = S.angle (σ ℓ) + p * ((z - 1 : ℤ) : ℝ)
      simp only [A, hℓ, ↓reduceIte, y, Int.cast_sub, Int.cast_one]
      ring
    · refine ⟨z, ?_⟩
      change A ℓ = S.angle (σ ℓ) + p * (z : ℝ)
      simp only [A, hℓ, ↓reduceIte, y]
  · intro ℓ
    by_cases hn : ℓ.val + 1 < k
    · let t : Fin k := ⟨ℓ.val + 1, hn⟩
      have htval : t.val = ℓ.val + 1 := rfl
      have hleft : halfGap S' ℓ = (A t - A ℓ) / 2 := by
        simpa only [halfGap, hn, ↓reduceDIte, S', t]
      rw [hleft]
      by_cases hℓ : ℓ.val + q < k
      · by_cases ht : t.val + q < k
        · have hs : (σ ℓ).val + 1 < k := by
            rw [hσlo ℓ hℓ]
            omega
          have heq : σ t = ⟨(σ ℓ).val + 1, hs⟩ := by
            apply Fin.ext
            simp only [Fin.val_mk]
            rw [hσlo t ht, hσlo ℓ hℓ]
            omega
          simp only [halfGap, hs, ↓reduceDIte]
          rw [← heq]
          simp only [A, hℓ, ht, ↓reduceIte, y]
          ring
        · have hs : ¬((σ ℓ).val + 1 < k) := by
            rw [hσlo ℓ hℓ]
            omega
          have heq : σ t = a := by
            apply Fin.ext
            rw [hσhi t ht]
            omega
          simp only [halfGap, hs, ↓reduceDIte]
          change (A t - A ℓ) / 2 =
            (S.angle a + p - S.angle (σ ℓ)) / 2
          simp only [A, ht, hℓ, ↓reduceIte, y, heq]
          ring
      · have ht : ¬(t.val + q < k) := by omega
        have hs : (σ ℓ).val + 1 < k := by
          rw [hσhi ℓ hℓ]
          omega
        have heq : σ t = ⟨(σ ℓ).val + 1, hs⟩ := by
          apply Fin.ext
          simp only [Fin.val_mk]
          rw [hσhi t ht, hσhi ℓ hℓ]
          omega
        simp only [halfGap, hs, ↓reduceDIte]
        rw [← heq]
        simp only [A, hℓ, ht, ↓reduceIte, y]
        ring
    · have hlast : ℓ.val = k - 1 := by omega
      have hleft : halfGap S' ℓ = (A a + p - A ℓ) / 2 := by
        simpa only [halfGap, hn, ↓reduceDIte, S', a, p]
      rw [hleft]
      by_cases ha : a.val + q < k
      · by_cases hℓ : ℓ.val + q < k
        · have hs : ¬((σ ℓ).val + 1 < k) := by
            rw [hσlo ℓ hℓ]
            omega
          have heq : σ a = a := by
            apply Fin.ext
            rw [hσlo a ha]
            omega
          simp only [halfGap, hs, ↓reduceDIte]
          change (A a + p - A ℓ) / 2 =
            (S.angle a + p - S.angle (σ ℓ)) / 2
          simp only [A, ha, hℓ, ↓reduceIte, y, heq]
          ring
        · have hs : (σ ℓ).val + 1 < k := by
            rw [hσhi ℓ hℓ]
            omega
          have heq : σ a = ⟨(σ ℓ).val + 1, hs⟩ := by
            apply Fin.ext
            simp only [Fin.val_mk]
            rw [hσlo a ha, hσhi ℓ hℓ]
            omega
          simp only [halfGap, hs, ↓reduceDIte]
          rw [← heq]
          simp only [A, ha, hℓ, ↓reduceIte, y]
          ring
      · have hℓ : ¬(ℓ.val + q < k) := by omega
        have hs : ¬((σ ℓ).val + 1 < k) := by
          rw [hσhi ℓ hℓ]
          omega
        have heq : σ a = a := by
          apply Fin.ext
          rw [hσhi a ha]
          omega
        simp only [halfGap, hs, ↓reduceDIte]
        change (A a + p - A ℓ) / 2 =
          (S.angle a + p - S.angle (σ ℓ)) / 2
        simp only [A, ha, hℓ, ↓reduceIte, y, heq]
        ring

end MPSHorseshoe.Forest
end
