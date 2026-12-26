/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Rows.CutDegree
public import MPSHorseshoe.Proofs.Lane2.SteinerCherry
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit

/-!
# Lemma 4.1 for a prescribed pair of pieces

A path from the cut stays on one side after its first edge. Each side has a terminal
away from the cut. The degree bound therefore gives exactly one first edge per side.
Planarity then rules out alternating terminal labels.
-/

@[expose] public section

namespace MPSHorseshoe.Rows
open Lane2

section
variable {V : Type} {G : SimpleGraph V} {p : V} {side : V → Bool}
    (cut : ∀ x y, G.Adj x y → x ≠ p → y ≠ p → side x = side y)

include cut

private lemma path_side {x y : V} (q : G.Walk x y) (avoid : p ∉ q.support) :
    ∀ z ∈ q.support, z ≠ p ∧ side z = side y := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at avoid ⊢
    exact fun _ h => by subst h; exact ⟨Ne.symm avoid, rfl⟩
  | @cons x y z h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at avoid
    have rest := ih avoid.2
    intro v hv
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have hy := rest y q.start_mem_support
      exact ⟨Ne.symm avoid.1, (cut _ _ h (Ne.symm avoid.1) hy.1).trans hy.2⟩
    · exact rest _ hv

private lemma from_cut (tree : G.IsTree) {x : V} (hx : x ≠ p) :
    ∃ u, G.Adj p u ∧ side u = side x ∧ ∃ q : G.Walk u x, ∀ z ∈ q.support, z ≠ p ∧ side z = side x := by
  obtain ⟨q, hq, -⟩ := tree.existsUnique_path p x
  cases q with
  | nil => exact (hx rfl).elim
  | @cons _ u _ h q =>
    have keep := path_side cut q ((SimpleGraph.Walk.cons_isPath_iff h q).mp hq).2
    exact ⟨u, h, (keep u q.start_mem_support).2, q, keep⟩

private lemma separated_paths (tree : G.IsTree)
    (unique : ∀ c, ∃! y, G.Adj p y ∧ side y = c)
    {x y z : V} (hx : x ≠ p) (hy : y ≠ p) (hz : z ≠ p)
    (same : side x = side z) (diff : side x ≠ side y) :
    ∃ (r : G.Walk x z) (s : G.Walk y p), ∀ t ∈ r.support, t ∉ s.support := by
  obtain ⟨a, ha, hax, qa, hqa⟩ := from_cut cut tree hx
  obtain ⟨b, hb, hby, qb, hqb⟩ := from_cut cut tree hy
  obtain ⟨d, hd, hdz, qd, hqd⟩ := from_cut cut tree hz
  have had : a = d := (unique (side z)).unique ⟨ha, hax.trans same⟩ ⟨hd, hdz⟩
  subst d
  refine ⟨qa.reverse.append qd, (SimpleGraph.Walk.cons hb qb).reverse, ?_⟩
  intro t ht ht'
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse, SimpleGraph.Walk.support_cons, List.mem_cons] at ht ht'
  have keep : t ≠ p ∧ side t = side x := ht.elim (hqa t) (fun h => ⟨(hqd t h).1, (hqd t h).2.trans same.symm⟩)
  exact diff (keep.2.symm.trans (hqb _ (ht'.resolve_left keep.1)).2)
end

private theorem two_branches {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (tree : G.IsTree) {p : V} (hdeg : G.degree p ≤ 2)
    {side : V → Bool} (cut : ∀ x y, G.Adj x y → x ≠ p → y ≠ p → side x = side y)
    (both : ∀ c, ∃ x, x ≠ p ∧ side x = c) :
    G.degree p = 2 ∧ ∀ c, ∃! y, G.Adj p y ∧ side y = c := by
  obtain ⟨x, hx, hxf⟩ := both false
  obtain ⟨y, hy, hyt⟩ := both true
  obtain ⟨u, hu, hux, -⟩ := from_cut cut tree hx
  obtain ⟨v, hv, hvy, -⟩ := from_cut cut tree hy
  have huf := hux.trans hxf
  have hvt := hvy.trans hyt
  have huv : u ≠ v := by intro h; rw [h, hvt] at huf; contradiction
  have hpair : ({u, v} : Finset V) = G.neighborFinset p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      exact (SimpleGraph.mem_neighborFinset G p z).mpr (hz.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))
    · simpa [huv] using (show (G.neighborFinset p).card ≤ 2 from hdeg)
  have choice (z : V) (hz : G.Adj p z) : z = u ∨ z = v := by
    have hm := (SimpleGraph.mem_neighborFinset G p z).mpr hz
    simpa [← hpair] using hm
  refine ⟨by change (G.neighborFinset p).card = 2; simp [← hpair, huv], ?_⟩
  rintro (_ | _)
  · refine ⟨u, ⟨hu, huf⟩, fun z hz => ?_⟩
    exact (choice z hz.1).resolve_right fun e => by have := hz.2; simp [e, hvt] at this
  · refine ⟨v, ⟨hv, hvt⟩, fun z hz => ?_⟩
    exact (choice z hz.1).resolve_left fun e => by have := hz.2; simp [e, huf] at this


/-- The first terminal common to two ordered lists is indexed by zero in each list. -/
private lemma first_zero {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : Fin n ↪o Fin k)
    (h : (⟨0, hk⟩ : Fin k) ∈ Set.range a) : a ⟨0, hn⟩ = ⟨0, hk⟩ := by
  obtain ⟨i, hi⟩ := h
  have le := a.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _)
  rw [hi] at le
  exact le_antisymm le (Nat.zero_le _)

/-- If the first point after the cut belongs to the second list, all the remaining
points of that list precede the second point of the first list. -/
private lemma ordered_gap
    {k n l : ℕ} (hk : 3 ≤ k) (S : CircleTerminals k) (A : CircleTerminals n) (B : CircleTerminals l)
    (a : Fin n ↪o Fin k) (b : Fin l ↪o Fin k) (ha : ∀ i, A.angle i = S.angle (a i))
    (hb : ∀ j, B.angle j = S.angle (b j))
    (hU : Set.range a ∪ Set.range b = Set.univ)
    (hI : Set.range a ∩ Set.range b = {⟨0, by omega⟩})
    (sep : ∀ i j t, 0 < (b i).val → b i < a j → a j < b t → False)
    (order : b ⟨1, B.hk⟩ < a ⟨1, A.hk⟩)
    (W : ℝ → ℝ) (hW : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    (m : Fin k) (ma : Fin n) (mb : Fin l)
    (hm : IsMaxGapIdx S m) (hma : IsMaxGapIdx A ma) (hmb : IsMaxGapIdx B mb) :
    gapSumOmit W S m ≤ gapSumOmit W A ma + gapSumOmit W B mb := by
  let p : Fin k := ⟨0, by omega⟩
  have hp : p ∈ Set.range a ∩ Set.range b := by rw [hI]; exact Set.mem_singleton _
  have hn := A.hk
  have hl := B.hk
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, hn⟩
  let b₁ : Fin l := ⟨1, hl⟩
  have hzero : a a₀ = p := first_zero _ _ a hp.1
  have hpos : 0 < (b b₁).val := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (b.strictMono (show (⟨0, by omega⟩ : Fin l) < b₁ from Nat.zero_lt_one))
  have count : n + l = k + 1 := by
    have hc := Set.ncard_union_add_ncard_inter (Set.range a) (Set.range b)
    rw [hU, hI, Set.ncard_univ, Set.ncard_singleton, Set.ncard_range_of_injective a.injective,
      Set.ncard_range_of_injective b.injective, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hc
    exact hc.symm
  refine lem_4_1_nonfull_split_proof W hW S A B hk (by omega) (by omega) count a₀ a₁
    (by simp [a₀, a₁, Nat.mod_eq_of_lt hn])
    ⟨a, b, a.injective, b.injective, ha, hb, hU, by rw [hzero]; exact hI, ?_⟩ m hm ma hma mb hmb
  intro j hj
  have hlt : b j < a a₁ := by
    rcases lt_trichotomy (b j) (a a₁) with h | h | h
    · exact h
    · have mem : b j ∈ Set.range a ∩ Set.range b := ⟨⟨a₁, h.symm⟩, ⟨j, rfl⟩⟩
      rw [hI, Set.mem_singleton_iff] at mem
      exact (hj (mem.trans hzero.symm)).elim
    · exact (sep b₁ a₁ j hpos order h).elim
  rw [ite_eq_left (show a₀.val + 1 < n from hn), ha, ha, hb]
  exact ⟨S.strictMono (lt_of_le_of_ne (by rw [hzero]; exact Nat.zero_le _) (Ne.symm hj)), S.strictMono hlt⟩

open Classical in
/-- **Lemma 4.1, given cut.** Number the terminals from the shared terminal, with the same
angles in both pieces. An edge away from the cut has both ends on the same side. For a
shortest embedded tree and non-decreasing potential, the cut has degree two, and the
gap and length inequalities hold for these very pieces. -/
theorem lem_4_1_given_cut
    (W : ℝ → ℝ) (hW : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {k k₁ k₂ : ℕ} (hk : 3 ≤ k) (S : CircleTerminals k) (T : CircleSteinerTree S)
    (hP : T.IsPlanar) (hne : ∀ x y, T.graph.Adj x y → T.pos x ≠ T.pos y)
    (hshort : ∀ (V : Type) [Fintype V] (E : Finset (Sym2 V)) (z : V → ℂ),
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Connected →
      (∀ i, unitPt (S.angle i) ∈ Set.range z) →
      T.length ≤ ∑ e ∈ E, Sym2.lift ⟨fun x y => dist (z x) (z y), fun _ _ => dist_comm _ _⟩ e)
    (side : Fin (k + T.nSteiner) → Bool)
    (cut : ∀ x y, T.graph.Adj x y → x.val ≠ 0 → y.val ≠ 0 → side x = side y)
    (A : CircleTerminals k₁) (B : CircleTerminals k₂) (a : Fin k₁ ↪o Fin k) (b : Fin k₂ ↪o Fin k)
    (ha : ∀ i, A.angle i = S.angle (a i)) (hb : ∀ j, B.angle j = S.angle (b j))
    (sa : ∀ i : Fin k, i ∈ Set.range a ↔ i.val = 0 ∨ side ⟨i.val, Nat.lt_add_right _ i.isLt⟩ = false)
    (sb : ∀ i : Fin k, i ∈ Set.range b ↔ i.val = 0 ∨ side ⟨i.val, Nat.lt_add_right _ i.isLt⟩ = true)
    (m : Fin k) (ma : Fin k₁) (mb : Fin k₂)
    (hm : IsMaxGapIdx S m) (hma : IsMaxGapIdx A ma) (hmb : IsMaxGapIdx B mb) :
    let len := fun c : Bool => (1 / 2 : ℝ) * ∑ x, ∑ y,
      if T.graph.Adj x y ∧ (if x.val = 0 then side y else side x) = c then dist (T.pos x) (T.pos y) else 0
    T.deg ⟨0, Nat.lt_add_right T.nSteiner (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk)⟩ = 2 ∧
    (∀ c, ∃! y, T.graph.Adj ⟨0, Nat.lt_add_right T.nSteiner (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk)⟩ y ∧ side y = c) ∧
    gapSumOmit W S m ≤ gapSumOmit W A ma + gapSumOmit W B mb ∧
    (len false - gapSumOmit W A ma) + (len true - gapSumOmit W B mb) ≤ T.length - gapSumOmit W S m := by
  let p : Fin k := ⟨0, by omega⟩
  let v : Fin k → Fin (k + T.nSteiner) := fun i => ⟨i.val, Nat.lt_add_right _ i.isLt⟩
  have away {i : Fin k} (hi : 0 < i.val) : v i ≠ v p :=
    fun he => hi.ne (congrArg Fin.val he).symm
  have split : ∀ x y, T.graph.Adj x y → x ≠ v p → y ≠ v p → side x = side y :=
    fun x y h hx hy => cut x y h (fun e => hx (Fin.ext e)) (fun e => hy (Fin.ext e))
  have norm : ‖T.pos (v p)‖ = 1 := by
    change ‖T.pos ⟨p.val, Nat.lt_add_right _ p.isLt⟩‖ = 1
    rw [T.pos_terminal p]
    have he : unitPt (S.angle p) = Complex.exp ((S.angle p : ℝ) * Complex.I) := by
      apply Complex.ext <;> simp [unitPt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [he, Complex.norm_exp_ofReal_mul_I]
  have upper := boundary_degree_le_two T hshort (v p) norm (fun y h => (hne _ _ h).symm)
  rw [deg_eq_degree] at upper
  let i : Fin k₁ := ⟨1, A.hk⟩
  let j : Fin k₂ := ⟨1, B.hk⟩
  have hi : 0 < (a i).val := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (a.strictMono (show (⟨0, by have := A.hk; omega⟩ : Fin k₁) < i from Nat.zero_lt_one))
  have hj : 0 < (b j).val := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (b.strictMono (show (⟨0, by have := B.hk; omega⟩ : Fin k₂) < j from Nat.zero_lt_one))
  have left (t : Fin k₁) (ht : 0 < (a t).val) : side (v (a t)) = false :=
    ((sa _).mp ⟨t, rfl⟩).resolve_left ht.ne'
  have right (t : Fin k₂) (ht : 0 < (b t).val) : side (v (b t)) = true :=
    ((sb _).mp ⟨t, rfl⟩).resolve_left ht.ne'
  obtain ⟨deg, unique⟩ := two_branches T.isTree upper split (by
    rintro (_ | _)
    · exact ⟨_, away hi, left i hi⟩
    · exact ⟨_, away hj, right j hj⟩)
  have no_alt (x y z : Fin k) (hx : 0 < x.val) (hxy : x < y) (hyz : y < z)
      (same : side (v x) = side (v z)) (diff : side (v x) ≠ side (v y)) : False := by
    have hy := Nat.lt_trans hx hxy
    obtain ⟨r, s, hs⟩ := separated_paths split T.isTree unique (away hx) (away hy)
      (away (Nat.lt_trans hy hyz)) same diff
    exact planar_paths_non_interleaving T hP (a := x) (b := z) (c := y) (d := p) r s hs
      (S.strictMono (hxy.trans hyz)) ⟨S.strictMono hxy, S.strictMono hyz⟩ (Or.inr (S.strictMono hx))
  have hU : Set.range a ∪ Set.range b = Set.univ := by
    ext x
    rw [Set.mem_union, sa, sb]
    change (x.val = 0 ∨ side (v x) = false) ∨ (x.val = 0 ∨ side (v x) = true) ↔ _
    cases side (v x) <;> simp
  have hI : Set.range a ∩ Set.range b = {p} := by
    ext x
    rw [Set.mem_inter_iff, sa, sb, Set.mem_singleton_iff, Fin.ext_iff]
    change (x.val = 0 ∨ side (v x) = false) ∧ (x.val = 0 ∨ side (v x) = true) ↔ x.val = 0
    cases side (v x) <;> simp
  have gap : gapSumOmit W S m ≤ gapSumOmit W A ma + gapSumOmit W B mb := by
    have hij : a i ≠ b j := by
      intro he
      have hf := left i hi
      rw [he, right j hj] at hf
      contradiction
    rcases lt_or_gt_of_ne hij with h | h
    · rw [add_comm]
      refine ordered_gap hk S B A b a hb ha (by rw [Set.union_comm]; exact hU)
        (by rw [Set.inter_comm]; exact hI) ?_ h W hW m mb ma hm hmb hma
      intro x y z hx hxy hyz
      have hy := Nat.lt_trans hx hxy
      exact no_alt _ _ _ hx hxy hyz ((left x hx).trans (left z (Nat.lt_trans hy hyz)).symm)
        (by rw [left x hx, right y hy]; decide)
    · refine ordered_gap hk S A B a b ha hb hU hI ?_ h W hW m ma mb hm hma hmb
      intro x y z hx hxy hyz
      have hy := Nat.lt_trans hx hxy
      exact no_alt _ _ _ hx hxy hyz ((right x hx).trans (right z (Nat.lt_trans hy hyz)).symm)
        (by rw [right x hx, left y hy]; decide)
  intro len
  have total : len false + len true = T.length := by
    dsimp only [len, CircleSteinerTree.length]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases (if x.val = 0 then side y else side x) <;> simp
  exact ⟨(deg_eq_degree T (v p)).trans deg, unique, gap, by linarith⟩

end MPSHorseshoe.Rows
end
