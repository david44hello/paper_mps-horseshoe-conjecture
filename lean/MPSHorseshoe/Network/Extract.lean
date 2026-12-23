/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.Auxiliary
public import MPSHorseshoe.Network.Planar
public import MPSHorseshoe.Network.Exists
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sort

/-!
# From a shortest network to full Steiner trees

The free points of a shortest network fall into connected groups. Each group together with its edges to the parts is a
full Steiner tree, and each edge between two parts is a chord.
-/

@[expose] public section

namespace MPSHorseshoe.Network

/-! ### Counting in trees -/

/-- In a tree whose nodes on the right have degree three, the edge count fixes the sum of the degrees on the left. -/
private theorem isTree_sum_ncard {X Y : Type*} [Fintype X] [Fintype Y] {K : SimpleGraph (X ⊕ Y)} (hK : K.IsTree)
    (h3 : ∀ y, (K.neighborSet (Sum.inr y)).ncard = 3) :
    ∑ x, (K.neighborSet (Sum.inl x)).ncard + 3 * Fintype.card Y + 2 = 2 * (Fintype.card X + Fintype.card Y) := by
  classical
  have h1 := hK.card_edgeFinset
  have h2 := K.sum_degrees_eq_twice_card_edges
  simp only [← SimpleGraph.ncard_neighborSet, Fintype.sum_sum_type, h3, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h2
  rw [Fintype.card_sum] at h1
  omega

/-- A tree with leaves on the left and nodes of degree three on the right has two more leaves. -/
private theorem isTree_card_left {X Y : Type*} [Fintype X] [Fintype Y] {K : SimpleGraph (X ⊕ Y)} (hK : K.IsTree)
    (h1 : ∀ x, (K.neighborSet (Sum.inl x)).ncard = 1) (h3 : ∀ y, (K.neighborSet (Sum.inr y)).ncard = 3) :
    Fintype.card X = Fintype.card Y + 2 := by
  have h := isTree_sum_ncard hK h3
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

/-- Pulling an acyclic graph back to one of its components gives a tree. -/
private theorem comap_component_isTree {W X : Type*} {H : SimpleGraph W} (hH : H.IsAcyclic) (c : H.ConnectedComponent)
    (g : X → W) (hg : Function.Injective g) (hr : ∀ w, H.connectedComponentMk w = c ↔ w ∈ Set.range g) :
    (H.comap g).IsTree := by
  let E : X ≃ c.supp := Equiv.ofBijective (fun x => ⟨g x, (hr (g x)).2 ⟨x, rfl⟩⟩) (by
    constructor
    · intro x y hxy
      exact hg (congrArg Subtype.val hxy)
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx⟩ := (hr w).1 hw
      exact ⟨x, Subtype.ext hx⟩)
  let I : H.comap g ≃g c.toSimpleGraph := ⟨E, by intro a b; exact Iff.rfl⟩
  exact I.isTree_iff.2 (hH.isTree_connectedComponent c)

/-- Neighbours in the pulled back component are the neighbours in the graph. -/
private theorem comap_component_neighborSet {W X : Type*} {H : SimpleGraph W} (c : H.ConnectedComponent)
    (g : X → W) (hr : ∀ w, H.connectedComponentMk w = c ↔ w ∈ Set.range g) (x : X) :
    g '' (H.comap g).neighborSet x = H.neighborSet (g x) := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hw
    have hw' : H.Adj (g x) w := hw
    have h1 : H.connectedComponentMk w = c := by
      rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw']
      exact (hr _).2 ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (hr w).1 h1
    exact ⟨y, hw', rfl⟩

/-! ### Terminals in the order of their angles -/

/-- Finitely many different points of the unit circle can be numbered by increasing angle. -/
private theorem exists_circleTerminals {X : Type*} [Fintype X] (z : X → ℂ) (hz : Function.Injective z)
    (h1 : ∀ x, ‖z x‖ = 1) {k : ℕ} (hk : Fintype.card X = k) (hk2 : 2 ≤ k) :
    ∃ (S : CircleTerminals k) (e : Fin k ≃ X), ∀ i, unitPt (S.angle i) = z (e i) := by
  classical
  have hunit : ∀ x, unitPt (Complex.arg (z x)) = z x := by
    intro x
    have h := Complex.norm_mul_exp_arg_mul_I (z x)
    rw [h1 x, Complex.ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    rw [Complex.exp_mul_I]
    apply Complex.ext <;> simp [unitPt, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have hinj : Function.Injective fun x => Complex.arg (z x) := by
    intro x y hxy
    apply hz
    rw [← hunit x, ← hunit y]
    exact congrArg unitPt hxy
  have hcard : (Finset.univ.image fun x => Complex.arg (z x)).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hk]
  let f := (Finset.univ.image fun x => Complex.arg (z x)).orderEmbOfFin hcard
  have hf : ∀ i, ∃ x, Complex.arg (z x) = f i := by
    intro i
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard i)
    exact ⟨x, hx⟩
  choose e he using hf
  have hei : Function.Injective e := by
    intro i j hij
    apply f.injective
    rw [← he i, ← he j, hij]
  have heb : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨hei, by rw [Fintype.card_fin, hk]⟩
  refine ⟨⟨hk2, f, f.strictMono, ?_⟩, Equiv.ofBijective e heb, ?_⟩
  · rw [← he, ← he]
    have h2 := Complex.arg_le_pi (z (e ⟨k - 1, by omega⟩))
    have h3 := Complex.neg_pi_lt_arg (z (e ⟨0, by omega⟩))
    linarith
  · intro i
    change unitPt (f i) = z (e i)
    rw [← he i, hunit]

/-! ### One component as a Steiner tree -/

/-- A component of an acyclic graph with leaves on the unit circle (left) and nodes of degree three (right), drawn in
    the closed disk, is a `CircleSteinerTree`. -/
private theorem exists_component_tree {A B : Type*} [Fintype A] [Fintype B] {H : SimpleGraph (A ⊕ B)}
    (hH : H.IsAcyclic) (hA : ∀ a, (H.neighborSet (Sum.inl a)).ncard = 1)
    (hB : ∀ b, (H.neighborSet (Sum.inr b)).ncard = 3) (p : A ⊕ B → ℂ) (hp : ∀ x, ‖p x‖ ≤ 1)
    (hp1 : ∀ a, ‖p (Sum.inl a)‖ = 1) (c : H.ConnectedComponent)
    (hinj : ∀ a a', H.connectedComponentMk (Sum.inl a) = c → H.connectedComponentMk (Sum.inl a') = c →
      p (Sum.inl a) = p (Sum.inl a') → a = a') :
    ∃ (k : ℕ) (S : CircleTerminals k) (T : CircleSteinerTree S) (e : Fin (k + T.nSteiner) → A ⊕ B),
      Function.Injective e ∧ (∀ x, H.connectedComponentMk x = c ↔ x ∈ Set.range e) ∧
      (∀ u v, T.graph.Adj u v ↔ H.Adj (e u) (e v)) ∧ (∀ u, T.pos u = p (e u)) ∧
      (∀ i : Fin k, ∃ a, e ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ = Sum.inl a) ∧
      (∀ j : Fin T.nSteiner, ∃ b, e ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = Sum.inr b) ∧
      k = T.nSteiner + 2 := by
  classical
  let X := {a : A // H.connectedComponentMk (Sum.inl a) = c}
  let Y := {b : B // H.connectedComponentMk (Sum.inr b) = c}
  let g : X ⊕ Y → A ⊕ B := Sum.map Subtype.val Subtype.val
  have hg : Function.Injective g := Subtype.val_injective.sumMap Subtype.val_injective
  have hr : ∀ w, H.connectedComponentMk w = c ↔ w ∈ Set.range g := by
    intro w
    constructor
    · intro hw
      cases w with
      | inl a => exact ⟨Sum.inl ⟨a, hw⟩, rfl⟩
      | inr b => exact ⟨Sum.inr ⟨b, hw⟩, rfl⟩
    · rintro ⟨x | x, rfl⟩
      · exact x.2
      · exact x.2
  have hK := comap_component_isTree hH c g hg hr
  have hcard : Fintype.card X = Fintype.card Y + 2 := by
    apply isTree_card_left hK
    · intro x
      rw [← Set.ncard_image_of_injective _ hg, comap_component_neighborSet c g hr]
      exact hA x.1
    · intro y
      rw [← Set.ncard_image_of_injective _ hg, comap_component_neighborSet c g hr]
      exact hB y.1
  obtain ⟨S, eX, heX⟩ := exists_circleTerminals (fun x : X => p (Sum.inl x.1))
    (fun x y hxy => Subtype.ext (hinj x.1 y.1 x.2 y.2 hxy)) (fun x => hp1 x.1) rfl (by omega)
  let eY : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
  let e' : Fin (Fintype.card X + Fintype.card Y) ≃ X ⊕ Y := finSumFinEquiv.symm.trans (Equiv.sumCongr eX eY)
  let e : Fin (Fintype.card X + Fintype.card Y) → A ⊕ B := fun u => g (e' u)
  have he : Function.Injective e := hg.comp e'.injective
  have hre : ∀ w, H.connectedComponentMk w = c ↔ w ∈ Set.range e := by
    intro w
    rw [hr w]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e'.symm x, by simp [e]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e' u, rfl⟩
  have hel : ∀ i : Fin (Fintype.card X), e ⟨i.val, Nat.lt_add_right _ i.isLt⟩ = Sum.inl (eX i).1 := by
    intro i
    have h1 : finSumFinEquiv.symm (⟨i.val, Nat.lt_add_right _ i.isLt⟩ : Fin (Fintype.card X + Fintype.card Y)) =
        Sum.inl i := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [e, e', Equiv.trans_apply, h1]
    rfl
  have her : ∀ j : Fin (Fintype.card Y), e ⟨Fintype.card X + j.val, Nat.add_lt_add_left j.isLt _⟩ =
      Sum.inr (eY j).1 := by
    intro j
    have h1 : finSumFinEquiv.symm (⟨Fintype.card X + j.val, Nat.add_lt_add_left j.isLt _⟩ :
        Fin (Fintype.card X + Fintype.card Y)) = Sum.inr j := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [e, e', Equiv.trans_apply, h1]
    rfl
  let T : CircleSteinerTree S :=
    { nSteiner := Fintype.card Y
      graph := H.comap e
      isTree := comap_component_isTree hH c e he hre
      pos := fun u => p (e u)
      pos_terminal := by
        intro i
        rw [hel i, heX i]
      pos_in_disk := fun u => hp _ }
  exact ⟨Fintype.card X, S, T, e, he, hre, fun u v => Iff.rfl, fun u => rfl, fun i => ⟨_, hel i⟩,
    fun j => ⟨_, her j⟩, hcard⟩

/-! ### The split graph: every part is cut into its single edges -/

section Split

variable {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))

/-- Nodes of the split graph: a pair `(j, v)` for every edge from a part `j` to `v`, and the free points. -/
private abbrev SplitNode : Type :=
  {a : Fin m × (Fin m ⊕ Fin n) // G.Adj (Sum.inl a.1) a.2} ⊕ Fin n

variable {G}

/-- The node of the network under a node of the split graph. -/
private def foot : SplitNode G → Fin m ⊕ Fin n
  | Sum.inl a => Sum.inl a.1.1
  | Sum.inr s => Sum.inr s

/-- The edges to `v` that a node of the split graph may have. -/
private def Aims : SplitNode G → Fin m ⊕ Fin n → Prop
  | Sum.inl a, v => a.1.2 = v
  | Sum.inr _, _ => True

variable (G) in
/-- The split graph. -/
private def splitGraph : SimpleGraph (SplitNode G) where
  Adj x y := G.Adj (foot x) (foot y) ∧ Aims x (foot y) ∧ Aims y (foot x)
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h => h.1.ne rfl

private theorem foot_unique {x y : SplitNode G} {v : Fin m ⊕ Fin n} (h : foot x = foot y) (hx : Aims x v)
    (hy : Aims y v) : x = y := by
  rcases x with ⟨⟨j, w⟩, hj⟩ | s <;> rcases y with ⟨⟨j', w'⟩, hj'⟩ | s'
  · simp only [foot, Sum.inl.injEq] at h
    simp only [Aims] at hx hy
    subst h hx hy
    rfl
  · simp [foot] at h
  · simp [foot] at h
  · simp only [foot, Sum.inr.injEq] at h
    rw [h]

private theorem exists_aims {u v : Fin m ⊕ Fin n} (h : G.Adj u v) : ∃ x : SplitNode G, foot x = u ∧ Aims x v := by
  rcases u with j | s
  · exact ⟨Sum.inl ⟨(j, v), h⟩, rfl, rfl⟩
  · exact ⟨Sum.inr s, rfl, trivial⟩

/-- Every edge of the network lifts to the split graph. -/
private theorem exists_lift {u v : Fin m ⊕ Fin n} (h : G.Adj u v) :
    ∃ x y : SplitNode G, foot x = u ∧ foot y = v ∧ (splitGraph G).Adj x y := by
  obtain ⟨x, hx, hx'⟩ := exists_aims h
  obtain ⟨y, hy, hy'⟩ := exists_aims h.symm
  subst hx hy
  exact ⟨x, y, rfl, rfl, h, hx', hy'⟩

private theorem exists_lift_from {x : SplitNode G} {v : Fin m ⊕ Fin n} (h : G.Adj (foot x) v) (hx : Aims x v) :
    ∃ y : SplitNode G, foot y = v ∧ (splitGraph G).Adj x y := by
  obtain ⟨y, hy, hy'⟩ := exists_aims h.symm
  subst hy
  exact ⟨y, rfl, h, hx, hy'⟩

private theorem lift_unique {x y x' y' : SplitNode G} (h : (splitGraph G).Adj x y) (h' : (splitGraph G).Adj x' y')
    (hx : foot x = foot x') (hy : foot y = foot y') : x = x' ∧ y = y' := by
  have h1 := h'.2.1
  have h2 := h'.2.2
  rw [← hy] at h1
  rw [← hx] at h2
  exact ⟨foot_unique hx h.2.1 h1, foot_unique hy h.2.2 h2⟩

/-- The projection to the network. -/
private def footHom : splitGraph G →g G where
  toFun := foot
  map_rel' := fun h => h.1

private theorem edges_map_nodup {x y : SplitNode G} (p : (splitGraph G).Walk x y) (hp : p.IsTrail) :
    (p.map footHom).IsTrail := by
  rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
  refine List.Nodup.map_on ?_ hp.edges_nodup
  intro e he e' he' hee
  have h1 := p.edges_subset_edgeSet he
  have h2 := p.edges_subset_edgeSet he'
  induction e using Sym2.ind with
  | _ a b =>
    induction e' using Sym2.ind with
    | _ a' b' =>
      rw [SimpleGraph.mem_edgeSet] at h1 h2
      simp only [Sym2.map_mk, Sym2.eq_iff] at hee
      rcases hee with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · obtain ⟨rfl, rfl⟩ := lift_unique h1 h2 h3 h4
        rfl
      · obtain ⟨rfl, rfl⟩ := lift_unique h1 h2.symm h3 h4
        exact Sym2.eq_swap

private theorem trail_nil (hG : G.IsAcyclic) {x y : SplitNode G} (p : (splitGraph G).Walk x y) (hp : p.IsTrail)
    (h : foot x = foot y) : x = y := by
  have h1 := (hG.isPath_iff_isTrail _).2 (edges_map_nodup p hp)
  have h2 : (p.map footHom).length = 0 := by
    have key : ∀ {u v : Fin m ⊕ Fin n} (q : G.Walk u v), q.IsPath → u = v → q.length = 0 := by
      intro u v q hq huv
      subst huv
      exact SimpleGraph.Walk.length_eq_zero_iff.2 (SimpleGraph.Walk.isPath_iff_nil.1 hq)
    exact key _ h1 h
  rw [SimpleGraph.Walk.length_map] at h2
  exact SimpleGraph.Walk.eq_of_length_eq_zero h2

/-- The split graph of a tree has no cycle. -/
private theorem splitGraph_isAcyclic (hG : G.IsAcyclic) : (splitGraph G).IsAcyclic := by
  intro x p hp
  have h1 := (hG.isPath_iff_isTrail _).2 (edges_map_nodup p hp.isTrail)
  have h3 := SimpleGraph.Walk.length_eq_zero_iff.2 (SimpleGraph.Walk.isPath_iff_nil.1 h1)
  rw [SimpleGraph.Walk.length_map] at h3
  have := hp.three_le_length
  omega

/-- On one component the projection to the network is injective. -/
private theorem foot_injOn (hG : G.IsAcyclic) {x y : SplitNode G}
    (hc : (splitGraph G).connectedComponentMk x = (splitGraph G).connectedComponentMk y) (h : foot x = foot y) :
    x = y := by
  classical
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact hc).exists_isPath
  exact trail_nil hG p hp.isTrail h

private theorem foot_image_neighborSet (x : SplitNode G) :
    foot '' (splitGraph G).neighborSet x = {v | G.Adj (foot x) v ∧ Aims x v} := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, hy.2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hxy⟩ := exists_lift_from h1 h2
    exact ⟨y, hxy, hy⟩

private theorem foot_injOn_neighborSet (x : SplitNode G) :
    Set.InjOn (foot : SplitNode G → _) ((splitGraph G).neighborSet x) := fun _ hy _ hz h =>
  (lift_unique hy hz rfl h).2

private theorem ncard_neighborSet_split (x : SplitNode G) :
    ((splitGraph G).neighborSet x).ncard = {v | G.Adj (foot x) v ∧ Aims x v}.ncard := by
  rw [← foot_image_neighborSet, (foot_injOn_neighborSet x).ncard_image]

private theorem ncard_neighborSet_inl (a : {a : Fin m × (Fin m ⊕ Fin n) // G.Adj (Sum.inl a.1) a.2}) :
    ((splitGraph G).neighborSet (Sum.inl a)).ncard = 1 := by
  rw [ncard_neighborSet_split, Set.ncard_eq_one]
  refine ⟨a.1.2, ?_⟩
  ext v
  constructor
  · rintro ⟨_, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨a.2, rfl⟩

private theorem ncard_neighborSet_inr (s : Fin n) :
    ((splitGraph G).neighborSet (Sum.inr s)).ncard = (G.neighborSet (Sum.inr s)).ncard := by
  rw [ncard_neighborSet_split]
  congr 1
  ext v
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Number of pairs `(j, v)`. -/
private theorem card_split_left (hG : G.IsTree) (h3 : ∀ s, (G.neighborSet (Sum.inr s)).ncard = 3) :
    Nat.card {a : Fin m × (Fin m ⊕ Fin n) // G.Adj (Sum.inl a.1) a.2} + 3 * n + 2 = 2 * (m + n) := by
  classical
  have h := isTree_sum_ncard hG h3
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  congr 2
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun (j : Fin m) (v : Fin m ⊕ Fin n) => G.Adj (Sum.inl j) v), Nat.card_sigma]
  rfl

end Split

/-! ### The trees over the components of the split graph -/

section Trees

variable {m n : ℕ} {Q : Fin m → Set ℂ} {N : Network m n}

/-- Position of a node of the split graph. -/
private def splitPos (N : Network m n) : SplitNode N.graph → ℂ
  | Sum.inl a => N.att a.1.1 a.1.2
  | Sum.inr s => N.pos s

private theorem splitPos_eq {x : SplitNode N.graph} {v : Fin m ⊕ Fin n} (h : Aims x v) :
    splitPos N x = N.endpt (foot x) v := by
  rcases x with ⟨⟨j, w⟩, hj⟩ | s
  · simp only [Aims] at h
    subst h
    rfl
  · rfl

private theorem splitPos_eq_left {x y : SplitNode N.graph} (h : (splitGraph N.graph).Adj x y) :
    splitPos N x = N.endpt (foot x) (foot y) := splitPos_eq h.2.1

private theorem splitPos_eq_right {x y : SplitNode N.graph} (h : (splitGraph N.graph).Adj x y) :
    splitPos N y = N.endpt (foot y) (foot x) := splitPos_eq h.2.2

/-- The tree `T` is the drawing of the component `c` of the split graph, numbered by `e`. -/
private structure TreeOver (N : Network m n) (c : (splitGraph N.graph).ConnectedComponent) {k : ℕ}
    {S : CircleTerminals k} (T : CircleSteinerTree S) (e : Fin (k + T.nSteiner) → SplitNode N.graph) : Prop where
  inj : Function.Injective e
  range : ∀ x, (splitGraph N.graph).connectedComponentMk x = c ↔ x ∈ Set.range e
  adj : ∀ u v, T.graph.Adj u v ↔ (splitGraph N.graph).Adj (e u) (e v)
  pos : ∀ u, T.pos u = splitPos N (e u)
  left : ∀ i : Fin k, ∃ a, e ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ = Sum.inl a
  right : ∀ j : Fin T.nSteiner, ∃ b, e ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = Sum.inr b
  card : k = T.nSteiner + 2

private theorem exists_treeOver (hm : 1 ≤ m) (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    (c : (splitGraph N.graph).ConnectedComponent) :
    ∃ (k : ℕ) (S : CircleTerminals k) (T : CircleSteinerTree S) (e : Fin (k + T.nSteiner) → SplitNode N.graph),
      TreeOver N c T e := by
  classical
  have hG := hN.isTree.isAcyclic
  have hp1 : ∀ a, ‖splitPos N (Sum.inl a)‖ = 1 := fun a => hQ1 _ _ (hN.admissible.att_mem _ _)
  obtain ⟨k, S, T, e, h1, h2, h3, h4, h5, h6, h7⟩ := exists_component_tree (splitGraph_isAcyclic hG)
    ncard_neighborSet_inl
    (fun s => by rw [ncard_neighborSet_inr]; exact hN.degree_eq_three hm hdisj hQ1 s) (splitPos N)
    (by
      rintro (a | s)
      · exact (hp1 a).le
      · exact hN.admissible.pos_mem s) hp1 c
    (by
      intro a a' ha ha' h
      have hj : a.1.1 = a'.1.1 := by
        by_contra hne
        refine Set.disjoint_left.1 (hdisj hne) (hN.admissible.att_mem a.1.1 a.1.2) ?_
        have h' : N.att a.1.1 a.1.2 = N.att a'.1.1 a'.1.2 := h
        rw [h']
        exact hN.admissible.att_mem _ _
      exact Sum.inl_injective (foot_injOn hG (ha.trans ha'.symm) (congrArg Sum.inl hj)))
  exact ⟨k, S, T, e, h1, h2, h3, h4, h5, h6, h7⟩

private theorem TreeOver.mk_eq {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) (u : Fin (k + T.nSteiner)) :
    (splitGraph N.graph).connectedComponentMk (e u) = c := (h.range _).2 ⟨u, rfl⟩

private theorem TreeOver.foot_inj {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) (hN : N.IsMinimal Q) {u v : Fin (k + T.nSteiner)}
    (huv : foot (e u) = foot (e v)) : u = v :=
  h.inj (foot_injOn hN.isTree.isAcyclic ((h.mk_eq u).trans (h.mk_eq v).symm) huv)

private theorem TreeOver.deg_eq {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) (u : Fin (k + T.nSteiner)) :
    T.deg u = ((splitGraph N.graph).neighborSet (e u)).ncard := by
  classical
  have hg : T.graph = (splitGraph N.graph).comap e := by
    ext a b
    exact h.adj a b
  rw [← comap_component_neighborSet c e h.range, Set.ncard_image_of_injective _ h.inj, ← hg]
  unfold CircleSteinerTree.deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

private theorem TreeOver.isFull {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) (hm : 1 ≤ m) (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) : T.IsFull := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    have h1 := (h.adj u v).1 huv
    have h2 := hN.edgeLen_pos hdisj h1.1
    unfold Network.edgeLen at h2
    rw [h.pos, h.pos, splitPos_eq_left h1, splitPos_eq_right h1]
    exact dist_pos.1 h2
  · intro i
    obtain ⟨a, ha⟩ := h.left i
    rw [h.deg_eq, ha, ncard_neighborSet_inl]
  · intro j
    obtain ⟨b, hb⟩ := h.right j
    intro s
    have hs : e s = Sum.inr b := hb
    have hps : T.pos s = N.pos b := by rw [h.pos, hs]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hps]
      exact hN.norm_pos_lt_one hm hdisj hQ1 b
    · rw [h.deg_eq, hs, ncard_neighborSet_inr]
      exact hN.degree_eq_three hm hdisj hQ1 b
    · rw [← hN.balance hdisj hQ1 b]
      refine Finset.sum_nbij (fun w => foot (e w)) ?_ ?_ ?_ ?_
      · intro w hw
        have hw' := (h.adj s w).1 (Finset.mem_filter.1 hw).2
        rw [hs] at hw'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw'.1⟩
      · intro w _ w' _ hww
        exact h.foot_inj hN hww
      · intro v hv
        have hv' : N.graph.Adj (Sum.inr b) v := (Finset.mem_filter.1 hv).2
        obtain ⟨y, hy, hby⟩ := exists_lift_from (x := (Sum.inr b : SplitNode N.graph)) hv' trivial
        have hyc : (splitGraph N.graph).connectedComponentMk y = c := by
          rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hby, ← hs]
          exact h.mk_eq s
        obtain ⟨w, rfl⟩ := (h.range y).1 hyc
        refine ⟨w, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hy⟩
        rw [h.adj, hs]
        exact hby
      · intro w hw
        have hw' := (h.adj s w).1 (Finset.mem_filter.1 hw).2
        rw [hs] at hw'
        have hpw : T.pos w = N.endpt (foot (e w)) (Sum.inr b) := by
          rw [h.pos]
          exact splitPos_eq_right hw'
        rw [hps, hpw]

private theorem mem_segment_of_param {a b : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • a + t • b ∈ segment ℝ a b :=
  ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩

private theorem TreeOver.isPlanar {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) : T.IsPlanar := by
  constructor
  · intro u v w z huv hwz hne t₁ ht₁ t₂ ht₂ heq
    have h1 := (h.adj u v).1 huv
    have h2 := (h.adj w z).1 hwz
    have hmem : ∀ x, x ∈ ({u, v} : Set (Fin (k + T.nSteiner))) → x ∈ ({w, z} : Set (Fin (k + T.nSteiner))) →
        False := by
      intro x hx hx'
      have : x ∈ ({u, v} : Set (Fin (k + T.nSteiner))) ∩ {w, z} := ⟨hx, hx'⟩
      rw [hne] at this
      exact this
    have hd := hN.edges_disjoint hdisj hQ1 h1.1 h2.1
      (fun hh => hmem u (by simp) (by rw [h.foot_inj hN hh]; simp))
      (fun hh => hmem u (by simp) (by rw [h.foot_inj hN hh]; simp))
      (fun hh => hmem v (by simp) (by rw [h.foot_inj hN hh]; simp))
      (fun hh => hmem v (by simp) (by rw [h.foot_inj hN hh]; simp))
    rw [← splitPos_eq_left h1, ← splitPos_eq_right h1, ← splitPos_eq_left h2, ← splitPos_eq_right h2, ← h.pos,
      ← h.pos, ← h.pos, ← h.pos] at hd
    refine Set.disjoint_left.1 hd (mem_segment_of_param ht₁) ?_
    rw [heq]
    exact mem_segment_of_param ht₂
  · intro u v huv t ht
    have h1 := (h.adj u v).1 huv
    have hne : T.pos u ≠ T.pos v := by
      have h2 := hN.edgeLen_pos hdisj h1.1
      unfold Network.edgeLen at h2
      rw [h.pos, h.pos, splitPos_eq_left h1, splitPos_eq_right h1]
      exact dist_pos.1 h2
    have hu : T.pos u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; exact T.pos_in_disk u
    have hv : T.pos v ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; exact T.pos_in_disk v
    have h3 := strictConvex_closedBall ℝ (0 : ℂ) 1 hu hv hne (by linarith [ht.2] : 0 < 1 - t) ht.1 (by ring)
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h3
    exact h3

private theorem TreeOver.exists_of_mem_carrier {c : (splitGraph N.graph).ConnectedComponent} {k : ℕ}
    {S : CircleTerminals k} {T : CircleSteinerTree S} {e : Fin (k + T.nSteiner) → SplitNode N.graph}
    (h : TreeOver N c T e) {z : ℂ} (hz : z ∈ T.carrier) :
    ∃ x y, (splitGraph N.graph).Adj x y ∧ (splitGraph N.graph).connectedComponentMk x = c ∧
      z ∈ segment ℝ (splitPos N x) (splitPos N y) := by
  obtain ⟨u, v, huv, hz⟩ := hz
  rw [h.pos, h.pos] at hz
  exact ⟨e u, e v, (h.adj u v).1 huv, h.mk_eq u, hz⟩

/-- Edges of different components that meet at a common part meet only on the circle. -/
private theorem norm_eq_one_of_foot_eq (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {x y x' y' : SplitNode N.graph} (h : (splitGraph N.graph).Adj x y) (h' : (splitGraph N.graph).Adj x' y')
    (hne : x ≠ x') (hf : foot x = foot x')
    {z : ℂ} (hz : z ∈ segment ℝ (splitPos N x) (splitPos N y))
    (hz' : z ∈ segment ℝ (splitPos N x') (splitPos N y')) : ‖z‖ = 1 := by
  rw [splitPos_eq_left h, splitPos_eq_right h] at hz
  rw [splitPos_eq_left h', splitPos_eq_right h', ← hf] at hz'
  have h1 := h.1
  have h2 := h'.1
  rw [← hf] at h2
  have hvw : foot y ≠ foot y' := by
    intro hh
    have h3 := h'.2.1
    rw [← hh] at h3
    exact hne (foot_unique hf h.2.1 h3)
  rcases x with a | s
  · exact hN.edges_at_part hdisj hQ1 h1 h2 hvw hz hz'
  · rcases x' with a' | s'
    · simp [foot] at hf
    · simp only [foot, Sum.inr.injEq] at hf
      rw [hf] at hne
      exact absurd rfl hne

/-- Edges of different components meet only on the circle. -/
private theorem norm_eq_one_of_mk_ne (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {x y x' y' : SplitNode N.graph} (h : (splitGraph N.graph).Adj x y) (h' : (splitGraph N.graph).Adj x' y')
    (hne : (splitGraph N.graph).connectedComponentMk x ≠ (splitGraph N.graph).connectedComponentMk x')
    {z : ℂ} (hz : z ∈ segment ℝ (splitPos N x) (splitPos N y))
    (hz' : z ∈ segment ℝ (splitPos N x') (splitPos N y')) : ‖z‖ = 1 := by
  have hxy := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h
  have hxy' := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h'
  have hzs : z ∈ segment ℝ (splitPos N y) (splitPos N x) := by rwa [segment_symm]
  have hzs' : z ∈ segment ℝ (splitPos N y') (splitPos N x') := by rwa [segment_symm]
  by_cases h1 : foot x = foot x'
  · exact norm_eq_one_of_foot_eq hN hdisj hQ1 h h' (fun hh => hne (by rw [hh])) h1 hz hz'
  by_cases h2 : foot x = foot y'
  · exact norm_eq_one_of_foot_eq hN hdisj hQ1 h h'.symm (fun hh => hne (by rw [hxy', hh])) h2 hz hzs'
  by_cases h3 : foot y = foot x'
  · exact norm_eq_one_of_foot_eq hN hdisj hQ1 h.symm h' (fun hh => hne (by rw [hxy, hh])) h3 hzs hz'
  by_cases h4 : foot y = foot y'
  · exact norm_eq_one_of_foot_eq hN hdisj hQ1 h.symm h'.symm (fun hh => hne (by rw [hxy, hxy', hh])) h4 hzs hzs'
  have hd := hN.edges_disjoint hdisj hQ1 h.1 h'.1 h1 h2 h3 h4
  rw [← splitPos_eq_left h, ← splitPos_eq_right h, ← splitPos_eq_left h', ← splitPos_eq_right h'] at hd
  exact absurd hz' (Set.disjoint_left.1 hd hz)

/-- The length of the network as a sum over the split graph. -/
private theorem length_eq_split (N : Network m n) [Fintype (SplitNode N.graph)] :
    open Classical in
    ∑ x : SplitNode N.graph, ∑ y : SplitNode N.graph,
      (if (splitGraph N.graph).Adj x y then dist (splitPos N x) (splitPos N y) else 0) = 2 * N.length := by
  classical
  unfold Network.length
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun q => (foot q.1, foot q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hq
    have h : (splitGraph N.graph).Adj x y := (Finset.mem_filter.1 hq).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩
  · rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' hh
    have h : (splitGraph N.graph).Adj x y := (Finset.mem_filter.1 hq).2
    have h' : (splitGraph N.graph).Adj x' y' := (Finset.mem_filter.1 hq').2
    obtain ⟨h1, h2⟩ := Prod.mk.inj hh
    obtain ⟨rfl, rfl⟩ := lift_unique h h' h1 h2
    rfl
  · rintro ⟨u, v⟩ hq
    have h : N.graph.Adj u v := (Finset.mem_filter.1 hq).2
    obtain ⟨x, y, rfl, rfl, hxy⟩ := exists_lift h
    exact ⟨(x, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩), rfl⟩
  · rintro ⟨x, y⟩ hq
    have h : (splitGraph N.graph).Adj x y := (Finset.mem_filter.1 hq).2
    change dist (splitPos N x) (splitPos N y) = N.edgeLen (foot x) (foot y)
    rw [splitPos_eq_left h, splitPos_eq_right h]
    rfl

end Trees

/-! ### All trees together -/

/-- The incidence graph has one edge for every terminal. -/
private theorem card_incidenceGraph_edges {m r : ℕ} {k : Fin r → ℕ} (owner : (i : Fin r) → Fin (k i) → Fin m)
    (hinj : ∀ i, Function.Injective (owner i)) : Nat.card (incidenceGraph owner).edgeSet = ∑ i, k i := by
  classical
  let f : (Σ i : Fin r, Fin (k i)) → (incidenceGraph owner).edgeSet := fun q =>
    ⟨s(Sum.inl (owner q.1 q.2), Sum.inr q.1), Or.inl ⟨q.1, q.2, rfl, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, ℓ⟩ ⟨i', ℓ'⟩ h
      have h' : s((Sum.inl (owner i ℓ) : Fin m ⊕ Fin r), Sum.inr i) = s(Sum.inl (owner i' ℓ'), Sum.inr i') :=
        congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · obtain rfl := Sum.inr_injective h2
        rw [hinj i (Sum.inl_injective h1)]
      · exact absurd h1 (by simp)
    · rintro ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ a b =>
        rcases hx with ⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩
        · change a = Sum.inl (owner i ℓ) at h1
          change b = Sum.inr i at h2
          subst h1 h2
          exact ⟨⟨i, ℓ⟩, rfl⟩
        · change a = Sum.inr i at h1
          change b = Sum.inl (owner i ℓ) at h2
          subst h1 h2
          exact ⟨⟨i, ℓ⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp

/-- The full trees of a shortest network. -/
theorem IsMinimal.exists_full_trees {m n : ℕ} (hm : 1 ≤ m) {Q : Fin m → Set ℂ} {N : Network m n} (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (terms : (i : Fin r) → CircleTerminals (k i))
      (tree : (i : Fin r) → CircleSteinerTree (terms i)) (owner : (i : Fin r) → Fin (k i) → Fin m),
      (∀ i, 2 ≤ k i) ∧ (∀ i, (tree i).IsFull) ∧ (∀ i, (tree i).IsPlanar) ∧
      (∀ (i : Fin r) (ℓ : Fin (k i)), unitPt ((terms i).angle ℓ) ∈ Q (owner i ℓ)) ∧
      (∀ i, Function.Injective (owner i)) ∧
      (Pairwise fun i₁ i₂ =>
        Disjoint ((tree i₁).carrier ∩ openDisk 1) ((tree i₂).carrier ∩ openDisk 1)) ∧
      (incidenceGraph owner).IsTree ∧ ∑ i, (tree i).length = N.length := by
  classical
  have hG := hN.isTree.isAcyclic
  let C := (splitGraph N.graph).ConnectedComponent
  have : Finite C := Quot.finite _
  have : Fintype C := Fintype.ofFinite C
  let σ : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  choose k terms tree e he using fun i => exists_treeOver hm hN hdisj hQ1 (σ i)
  choose a ha using fun i => (he i).left
  let owner : (i : Fin (Fintype.card C)) → Fin (k i) → Fin m := fun i ℓ => (a i ℓ).1.1
  have hinj : ∀ i, Function.Injective (owner i) := by
    intro i ℓ ℓ' h
    have h1 := (he i).foot_inj hN (u := ⟨ℓ.val, Nat.lt_add_right _ ℓ.isLt⟩)
      (v := ⟨ℓ'.val, Nat.lt_add_right _ ℓ'.isLt⟩) (by
        rw [ha, ha]
        exact congrArg Sum.inl h)
    exact Fin.ext (Fin.mk.inj h1)
  -- all trees together use every node of the split graph once
  let E : (Σ i, Fin (k i + (tree i).nSteiner)) → SplitNode N.graph := fun q => e q.1 q.2
  have hE : Function.Bijective E := by
    constructor
    · rintro ⟨i, u⟩ ⟨i', u'⟩ h
      have h' : e i u = e i' u' := h
      have hi : i = i' := by
        apply σ.injective
        rw [← (he i).mk_eq u, ← (he i').mk_eq u', h']
      subst hi
      rw [(he i).inj h']
    · intro x
      obtain ⟨u, hu⟩ := ((he (σ.symm ((splitGraph N.graph).connectedComponentMk x))).range x).1
        (σ.apply_symm_apply _).symm
      exact ⟨⟨_, u⟩, hu⟩
  -- a terminal of the split graph is a terminal of its tree
  have hterm : ∀ (i : Fin (Fintype.card C)) (b), (splitGraph N.graph).connectedComponentMk (Sum.inl b) = σ i →
      ∃ ℓ, owner i ℓ = b.1.1 := by
    intro i b hb
    obtain ⟨u, hu⟩ := ((he i).range _).1 hb
    by_cases huk : u.val < k i
    · refine ⟨⟨u.val, huk⟩, ?_⟩
      have h1 : e i u = Sum.inl (a i ⟨u.val, huk⟩) := ha i ⟨u.val, huk⟩
      rw [hu] at h1
      change (a i ⟨u.val, huk⟩).1.1 = b.1.1
      rw [← Sum.inl_injective h1]
    · obtain ⟨s, hs⟩ := (he i).right ⟨u.val - k i, by have := u.isLt; omega⟩
      have h1 : (⟨k i + (u.val - k i), by have := u.isLt; omega⟩ : Fin (k i + (tree i).nSteiner)) = u :=
        Fin.ext (by simp only; omega)
      rw [h1, hu] at hs
      cases hs
  have hadj : ∀ i ℓ, (incidenceGraph owner).Adj (Sum.inl (owner i ℓ)) (Sum.inr i) := fun i ℓ =>
    Or.inl ⟨i, ℓ, rfl, rfl⟩
  have hconn : (incidenceGraph owner).Connected := by
    let ind : SplitNode N.graph → Fin (Fintype.card C) := fun x =>
      σ.symm ((splitGraph N.graph).connectedComponentMk x)
    let f : Fin m ⊕ Fin n → Fin m ⊕ Fin (Fintype.card C) :=
      Sum.elim Sum.inl fun s => Sum.inr (ind (Sum.inr s))
    have hf : ∀ x : SplitNode N.graph, (incidenceGraph owner).Reachable (f (foot x)) (Sum.inr (ind x)) := by
      rintro (b | s)
      · obtain ⟨ℓ, hℓ⟩ := hterm (ind (Sum.inl b)) b (σ.apply_symm_apply _).symm
        have h1 := (hadj (ind (Sum.inl b)) ℓ).reachable
        rw [hℓ] at h1
        exact h1
      · exact SimpleGraph.Reachable.refl _
    have hstep : ∀ u v, N.graph.Adj u v → (incidenceGraph owner).Reachable (f u) (f v) := by
      intro u v huv
      obtain ⟨x, y, rfl, rfl, hxy⟩ := exists_lift huv
      have h1 := hf y
      rw [show ind y = ind x from
        congrArg σ.symm (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm] at h1
      exact (hf x).trans h1.symm
    have hreach : ∀ u v, (incidenceGraph owner).Reachable (f u) (f v) := by
      intro u v
      obtain ⟨p⟩ := hN.isTree.connected.preconnected u v
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact (hstep _ _ h).trans ih
    have hsurj : ∀ w, ∃ u, (incidenceGraph owner).Reachable w (f u) := by
      rintro (j | i)
      · exact ⟨Sum.inl j, SimpleGraph.Reachable.refl _⟩
      · exact ⟨Sum.inl (owner i ⟨0, by have := (he i).card; omega⟩), (hadj i _).symm.reachable⟩
    have : Nonempty (Fin m ⊕ Fin (Fintype.card C)) := ⟨Sum.inl ⟨0, hm⟩⟩
    refine ⟨fun w w' => ?_⟩
    obtain ⟨u, hu⟩ := hsurj w
    obtain ⟨u', hu'⟩ := hsurj w'
    exact (hu.trans (hreach u u')).trans hu'.symm
  have hcount : ∑ i, k i + 1 = m + Fintype.card C := by
    have h1 := card_split_left hN.isTree (hN.degree_eq_three hm hdisj hQ1)
    have h2 : ∑ i, (k i + (tree i).nSteiner) =
        Nat.card {a : Fin m × (Fin m ⊕ Fin n) // N.graph.Adj (Sum.inl a.1) a.2} + n := by
      have h3 := Nat.card_congr (Equiv.ofBijective E hE)
      rw [Nat.card_sigma, Nat.card_sum, Nat.card_fin] at h3
      simpa using h3
    have h4 : ∑ i, 2 * k i = ∑ i, (k i + (tree i).nSteiner) + 2 * Fintype.card C := by
      have h5 : ∀ i, 2 * k i = (k i + (tree i).nSteiner) + 2 := fun i => by have := (he i).card; omega
      rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib]
      simp [mul_comm]
    rw [← Finset.mul_sum] at h4
    omega
  refine ⟨Fintype.card C, k, terms, tree, owner, ?_, ?_, ?_, ?_, hinj, ?_, ?_, ?_⟩
  · intro i
    have := (he i).card
    omega
  · exact fun i => (he i).isFull hm hN hdisj hQ1
  · exact fun i => (he i).isPlanar hN hdisj hQ1
  · intro i ℓ
    rw [← (tree i).pos_terminal ℓ, (he i).pos, ha]
    exact hN.admissible.att_mem _ _
  · intro i₁ i₂ hi
    rw [Set.disjoint_left]
    rintro z ⟨hz1, hz⟩ ⟨hz2, _⟩
    obtain ⟨x, y, hxy, hx, hzx⟩ := (he i₁).exists_of_mem_carrier hz1
    obtain ⟨x', y', hxy', hx', hzx'⟩ := (he i₂).exists_of_mem_carrier hz2
    have h1 := norm_eq_one_of_mk_ne hN hdisj hQ1 hxy hxy'
      (by rw [hx, hx']; exact fun hh => hi (σ.injective hh)) hzx hzx'
    have h2 : ‖z‖ < 1 := by
      rw [openDisk, mem_ball_zero_iff] at hz
      exact hz
    linarith
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [card_incidenceGraph_edges owner hinj, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    exact hcount
  · have hlen := length_eq_split N
    have h1 : ∀ i, 2 * (tree i).length = ∑ u, ∑ y : SplitNode N.graph,
        (if (splitGraph N.graph).Adj (e i u) y then dist (splitPos N (e i u)) (splitPos N y) else 0) := by
      intro i
      unfold CircleSteinerTree.length
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Fintype.sum_of_injective (e i) (he i).inj _ _ ?_ ?_
      · intro y hy
        rw [ite_eq_right]
        intro hh
        apply hy
        rw [← (he i).range, ← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hh]
        exact (he i).mk_eq u
      · intro v
        simp only [(he i).adj, (he i).pos]
    have h2 : 2 * ∑ i, (tree i).length = 2 * N.length := by
      rw [← hlen, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Fintype.sum_sigma']
      exact hE.sum_comp fun x => ∑ y : SplitNode N.graph,
        (if (splitGraph N.graph).Adj x y then dist (splitPos N x) (splitPos N y) else 0)
    linarith

/-- With at least two outer parts, every part meets the inner set on the unit circle. -/
private theorem boundary_terminals_nonempty {m : ℕ} (hm : 2 ≤ m)
    {D : Fin m → Set ℂ} (hD : ∀ j, IsCompact (D j))
    (hDc : ∀ j, IsConnected (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hout : ∀ j, ∀ z ∈ D j, 1 ≤ ‖z‖)
    {I : Set ℂ} (hI : IsCompact I)
    (hIsub : ∀ z ∈ I, ‖z‖ ≤ 1)
    (hconn : IsConnected ((⋃ j, D j) ∪ I)) :
    ∀ j, (D j ∩ circleSet 1).Nonempty := by
  classical
  intro j
  let jz : Fin m :=
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let jo : Fin m :=
    ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have hzo : jz ≠ jo := by
    intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ≠ j := by
    by_cases hj : jz = j
    · refine ⟨jo, ?_⟩
      intro h
      exact hzo (hj.trans h.symm)
    · exact ⟨jz, hj⟩
  let U : Fin m → Set ℂ :=
    fun i => if i = j₀ then D i ∪ I else D i
  have hDU : ∀ i, D i ⊆ U i := by
    intro i x hx
    dsimp only [U]
    split_ifs
    · exact Or.inl hx
    · exact hx
  have hUc : ∀ i, IsCompact (U i) := by
    intro i
    dsimp only [U]
    split_ifs
    · exact (hD i).union hI
    · exact hD i
  have hUne : ∀ i, (U i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := (hDc i).nonempty
    exact ⟨x, hDU i hx⟩
  have hUeq : (⋃ i, U i) = (⋃ i, D i) ∪ I := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      by_cases hi : i = j₀
      · have hx' : x ∈ D i ∪ I := by
          simpa [U, hi] using hxi
        rcases hx' with hxD | hxI
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hxD⟩)
        · exact Or.inr hxI
      · have hxD : x ∈ D i := by
          simpa [U, hi] using hxi
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hxD⟩)
    · intro x hx
      rcases hx with hxD | hxI
      · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxD
        exact Set.mem_iUnion.mpr ⟨i, hDU i hxi⟩
      · refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
        simpa [U] using (show x ∈ D j₀ ∪ I from Or.inr hxI)
  have hG : (MPSHorseshoe.Planar.nerveGraph U).Connected := by
    apply MPSHorseshoe.Planar.nerveGraph_connected
      (fun i => (hUc i).isClosed) hUne
    rw [hUeq]
    exact hconn
  by_contra hne
  have hnotI : ∀ z ∈ D j, z ∉ I := by
    intro z hzD hzI
    apply hne
    refine ⟨z, hzD, ?_⟩
    change dist z (0 : ℂ) = (1 : ℝ)
    simpa only [dist_zero_right] using
      (le_antisymm (hIsub z hzI) (hout j z hzD))
  have hisolated :
      ∀ i, ¬(MPSHorseshoe.Planar.nerveGraph U).Adj j i := by
    intro i hi
    rcases hi with ⟨hji, x, hxj, hxi⟩
    have hxDj : x ∈ D j := by
      simpa [U, Ne.symm hj₀] using hxj
    by_cases hi₀ : i = j₀
    · have hx' : x ∈ D i ∪ I := by
        simpa [U, hi₀] using hxi
      rcases hx' with hxDi | hxI
      · exact Set.disjoint_left.mp (hdisj hji) hxDj hxDi
      · exact hnotI x hxDj hxI
    · have hxDi : x ∈ D i := by
        simpa [U, hi₀] using hxi
      exact Set.disjoint_left.mp (hdisj hji) hxDj hxDi
  obtain ⟨p⟩ := hG.preconnected j j₀
  cases p with
  | nil =>
      exact hj₀ rfl
  | cons h p =>
      exact hisolated _ h

/-- Everything together: the inner set `I` can be replaced by full Steiner trees that are not longer. -/
theorem exists_full_forest {m : ℕ} (hm : 1 ≤ m) {D : Fin m → Set ℂ} (hD : ∀ j, IsCompact (D j))
    (hDc : ∀ j, IsConnected (D j)) (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hout : ∀ j, ∀ z ∈ D j, 1 ≤ ‖z‖) {I : Set ℂ} (hI : IsCompact I) (hIsub : ∀ z ∈ I, ‖z‖ ≤ 1)
    (hconn : IsConnected ((⋃ j, D j) ∪ I)) (hfin : H1 I ≠ ⊤) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (terms : (i : Fin r) → CircleTerminals (k i))
      (tree : (i : Fin r) → CircleSteinerTree (terms i)) (owner : (i : Fin r) → Fin (k i) → Fin m),
      (∀ i, 2 ≤ k i) ∧ (∀ i, (tree i).IsFull) ∧ (∀ i, (tree i).IsPlanar) ∧
      (∀ (i : Fin r) (ℓ : Fin (k i)), unitPt ((terms i).angle ℓ) ∈ D (owner i ℓ)) ∧
      (∀ i, Function.Injective (owner i)) ∧
      (Pairwise fun i₁ i₂ =>
        Disjoint ((tree i₁).carrier ∩ openDisk 1) ((tree i₂).carrier ∩ openDisk 1)) ∧
      (incidenceGraph owner).IsTree ∧ ∑ i, (tree i).length ≤ H1Real I := by
  classical
  by_cases hm1 : m = 1
  · subst m
    let k : Fin 0 → ℕ := fun i => Fin.elim0 i
    let terms : (i : Fin 0) → CircleTerminals (k i) :=
      fun i => Fin.elim0 i
    let tree : (i : Fin 0) → CircleSteinerTree (terms i) :=
      fun i => Fin.elim0 i
    let owner : (i : Fin 0) → Fin (k i) → Fin 1 :=
      fun i => Fin.elim0 i
    refine ⟨0, k, terms, tree, owner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i ℓ
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i₁ i₂ _
      exact Fin.elim0 i₁
    · have : Nonempty (Fin 1 ⊕ Fin 0) :=
        ⟨Sum.inl ⟨0, by decide⟩⟩
      have : Subsingleton (Fin 1 ⊕ Fin 0) := ⟨by
        rintro (a | a) (b | b)
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact Fin.elim0 b
        · exact Fin.elim0 a
        · exact Fin.elim0 a⟩
      exact SimpleGraph.IsTree.of_subsingleton
    · simpa using
        (show 0 ≤ H1Real I from ENNReal.toReal_nonneg)
  · have hm2 : 2 ≤ m := by omega
    let Q : Fin m → Set ℂ := fun j => D j ∩ circleSet 1
    have hQcompact : ∀ j, IsCompact (Q j) := by
      intro j
      apply (hD j).inter_right
      have hsphere :
          circleSet 1 = {z : ℂ | ‖z‖ = (1 : ℝ)} := by
        ext z
        simp [circleSet]
      rw [hsphere]
      exact isClosed_eq continuous_norm continuous_const
    have hQne : ∀ j, (Q j).Nonempty := by
      exact boundary_terminals_nonempty hm2 hD hDc hdisj hout hI hIsub hconn
    have hQdisj : Pairwise fun i j => Disjoint (Q i) (Q j) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      exact Set.disjoint_left.mp (hdisj hij) hzi.1 hzj.1
    have hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1 := by
      intro j z hz
      simpa only [circleSet, Metric.mem_sphere, dist_zero_right] using hz.2
    obtain ⟨n, N, hN⟩ := exists_minimal hm2 hQcompact hQne
    obtain ⟨r, k, terms, tree, owner, hk, hfull, hplanar,
      hatt, howner, hsep, htree, hlength⟩ :=
      hN.exists_full_trees hm hQdisj hQ1
    have hbound : N.length ≤ H1Real I := by
      by_contra hle
      have hε : 0 < (N.length - H1Real I) / 2 := by
        linarith
      obtain ⟨n', N', hN', hlength'⟩ :=
        exists_network_le hm2 hD hDc hdisj hout hI hIsub hconn hfin hε
      have hminimal : N.length ≤ N'.length :=
        hN.length_le n' N' hN'
      linarith
    refine ⟨r, k, terms, tree, owner, hk, hfull, hplanar,
      ?_, howner, hsep, htree, ?_⟩
    · intro i ℓ
      exact (hatt i ℓ).1
    · rw [hlength]
      exact hbound

end MPSHorseshoe.Network
end
