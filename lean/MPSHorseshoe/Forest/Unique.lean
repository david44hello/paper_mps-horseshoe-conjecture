/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Forest.Build
public import MPSHorseshoe.Forest.LowerBound

/-!
# The length bound for all covering sets, and no minimizer enters the inner disk

If a covering set of least length contained a point `x₀` of the open inner disk, a small ball around `x₀` could be taken
out. The rest has finitely many components, and a forest of the set with very short chords reconnects them with a few of
these chords. The new set is shorter.
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Planar

/-- Every compact connected covering set has length at least `L_H(R)`. -/
theorem horseshoeLen_le_H1 {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S) :
    ENNReal.ofReal (horseshoeLen R 1) ≤ H1 S := by
  by_cases hfin : H1 S = ⊤
  · rw [hfin]
    exact le_top
  have hR0 : 0 < R := by linarith
  have hS' := Lane2.projClosedDisk_isCompetitor one_pos hR hS
  have hle := Lane2.projClosedDisk_H1_le hR0 S
  have hfin' : H1 (projClosedDisk R '' S) ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have hsub : projClosedDisk R '' S ⊆ closedDisk R := by
    rintro _ ⟨z, -, rfl⟩
    exact mem_closedBall_zero_iff.mpr (norm_projClosedDisk_le hR0 z)
  refine le_trans ?_ hle
  rw [ENNReal.ofReal_le_iff_le_toReal hfin']
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨F, hF, -⟩ := exists_forest hR hS' hsub hfin' hε
  exact (forest_bound hR F).1.trans hF

/-- Sets that are joined by connectors: at most one connector less than sets is needed. -/
theorem exists_few_connectors {ι κ : Type*} [Fintype ι] {Y : ι → Set ℂ} {Z : κ → Set ℂ}
    (hY : ∀ a, IsConnected (Y a)) (hZ : ∀ i, IsConnected (Z i)) {G : SimpleGraph ι} (hG : G.Connected)
    (hadj : ∀ a b, G.Adj a b → (Y a ∩ Y b).Nonempty ∨ ∃ i, (Y a ∩ Z i).Nonempty ∧ (Y b ∩ Z i).Nonempty) :
    ∃ C : Finset κ, C.card + 1 ≤ Fintype.card ι ∧ IsConnected ((⋃ a, Y a) ∪ ⋃ i ∈ C, Z i) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let good : Sym2 ι → κ → Prop := fun e i => ∀ a ∈ e, (Y a ∩ Z i).Nonempty
  let C : Finset κ := T.edgeFinset.biUnion fun e => if h : ∃ i, good e i then {h.choose} else ∅
  have hcard : C.card + 1 ≤ Fintype.card ι := by
    rw [← hT.card_edgeFinset]
    have h := Finset.card_biUnion_le_card_mul T.edgeFinset
      (fun e => if h : ∃ i, good e i then ({h.choose} : Finset κ) else ∅) 1 (by
        intro e _
        split_ifs <;> simp)
    simpa using h
  have hstep : ∀ a b, T.Adj a b → (Y a ∩ Y b).Nonempty ∨
      ∃ i ∈ C, (Y a ∩ Z i).Nonempty ∧ (Y b ∩ Z i).Nonempty := by
    intro a b hab
    rcases hadj a b (hTG hab) with h | ⟨i, hai, hbi⟩
    · exact Or.inl h
    · right
      have hex : ∃ i, good s(a, b) i := by
        refine ⟨i, fun x hx => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hai
        · exact hbi
      refine ⟨hex.choose, Finset.mem_biUnion.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, ?_⟩, ?_, ?_⟩
      · rw [dite_cond_eq_true (eq_true hex)]
        exact Finset.mem_singleton_self _
      · exact hex.choose_spec a (Sym2.mem_mk_left a b)
      · exact hex.choose_spec b (Sym2.mem_mk_right a b)
  have hCmem : ∀ i ∈ C, ∃ a, (Y a ∩ Z i).Nonempty := by
    intro i hi
    obtain ⟨e, -, hie⟩ := Finset.mem_biUnion.mp hi
    split_ifs at hie with hex
    · rw [Finset.mem_singleton] at hie
      subst hie
      induction e with
      | h a b => exact ⟨a, hex.choose_spec a (Sym2.mem_mk_left a b)⟩
    · exact absurd hie (Finset.notMem_empty _)
  refine ⟨C, hcard, ?_⟩
  let s : ι ⊕ C → Set ℂ := Sum.elim Y fun i => Z i
  have hset : (⋃ a, Y a) ∪ ⋃ i ∈ C, Z i = ⋃ x, s x := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Sum.exists, s, Sum.elim_inl, Sum.elim_inr, Subtype.exists, exists_prop]
  have hs : ∀ x, IsConnected (s x) := by
    rintro (a | i)
    · exact hY a
    · exact hZ i
  let r : ι ⊕ C → ι ⊕ C → Prop := fun x y => (s x ∩ s y).Nonempty
  have hrsymm : ∀ x y, r x y → r y x := fun x y h => by
    simp only [r] at h ⊢
    rwa [Set.inter_comm]
  have hsymm : ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hrsymm _ _ hbc) ih
  have hbase : ∀ a b, Relation.ReflTransGen r (Sum.inl a) (Sum.inl b) := by
    have key : ∀ (a b : ι) (_ : T.Walk a b), Relation.ReflTransGen r (Sum.inl a) (Sum.inl b) := by
      intro a b p
      induction p with
      | nil => exact .refl
      | @cons a b c hab p ih =>
          refine Relation.ReflTransGen.trans ?_ ih
          rcases hstep a b hab with h | ⟨i, hi, hai, hbi⟩
          · exact Relation.ReflTransGen.single h
          · have h1 : r (Sum.inl a) (Sum.inr ⟨i, hi⟩) := hai
            have h2 : r (Sum.inr ⟨i, hi⟩) (Sum.inl b) := hrsymm _ _ hbi
            exact (Relation.ReflTransGen.single h1).tail h2
    intro a b
    obtain ⟨p⟩ := hT.connected.preconnected a b
    exact key a b p
  have hto : ∀ x, ∃ a, Relation.ReflTransGen r x (Sum.inl a) := by
    rintro (a | ⟨i, hi⟩)
    · exact ⟨a, .refl⟩
    · obtain ⟨a, ha⟩ := hCmem i hi
      exact ⟨a, Relation.ReflTransGen.single (hrsymm _ _ ha)⟩
  have : Nonempty (ι ⊕ C) := ⟨Sum.inl hG.nonempty.some⟩
  rw [hset]
  refine IsConnected.iUnion_of_reflTransGen hs fun x y => ?_
  obtain ⟨a, ha⟩ := hto x
  obtain ⟨b, hb⟩ := hto y
  exact (ha.trans (hbase a b)).trans (hsymm hb)

/-- A chord with a half-gap below `ψ` is shorter than `2 ψ`. -/
theorem chord_length_lt {k : ℕ} (hk : k = 2) {S : CircleTerminals k} (T : CircleSteinerTree S) (hT : T.IsFull)
    {ψ : ℝ} (ℓ : Fin k) (hℓ : halfGap S ℓ < ψ) : T.length < 2 * ψ := by
  classical
  subst hk
  have hn : T.nSteiner = 0 := Lane2.nSteiner_eq_sub_two T hT
  have hdist : T.length ≤ dist (unitPt (S.angle 0)) (unitPt (S.angle 1)) := by
    rw [length_eq_sum_lt T]
    let v₀ : Fin (2 + T.nSteiner) := ⟨0, by omega⟩
    let v₁ : Fin (2 + T.nSteiner) := ⟨1, by omega⟩
    have hsub : (Finset.univ : Finset (Fin (2 + T.nSteiner) × Fin (2 + T.nSteiner))).filter
        (fun p => p.1 < p.2 ∧ T.graph.Adj p.1 p.2) ⊆ {(v₀, v₁)} := by
      rintro ⟨a, b⟩ hp
      have hab : a < b := (Finset.mem_filter.mp hp).2.1
      have ha := a.isLt
      have hb := b.isLt
      have hab' : a.val < b.val := hab
      rw [Finset.mem_singleton]
      exact Prod.ext (Fin.ext (show a.val = 0 by omega)) (Fin.ext (show b.val = 1 by omega))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => dist_nonneg).trans ?_
    rw [Finset.sum_singleton]
    exact (congrArg₂ dist (T.pos_terminal 0) (T.pos_terminal 1)).le
  have hpos : 0 < halfGap S ℓ := Lane2.halfGap_pos S ℓ
  have hsin : |Real.sin ((S.angle 0 - S.angle 1) / 2)| = |Real.sin (halfGap S ℓ)| := by
    have h0 : halfGap S 0 = (S.angle 1 - S.angle 0) / 2 := by simp [halfGap]
    have h1 : halfGap S 1 = (S.angle 0 + 2 * Real.pi - S.angle 1) / 2 := by simp [halfGap]
    have hcase : ℓ = 0 ∨ ℓ = 1 := by
      have := ℓ.isLt
      by_cases h : ℓ.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by simp; omega))
    rcases hcase with rfl | rfl
    · rw [h0, show (S.angle 0 - S.angle 1) / 2 = -((S.angle 1 - S.angle 0) / 2) by ring, Real.sin_neg, abs_neg]
    · rw [h1, show (S.angle 0 + 2 * Real.pi - S.angle 1) / 2 = (S.angle 0 - S.angle 1) / 2 + Real.pi by ring,
        Real.sin_add_pi, abs_neg]
  have hle : |Real.sin (halfGap S ℓ)| ≤ halfGap S ℓ := by
    rw [abs_le]
    constructor
    · have h1 := Real.sin_le hpos.le
      have h2 := Real.neg_one_le_sin (halfGap S ℓ)
      by_contra hcon
      push Not at hcon
      have h3 := Real.sin_le (x := -(-halfGap S ℓ)) (by linarith)
      have h4 : -halfGap S ℓ ≤ Real.sin (halfGap S ℓ) := by
        rcases le_or_gt (halfGap S ℓ) Real.pi with h | h
        · exact (by linarith : -halfGap S ℓ ≤ 0).trans (Real.sin_nonneg_of_nonneg_of_le_pi hpos.le h)
        · have := Real.pi_gt_three
          linarith
      linarith
    · exact Real.sin_le hpos.le
  rw [Lane2.dist_unitPt_eq, hsin] at hdist
  linarith

/-- A factor close to `1` changes a length only a little. -/
theorem exists_scale {ρ B c : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ a < ρ, ∀ t, a < t → 0 < t → ρ / t * B < B + c := by
  refine ⟨ρ * B / (B + c), ?_, fun t ht ht0 => ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at ht
    rw [div_mul_eq_mul_div, div_lt_iff₀ ht0]
    linarith

/-- A connected set that contains `x₀` and a point outside a ball around it has positive length in the ball. -/
theorem le_H1Real_inter_ball {S : Set ℂ} (hS : IsConnected S) (hfin : H1 S ≠ ⊤) {x₀ p : ℂ} (hx₀ : x₀ ∈ S)
    (hp : p ∈ S) {τ : ℝ} (hτ : 0 < τ) (hpτ : τ ≤ dist p x₀) : τ ≤ H1Real (S ∩ Metric.ball x₀ τ) := by
  let f : ℂ → ℝ := fun z => dist z x₀
  have hf : LipschitzWith 1 f := LipschitzWith.dist_left x₀
  have himg : Set.Ico 0 τ ⊆ f '' (S ∩ Metric.ball x₀ τ) := by
    intro s hs
    have h := hS.isPreconnected.intermediate_value₂ hx₀ hp hf.continuous.continuousOn
      (continuousOn_const (c := s)) (by simpa [f] using hs.1) (hs.2.le.trans hpτ)
    obtain ⟨z, hz, hzs⟩ := h
    have hzs' : dist z x₀ = s := hzs
    exact ⟨z, ⟨hz, Metric.mem_ball.mpr (hzs' ▸ hs.2)⟩, hzs⟩
  have h1 := hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (S ∩ Metric.ball x₀ τ)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, MeasureTheory.hausdorffMeasure_real] at h1
  have h2 := (MeasureTheory.measure_mono himg).trans h1
  rw [Real.volume_Ico, sub_zero] at h2
  have hfin' : H1 (S ∩ Metric.ball x₀ τ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.inter_subset_left)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin').mp h2

/-- The pieces `Y a` that meet an outer part of a forest are joined by the trees of the forest. -/
theorem connected_pieces {R : ℝ} (F : FiniteForest R) {n : ℕ} {Y : Fin n → Set ℂ} (hYc : ∀ a, IsClosed (Y a))
    (hcov : ∀ j, F.extComp j ⊆ ⋃ a, Y a) {Z : Fin F.r → Set ℂ}
    (hZ : ∀ i ℓ, (R - 1) • unitPt ((F.terms i).angle ℓ) ∈ Z i)
    {G : SimpleGraph {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty}}
    (hG : ∀ a b, a ≠ b → ((Y a.1 ∩ Y b.1).Nonempty ∨ ∃ i, (Y a.1 ∩ Z i).Nonempty ∧ (Y b.1 ∩ Z i).Nonempty) →
      G.Adj a b) : G.Connected := by
  classical
  have hreach : ∀ a b, ((Y a.1 ∩ Y b.1).Nonempty ∨ ∃ i, (Y a.1 ∩ Z i).Nonempty ∧ (Y b.1 ∩ Z i).Nonempty) →
      G.Reachable a b := by
    intro a b h
    by_cases hab : a = b
    · rw [hab]
    · exact (hG a b hab h).reachable
  -- all pieces that meet one outer part are joined
  have hpart : ∀ j, ∀ a b : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty}, (Y a.1 ∩ F.extComp j).Nonempty →
      (Y b.1 ∩ F.extComp j).Nonempty → G.Reachable a b := by
    intro j a b ha hb
    let U : {a : Fin n // (Y a ∩ F.extComp j).Nonempty} → Set ℂ := fun a => Y a.1 ∩ F.extComp j
    have hU : (⋃ a, U a) = F.extComp j := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun a => Set.inter_subset_right
      · intro z hz
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcov j hz)
        exact Set.mem_iUnion.mpr ⟨⟨a, z, ha, hz⟩, ha, hz⟩
    have hconn := nerveGraph_connected (U := U) (fun a => (hYc a.1).inter (F.ext_compact j).isClosed)
      (fun a => a.2) (hU.symm ▸ F.ext_connected j)
    have key : ∀ (c d : {a : Fin n // (Y a ∩ F.extComp j).Nonempty}) (_ : (nerveGraph U).Walk c d),
        G.Reachable ⟨c.1, j, c.2⟩ ⟨d.1, j, d.2⟩ := by
      intro c d p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons c d e hcd p ih =>
          refine (hreach _ _ (Or.inl ?_)).trans ih
          obtain ⟨z, hz1, hz2⟩ := hcd.2
          exact ⟨z, hz1.1, hz2.1⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨a.1, ha⟩ ⟨b.1, hb⟩
    exact key _ _ p
  have hpiece : ∀ j, ∀ z ∈ F.extComp j, ∃ a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty},
      z ∈ Y a.1 ∧ (Y a.1 ∩ F.extComp j).Nonempty := by
    intro j z hz
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcov j hz)
    exact ⟨⟨a, j, z, ha, hz⟩, ha, ⟨z, ha, hz⟩⟩
  let M : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} → Fin F.m ⊕ Fin F.r → Prop := fun a x =>
    match x with
    | Sum.inl j => ∀ b : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty},
        (Y b.1 ∩ F.extComp j).Nonempty → G.Reachable a b
    | Sum.inr i => ∀ b : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty},
        (Y b.1 ∩ Z i).Nonempty → G.Reachable a b
  have hMstep : ∀ a x y, (incidenceGraph F.owner).Adj x y → M a x → M a y := by
    rintro a x y (⟨i, ℓ, rfl, rfl⟩ | ⟨i, ℓ, rfl, rfl⟩) hM
    · intro b hb
      obtain ⟨c, hc1, hc2⟩ := hpiece _ _ (F.attached i ℓ)
      exact (hM c hc2).trans (hreach c b (Or.inr ⟨i, ⟨_, hc1, hZ i ℓ⟩, hb⟩))
    · intro b hb
      obtain ⟨c, hc1, hc2⟩ := hpiece _ _ (F.attached i ℓ)
      exact (hM c ⟨_, hc1, hZ i ℓ⟩).trans (hpart _ c b hc2 hb)
  have hMwalk : ∀ a x y (_ : (incidenceGraph F.owner).Walk x y), M a x → M a y := by
    intro a x y p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hM => ih (hMstep a _ _ h hM)
  have hpre : G.Preconnected := by
    intro a b
    obtain ⟨j, hj⟩ := a.2
    obtain ⟨j', hj'⟩ := b.2
    obtain ⟨p⟩ := F.isTree.connected.preconnected (Sum.inl j) (Sum.inl j')
    have hstart : M a (Sum.inl j) := fun b hb => hpart j a b hj hb
    exact hMwalk a _ _ p hstart b hj'
  have hne : Nonempty {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} := by
    have hj : Nonempty (Fin F.m) := by
      obtain ⟨x⟩ := F.isTree.connected.nonempty
      rcases x with j | i
      · exact ⟨j⟩
      · exact ⟨F.owner i ⟨0, by have := F.hk i; omega⟩⟩
    obtain ⟨j⟩ := hj
    obtain ⟨z, hz⟩ := (F.ext_connected j).nonempty
    obtain ⟨a, -, -⟩ := hpiece j z hz
    exact ⟨a⟩
  exact ⟨hpre⟩

set_option maxHeartbeats 800000 in
/-- A covering set of length at most `L_H(R)` in the closed disk does not meet the open inner disk. -/
theorem disjoint_openDisk {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S) (hsub : S ⊆ closedDisk R)
    (hlen : H1 S ≤ ENNReal.ofReal (horseshoeLen R 1)) : Disjoint S (openDisk (R - 1)) := by
  classical
  by_contra hdis
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := Set.not_disjoint_iff.mp hdis
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R - 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith
  have hRpos : 0 < R := by linarith
  have hx₀n : ‖x₀‖ < ρ := by
    rw [hρ]
    simpa [openDisk] using hx₀ρ
  have hfin : H1 S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
  have hLnn : 0 ≤ horseshoeLen R 1 := horseshoeLen_nonneg one_pos hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = H1Real S := ⟨_, rfl⟩
  have hHL : H = horseshoeLen R 1 := by
    rw [hH]
    apply le_antisymm
    · unfold H1Real
      rw [← ENNReal.toReal_ofReal hLnn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
    · exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (horseshoeLen_le_H1 hR hS)
  have hH0 : 0 ≤ H := hHL ▸ hLnn
  -- a small ball around `x₀`
  obtain ⟨τ, ⟨hτ0, hτρ⟩, hslice⟩ := exists_finite_slice hS.1 hfin x₀ (sub_pos.mpr hx₀n)
  obtain ⟨p, hp, hpR⟩ := hS.2.2 (R : ℂ) (by simp [circleSet, abs_of_pos hRpos])
  have hpn : ρ ≤ ‖p‖ := by
    have h1 : ‖(R : ℂ)‖ - ‖p‖ ≤ ‖(R : ℂ) - p‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm, dist_comm, Complex.norm_real, Real.norm_of_nonneg hRpos.le] at h1
    linarith
  have hpτ : τ ≤ dist p x₀ := by
    have h1 : ‖p‖ - ‖x₀‖ ≤ ‖p - x₀‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm] at h1
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = H1Real (S ∩ Metric.ball x₀ τ) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := hΛ ▸ hτ0.trans_le (le_H1Real_inter_ball hS.2.1 hfin hx₀ hp hτ0 hpτ)
  obtain ⟨A, hA⟩ : ∃ A : Set ℂ, A = S \ Metric.ball x₀ τ := ⟨_, rfl⟩
  have hAfin : H1 A ≠ ⊤ := hA ▸ ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.sdiff_subset)
  have hsplit : Λ + H1Real A = H := by
    have e1 : H1 (S ∩ Metric.ball x₀ τ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.inter_subset_left)
    have e2 : H1 (S \ Metric.ball x₀ τ) ≠ ⊤ := hA ▸ hAfin
    rw [hΛ, hA, hH]
    unfold H1Real
    rw [← ENNReal.toReal_add e1 e2]
    congr 1
    exact MeasureTheory.measure_inter_add_sdiff S Metric.isOpen_ball.measurableSet
  have hHA0 : 0 ≤ H1Real A := ENNReal.toReal_nonneg
  -- the components of the rest
  have hAcl : IsClosed A := hA ▸ hS.1.isClosed.sdiff Metric.isOpen_ball
  have hAS : A ⊆ S := hA ▸ Set.sdiff_subset
  have hSA : S \ A = S ∩ Metric.ball x₀ τ := by rw [hA, Set.sdiff_sdiff_right_self]
  have hcl : closure (S \ A) ∩ A ⊆ S ∩ Metric.sphere x₀ τ := by
    rintro z ⟨hz, hzA⟩
    have h1 : z ∈ Metric.closedBall x₀ τ := by
      refine closure_minimal ?_ Metric.isClosed_closedBall hz
      rw [hSA]
      exact Set.inter_subset_right.trans Metric.ball_subset_closedBall
    have h2 : z ∉ Metric.ball x₀ τ := by
      rw [hA] at hzA
      exact hzA.2
    refine ⟨hAS hzA, Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp h1) ?_)⟩
    simpa using h2
  have hne : (S \ A).Nonempty := ⟨x₀, hSA ▸ ⟨hx₀, Metric.mem_ball_self hτ0⟩⟩
  obtain ⟨n, E, -, hEc, hEconn, hEdisj, hEU, -⟩ := exists_pieces hS.1 hS.2.1 hAcl hAS hslice hcl hne
  -- the bound for the chords
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = min (Real.pi / 2) (Λ / (4 * ρ * (n + 1))) := ⟨_, rfl⟩
  have hψ0 : 0 < ψ := by
    rw [hψ]
    exact lt_min (by positivity) (by positivity)
  have hψpi : ψ ≤ Real.pi / 2 := hψ ▸ min_le_left _ _
  have hψΛ : 4 * ρ * (n + 1) * ψ ≤ Λ := by
    have h1 : ψ ≤ Λ / (4 * ρ * (n + 1)) := hψ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη := etaChordOf_pos hψ0 hψpi
  have hG1 := Lane2.G1_pos hR
  -- the radius `t`
  obtain ⟨a₁, ha₁, hs₁⟩ := exists_scale hρ0 hH0 (c := ρ * min (G1 R) (2 / 10000 : ℝ)) (by positivity)
  obtain ⟨a₂, ha₂, hs₂⟩ := exists_scale hρ0 hH0 (c := ρ * etaChordOf ψ) (by positivity)
  obtain ⟨a₃, ha₃, hs₃⟩ := exists_scale hρ0 hHA0 (half_pos hΛ0)
  have hlow : max (‖x₀‖ + τ) (max a₁ (max a₂ a₃)) < ρ :=
    max_lt (by linarith) (max_lt ha₁ (max_lt ha₂ ha₃))
  obtain ⟨t, ⟨htl, htρ⟩, htslice⟩ := exists_finite_slice hS.1 hfin 0 hlow
  obtain ⟨ht1, ht'⟩ := max_lt_iff.mp htl
  obtain ⟨ht2, ht''⟩ := max_lt_iff.mp ht'
  obtain ⟨ht3, ht4⟩ := max_lt_iff.mp ht''
  have ht0 : 0 < t := by linarith [norm_nonneg x₀]
  have hxt : ‖x₀‖ < t := by linarith
  obtain ⟨F, hF1, -, hF3⟩ := exists_forest_of_slice hR hS hsub hfin hx₀ hxt (hρ ▸ htρ) htslice
  rw [← hρ, ← hH] at hF1
  rw [← hρ] at hF3
  obtain ⟨-, hB2, hB3⟩ := forest_bound hR F
  rw [← hHL, ← hρ] at hB2 hB3
  have hall2 : ∀ i, F.k i = 2 := by
    intro i
    by_contra hne2
    have h3 : 3 ≤ F.k i := by have := F.hk i; omega
    have h4 := hB2 ⟨i, h3⟩
    have h5 := hs₁ t ht2 ht0
    linarith
  have hshort : ∀ i, (F.tree i).length < 2 * ψ := by
    intro i
    by_contra hlong
    have hnot : ¬∀ ℓ : Fin (F.k i), ψ ≤ halfGap (F.terms i) ℓ := by
      intro hall
      have h4 := hB3 hall2 ψ hψ0 hψpi ⟨i, hall⟩
      have h5 := hs₂ t ht3 ht0
      linarith
    push Not at hnot
    obtain ⟨ℓ, hℓ⟩ := hnot
    exact hlong (chord_length_lt (hall2 i) (F.tree i) (F.tree_full i) ℓ hℓ)
  -- the pushed components
  have hΦ : Continuous (pushOut ρ t) := (lipschitz_pushOut ht0 htρ.le).continuous
  let Y : Fin n → Set ℂ := fun a => pushOut ρ t '' E a
  have hYc : ∀ a, IsCompact (Y a) := fun a => (hEc a).image hΦ
  have hYconn : ∀ a, IsConnected (Y a) := fun a => (hEconn a).image _ hΦ.continuousOn
  have hcov : ∀ j, F.extComp j ⊆ ⋃ a, Y a := by
    intro j z hz
    obtain ⟨s, ⟨hs, hst⟩, rfl⟩ := hF3 j hz
    have hsA : s ∈ A := by
      rw [hA]
      refine ⟨hs, fun hsb => hst ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hsb
      rw [mem_ball_zero_iff]
      have h1 : ‖s‖ ≤ ‖s - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (s - x₀) x₀
      linarith
    rw [← hEU] at hsA
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hsA
    exact Set.mem_iUnion.mpr ⟨a, s, ha, rfl⟩
  let Z : Fin F.r → Set ℂ := fun i => (fun z : ℂ => (R - 1) • z) '' (F.tree i).carrier
  have hσ : Continuous fun z : ℂ => (R - 1) • z := continuous_const_smul _
  have hZconn : ∀ i, IsConnected (Z i) := fun i =>
    (isConnected_carrier (F.tree i) (F.tree_full i)).image _ hσ.continuousOn
  have hZc : ∀ i, IsCompact (Z i) := fun i => (isCompact_carrier (F.tree i)).image hσ
  have hZH : ∀ i, H1 (Z i) ≤ ENNReal.ofReal (ρ * (2 * ψ)) := by
    intro i
    have h1 : H1 (Z i) = ENNReal.ofReal (R - 1) * H1 (F.tree i).carrier := Planar.H1_smulSet (by linarith) _
    rw [h1, H1_carrier (F.tree i) (F.tree_full i) (F.tree_planar i), ← hρ, ← ENNReal.ofReal_mul hρ0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hshort i).le hρ0.le)
  let G : SimpleGraph {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} :=
    { Adj := fun a b => a ≠ b ∧
        ((Y a.1 ∩ Y b.1).Nonempty ∨ ∃ i, (Y a.1 ∩ Z i).Nonempty ∧ (Y b.1 ∩ Z i).Nonempty)
      symm.symm := fun a b h => ⟨h.1.symm, h.2.imp (fun h => by rwa [Set.inter_comm])
        fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
      loopless.irrefl := fun a h => h.1 rfl }
  have hGconn : G.Connected := connected_pieces F (Z := Z) (fun a => (hYc a).isClosed) hcov
    (fun i ℓ => ⟨_, terminal_mem_carrier (F.tree i) (F.tree_full i) ℓ, rfl⟩) fun a b hab h => ⟨hab, h⟩
  obtain ⟨C, hCcard, hCconn⟩ := exists_few_connectors
    (Y := fun a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} => Y a.1) (fun a => hYconn a.1) hZconn hGconn fun a b h => h.2
  have hcardn : C.card ≤ n := by
    have h1 : Fintype.card {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} ≤ n := by
      simpa using Fintype.card_subtype_le fun a : Fin n => ∃ j, (Y a ∩ F.extComp j).Nonempty
    omega
  -- the new covering set
  obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = (⋃ a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty}, Y a.1) ∪
      ⋃ i ∈ C, Z i := ⟨_, rfl⟩
  have hWcomp : IsCompetitor R 1 W := by
    refine ⟨?_, hW ▸ hCconn, ?_⟩
    · rw [hW]
      exact (isCompact_iUnion fun a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty} => hYc a.1).union (C.isCompact_biUnion fun i _ => hZc i)
    · intro Q hQ
      obtain ⟨q, hq, hqQ⟩ := F.ext_covers Q hQ
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcov j hj)
      exact ⟨q, hW ▸ Or.inl (Set.mem_iUnion.mpr ⟨⟨a, j, q, ha, hj⟩, ha⟩), hqQ⟩
  have hY1 : H1 (⋃ a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty}, Y a.1) ≤
      ENNReal.ofReal (ρ / t * H1Real A) := by
    have h1 : (⋃ a : {a : Fin n // ∃ j, (Y a ∩ F.extComp j).Nonempty}, Y a.1) ⊆ pushOut ρ t '' A := by
      refine Set.iUnion_subset fun a => ?_
      rw [← hEU]
      exact Set.image_mono (Set.subset_iUnion E a.1)
    refine (MeasureTheory.measure_mono h1).trans ((H1_pushOut_le ht0 htρ A).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    unfold H1Real
    rw [ENNReal.ofReal_toReal hAfin]
  have hZ1 : H1 (⋃ i ∈ C, Z i) ≤ ENNReal.ofReal (n * (ρ * (2 * ψ))) := by
    refine (MeasureTheory.measure_biUnion_finset_le C Z).trans ?_
    calc ∑ i ∈ C, H1 (Z i) ≤ ∑ _i ∈ C, ENNReal.ofReal (ρ * (2 * ψ)) := Finset.sum_le_sum fun i _ => hZH i
      _ = C.card * ENNReal.ofReal (ρ * (2 * ψ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * ENNReal.ofReal (ρ * (2 * ψ)) := by gcongr
      _ = ENNReal.ofReal (n * (ρ * (2 * ψ))) := by
          rw [ENNReal.ofReal_mul (p := (n : ℝ)) (q := ρ * (2 * ψ)) (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have hWlen : H1 W ≤ ENNReal.ofReal (ρ / t * H1Real A + n * (ρ * (2 * ψ))) := by
    rw [hW, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add hY1 hZ1)
  have hfinal := (horseshoeLen_le_H1 hR hWcomp).trans hWlen
  rw [← hHL, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  have h7 := hs₃ t ht4 ht0
  have h8 : (n : ℝ) * (ρ * (2 * ψ)) ≤ Λ / 2 := by
    have : 0 ≤ ρ * ψ := by positivity
    nlinarith
  linarith

end MPSHorseshoe.Forest
end
