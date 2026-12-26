/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Network.Local
public import MPSHorseshoe.Network.Edges
public import Mathlib.Analysis.Normed.Affine.Convex

/-!
# The edges of a shortest network do not cross
-/

@[expose] public section

namespace MPSHorseshoe.Network

variable {m n : ℕ} {Q : Fin m → Set ℂ} {N : Network m n}

/-- The normalized direction from `p` towards `q`. -/
private noncomputable def planarDirection (p q : ℂ) : ℂ :=
  (1 / dist q p : ℝ) • (q - p)

private lemma planarDirection_norm {p q : ℂ} (hqp : q ≠ p) :
    ‖planarDirection p q‖ = 1 := by
  have hd : 0 < dist q p := dist_pos.mpr hqp
  unfold planarDirection
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
    ← dist_eq_norm]
  simp [one_div, ne_of_gt hd]

/-- A noninitial point of a segment determines its normalized direction. -/
private lemma planarDirection_of_mem_segment {p q x : ℂ}
    (hx : x ∈ segment ℝ p q) (hxp : x ≠ p) :
    planarDirection p x = planarDirection p q := by
  rcases hx with ⟨a, b, ha, hb, hab, hx⟩
  have hshift : x - p = b • (q - p) := by
    calc
      x - p = (a • p + b • q) - p :=
        congrArg (fun y : ℂ => y - p) hx.symm
      _ = b • (q - p) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
        abel
  have hb0 : b ≠ 0 := by
    intro h
    apply hxp
    apply sub_eq_zero.mp
    simpa [h] using hshift
  have hdist : dist x p = b * dist q p := by
    rw [dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hb, ← dist_eq_norm]
  unfold planarDirection
  rw [hdist, hshift, smul_smul]
  simp [one_div, mul_inv_rev, mul_assoc, hb0]

/-- In a balanced triple, a unit vector cannot coincide with another vector
if the remaining vector also has unit norm. -/
private lemma planar_ne_of_balanced_units {a b c : ℂ}
    (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hbal : a + b + c = 0) :
    a ≠ b := by
  intro hab
  have hsum : a + a + c = 0 := by
    simpa only [← hab] using hbal
  have hc' : c = -(a + a) := by
    linear_combination hsum
  have htwice : a + a = (2 : ℝ) • a := by
    simp only [two_smul]
  have hnorm : ‖c‖ = (2 : ℝ) := by
    rw [hc', norm_neg, htwice, norm_smul, ha]
    norm_num
  linarith

/-- Enumerate a three-element neighbor set starting with two prescribed neighbors. -/
private lemma planar_three_neighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v w : V}
    (hdegree : (G.neighborSet u).ncard = 3)
    (hv : G.Adj u v) (hw : G.Adj u w) (hvw : v ≠ w) :
    open Classical in
    ∃ t, v ≠ t ∧ w ≠ t ∧ G.Adj u t ∧
      Finset.univ.filter (fun y => G.Adj u y) = {v, w, t} := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ :=
    Set.ncard_eq_three.mp hdegree
  have hmem (y : V) : G.Adj u y ↔ y = a ∨ y = b ∨ y = c := by
    change y ∈ G.neighborSet u ↔ y = a ∨ y = b ∨ y = c
    rw [hset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have ha : G.Adj u a := (hmem a).mpr (Or.inl rfl)
  have hb : G.Adj u b := (hmem b).mpr (Or.inr (Or.inl rfl))
  have hc : G.Adj u c := (hmem c).mpr (Or.inr (Or.inr rfl))
  have hv' := (hmem v).mp hv
  have hw' := (hmem w).mp hw
  rcases hv' with hv' | hv' | hv' <;>
    rcases hw' with hw' | hw' | hw' <;>
    subst v <;> subst w
  · exact (hvw rfl).elim
  · refine ⟨c, hac, hbc, hc, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
  · refine ⟨b, hab, hbc.symm, hb, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    tauto
  · refine ⟨c, hbc, hac, hc, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    tauto
  · exact (hvw rfl).elim
  · refine ⟨a, hab.symm, hac.symm, ha, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    tauto
  · refine ⟨b, hbc.symm, hab, hb, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    tauto
  · refine ⟨a, hac.symm, hab.symm, ha, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hmem]
    tauto
  · exact (hvw rfl).elim

/-- A vertex of degree three has a neighbor outside any two prescribed vertices. -/
private lemma planar_neighbor_avoiding_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v w : V}
    (hdegree : (G.neighborSet u).ncard = 3) :
    ∃ t, G.Adj u t ∧ t ≠ v ∧ t ≠ w := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ :=
    Set.ncard_eq_three.mp hdegree
  have ha : G.Adj u a := by
    change a ∈ G.neighborSet u
    rw [hset]
    simp
  have hb : G.Adj u b := by
    change b ∈ G.neighborSet u
    rw [hset]
    simp
  have hc : G.Adj u c := by
    change c ∈ G.neighborSet u
    rw [hset]
    simp
  by_cases hav : a = v
  · by_cases hbw : b = w
    · refine ⟨c, hc, ?_, ?_⟩
      · intro hcv
        exact hac (hav.trans hcv.symm)
      · intro hcw
        exact hbc (hbw.trans hcw.symm)
    · refine ⟨b, hb, ?_, hbw⟩
      intro hbv
      exact hab (hav.trans hbv.symm)
  · by_cases haw : a = w
    · by_cases hbv : b = v
      · refine ⟨c, hc, ?_, ?_⟩
        · intro hcv
          exact hbc (hbv.trans hcv.symm)
        · intro hcw
          exact hac (haw.trans hcw.symm)
      · refine ⟨b, hb, hbv, ?_⟩
        intro hbw
        exact hab (haw.trans hbw.symm)
    · exact ⟨a, ha, hav, haw⟩

/-- Every endpoint of an admissible network lies in the closed unit disk. -/
private lemma planar_endpt_norm_le_one (hN : N.Admissible Q)
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1) (u v : Fin m ⊕ Fin n) :
    ‖N.endpt u v‖ ≤ 1 := by
  cases u with
  | inl j =>
      exact (hQ1 j _ (hN.att_mem j v)).le
  | inr s =>
      exact hN.pos_mem s

/-- A segment between two points of the closed unit disk stays in that disk. -/
private lemma planar_segment_norm_le_one {p q x : ℂ}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hx : x ∈ segment ℝ p q) :
    ‖x‖ ≤ 1 := by
  rcases hx with ⟨a, b, ha, hb, hab, hx⟩
  calc
    ‖x‖ = ‖a • p + b • q‖ := congrArg (fun z : ℂ => ‖z‖) hx.symm
    _ ≤ ‖a • p‖ + ‖b • q‖ := norm_add_le _ _
    _ = a * ‖p‖ + b * ‖q‖ := by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a + b := by
      simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
    _ = 1 := hab

/-- Squared planar distance in real coordinates. -/
private lemma planar_dist_sq (p q : ℂ) :
    dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, pow_two]

/-- The squared-distance identity for an affine combination. -/
private lemma planar_dist_sq_combo (z p q : ℂ) (a b : ℝ)
    (hab : a + b = 1) :
    dist z (a • p + b • q) ^ 2 =
      a * dist z p ^ 2 + b * dist z q ^ 2 -
        a * b * dist p q ^ 2 := by
  rw [show a = 1 - b by linarith]
  simp [planar_dist_sq]
  <;> ring

/-- Before its last point, a nearest-site segment lies strictly in its site's half-plane. -/
private lemma planar_dist_sq_lt_of_mem_segment {p q y x : ℂ}
    (hpq : p ≠ q) (hmem : x ∈ segment ℝ p y) (hxy : x ≠ y)
    (hnear : dist p y ≤ dist q y) :
    dist p x ^ 2 < dist q x ^ 2 := by
  rcases hmem with ⟨a, b, ha, hb, hab, hx⟩
  have hapos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := le_antisymm (le_of_not_gt h) ha
    have hb1 : b = 1 := by linarith
    apply hxy
    simpa [ha0, hb1] using hx.symm
  have hsq : dist p y ^ 2 ≤ dist q y ^ 2 :=
    (sq_le_sq₀ (dist_nonneg : 0 ≤ dist p y)
      (dist_nonneg : 0 ≤ dist q y)).mpr hnear
  have hq := planar_dist_sq_combo q p y a b hab
  have hp := planar_dist_sq_combo p p y a b hab
  rw [hx] at hq hp
  have hdelta :
      dist q x ^ 2 - dist p x ^ 2 =
        a * dist p q ^ 2 + b * (dist q y ^ 2 - dist p y ^ 2) := by
    rw [hq, hp, dist_self, dist_comm q p]
    ring
  have hpos : 0 < a * dist p q ^ 2 :=
    mul_pos hapos (pow_pos (dist_pos.mpr hpq) 2)
  have hnonneg : 0 ≤ b * (dist q y ^ 2 - dist p y ^ 2) :=
    mul_nonneg hb (sub_nonneg.mpr hsq)
  nlinarith only [hdelta, hpos, hnonneg]

/-- A point of the unit circle on a disk segment is an endpoint. -/
private lemma planar_eq_right_of_unit_segment {p q x : ℂ}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hx : ‖x‖ = 1)
    (hmem : x ∈ segment ℝ p q) (hxp : x ≠ p) :
    x = q := by
  by_contra hxq
  rcases hmem with ⟨a, b, ha, hb, hab, hxy⟩
  have hapos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := le_antisymm (le_of_not_gt h) ha
    have hb1 : b = 1 := by linarith
    apply hxq
    simpa [ha0, hb1] using hxy.symm
  have hbpos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := le_antisymm (le_of_not_gt h) hb
    have ha1 : a = 1 := by linarith
    apply hxp
    simpa [hb0, ha1] using hxy.symm
  have hpq : p ≠ q := by
    intro hpq
    apply hxp
    calc
      x = a • p + b • q := hxy.symm
      _ = (a + b) • p := by rw [← hpq, add_smul]
      _ = p := by rw [hab, one_smul]
  have hp2 : 0 ≤ 1 - ‖p‖ ^ 2 := by
    have hs :=
      (sq_le_sq₀ (norm_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)).mpr hp
    nlinarith only [hs]
  have hq2 : 0 ≤ 1 - ‖q‖ ^ 2 := by
    have hs :=
      (sq_le_sq₀ (norm_nonneg q) (by norm_num : (0 : ℝ) ≤ 1)).mpr hq
    nlinarith only [hs]
  have hid := planar_dist_sq_combo (0 : ℂ) p q a b hab
  rw [hxy] at hid
  have hid' :
      (1 : ℝ) = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 -
        a * b * dist p q ^ 2 := by
    simpa [hx] using hid
  have hnonp : 0 ≤ a * (1 - ‖p‖ ^ 2) := mul_nonneg ha hp2
  have hnonq : 0 ≤ b * (1 - ‖q‖ ^ 2) := mul_nonneg hb hq2
  have hpos : 0 < a * b * dist p q ^ 2 :=
    mul_pos (mul_pos hapos hbpos) (pow_pos (dist_pos.mpr hpq) 2)
  nlinarith only [hid', hab, hnonp, hnonq, hpos]

/-- Ordered positive multiples of two displacements give segment membership. -/
private lemma planar_mem_segment_of_smul_eq {p a b : ℂ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r)
    (heq : r • (a - p) = t • (b - p)) :
    a ∈ segment ℝ p b := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hk0 : 0 ≤ t / r := div_nonneg ht hr.le
  have hk1 : t / r ≤ 1 :=
    (div_le_iff₀ hr).mpr (by simpa using htr)
  have hshift : a - p = (t / r) • (b - p) := by
    calc
      a - p = (1 / r : ℝ) • (r • (a - p)) := by
        simp [smul_smul, one_div, hr0]
      _ = (1 / r : ℝ) • (t • (b - p)) :=
        congrArg (fun y : ℂ => (1 / r : ℝ) • y) heq
      _ = (t / r) • (b - p) := by
        rw [smul_smul, show (1 / r : ℝ) * t = t / r by ring]
  refine ⟨1 - t / r, t / r, sub_nonneg.mpr hk1, hk0, by ring, ?_⟩
  calc
    (1 - t / r) • p + (t / r) • b = p + (t / r) • (b - p) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    _ = a := by
      rw [← hshift]
      abel

/-- Two segments sharing a noninitial point have comparable last points. -/
private lemma planar_segments_comparable {p a b x : ℂ}
    (hx1 : x ∈ segment ℝ p a) (hx2 : x ∈ segment ℝ p b)
    (hxp : x ≠ p) :
    a ∈ segment ℝ p b ∨ b ∈ segment ℝ p a := by
  rcases hx1 with ⟨α, β, hα, hβ, hαβ, hx1⟩
  rcases hx2 with ⟨γ, δ, hγ, hδ, hγδ, hx2⟩
  have hβpos : 0 < β := by
    by_contra h
    have hβ0 : β = 0 := le_antisymm (le_of_not_gt h) hβ
    have hα1 : α = 1 := by linarith
    apply hxp
    simpa [hβ0, hα1] using hx1.symm
  have hδpos : 0 < δ := by
    by_contra h
    have hδ0 : δ = 0 := le_antisymm (le_of_not_gt h) hδ
    have hγ1 : γ = 1 := by linarith
    apply hxp
    simpa [hδ0, hγ1] using hx2.symm
  have hshift1 : x - p = β • (a - p) := by
    calc
      x - p = (α • p + β • a) - p :=
        congrArg (fun y : ℂ => y - p) hx1.symm
      _ = β • (a - p) := by
        rw [show α = 1 - β by linarith, sub_smul, one_smul, smul_sub]
        abel
  have hshift2 : x - p = δ • (b - p) := by
    calc
      x - p = (γ • p + δ • b) - p :=
        congrArg (fun y : ℂ => y - p) hx2.symm
      _ = δ • (b - p) := by
        rw [show γ = 1 - δ by linarith, sub_smul, one_smul, smul_sub]
        abel
  rcases le_total δ β with hle | hle
  · exact Or.inl
      (planar_mem_segment_of_smul_eq hβpos hδ hle
        (hshift1.symm.trans hshift2))
  · exact Or.inr
      (planar_mem_segment_of_smul_eq hδpos hβ hle
        (hshift2.symm.trans hshift1))

/-- Deleting a positive-length edge, and possibly other edges, strictly decreases length. -/
private lemma planar_length_lt_of_graph_deletion (M : Network m n)
    {G : SimpleGraph (Fin m ⊕ Fin n)} (hG : G ≤ M.graph)
    {u v : Fin m ⊕ Fin n} (huv : M.graph.Adj u v)
    (hnot : ¬ G.Adj u v) (hpos : 0 < M.edgeLen u v) :
    ({ M with graph := G } : Network m n).length < M.length := by
  classical
  have hterm (a b : Fin m ⊕ Fin n) :
      (if G.Adj a b then M.edgeLen a b else 0) ≤
        (if M.graph.Adj a b then M.edgeLen a b else 0) := by
    by_cases hab : G.Adj a b
    · simp only [hab, hG hab, ite_true, le_refl]
    · simp only [hab, ite_false]
      split_ifs
      · exact edgeLen_nonneg M a b
      · exact le_rfl
  have hsum :
      (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
        if G.Adj a b then M.edgeLen a b else 0) <
      (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
        if M.graph.Adj a b then M.edgeLen a b else 0) := by
    apply Finset.sum_lt_sum
    · intro a ha
      exact Finset.sum_le_sum fun b hb => hterm a b
    · refine ⟨u, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro b hb
        exact hterm u b
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        simpa only [huv, hnot, ite_true, ite_false] using hpos
  change
    (1 / 2 : ℝ) *
        (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
          if G.Adj a b then M.edgeLen a b else 0) <
      (1 / 2 : ℝ) *
        (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
          if M.graph.Adj a b then M.edgeLen a b else 0)
  exact mul_lt_mul_of_pos_left hsum (by norm_num)

/-- Every connected spanning subgraph of an equally short competitor retains its positive edges. -/
private lemma planar_positive_edge_retained (hN : N.IsMinimal Q)
    {n' : ℕ} {M : Network m n'} (hM : M.Admissible Q)
    (hlen : M.length ≤ N.length)
    {G : SimpleGraph (Fin m ⊕ Fin n')} (hG : G ≤ M.graph)
    (hconn : G.Connected)
    {u v : Fin m ⊕ Fin n'} (huv : M.graph.Adj u v)
    (hpos : 0 < M.edgeLen u v) :
    G.Adj u v := by
  by_contra hnot
  let M' : Network m n' := { M with graph := G }
  have hM' : M'.Admissible Q := by
    exact ⟨hconn, hM.pos_mem, hM.att_mem⟩
  have hlt : M'.length < M.length :=
    planar_length_lt_of_graph_deletion M hG huv hnot hpos
  have hshort : M'.length < N.length := lt_of_lt_of_le hlt hlen
  exact (not_lt_of_ge (hN.length_le n' M' hM')) hshort

/-- Each attachment of a minimal network minimizes the length of its own edge. -/
private lemma planar_attachment_le (hN : N.IsMinimal Q)
    {j : Fin m} {v : Fin m ⊕ Fin n}
    (hjv : N.graph.Adj (Sum.inl j) v) {p : ℂ} (hp : p ∈ Q j) :
    dist (N.att j v) (N.endpt v (Sum.inl j)) ≤
      dist p (N.endpt v (Sum.inl j)) := by
  classical
  let N' : Network m n :=
    { N with
      att := fun k y => if k = j ∧ y = v then p else N.att k y }
  have hAdm : N'.Admissible Q := by
    refine ⟨hN.admissible.connected, hN.admissible.pos_mem, ?_⟩
    intro k y
    change (if k = j ∧ y = v then p else N.att k y) ∈ Q k
    by_cases h : k = j ∧ y = v
    · rcases h with ⟨rfl, rfl⟩
      simpa using hp
    · simpa [h] using hN.admissible.att_mem k y
  have hend (a b : Fin m ⊕ Fin n) :
      N'.endpt a b =
        if a = Sum.inl j ∧ b = v then p else N.endpt a b := by
    cases a with
    | inl k => simp [N', Network.endpt]
    | inr s => simp [N', Network.endpt]
  have hvj : v ≠ Sum.inl j := hjv.ne.symm
  have hnew :
      N'.edgeLen (Sum.inl j) v = dist p (N.endpt v (Sum.inl j)) := by
    unfold Network.edgeLen
    rw [hend, hend]
    simp [hvj]
  by_contra hle
  have hstrict : N'.edgeLen (Sum.inl j) v < N.edgeLen (Sum.inl j) v := by
    rw [hnew]
    exact lt_of_not_ge hle
  have hedge (a b : Fin m ⊕ Fin n) :
      N'.edgeLen a b ≤ N.edgeLen a b := by
    by_cases h : a = Sum.inl j ∧ b = v
    · rcases h with ⟨rfl, rfl⟩
      exact hstrict.le
    · by_cases h' : b = Sum.inl j ∧ a = v
      · rcases h' with ⟨hb, ha⟩
        rw [ha, hb, edgeLen_comm N' v (Sum.inl j),
          edgeLen_comm N v (Sum.inl j)]
        exact hstrict.le
      · have heq : N'.edgeLen a b = N.edgeLen a b := by
          unfold Network.edgeLen
          rw [hend, hend]
          simp [h, h']
        exact le_of_eq heq
  have hterm (a b : Fin m ⊕ Fin n) :
      (if N.graph.Adj a b then N'.edgeLen a b else 0) ≤
        (if N.graph.Adj a b then N.edgeLen a b else 0) := by
    split_ifs
    · exact hedge a b
    · exact le_rfl
  have hsum :
      (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
        if N.graph.Adj a b then N'.edgeLen a b else 0) <
      (∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n,
        if N.graph.Adj a b then N.edgeLen a b else 0) := by
    apply Finset.sum_lt_sum
    · intro a ha
      exact Finset.sum_le_sum fun b hb => hterm a b
    · refine ⟨Sum.inl j, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum
      · intro b hb
        exact hterm (Sum.inl j) b
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        simpa only [hjv, ite_true] using hstrict
  have hlength : N'.length < N.length := by
    unfold Network.length
    exact mul_lt_mul_of_pos_left hsum (by norm_num)
  exact (not_lt_of_ge (hN.length_le n N' hAdm)) hlength

/-- If there are two nodes, every node has a neighbor. -/
private lemma planar_exists_adj (hN : N.IsMinimal Q) {a b : Fin m ⊕ Fin n} (hab : a ≠ b) :
    ∃ w, N.graph.Adj a w := by
  obtain ⟨p⟩ := hN.admissible.connected.preconnected a b
  cases p with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

/-- A shortest network with an edge has at least one part: without parts one free point alone is better. -/
private lemma planar_one_le (hN : N.IsMinimal Q) {a b : Fin m ⊕ Fin n} (hab : N.graph.Adj a b) : 1 ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exfalso
    subst h0
    let N' : Network 0 1 := { graph := ⊥, pos := fun _ => 0, att := fun j => j.elim0 }
    haveI : Subsingleton (Fin 0 ⊕ Fin 1) := ⟨fun c d => by
      rcases c with c | c
      · exact c.elim0
      · rcases d with d | d
        · exact d.elim0
        · rw [Subsingleton.elim c d]⟩
    have hA : N'.Admissible Q :=
      { connected := by
          haveI : Nonempty (Fin 0 ⊕ Fin 1) := ⟨Sum.inr 0⟩
          exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
        pos_mem := fun _ => by change ‖(0 : ℂ)‖ ≤ 1; simp
        att_mem := fun j => j.elim0 }
    have hl : N'.length = 0 := by
      unfold Network.length
      simp [N']
    have hle : N'.length ≤ N.length := by
      rw [hl, length_eq_sum_edges]
      exact Finset.sum_nonneg fun e _ => edgeLen'_nonneg N e
    have hn := hN.few_points 1 N' hA hle
    have hsub : a = b := by
      rcases a with a | a
      · exact a.elim0
      · rcases b with b | b
        · exact b.elim0
        · congr 1
          exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    exact hab.ne hsub
  · exact h0

/-- A unit-norm endpoint cannot coincide with an endpoint at a different node. -/
private lemma planar_unit_endpoint_ne (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {u v t r : Fin m ⊕ Fin n} (huv : u ≠ v)
    (hnorm : ‖N.endpt u t‖ = 1) :
    N.endpt u t ≠ N.endpt v r := by
  intro heq
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          have hij : i ≠ j := by
            intro hij
            apply huv
            exact congrArg Sum.inl hij
          have hmem : N.endpt (Sum.inl i) t ∈ Q j := by
            rw [heq]
            exact hN.admissible.att_mem j r
          exact Set.disjoint_left.mp (hdisj hij)
            (hN.admissible.att_mem i t) hmem
      | inr s =>
          have hs : ‖N.pos s‖ = 1 := by
            change ‖N.endpt (Sum.inr s) r‖ = 1
            rw [← heq]
            exact hnorm
          exact (not_lt_of_ge hs.ge) (hN.norm_pos_lt_one_of_has_neighbor hdisj hQ1 s
            (planar_exists_adj hN huv.symm))
  | inr s =>
      exact (not_lt_of_ge hnorm.ge) (hN.norm_pos_lt_one_of_has_neighbor hdisj hQ1 s
        (planar_exists_adj hN huv))

/-- Segments with disjoint node sets cannot intersect on the unit circle. -/
private lemma planar_intersection_norm_lt_one (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {u v w z : Fin m ⊕ Fin n}
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    {x : ℂ}
    (hx1 : x ∈ segment ℝ (N.endpt u v) (N.endpt v u))
    (hx2 : x ∈ segment ℝ (N.endpt w z) (N.endpt z w)) :
    ‖x‖ < 1 := by
  have hxle : ‖x‖ ≤ 1 :=
    planar_segment_norm_le_one
      (planar_endpt_norm_le_one hN.admissible hQ1 u v)
      (planar_endpt_norm_le_one hN.admissible hQ1 v u) hx1
  by_contra hxlt
  have hunit : ‖x‖ = 1 := le_antisymm hxle (le_of_not_gt hxlt)
  have hleft : x = N.endpt u v ∨ x = N.endpt v u := by
    by_cases hxu : x = N.endpt u v
    · exact Or.inl hxu
    · exact Or.inr
        (planar_eq_right_of_unit_segment
          (planar_endpt_norm_le_one hN.admissible hQ1 u v)
          (planar_endpt_norm_le_one hN.admissible hQ1 v u)
          hunit hx1 hxu)
  have hright : x = N.endpt w z ∨ x = N.endpt z w := by
    by_cases hxw : x = N.endpt w z
    · exact Or.inl hxw
    · exact Or.inr
        (planar_eq_right_of_unit_segment
          (planar_endpt_norm_le_one hN.admissible hQ1 w z)
          (planar_endpt_norm_le_one hN.admissible hQ1 z w)
          hunit hx2 hxw)
  have hendpoint (a b c d : Fin m ⊕ Fin n) (hne : a ≠ c)
      (hxa : x = N.endpt a b) (hxc : x = N.endpt c d) : False := by
    have hnorm : ‖N.endpt a b‖ = 1 := by
      rw [← hxa]
      exact hunit
    exact (planar_unit_endpoint_ne hN hdisj hQ1 hne hnorm)
      (hxa.symm.trans hxc)
  rcases hleft with hxu | hxv
  · rcases hright with hxw | hxz
    · exact hendpoint u v w z huw hxu hxw
    · exact hendpoint u v z w huz hxu hxz
  · rcases hright with hxw | hxz
    · exact hendpoint v u w z hvw hxv hxw
    · exact hendpoint v u z w hvz hxv hxz

/-- Distances add at a point of a segment. -/
private lemma planar_segment_dist_add' {p q x : ℂ} (hx : x ∈ segment ℝ p q) : dist p x + dist x q = dist p q :=
  dist_add_dist_of_mem_segment hx

/-- The old nodes among the nodes with one more free point. -/
private def liftNode (a : Fin m ⊕ Fin n) : Fin m ⊕ Fin (n + 1) := Sum.map id Fin.castSucc a

/-- The new free point. -/
private def newNode : Fin m ⊕ Fin (n + 1) := Sum.inr (Fin.last n)

private lemma liftNode_injective : Function.Injective (liftNode : Fin m ⊕ Fin n → Fin m ⊕ Fin (n + 1)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective n⟩

private lemma liftNode_ne_newNode (a : Fin m ⊕ Fin n) : liftNode a ≠ (newNode : Fin m ⊕ Fin (n + 1)) := by
  rcases a with j | s
  · intro h
    cases h
  · intro h
    exact (Fin.castSucc_lt_last s).ne (Sum.inr_injective h)

private lemma eq_liftNode_or_newNode (p : Fin m ⊕ Fin (n + 1)) : (∃ a, p = liftNode a) ∨ p = newNode := by
  rcases p with j | s
  · exact Or.inl ⟨Sum.inl j, rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last s with ⟨t, rfl⟩ | rfl
    · exact Or.inl ⟨Sum.inr t, rfl⟩
    · exact Or.inr rfl

/-- The edges `{u, v}` and `{w, z}` are replaced by four edges to a new free point. -/
private def splitGraph (H : SimpleGraph (Fin m ⊕ Fin n)) (u v w z : Fin m ⊕ Fin n) :
    SimpleGraph (Fin m ⊕ Fin (n + 1)) where
  Adj p q :=
    (∃ a b, H.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(w, z) ∧ p = liftNode a ∧ q = liftNode b) ∨
    (p = newNode ∧ ∃ a, (a = u ∨ a = v ∨ a = w ∨ a = z) ∧ q = liftNode a) ∨
    (q = newNode ∧ ∃ a, (a = u ∨ a = v ∨ a = w ∨ a = z) ∧ p = liftNode a)
  symm.symm := by
    rintro p q (⟨a, b, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨b, a, h1.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap (a := b)], h5, h4⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  loopless.irrefl := by
    rintro p (⟨a, b, h1, _, _, h4, h5⟩ | ⟨h1, a, _, h2⟩ | ⟨h1, a, _, h2⟩)
    · exact h1.ne (liftNode_injective (h4.symm.trans h5))
    · exact liftNode_ne_newNode a (h2.symm.trans h1)
    · exact liftNode_ne_newNode a (h2.symm.trans h1)

open Classical in
/-- The network with the new free point at `x`. -/
private noncomputable def splitNet (N : Network m n) (u v w z : Fin m ⊕ Fin n) (x : ℂ) : Network m (n + 1) where
  graph := splitGraph N.graph u v w z
  pos := Fin.lastCases (motive := fun _ => ℂ) x N.pos
  att j := Sum.elim (fun i => N.att j (Sum.inl i)) (Fin.lastCases (motive := fun _ => ℂ)
    (if Sum.inl j = u then N.att j v else if Sum.inl j = v then N.att j u else
      if Sum.inl j = w then N.att j z else N.att j w) fun s => N.att j (Sum.inr s))

private lemma splitNet_endpt_lift (N : Network m n) (u v w z : Fin m ⊕ Fin n) (x : ℂ) (a b : Fin m ⊕ Fin n) :
    (splitNet N u v w z x).endpt (liftNode a) (liftNode b) = N.endpt a b := by
  rcases a with j | s
  · rcases b with i | t
    · rfl
    · change Fin.lastCases (motive := fun _ => ℂ) _ (fun s => N.att j (Sum.inr s)) (Fin.castSucc t) = N.att j (Sum.inr t)
      rw [Fin.lastCases_castSucc]
  · change Fin.lastCases (motive := fun _ => ℂ) x N.pos (Fin.castSucc s) = N.pos s
    rw [Fin.lastCases_castSucc]

private lemma splitNet_endpt_new (N : Network m n) (u v w z : Fin m ⊕ Fin n) (x : ℂ) (a : Fin m ⊕ Fin n) :
    (splitNet N u v w z x).endpt newNode (liftNode a) = x := by
  change Fin.lastCases (motive := fun _ => ℂ) x N.pos (Fin.last n) = x
  rw [Fin.lastCases_last]

private lemma splitNet_endpt_star (N : Network m n) {u v w z : Fin m ⊕ Fin n} (x : ℂ) (huv : u ≠ v)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    (splitNet N u v w z x).endpt (liftNode u) newNode = N.endpt u v ∧
    (splitNet N u v w z x).endpt (liftNode v) newNode = N.endpt v u ∧
    (splitNet N u v w z x).endpt (liftNode w) newNode = N.endpt w z ∧
    (splitNet N u v w z x).endpt (liftNode z) newNode = N.endpt z w := by
  have hpart : ∀ j : Fin m, (splitNet N u v w z x).endpt (liftNode (Sum.inl j)) newNode =
      (open Classical in if Sum.inl j = u then N.att j v else if Sum.inl j = v then N.att j u else
        if Sum.inl j = w then N.att j z else N.att j w) := by
    intro j
    change Fin.lastCases (motive := fun _ => ℂ) _ (fun s => N.att j (Sum.inr s)) (Fin.last n) = _
    rw [Fin.lastCases_last]
    rfl
  have hfree : ∀ s : Fin n, (splitNet N u v w z x).endpt (liftNode (Sum.inr s)) newNode = N.pos s := by
    intro s
    change Fin.lastCases (motive := fun _ => ℂ) x N.pos (Fin.castSucc s) = N.pos s
    rw [Fin.lastCases_castSucc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases u with j | s
    · rw [hpart]; simp [Network.endpt]
    · rw [hfree]; rfl
  · rcases v with j | s
    · rw [hpart]; simp [Network.endpt, huv.symm]
    · rw [hfree]; rfl
  · rcases w with j | s
    · rw [hpart]; simp [Network.endpt, huw.symm, hvw.symm]
    · rw [hfree]; rfl
  · rcases z with j | s
    · rw [hpart]; simp [Network.endpt, huz.symm, hvz.symm, hwz.symm]
    · rw [hfree]; rfl

/-- The new network is not longer when the new point lies on both edges. -/
private lemma splitNet_length_le (N : Network m n) {u v w z : Fin m ⊕ Fin n} {x : ℂ}
    (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hx1 : dist (N.endpt u v) x + dist x (N.endpt v u) = dist (N.endpt u v) (N.endpt v u))
    (hx2 : dist (N.endpt w z) x + dist x (N.endpt z w) = dist (N.endpt w z) (N.endpt z w)) :
    (splitNet N u v w z x).length ≤ N.length := by
  classical
  set M := splitNet N u v w z x with hM
  obtain ⟨eu, ev, ew, ez⟩ := splitNet_endpt_star N x h1.ne huw huz hvw hvz h2.ne
  rw [length_eq_sum_edges, length_eq_sum_edges]
  set E := (N.graph.edgeFinset.erase s(u, v)).erase s(w, z) with hE
  have hsub : M.graph.edgeFinset ⊆ E.image (Sym2.map liftNode) ∪
      {s(liftNode u, newNode), s(liftNode v, newNode), s(liftNode w, newNode), s(liftNode z, newNode)} := by
    intro e
    refine Sym2.ind (fun p q => ?_) e
    intro he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [Finset.mem_union]
    rcases he with ⟨a, b, h3, h4, h5, rfl, rfl⟩ | ⟨rfl, a, ha, rfl⟩ | ⟨rfl, a, ha, rfl⟩
    · left
      refine Finset.mem_image.2 ⟨s(a, b), ?_, rfl⟩
      rw [hE, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      exact ⟨h5, h4, h3⟩
    · right
      rw [Sym2.eq_swap]
      rcases ha with rfl | rfl | rfl | rfl <;> simp
    · right
      rcases ha with rfl | rfl | rfl | rfl <;> simp
  have hnn : ∀ e, 0 ≤ M.edgeLen' e := edgeLen'_nonneg M
  have h3 : ∑ e ∈ M.graph.edgeFinset, M.edgeLen' e ≤ ∑ e ∈ E.image (Sym2.map liftNode), M.edgeLen' e +
      (M.edgeLen' s(liftNode u, newNode) + (M.edgeLen' s(liftNode v, newNode) +
        (M.edgeLen' s(liftNode w, newNode) + M.edgeLen' s(liftNode z, newNode)))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnn e).trans ?_
    refine (sum_union_le hnn _ _).trans (add_le_add le_rfl ?_)
    refine (sum_insert_le hnn _ _).trans (add_le_add le_rfl ?_)
    refine (sum_insert_le hnn _ _).trans (add_le_add le_rfl ?_)
    refine (sum_insert_le hnn _ _).trans (add_le_add le_rfl ?_)
    rw [Finset.sum_singleton]
  have h4 : ∑ e ∈ E.image (Sym2.map liftNode), M.edgeLen' e = ∑ e ∈ E, N.edgeLen' e := by
    rw [Finset.sum_image fun a _ b _ h => Sym2.map.injective liftNode_injective h]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Sym2.ind (fun a b => ?_) e
    rw [Sym2.map_mk]
    change M.edgeLen (liftNode a) (liftNode b) = N.edgeLen a b
    unfold Network.edgeLen
    rw [hM, splitNet_endpt_lift, splitNet_endpt_lift]
  have hne : s(w, z) ≠ s(u, v) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h5, _⟩ | ⟨h5, _⟩
    · exact huw h5.symm
    · exact hvw h5.symm
  have h5 : ∑ e ∈ N.graph.edgeFinset, N.edgeLen' e = N.edgeLen' s(u, v) + (N.edgeLen' s(w, z) + ∑ e ∈ E, N.edgeLen' e) := by
    rw [← Finset.add_sum_erase _ _ (show s(u, v) ∈ N.graph.edgeFinset from SimpleGraph.mem_edgeFinset.2 h1),
      ← Finset.add_sum_erase _ _ (show s(w, z) ∈ N.graph.edgeFinset.erase s(u, v) from
        Finset.mem_erase.2 ⟨hne, SimpleGraph.mem_edgeFinset.2 h2⟩)]
  have h6 : ∀ a, M.edgeLen' s(liftNode a, newNode) = dist (M.endpt (liftNode a) newNode) x := by
    intro a
    change M.edgeLen _ _ = _
    unfold Network.edgeLen
    rw [hM, splitNet_endpt_new]
  rw [h4, h6, h6, h6, h6, hM, eu, ev, ew, ez] at h3
  rw [h5]
  have h7 : N.edgeLen' s(u, v) = dist (N.endpt u v) (N.endpt v u) := rfl
  have h8 : N.edgeLen' s(w, z) = dist (N.endpt w z) (N.endpt z w) := rfl
  rw [h7, h8, ← hx1, ← hx2, dist_comm x, dist_comm x]
  linarith

/-- A graph in which the ends of all old edges stay joined, and the new point is joined to an old one, is connected. -/
private lemma split_connected {H : SimpleGraph (Fin m ⊕ Fin n)} (hH : H.Connected)
    {G : SimpleGraph (Fin m ⊕ Fin (n + 1))} (h : ∀ a b, H.Adj a b → G.Reachable (liftNode a) (liftNode b))
    {u : Fin m ⊕ Fin n} (hc : G.Reachable newNode (liftNode u)) : G.Connected := by
  have hold : ∀ a, G.Reachable (liftNode a) (liftNode u) := by
    intro a
    obtain ⟨p⟩ := hH.preconnected a u
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (h _ _ hadj).trans (ih hc)
  have hall : ∀ p, G.Reachable p (liftNode u) := by
    intro p
    rcases eq_liftNode_or_newNode p with ⟨a, rfl⟩ | rfl
    · exact hold a
    · exact hc
  haveI : Nonempty (Fin m ⊕ Fin (n + 1)) := ⟨newNode⟩
  exact ⟨fun p q => (hall p).trans (hall q).symm⟩

/-- Reachability without the two edges carries over to a graph that contains the other old edges. -/
private lemma split_reachable {H H' : SimpleGraph (Fin m ⊕ Fin n)} {G : SimpleGraph (Fin m ⊕ Fin (n + 1))}
    (h : ∀ a b, H'.Adj a b → G.Adj (liftNode a) (liftNode b)) {a b : Fin m ⊕ Fin n} (hr : H'.Reachable a b) :
    G.Reachable (liftNode a) (liftNode b) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).reachable.trans ih

/-- Without two edges, one end of the first is still joined to one end of the second. -/
private lemma split_exists_reachable {H : SimpleGraph (Fin m ⊕ Fin n)} (hH : H.Connected) (u v w z : Fin m ⊕ Fin n) :
    ∃ a b, (a = u ∨ a = v) ∧ (b = w ∨ b = z) ∧ (H.deleteEdges {s(u, v), s(w, z)}).Reachable a b := by
  by_contra hcon
  push Not at hcon
  set H' := H.deleteEdges {s(u, v), s(w, z)} with hH'
  have hclosed : ∀ a b, H.Adj a b → (H'.Reachable u a ∨ H'.Reachable v a) → (H'.Reachable u b ∨ H'.Reachable v b) := by
    intro a b hab ha
    by_cases h1 : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl _)
      · exact Or.inl (SimpleGraph.Reachable.refl _)
    · by_cases h2 : s(a, b) = s(w, z)
      · exfalso
        have ha' : a = w ∨ a = z := by
          rcases Sym2.eq_iff.1 h2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr h
        rcases ha with ha | ha
        · exact hcon u a (Or.inl rfl) ha' ha
        · exact hcon v a (Or.inr rfl) ha' ha
      · have hadj : H'.Adj a b := by
          rw [hH', SimpleGraph.deleteEdges_adj]
          refine ⟨hab, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨h1, h2⟩
        exact ha.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable)
  have hw : H'.Reachable u w ∨ H'.Reachable v w := by
    obtain ⟨p⟩ := hH.preconnected u w
    have haux : ∀ a b, H.Walk a b → (H'.Reachable u a ∨ H'.Reachable v a) → (H'.Reachable u b ∨ H'.Reachable v b) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun h => ih (hclosed _ _ hadj h)
    exact haux u w p (Or.inl (SimpleGraph.Reachable.refl _))
  rcases hw with hw | hw
  · exact hcon u w (Or.inl rfl) (Or.inl rfl) hw
  · exact hcon v w (Or.inr rfl) (Or.inl rfl) hw

/-- First case: the edge from the new point to `v` has positive length and can be left out. -/
private lemma split_case_edge (hAdm : N.Admissible Q) {u v w z : Fin m ⊕ Fin n}
    (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hr : (N.graph.deleteEdges {s(u, v), s(w, z)}).Reachable v w) (x : ℂ) :
    ((splitNet N u v w z x).graph.deleteEdges {s(newNode, liftNode v)}).Connected := by
  set G := (splitNet N u v w z x).graph.deleteEdges {s(newNode, liftNode v)} with hG
  have hold : ∀ a b, N.graph.Adj a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(w, z) → G.Adj (liftNode a) (liftNode b) := by
    intro a b hab h3 h4
    rw [hG, SimpleGraph.deleteEdges_adj]
    refine ⟨Or.inl ⟨a, b, hab, h3, h4, rfl, rfl⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h5, _⟩ | ⟨_, h5⟩
    · exact liftNode_ne_newNode a h5
    · exact liftNode_ne_newNode b h5
  have hstar : ∀ a, (a = u ∨ a = v ∨ a = w ∨ a = z) → a ≠ v → G.Adj newNode (liftNode a) := by
    intro a ha hav
    rw [hG, SimpleGraph.deleteEdges_adj]
    refine ⟨Or.inr (Or.inl ⟨rfl, a, ha, rfl⟩), ?_⟩
    rw [Set.mem_singleton_iff]
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, h5⟩ | ⟨h5, _⟩
    · exact hav (liftNode_injective h5)
    · exact liftNode_ne_newNode v h5.symm
  have hu := hstar u (Or.inl rfl) h1.ne
  have hw := hstar w (Or.inr (Or.inr (Or.inl rfl))) hvw.symm
  have hz := hstar z (Or.inr (Or.inr (Or.inr rfl))) hvz.symm
  have hr' : G.Reachable (liftNode v) (liftNode w) :=
    split_reachable (H := N.graph) (fun a b hab => by
      rw [SimpleGraph.deleteEdges_adj] at hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hab
      exact hold a b hab.1 hab.2.1 hab.2.2) hr
  have huv' : G.Reachable (liftNode u) (liftNode v) := hu.symm.reachable.trans (hw.reachable.trans hr'.symm)
  have hwz' : G.Reachable (liftNode w) (liftNode z) := hw.symm.reachable.trans hz.reachable
  refine split_connected hAdm.connected (fun a b hab => ?_) hu.reachable
  by_cases h3 : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv'
    · exact huv'.symm
  · by_cases h4 : s(a, b) = s(w, z)
    · rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwz'
      · exact hwz'.symm
    · exact (hold a b hab h3 h4).reachable

/-- Second case: an old edge at `v` on the way from `v` to `w` can be left out. -/
private lemma split_case_path (hAdm : N.Admissible Q) {u v w z : Fin m ⊕ Fin n} (hvw : v ≠ w)
    (hr : (N.graph.deleteEdges {s(u, v), s(w, z)}).Reachable v w) (x : ℂ) :
    ∃ v', N.graph.Adj v v' ∧ (splitNet N u v w z x).graph.Adj (liftNode v) (liftNode v') ∧
      ((splitNet N u v w z x).graph.deleteEdges {s(liftNode v, liftNode v')}).Connected := by
  classical
  set H' := N.graph.deleteEdges {s(u, v), s(w, z)} with hH'
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ v' _ hadj q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hq : s(v, v') ∉ q.edges := fun h => hp.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges q h)
    have hr' : (H'.deleteEdges {s(v, v')}).Reachable v' w := ⟨q.toDeleteEdge _ hq⟩
    have hadj' := hadj
    rw [hH', SimpleGraph.deleteEdges_adj] at hadj'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hadj'
    refine ⟨v', hadj'.1, Or.inl ⟨v, v', hadj'.1, hadj'.2.1, hadj'.2.2, rfl, rfl⟩, ?_⟩
    set G := (splitNet N u v w z x).graph.deleteEdges {s(liftNode v, liftNode v')} with hG
    have hold : ∀ a b, N.graph.Adj a b → s(a, b) ≠ s(u, v) → s(a, b) ≠ s(w, z) → s(a, b) ≠ s(v, v') →
        G.Adj (liftNode a) (liftNode b) := by
      intro a b hab h3 h4 h5
      rw [hG, SimpleGraph.deleteEdges_adj]
      refine ⟨Or.inl ⟨a, b, hab, h3, h4, rfl, rfl⟩, ?_⟩
      rw [Set.mem_singleton_iff]
      intro h
      exact h5 (Sym2.map.injective liftNode_injective h)
    have hstar : ∀ a, (a = u ∨ a = v ∨ a = w ∨ a = z) → G.Adj newNode (liftNode a) := by
      intro a ha
      rw [hG, SimpleGraph.deleteEdges_adj]
      refine ⟨Or.inr (Or.inl ⟨rfl, a, ha, rfl⟩), ?_⟩
      rw [Set.mem_singleton_iff]
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h5, _⟩ | ⟨h5, _⟩
      · exact liftNode_ne_newNode v h5.symm
      · exact liftNode_ne_newNode v' h5.symm
    have hu := (hstar u (Or.inl rfl)).reachable
    have hv := (hstar v (Or.inr (Or.inl rfl))).reachable
    have hw := (hstar w (Or.inr (Or.inr (Or.inl rfl)))).reachable
    have hz := (hstar z (Or.inr (Or.inr (Or.inr rfl)))).reachable
    have hr2 : G.Reachable (liftNode v') (liftNode w) :=
      split_reachable (H := N.graph) (fun a b hab => by
        rw [SimpleGraph.deleteEdges_adj, hH', SimpleGraph.deleteEdges_adj] at hab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hab
        exact hold a b hab.1.1 hab.1.2.1 hab.1.2.2 hab.2) hr'
    have h6 : G.Reachable (liftNode v) (liftNode v') := hv.symm.trans (hw.trans hr2.symm)
    refine split_connected hAdm.connected (fun a b hab => ?_) hu
    by_cases h3 : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu.symm.trans hv
      · exact hv.symm.trans hu
    · by_cases h4 : s(a, b) = s(w, z)
      · rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw.symm.trans hz
        · exact hz.symm.trans hw
      · by_cases h5 : s(a, b) = s(v, v')
        · rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h6
          · exact h6.symm
        · exact (hold a b hab h3 h4 h5).reachable

private lemma splitNet_admissible (hAdm : N.Admissible Q) {u v w z : Fin m ⊕ Fin n} {x : ℂ} (hx : ‖x‖ < 1)
    (hc : (splitNet N u v w z x).graph.Connected) : (splitNet N u v w z x).Admissible Q := by
  classical
  refine ⟨hc, fun s => ?_, fun j a => ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last s with ⟨t, rfl⟩ | rfl
    · change ‖Fin.lastCases (motive := fun _ => ℂ) x N.pos (Fin.castSucc t)‖ ≤ 1
      rw [Fin.lastCases_castSucc]
      exact hAdm.pos_mem t
    · change ‖Fin.lastCases (motive := fun _ => ℂ) x N.pos (Fin.last n)‖ ≤ 1
      rw [Fin.lastCases_last]
      exact hx.le
  · rcases a with i | s
    · exact hAdm.att_mem j _
    · rcases Fin.eq_castSucc_or_eq_last s with ⟨t, rfl⟩ | rfl
      · change Fin.lastCases (motive := fun _ => ℂ) _ (fun s => N.att j (Sum.inr s)) (Fin.castSucc t) ∈ Q j
        rw [Fin.lastCases_castSucc]
        exact hAdm.att_mem j _
      · change Fin.lastCases (motive := fun _ => ℂ) _ (fun s => N.att j (Sum.inr s)) (Fin.last n) ∈ Q j
        rw [Fin.lastCases_last]
        split_ifs <;> exact hAdm.att_mem j _

/-- The statement for a naming in which `v` and `w` stay joined, when `v` does not end at the crossing point. -/
private lemma split_competitor_edge (hAdm : N.Admissible Q) {u v w z : Fin m ⊕ Fin n}
    (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) {x : ℂ}
    (hx1 : dist (N.endpt u v) x + dist x (N.endpt v u) = dist (N.endpt u v) (N.endpt v u))
    (hx2 : dist (N.endpt w z) x + dist x (N.endpt z w) = dist (N.endpt w z) (N.endpt z w)) (hx : ‖x‖ < 1)
    (hr : (N.graph.deleteEdges {s(u, v), s(w, z)}).Reachable v w) (hne : N.endpt v u ≠ x) :
    ∃ (M : Network m (n + 1)) (G : SimpleGraph (Fin m ⊕ Fin (n + 1))),
      M.Admissible Q ∧ M.length ≤ N.length ∧ G ≤ M.graph ∧ G.Connected ∧
        ∃ a b, M.graph.Adj a b ∧ ¬ G.Adj a b ∧ 0 < M.edgeLen a b := by
  have hc := split_case_edge hAdm h1 h2 hvw hvz hr x
  have hle := SimpleGraph.deleteEdges_le (G := (splitNet N u v w z x).graph) {s(newNode, liftNode v)}
  refine ⟨splitNet N u v w z x, _, splitNet_admissible hAdm hx (hc.mono hle),
    splitNet_length_le N h1 h2 huw huz hvw hvz hx1 hx2, hle, hc, newNode, liftNode v,
    Or.inr (Or.inl ⟨rfl, v, Or.inr (Or.inl rfl), rfl⟩), ?_, ?_⟩
  · rw [SimpleGraph.deleteEdges_adj]
    exact fun h => h.2 rfl
  · unfold Network.edgeLen
    rw [splitNet_endpt_new, (splitNet_endpt_star N x h1.ne huw huz hvw hvz h2.ne).2.1]
    exact dist_pos.2 hne.symm

private lemma split_competitor_named (hAdm : N.Admissible Q)
    (hpos : ∀ a b, N.graph.Adj a b → 0 < N.edgeLen a b) {u v w z : Fin m ⊕ Fin n}
    (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) {x : ℂ}
    (hx1 : dist (N.endpt u v) x + dist x (N.endpt v u) = dist (N.endpt u v) (N.endpt v u))
    (hx2 : dist (N.endpt w z) x + dist x (N.endpt z w) = dist (N.endpt w z) (N.endpt z w)) (hx : ‖x‖ < 1)
    (hr : (N.graph.deleteEdges {s(u, v), s(w, z)}).Reachable v w) :
    ∃ (M : Network m (n + 1)) (G : SimpleGraph (Fin m ⊕ Fin (n + 1))),
      M.Admissible Q ∧ M.length ≤ N.length ∧ G ≤ M.graph ∧ G.Connected ∧
        ∃ a b, M.graph.Adj a b ∧ ¬ G.Adj a b ∧ 0 < M.edgeLen a b := by
  by_cases hv : N.endpt v u = x
  · obtain ⟨v', h3, h4, hc⟩ := split_case_path hAdm hvw hr x
    have hle := SimpleGraph.deleteEdges_le (G := (splitNet N u v w z x).graph) {s(liftNode v, liftNode v')}
    refine ⟨splitNet N u v w z x, _, splitNet_admissible hAdm hx (hc.mono hle),
      splitNet_length_le N h1 h2 huw huz hvw hvz hx1 hx2, hle, hc, liftNode v, liftNode v', h4, ?_, ?_⟩
    · rw [SimpleGraph.deleteEdges_adj]
      exact fun h => h.2 rfl
    · unfold Network.edgeLen
      rw [splitNet_endpt_lift, splitNet_endpt_lift]
      exact hpos v v' h3
  · exact split_competitor_edge hAdm h1 h2 huw huz hvw hvz hx1 hx2 hx hr hv

/-- Splitting two crossing edges at a new free point permits deletion of a positive edge. -/
private lemma planar_split_crossing_competitor
    (hAdm : N.Admissible Q)
    (hpos : ∀ a b, N.graph.Adj a b → 0 < N.edgeLen a b)
    {u v w z : Fin m ⊕ Fin n}
    (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    {x : ℂ}
    (hx1 : x ∈ segment ℝ (N.endpt u v) (N.endpt v u))
    (hx2 : x ∈ segment ℝ (N.endpt w z) (N.endpt z w))
    (hx : ‖x‖ < 1) :
    ∃ (M : Network m (n + 1))
      (G : SimpleGraph (Fin m ⊕ Fin (n + 1))),
      M.Admissible Q ∧ M.length ≤ N.length ∧
        G ≤ M.graph ∧ G.Connected ∧
          ∃ a b, M.graph.Adj a b ∧ ¬ G.Adj a b ∧
            0 < M.edgeLen a b := by
  have hd1 := planar_segment_dist_add' hx1
  have hd2 := planar_segment_dist_add' hx2
  have hd1' : dist (N.endpt v u) x + dist x (N.endpt u v) = dist (N.endpt v u) (N.endpt u v) := by
    rw [dist_comm (N.endpt v u) x, dist_comm x (N.endpt u v), add_comm, hd1, dist_comm]
  have hd2' : dist (N.endpt z w) x + dist x (N.endpt w z) = dist (N.endpt z w) (N.endpt w z) := by
    rw [dist_comm (N.endpt z w) x, dist_comm x (N.endpt w z), add_comm, hd2, dist_comm]
  obtain ⟨a, b, ha, hb, hr⟩ := split_exists_reachable hAdm.connected u v w z
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact split_competitor_named hAdm hpos h1.symm h2 hvw hvz huw huz hd1' hd2 hx
      (by rwa [Sym2.eq_swap (a := v)])
  · exact split_competitor_named hAdm hpos h1.symm h2.symm hvz hvw huz huw hd1' hd2' hx
      (by rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := b)])
  · exact split_competitor_named hAdm hpos h1 h2 huw huz hvw hvz hd1 hd2 hx hr
  · exact split_competitor_named hAdm hpos h1 h2.symm huz huw hvz hvw hd1 hd2' hx
      (by rwa [Sym2.eq_swap (a := b)])

/-- Two edges without a common node are disjoint. -/
theorem IsMinimal.edges_disjoint (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {u v w z : Fin m ⊕ Fin n} (h1 : N.graph.Adj u v) (h2 : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) :
    Disjoint (segment ℝ (N.endpt u v) (N.endpt v u)) (segment ℝ (N.endpt w z) (N.endpt z w)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxlt : ‖x‖ < 1 :=
    planar_intersection_norm_lt_one hN hdisj hQ1 huw huz hvw hvz hx1 hx2
  obtain ⟨M, G, hM, hlen, hG, hconn, a, b, hab, hmissing, hpositive⟩ :=
    planar_split_crossing_competitor hN.admissible
      (fun a b hab => hN.edgeLen_pos hdisj hab)
      h1 h2 huw huz hvw hvz hx1 hx2 hxlt
  exact hmissing
    (planar_positive_edge_retained hN hM hlen hG hconn hab hpositive)

/-- A free point cannot lie on an edge whose two nodes are different from it. -/
private lemma planar_free_point_not_mem_edge (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {s : Fin n} {u v : Fin m ⊕ Fin n} (h : N.graph.Adj u v)
    (hsu : Sum.inr s ≠ u) (hsv : Sum.inr s ≠ v) :
    N.pos s ∉ segment ℝ (N.endpt u v) (N.endpt v u) := by
  obtain ⟨t, ht, htu, htv⟩ :=
    planar_neighbor_avoiding_two (u := Sum.inr s) (v := u) (w := v)
      N.graph (hN.degree_eq_three (planar_one_le hN h) hdisj hQ1 s)
  have hd := hN.edges_disjoint hdisj hQ1 ht h hsu hsv htu htv
  intro hx
  have hs :
      N.pos s ∈ segment ℝ (N.endpt (Sum.inr s) t)
        (N.endpt t (Sum.inr s)) := by
    change N.pos s ∈ segment ℝ (N.pos s) (N.endpt t (Sum.inr s))
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
  exact Set.disjoint_left.mp hd hs hx

/-- An endpoint inside the open disk cannot lie on an edge avoiding its node. -/
private lemma planar_endpoint_not_mem_of_norm_lt_one (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {u t w z : Fin m ⊕ Fin n} (hwz : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hsmall : ‖N.endpt u t‖ < 1) :
    N.endpt u t ∉ segment ℝ (N.endpt w z) (N.endpt z w) := by
  cases u with
  | inl i =>
      have hi : ‖N.endpt (Sum.inl i) t‖ = 1 :=
        hQ1 i _ (hN.admissible.att_mem i t)
      exact (not_lt_of_ge hi.ge hsmall).elim
  | inr s =>
      exact planar_free_point_not_mem_edge hN hdisj hQ1 hwz huw huz

/-- No endpoint lies on an edge avoiding its node, including on the unit circle. -/
private lemma planar_endpoint_not_mem_edge (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {u t w z : Fin m ⊕ Fin n} (hwz : N.graph.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) :
    N.endpt u t ∉ segment ℝ (N.endpt w z) (N.endpt z w) := by
  intro hx
  by_cases hsmall : ‖N.endpt u t‖ < 1
  · exact planar_endpoint_not_mem_of_norm_lt_one
      hN hdisj hQ1 hwz huw huz hsmall hx
  · have hunit : ‖N.endpt u t‖ = 1 :=
      le_antisymm (planar_endpt_norm_le_one hN.admissible hQ1 u t)
        (le_of_not_gt hsmall)
    have hne : N.endpt u t ≠ N.endpt w z :=
      planar_unit_endpoint_ne hN hdisj hQ1 huw hunit
    have heq : N.endpt u t = N.endpt z w :=
      planar_eq_right_of_unit_segment
        (planar_endpt_norm_le_one hN.admissible hQ1 w z)
        (planar_endpt_norm_le_one hN.admissible hQ1 z w)
        hunit hx hne
    exact (planar_unit_endpoint_ne hN hdisj hQ1 huz hunit) heq

/-- Two different edges at the same part meet at most on the circle. -/
theorem IsMinimal.edges_at_part (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {j : Fin m} {v w : Fin m ⊕ Fin n} (h1 : N.graph.Adj (Sum.inl j) v) (h2 : N.graph.Adj (Sum.inl j) w)
    (hvw : v ≠ w) {x : ℂ} (hx1 : x ∈ segment ℝ (N.endpt (Sum.inl j) v) (N.endpt v (Sum.inl j)))
    (hx2 : x ∈ segment ℝ (N.endpt (Sum.inl j) w) (N.endpt w (Sum.inl j))) : ‖x‖ = 1 := by
  let p₁ : ℂ := N.endpt (Sum.inl j) v
  let p₂ : ℂ := N.endpt (Sum.inl j) w
  let a : ℂ := N.endpt v (Sum.inl j)
  let b : ℂ := N.endpt w (Sum.inl j)
  have hp₁ : ‖p₁‖ = 1 :=
    hQ1 j _ (hN.admissible.att_mem j v)
  have hp₂ : ‖p₂‖ = 1 :=
    hQ1 j _ (hN.admissible.att_mem j w)
  have ha : ‖a‖ ≤ 1 :=
    planar_endpt_norm_le_one hN.admissible hQ1 v (Sum.inl j)
  have hb : ‖b‖ ≤ 1 :=
    planar_endpt_norm_le_one hN.admissible hQ1 w (Sum.inl j)
  have hnear1 : dist p₁ a ≤ dist p₂ a :=
    planar_attachment_le hN h1 (hN.admissible.att_mem j w)
  have hnear2 : dist p₂ b ≤ dist p₁ b :=
    planar_attachment_le hN h2 (hN.admissible.att_mem j v)
  have hxle : ‖x‖ ≤ 1 :=
    planar_segment_norm_le_one hp₁.le ha hx1
  apply le_antisymm hxle
  by_contra hlow
  have hxlt : ‖x‖ < 1 := lt_of_not_ge hlow
  have havoid_a : a ∉ segment ℝ p₂ b :=
    planar_endpoint_not_mem_edge
      (u := v) (t := Sum.inl j) hN hdisj hQ1 h2 h1.ne.symm hvw
  have havoid_b : b ∉ segment ℝ p₁ a :=
    planar_endpoint_not_mem_edge
      (u := w) (t := Sum.inl j) hN hdisj hQ1 h1 h2.ne.symm hvw.symm
  have hxne_a : x ≠ a := by
    intro h
    apply havoid_a
    simpa only [h] using hx2
  have hxne_b : x ≠ b := by
    intro h
    apply havoid_b
    simpa only [h] using hx1
  have hxne_p₁ : x ≠ p₁ := by
    intro h
    rw [h, hp₁] at hxlt
    exact (lt_irrefl _) hxlt
  have hxne_p₂ : x ≠ p₂ := by
    intro h
    rw [h, hp₂] at hxlt
    exact (lt_irrefl _) hxlt
  have hp12 : p₁ = p₂ := by
    by_contra hne
    have hleft :=
      planar_dist_sq_lt_of_mem_segment hne hx1 hxne_a hnear1
    have hp21 : p₂ ≠ p₁ := by
      intro h
      exact hne h.symm
    have hright :=
      planar_dist_sq_lt_of_mem_segment hp21 hx2 hxne_b hnear2
    exact (not_lt_of_ge hright.le) hleft
  have hx2' : x ∈ segment ℝ p₁ b := by
    rw [hp12]
    exact hx2
  rcases planar_segments_comparable hx1 hx2' hxne_p₁ with ha_on | hb_on
  · apply havoid_a
    rw [← hp12]
    exact ha_on
  · exact havoid_b hb_on

/-- Two different edges at a free point meet only there. -/
theorem IsMinimal.edges_at_point (hN : N.IsMinimal Q)
    (hdisj : Pairwise fun i j => Disjoint (Q i) (Q j)) (hQ1 : ∀ j, ∀ z ∈ Q j, ‖z‖ = 1)
    {s : Fin n} {v w : Fin m ⊕ Fin n} (h1 : N.graph.Adj (Sum.inr s) v) (h2 : N.graph.Adj (Sum.inr s) w)
    (hvw : v ≠ w) {x : ℂ} (hx1 : x ∈ segment ℝ (N.pos s) (N.endpt v (Sum.inr s)))
    (hx2 : x ∈ segment ℝ (N.pos s) (N.endpt w (Sum.inr s))) : x = N.pos s := by
  classical
  obtain ⟨t, hvt, hwt, ht, hneighbors⟩ :=
    planar_three_neighbors N.graph (hN.degree_eq_three (planar_one_le hN h1) hdisj hQ1 s) h1 h2 hvw
  let d : (Fin m ⊕ Fin n) → ℂ :=
    fun y => planarDirection (N.pos s) (N.endpt y (Sum.inr s))
  have hunit : ∀ y, N.graph.Adj (Sum.inr s) y → ‖d y‖ = 1 := by
    intro y hy
    change ‖planarDirection (N.pos s) (N.endpt y (Sum.inr s))‖ = 1
    apply planarDirection_norm
    have hypos := hN.edgeLen_pos hdisj hy
    change 0 < dist (N.pos s) (N.endpt y (Sum.inr s)) at hypos
    exact Ne.symm (dist_pos.mp hypos)
  have hsum : d v + d w + d t = 0 := by
    have hb := hN.balance hdisj hQ1 s
    change (∑ y ∈ Finset.univ.filter
      (fun y => N.graph.Adj (Sum.inr s) y), d y) = 0 at hb
    rw [hneighbors] at hb
    simpa [hvw, hvt, hwt, add_assoc] using hb
  have hdir : d v ≠ d w :=
    planar_ne_of_balanced_units (hunit v h1) (hunit t ht) hsum
  by_contra hxp
  apply hdir
  change planarDirection (N.pos s) (N.endpt v (Sum.inr s)) =
    planarDirection (N.pos s) (N.endpt w (Sum.inr s))
  exact (planarDirection_of_mem_segment hx1 hxp).symm.trans
    (planarDirection_of_mem_segment hx2 hxp)

end MPSHorseshoe.Network
end
