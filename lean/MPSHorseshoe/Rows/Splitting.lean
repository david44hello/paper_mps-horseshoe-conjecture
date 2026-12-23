/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs.Auxiliary
public import MPSHorseshoe.Proofs.Lane2.SteinerCherry
public import MPSHorseshoe.Proofs.Lane2.SteinerSplit

/-!
# Splitting a tree at a terminal of degree two (Lemma 4.1)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Lane2

/-- Two terminals of a circle set with the same point are equal. -/
private lemma terminal_inj {k : ℕ} (S : CircleTerminals k) {i j : Fin k}
    (h : unitPt (S.angle i) = unitPt (S.angle j)) : i = j := by
  have h0 : dist (unitPt (S.angle i)) (unitPt (S.angle j)) = 0 := by rw [h, dist_self]
  rw [dist_unitPt_eq] at h0
  have hsin : Real.sin ((S.angle i - S.angle j) / 2) = 0 := by
    have : |Real.sin ((S.angle i - S.angle j) / 2)| = 0 := by linarith
    exact abs_eq_zero.1 this
  have hlow : ∀ l : Fin k, S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ ≤ S.angle l := fun l =>
    S.strictMono.monotone (Nat.zero_le l.val)
  have hup : ∀ l : Fin k, S.angle l ≤
      S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ := fun l =>
    S.strictMono.monotone (by change l.val ≤ k - 1; omega)
  have hspan := S.span_lt
  have hzero : (S.angle i - S.angle j) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hlow i, hup j]) (by linarith [hup i, hlow j])).1 hsin
  exact S.strictMono.injective (by linarith)

/-- A vertex with norm one is a terminal. -/
private lemma eq_terminal_of_norm_one {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hT : T.IsMinimalPlanar) (v : Fin (k + T.nSteiner)) (hv : ‖T.pos v‖ = 1) :
    ∃ i : Fin k, v = ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ := by
  by_cases h : v.val < k
  · exact ⟨⟨v.val, h⟩, rfl⟩
  · exfalso
    have hlt := v.isLt
    have hvj : v = ⟨k + (v.val - k), by omega⟩ := Fin.ext (by simp; omega)
    have h1 := (hT.2.2.2 ⟨v.val - k, by omega⟩).1
    dsimp only at h1
    rw [← hvj] at h1
    linarith

/-- For two edges `v b`, `v d` at the same vertex, the end `d` of the second does not lie on the first. -/
private lemma end_not_mem_edge {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hT : T.IsMinimalPlanar) {v b d : Fin (k + T.nSteiner)} (hvb : T.graph.Adj v b) (hvd : T.graph.Adj v d)
    (hbd : b ≠ d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) • T.pos v + t • T.pos b ≠ T.pos d := by
  classical
  intro hEq
  have hvd_pos : T.pos v ≠ T.pos d := hT.2.1 v d hvd
  have hdv : d ≠ v := hvd.ne'
  have ht0' : 0 < t := by
    refine lt_of_le_of_ne ht0 (fun h => hvd_pos ?_)
    rw [← hEq, ← h]; simp
  by_cases hd : d.val < k
  · have hdnorm : ‖T.pos d‖ = 1 := by
      have := T.pos_terminal ⟨d.val, hd⟩
      change T.pos d = _ at this
      rw [this]
      have h2 : unitPt (S.angle ⟨d.val, hd⟩) = Complex.exp ((S.angle ⟨d.val, hd⟩ : ℝ) * Complex.I) := by
        apply Complex.ext <;> simp [unitPt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [h2, Complex.norm_exp_ofReal_mul_I]
    rcases ht1.lt_or_eq with hlt | heq
    · have := hT.1.2 v b hvb t ⟨ht0', hlt⟩
      rw [hEq] at this; linarith
    · have hpos : T.pos b = T.pos d := by rw [← hEq, heq]; simp
      obtain ⟨i, hi⟩ := eq_terminal_of_norm_one T hT b (by rw [hpos]; exact hdnorm)
      obtain ⟨j, hj⟩ := eq_terminal_of_norm_one T hT d hdnorm
      rw [hi, hj, T.pos_terminal, T.pos_terminal] at hpos
      exact hbd (by rw [hi, hj, terminal_inj S hpos])
  · have hlt := d.isLt
    have hdj : d = ⟨k + (d.val - k), by omega⟩ := Fin.ext (by simp; omega)
    have h3 : T.deg d = 3 := by
      have := (hT.2.2.2 ⟨d.val - k, by omega⟩).2.1
      dsimp only at this
      rwa [← hdj] at this
    obtain ⟨w, hw, hwn⟩ : ∃ w ∈ Finset.univ.filter (fun w => T.graph.Adj d w), w ∉ ({v, b} : Finset _) := by
      by_contra hno
      push Not at hno
      have hle : (Finset.univ.filter (fun w => T.graph.Adj d w)).card ≤ ({v, b} : Finset _).card :=
        Finset.card_le_card (fun w hw => hno w hw)
      have h2 : ({v, b} : Finset (Fin (k + T.nSteiner))).card ≤ 2 := Finset.card_le_two
      have h3' : (Finset.univ.filter (fun w => T.graph.Adj d w)).card = 3 := by
        unfold CircleSteinerTree.deg at h3; convert h3
      omega
    have hdw : T.graph.Adj d w := (Finset.mem_filter.1 hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    refine hT.1.1 v b d w hvb hdw ?_ t ⟨ht0, ht1⟩ 0 ⟨le_refl _, zero_le_one⟩ (by rw [hEq]; simp)
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and, not_or]
    rintro (rfl | rfl)
    · exact ⟨hdv.symm, fun h => hwn.1 h.symm⟩
    · exact ⟨hbd, fun h => hwn.2 h.symm⟩

/-- Two different edges at the same vertex meet only there. -/
private lemma edges_at_vertex_meet {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)
    (hT : T.IsMinimalPlanar) {v b d : Fin (k + T.nSteiner)} (hvb : T.graph.Adj v b) (hvd : T.graph.Adj v d)
    (hbd : b ≠ d) {t s : ℝ} (ht0 : 0 ≤ t) (hs0 : 0 ≤ s)
    (h : (1 - t) • T.pos v + t • T.pos b = (1 - s) • T.pos v + s • T.pos d) : t = 0 := by
  by_contra htne
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
  have hkey : t • (T.pos b - T.pos v) = s • (T.pos d - T.pos v) := by
    have h1 : (1 - t) • T.pos v + t • T.pos b - T.pos v = t • (T.pos b - T.pos v) := by module
    have h2 : (1 - s) • T.pos v + s • T.pos d - T.pos v = s • (T.pos d - T.pos v) := by module
    rw [← h1, ← h2, h]
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hs0 (fun hs => ?_)
    rw [← hs, zero_smul, smul_eq_zero] at hkey
    rcases hkey with h1 | h1
    · exact htne h1
    · exact hT.2.1 v b hvb (sub_eq_zero.1 h1).symm
  rcases le_total t s with hts | hst
  · refine end_not_mem_edge T hT hvb hvd hbd (t / s) (by positivity) ((div_le_one hspos).2 hts) ?_
    have h1 : (t / s) • (T.pos b - T.pos v) = T.pos d - T.pos v := by
      rw [div_eq_inv_mul, mul_smul, hkey, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
    have h2 : (1 - t / s) • T.pos v + (t / s) • T.pos b = T.pos v + (t / s) • (T.pos b - T.pos v) := by module
    rw [h2, h1]; abel
  · refine end_not_mem_edge T hT hvd hvb hbd.symm (s / t) (by positivity) ((div_le_one htpos).2 hst) ?_
    have h1 : (s / t) • (T.pos d - T.pos v) = T.pos b - T.pos v := by
      rw [div_eq_inv_mul, mul_smul, ← hkey, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    have h2 : (1 - s / t) • T.pos v + (s / t) • T.pos d = T.pos v + (s / t) • (T.pos d - T.pos v) := by module
    rw [h2, h1]; abel

/-- The drawn trees of a splitting with vertex maps `m₁, m₂` that share only the vertex `v₀`: the union is the drawn
tree and the two parts share only the point of `v₀`. -/
private lemma carrier_split {k k₁ k₂ : ℕ} {S : CircleTerminals k} {S₁ : CircleTerminals k₁} {S₂ : CircleTerminals k₂}
    (T : CircleSteinerTree S) (T₁ : CircleSteinerTree S₁) (T₂ : CircleSteinerTree S₂) (hT : T.IsMinimalPlanar)
    (v₀ : Fin (k + T.nSteiner))
    (m₁ : Fin (k₁ + T₁.nSteiner) → Fin (k + T.nSteiner)) (m₂ : Fin (k₂ + T₂.nSteiner) → Fin (k + T.nSteiner))
    (hpos₁ : ∀ v, T₁.pos v = T.pos (m₁ v)) (hpos₂ : ∀ v, T₂.pos v = T.pos (m₂ v))
    (hadj₁ : ∀ a b, T₁.graph.Adj a b → T.graph.Adj (m₁ a) (m₁ b))
    (hadj₂ : ∀ a b, T₂.graph.Adj a b → T.graph.Adj (m₂ a) (m₂ b))
    (hedge : ∀ x y, T.graph.Adj x y → (∃ a b, m₁ a = x ∧ m₁ b = y ∧ T₁.graph.Adj a b) ∨
      (∃ a b, m₂ a = x ∧ m₂ b = y ∧ T₂.graph.Adj a b))
    (hshare : ∀ a b, m₁ a = m₂ b → m₁ a = v₀)
    (hat₁ : ∃ a b, m₁ a = v₀ ∧ T₁.graph.Adj a b) (hat₂ : ∃ a b, m₂ a = v₀ ∧ T₂.graph.Adj a b) :
    T₁.carrier ∪ T₂.carrier = T.carrier ∧ T₁.carrier ∩ T₂.carrier = {T.pos v₀} := by
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro (⟨a, b, hab, hz⟩ | ⟨a, b, hab, hz⟩)
      · exact ⟨m₁ a, m₁ b, hadj₁ a b hab, by rwa [← hpos₁, ← hpos₁]⟩
      · exact ⟨m₂ a, m₂ b, hadj₂ a b hab, by rwa [← hpos₂, ← hpos₂]⟩
    · rintro ⟨x, y, hxy, hz⟩
      rcases hedge x y hxy with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
      · exact Or.inl ⟨a, b, hab, by rwa [hpos₁, hpos₁]⟩
      · exact Or.inr ⟨a, b, hab, by rwa [hpos₂, hpos₂]⟩
  · ext z
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, hab, hz₁⟩, ⟨c, d, hcd, hz₂⟩⟩
      rw [hpos₁, hpos₁] at hz₁
      rw [hpos₂, hpos₂] at hz₂
      -- the edges have the common vertex `v₀`, taken as the first end of both
      have key : ∀ (a b : Fin (k₁ + T₁.nSteiner)) (c d : Fin (k₂ + T₂.nSteiner)), T₁.graph.Adj a b →
          T₂.graph.Adj c d → z ∈ segment ℝ (T.pos (m₁ a)) (T.pos (m₁ b)) →
          z ∈ segment ℝ (T.pos (m₂ c)) (T.pos (m₂ d)) → m₁ a = m₂ c → z = T.pos v₀ := by
        intro a b c d hab hcd hz₁ hz₂ hac
        have hav := hshare a c hac
        have hcv : m₂ c = v₀ := hac.symm.trans hav
        have hbd : m₁ b ≠ m₂ d := fun h => (hadj₁ a b hab).ne (hav.trans (hshare b d h).symm)
        have h1 := hadj₁ a b hab
        have h2 := hadj₂ c d hcd
        rw [hav] at h1 hz₁
        rw [hcv] at h2 hz₂
        obtain ⟨t', t, ht', ht, htt, rfl⟩ := hz₁
        obtain ⟨s', s, hs', hs, hss, hzs⟩ := hz₂
        obtain rfl : t' = 1 - t := by linarith
        obtain rfl : s' = 1 - s := by linarith
        have h0 := edges_at_vertex_meet T hT h1 h2 hbd ht hs hzs.symm
        rw [h0]; simp
      by_cases hdisj : ({m₁ a, m₁ b} : Set (Fin (k + T.nSteiner))) ∩ {m₂ c, m₂ d} = ∅
      · exfalso
        obtain ⟨t', t, ht', ht, htt, hzt⟩ := hz₁
        obtain ⟨s', s, hs', hs, hss, hzs⟩ := hz₂
        obtain rfl : t' = 1 - t := by linarith
        obtain rfl : s' = 1 - s := by linarith
        exact hT.1.1 _ _ _ _ (hadj₁ a b hab) (hadj₂ c d hcd) hdisj t ⟨ht, by linarith⟩ s ⟨hs, by linarith⟩
          (hzt.trans hzs.symm)
      · obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_iff_ne_empty.2 hdisj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
        rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
        · exact key a b c d hab hcd hz₁ hz₂ (h1.symm.trans h2)
        · exact key a b d c hab hcd.symm hz₁ (by rwa [segment_symm]) (h1.symm.trans h2)
        · exact key b a c d hab.symm hcd (by rwa [segment_symm]) hz₂ (h1.symm.trans h2)
        · exact key b a d c hab.symm hcd.symm (by rwa [segment_symm]) (by rwa [segment_symm]) (h1.symm.trans h2)
    · rintro rfl
      obtain ⟨a, b, ha, hab⟩ := hat₁
      obtain ⟨c, d, hc, hcd⟩ := hat₂
      exact ⟨⟨a, b, hab, by rw [hpos₁ a, ha]; exact left_mem_segment ℝ _ _⟩,
        ⟨c, d, hcd, by rw [hpos₂ c, hc]; exact left_mem_segment ℝ _ _⟩⟩

/-- The cyclic shift of the terminals does not change the drawn tree. -/
private lemma shiftTree_carrier {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) (r : Fin k) :
    (shiftTree T r).carrier = T.carrier := by
  let perm := shiftPerm S.hk T.nSteiner r
  ext z
  constructor
  · rintro ⟨u, v, huv, hz⟩
    exact ⟨perm u, perm v, huv, hz⟩
  · rintro ⟨u, v, huv, hz⟩
    refine ⟨perm.symm u, perm.symm v, ?_, ?_⟩
    · change T.graph.Adj (perm (perm.symm u)) (perm (perm.symm v))
      simpa using huv
    · change z ∈ segment ℝ (T.pos (perm (perm.symm u))) (T.pos (perm (perm.symm v)))
      simpa using hz

/-- The construction of `Lane2.nonfull_split_tree_zero` with the vertex maps `m₁, m₂` of the two trees into the
vertices of `T` kept in the conclusion: positions agree, the edges of `T` are the edges of the two trees, the images
share only the vertex `0`, and this vertex has an edge in both trees. -/
private lemma split_tree_zero_maps {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k)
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
          S₂.angle j < S₁.angle ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩) ∧
        ∃ (m₁ : Fin (k₁ + T₁.nSteiner) → Fin (k + T.nSteiner)) (m₂ : Fin (k₂ + T₂.nSteiner) → Fin (k + T.nSteiner)),
          (∀ v, T₁.pos v = T.pos (m₁ v)) ∧ (∀ v, T₂.pos v = T.pos (m₂ v)) ∧
          (∀ a b, T₁.graph.Adj a b → T.graph.Adj (m₁ a) (m₁ b)) ∧
          (∀ a b, T₂.graph.Adj a b → T.graph.Adj (m₂ a) (m₂ b)) ∧
          (∀ x y, T.graph.Adj x y → (∃ a b, m₁ a = x ∧ m₁ b = y ∧ T₁.graph.Adj a b) ∨
            (∃ a b, m₂ a = x ∧ m₂ b = y ∧ T₂.graph.Adj a b)) ∧
          (∀ a b, m₁ a = m₂ b → m₁ a = ⟨0, by omega⟩) ∧
          (∃ a b, m₁ a = ⟨0, by omega⟩ ∧ T₁.graph.Adj a b) ∧
          (∃ a b, m₂ a = ⟨0, by omega⟩ ∧ T₂.graph.Adj a b) := by
  classical
  let p : Fin k := ⟨0, by omega⟩
  let vp : Fin (k + T.nSteiner) := ⟨0, by omega⟩
  have hvpDeg : T.graph.degree vp = 2 := by rw [← deg_eq_degree]; exact hpDeg
  obtain ⟨u₁, u₂, P₁, P₂, huNe, huv1, huv2, hP1vp, hP2vp, hP1u1, hNP2u1, hP2u2, hNP1u2,
      hCover, hInter, hEdgeSide, hTree1, hTree2, hNbr1, hNbr2⟩ :=
    tree_split_at_deg_two T.isTree vp hvpDeg
  -- Helper: build a `CircleTerminals` and `CircleSteinerTree` on any side `P` of the split.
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
  have hOn1 : ∀ x y, T.graph.Adj x y → P₁ x → P₁ y → ∃ a b, (emb₁ a).1 = x ∧ (emb₁ b).1 = y ∧ T₁.graph.Adj a b := by
    intro x y hxy hx hy
    exact ⟨emb₁.symm ⟨x, hx⟩, emb₁.symm ⟨y, hy⟩, by simp, by simp, (hAdj₁ _ _).2 (by simpa using hxy)⟩
  have hOn2 : ∀ x y, T.graph.Adj x y → P₂ x → P₂ y → ∃ a b, (emb₂ a).1 = x ∧ (emb₂ b).1 = y ∧ T₂.graph.Adj a b := by
    intro x y hxy hx hy
    exact ⟨emb₂.symm ⟨x, hx⟩, emb₂.symm ⟨y, hy⟩, by simp, by simp, (hAdj₂ _ _).2 (by simpa using hxy)⟩
  have hSplitEdge : ∀ x y, T.graph.Adj x y →
      (∃ a b, (emb₁ a).1 = x ∧ (emb₁ b).1 = y ∧ T₁.graph.Adj a b) ∨
      (∃ a b, (emb₂ a).1 = x ∧ (emb₂ b).1 = y ∧ T₂.graph.Adj a b) := by
    intro x y hxy
    rcases hEdgeSide x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (hOn1 x y hxy hx hy)
    · exact Or.inr (hOn2 x y hxy hx hy)
  have hShare : ∀ a b, (emb₁ a).1 = (emb₂ b).1 → (emb₁ a).1 = vp := fun a b hab =>
    (hInter _).1 ⟨(emb₁ a).2, hab ▸ (emb₂ b).2⟩
  have hAt1 : ∃ a b, (emb₁ a).1 = vp ∧ T₁.graph.Adj a b := by
    obtain ⟨a, b, ha, _, hab⟩ := hOn1 vp u₁ huv1 hP1vp hP1u1
    exact ⟨a, b, ha, hab⟩
  have hAt2 : ∃ a b, (emb₂ a).1 = vp ∧ T₂.graph.Adj a b := by
    obtain ⟨a, b, ha, _, hab⟩ := hOn2 vp u₂ huv2 hP2vp hP2u2
    exact ⟨a, b, ha, hab⟩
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
  -- Since `p = ⟨0, _⟩ ∈ range ι₁` and `ι₁` is strictly monotone, `ι₁ ⟨0, _⟩ = p`, and similarly `ι₂ ⟨0, _⟩ = p`.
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
  -- Verify `T.length = T₁.length + T₂.length`.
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
  -- Directly prove: no `0 < a < c < b` (`a, b ∈ S₁, c ∈ S₂`) and no `0 < c < a < d` (`c, d ∈ S₂, a ∈ S₁`).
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
  -- Therefore EITHER `∀ j ≠ 0, (ι₂ j).val < (ι₁ 1).val` OR `∀ i ≠ 0, (ι₁ i).val < (ι₂ 1).val`.
  have hNeIJ : ∀ (i : Fin k₁) (j : Fin k₂), 0 < i.val → 0 < j.val → (ι₁ i).val ≠ (ι₂ j).val := by
    intro i j hi hj hEq
    have hIn : ι₁ i ∈ Set.range ι₁ ∩ Set.range ι₂ := ⟨⟨i, rfl⟩, ⟨j, (Fin.ext hEq).symm⟩⟩
    rw [hInterT, Set.mem_singleton_iff] at hIn
    have := ι₁.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ : Fin k₁) < i from hi)
    rw [hι1_zero, hIn] at this; exact lt_irrefl _ this
  let i1 : Fin k₁ := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩
  let j1 : Fin k₂ := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₂.hk⟩
  rcases lt_or_gt_of_ne (hNeIJ i1 j1 (by simp [i1]) (by simp [j1])) with hlt | hgt
  · -- `(ι₁ 1).val < (ι₂ 1).val`, so all `i ≠ 0` have `(ι₁ i).val < (ι₂ 1).val`: swap `(S₂, S₁)`.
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
      by rw [Set.inter_comm, hι2_zero]; exact hInterT, ?_,
      fun v => (emb₂ v).1, fun v => (emb₁ v).1, hPos₂, hPos₁, fun a b => (hAdj₂ a b).1, fun a b => (hAdj₁ a b).1,
      fun x y hxy => (hSplitEdge x y hxy).symm, fun a b hab => hab.trans (hShare b a hab.symm), hAt2, hAt1⟩
    intro i hi
    rw [hι2_zero] at hi
    have hi0 : 0 < i.val := by
      by_contra h0; have hiVal : i.val = 0 := by omega
      exact hi (by rw [show i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ from Fin.ext hiVal, hι1_zero])
    rw [hAng₂, hAng₁, hAng₂, hι2_zero]
    refine ⟨S.strictMono (by
      have := ι₁.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ : Fin k₁) < i from hi0)
      rw [hι1_zero] at this; exact this), S.strictMono (hAll i hi)⟩
  · -- `(ι₂ 1).val < (ι₁ 1).val`, so all `j ≠ 0` have `(ι₂ j).val < (ι₁ 1).val`: keep `(S₁, S₂)`.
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
      ι₁, ι₂, ι₁.injective, ι₂.injective, hAng₁, hAng₂, hUnion, by rw [hι1_zero]; exact hInterT, ?_,
      fun v => (emb₁ v).1, fun v => (emb₂ v).1, hPos₁, hPos₂, fun a b => (hAdj₁ a b).1, fun a b => (hAdj₂ a b).1,
      hSplitEdge, hShare, hAt1, hAt2⟩
    intro j hj
    rw [hι1_zero] at hj
    have hj0 : 0 < j.val := by
      by_contra h0; have hjVal : j.val = 0 := by omega
      exact hj (by rw [show j = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ from Fin.ext hjVal, hι2_zero])
    rw [hAng₁, hAng₂, hAng₁, hι1_zero]
    refine ⟨S.strictMono (by
      have := ι₂.strictMono (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ : Fin k₂) < j from hj0)
      rw [hι2_zero] at this; exact this), S.strictMono (hAll j hj)⟩

/-- **Lemma 4.1 (Non-full splitting):**
Let `W` be non-decreasing on `[0, π/2]`, and let a tree `T` on `k ≥ 3` points of `S¹` with the local properties
`IsMinimalPlanar` have degree two at the terminal `a_p`. Then `T` is the union of two such trees `T₁, T₂` on
fewer terminals that share only the point `a_p`, the lengths add up, and
`𝒲(S) ≤ 𝒲(S₁) + 𝒲(S₂)`, where each `𝒲` omits one largest gap. -/
theorem lem_4_1_nonfull_split
    (W : ℝ → ℝ) (hW_mono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {k : ℕ} (hk3 : 3 ≤ k) (S : CircleTerminals k) (T : CircleSteinerTree S) (hT : T.IsMinimalPlanar)
    (p : Fin k) (hp : T.deg ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ = 2)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax) :
    ∃ (k₁ k₂ : ℕ) (S₁ : CircleTerminals k₁) (S₂ : CircleTerminals k₂)
      (T₁ : CircleSteinerTree S₁) (T₂ : CircleSteinerTree S₂),
      k₁ < k ∧ k₂ < k ∧ T₁.IsMinimalPlanar ∧ T₂.IsMinimalPlanar ∧
      T₁.carrier ∪ T₂.carrier = T.carrier ∧
      T₁.carrier ∩ T₂.carrier = {unitPt (S.angle p)} ∧
      T.length = T₁.length + T₂.length ∧
      ∀ (iMax₁ : Fin k₁) (iMax₂ : Fin k₂), IsMaxGapIdx S₁ iMax₁ → IsMaxGapIdx S₂ iMax₂ →
        gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ := by
  let S' := shiftTerminals S p
  let T' := shiftTree T p
  have hMin' : T'.IsMinimalPlanar := shiftTree_isMinimalPlanar T p hT
  have hLen' : T'.length = T.length := shiftTree_length T p
  obtain ⟨hiMax', hGapEq⟩ := shiftTerminals_gapSumOmit W S p iMax hiMax
  let perm := shiftPerm S.hk T.nSteiner p
  have hPerm0 : perm ⟨0, by omega⟩ = ⟨p.val, Nat.lt_add_right T.nSteiner p.isLt⟩ := by
    simp [perm, shiftPerm, show (0 : ℕ) < k by omega, Nat.mod_eq_of_lt p.isLt]
  have hpDeg' : T'.deg ⟨0, by omega⟩ = 2 := by
    classical
    unfold CircleSteinerTree.deg at hp ⊢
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
    rw [hBij]; exact hp
  obtain ⟨k₁, k₂, S₁, S₂, T₁, T₂, hk₁, hk₂, hSum, hMin₁, hMin₂, hLenSplit,
      ι₁, ι₂, hInj₁, hInj₂, hAng₁, hAng₂, hU, hI, hBox,
      m₁, m₂, hpos₁, hpos₂, hadj₁, hadj₂, hedge, hshare, hat₁, hat₂⟩ :=
    split_tree_zero_maps hk3 S' T' hMin' hpDeg'
  obtain ⟨hCarU, hCarI⟩ := carrier_split T' T₁ T₂ hMin' _ m₁ m₂ hpos₁ hpos₂ hadj₁ hadj₂ hedge hshare hat₁ hat₂
  have hPos0 : T'.pos ⟨0, by omega⟩ = unitPt (S.angle p) := by
    change T.pos (perm ⟨0, by omega⟩) = _
    rw [hPerm0, T.pos_terminal p]
  refine ⟨k₁, k₂, S₁, S₂, T₁, T₂, hk₁, hk₂, hMin₁, hMin₂, hCarU.trans (shiftTree_carrier T p),
    by rw [hCarI, hPos0], by linarith, fun iMax₁ iMax₂ hMax1 hMax2 => ?_⟩
  have hSplitGap := lem_4_1_nonfull_split_proof W hW_mono S' S₁ S₂ hk3 hk₁ hk₂ hSum
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk⟩
    (by simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk)])
    ⟨ι₁, ι₂, hInj₁, hInj₂, hAng₁, hAng₂, hU, hI, fun j hj => by
      have h1 : (0 : ℕ) + 1 < k₁ := Nat.lt_of_lt_of_le Nat.one_lt_two S₁.hk
      simpa [h1] using hBox j hj⟩
    ⟨(iMax.val + k - p.val) % k, Nat.mod_lt _ (by omega)⟩ hiMax' iMax₁ hMax1 iMax₂ hMax2
  linarith

end MPSHorseshoe.Rows
end
