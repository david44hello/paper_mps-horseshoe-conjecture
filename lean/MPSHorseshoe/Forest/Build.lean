/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Forest.Split
public import MPSHorseshoe.Network.Extract
public import MPSHorseshoe.Planar.Scaling

/-!
# Every covering set has nearby finite forests (Theorem 6.3)
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Planar MPSHorseshoe.Network

/-- The forest that belongs to the split at radius `t`. -/
theorem exists_forest_of_slice {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S)
    (hsub : S ⊆ closedDisk R) (hfin : H1 S ≠ ⊤) {x₀ : ℂ} (hx₀ : x₀ ∈ S) {t : ℝ} (ht : ‖x₀‖ < t)
    (htρ : t < R - 1) (hslice : (S ∩ Metric.sphere 0 t).Finite) :
    ∃ F : FiniteForest R, F.totalLen ≤ (R - 1) / t * H1Real S ∧
      (∑ j : Fin F.m, H1Real (F.extComp j)) ≤ (R - 1) / t * H1Real (S \ Metric.ball 0 t) ∧
      ∀ j, F.extComp j ⊆ pushOut (R - 1) t '' (S \ Metric.ball 0 t) := by
  classical
  obtain ⟨m, D, I, hm, hDc, hDconn, hDann, hDfin, hDdisj, hDcov, hDess, hIc, hIsub, hconn, hIfin, hlen, hlen2,
    hDimg⟩ := exists_split hR hS hsub hfin hx₀ ht htρ hslice
  have hρ0 : 0 < R - 1 := by linarith
  have hρinv : 0 < (R - 1)⁻¹ := inv_pos.mpr hρ0
  let σ : ℂ → ℂ := fun z => (R - 1)⁻¹ • z
  have hσc : Continuous σ := continuous_const_smul _
  have hσinj : Function.Injective σ := smul_right_injective ℂ hρinv.ne'
  have hσn : ∀ z, ‖σ z‖ = (R - 1)⁻¹ * ‖z‖ := fun z => by
    simp only [σ]
    rw [norm_smul, Real.norm_of_nonneg hρinv.le]
  have hone : (R - 1)⁻¹ * (R - 1) = 1 := inv_mul_cancel₀ hρ0.ne'
  have hout : ∀ j, ∀ z ∈ σ '' D j, 1 ≤ ‖z‖ := by
    rintro j _ ⟨z, hz, rfl⟩
    have h1 : R - 1 ≤ ‖z‖ := by simpa [omegaExt, openDisk] using (hDann j hz).2
    rw [hσn]
    exact hone.symm.le.trans (mul_le_mul_of_nonneg_left h1 hρinv.le)
  have hin : ∀ z ∈ σ '' I, ‖z‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖z‖ ≤ R - 1 := by simpa [closedDisk] using hIsub hz
    rw [hσn]
    exact (mul_le_mul_of_nonneg_left h1 hρinv.le).trans hone.le
  have hconn' : IsConnected ((⋃ j, σ '' D j) ∪ σ '' I) := by
    rw [← Set.image_iUnion, ← Set.image_union]
    exact hconn.image _ hσc.continuousOn
  have hHI : H1 (σ '' I) = ENNReal.ofReal (R - 1)⁻¹ * H1 I := H1_smulSet hρinv I
  have hfin' : H1 (σ '' I) ≠ ⊤ := by
    rw [hHI]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin
  obtain ⟨r, k, terms, tree, owner, hk, hfull, hplanar, hatt, hinj, htd, htree, htlen⟩ :=
    exists_full_forest hm (D := fun j => σ '' D j) (fun j => (hDc j).image hσc)
      (fun j => (hDconn j).image _ hσc.continuousOn)
      (fun i j hij => (Set.disjoint_image_iff hσinj).mpr (hDdisj hij)) hout (I := σ '' I) (hIc.image hσc) hin
      hconn' hfin'
  refine ⟨{ m := m, r := r, extComp := D, ext_compact := hDc, ext_connected := hDconn, ext_in_annulus := hDann,
            ext_finite := hDfin, ext_disjoint := hDdisj, ext_covers := hDcov, ext_essential := hDess, k := k,
            hk := hk, terms := terms, tree := tree, tree_full := hfull, tree_planar := hplanar, owner := owner,
            attached := ?_, owner_injective := hinj, trees_disjoint := htd, isTree := htree }, ?_, hlen2, hDimg⟩
  · intro i ℓ
    obtain ⟨z, hz, hzu⟩ := hatt i ℓ
    rw [← hzu]
    simp only [σ]
    rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    exact hz
  · unfold FiniteForest.totalLen
    refine le_trans ?_ hlen
    have h1 : H1Real (σ '' I) = (R - 1)⁻¹ * H1Real I := by
      unfold H1Real
      rw [hHI, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρinv.le]
    rw [h1] at htlen
    have h2 := mul_le_mul_of_nonneg_left htlen hρ0.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul] at h2
    exact add_le_add le_rfl h2

/-- A covering set that does not enter the open inner disk is a forest with one outer part and no trees. -/
theorem exists_forest_of_disjoint {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S)
    (hsub : S ⊆ closedDisk R) (hfin : H1 S ≠ ⊤) (hdis : Disjoint S (openDisk (R - 1))) :
    ∃ F : FiniteForest R, F.totalLen = H1Real S ∧ (∑ j : Fin F.m, H1Real (F.extComp j)) = H1Real S ∧
      ∀ j, F.extComp j = S := by
  have hRpos : 0 < R := by linarith
  refine ⟨{ m := 1, r := 0, extComp := fun _ => S, ext_compact := fun _ => hS.1, ext_connected := fun _ => hS.2.1,
            ext_in_annulus := fun _ z hz => ⟨hsub hz, fun h => Set.disjoint_left.mp hdis hz h⟩,
            ext_finite := fun _ => hfin, ext_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij,
            ext_covers := ?_, ext_essential := ?_, k := fun i => i.elim0, hk := fun i => i.elim0,
            terms := fun i => i.elim0, tree := fun i => i.elim0, tree_full := fun i => i.elim0,
            tree_planar := fun i => i.elim0, owner := fun i => i.elim0, attached := fun i => i.elim0,
            owner_injective := fun i => i.elim0, trees_disjoint := fun i => i.elim0, isTree := ?_ }, ?_, ?_, fun _ => rfl⟩
  · intro Q hQ
    obtain ⟨p, hp, hpQ⟩ := hS.2.2 Q hQ
    exact ⟨p, Set.mem_iUnion.mpr ⟨0, hp⟩, hpQ⟩
  · intro j hcov
    obtain ⟨p, hp, -⟩ := hcov (R : ℂ) (by simp [circleSet, abs_of_pos hRpos])
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨j', hj', -⟩ := hp
    exact (Finset.mem_erase.mp hj').1 (Subsingleton.elim _ _)
  · exact SimpleGraph.IsTree.of_subsingleton
  · simp [FiniteForest.totalLen]
  · simp

/-- The length outside a slightly smaller disk is almost the length outside the disk. -/
theorem exists_radius_near {S : Set ℂ} (hS : MeasurableSet S) (hfin : H1 S ≠ ⊤) {ρ : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ < ρ, ∀ t, t₀ ≤ t → H1Real (S \ Metric.ball 0 t) ≤ H1Real (S \ Metric.ball 0 ρ) + ε := by
  let s : ℕ → Set ℂ := fun n => S ∩ Metric.ball 0 (ρ - 1 / ((n : ℝ) + 1))
  have hmono : Monotone s := by
    intro a b hab
    refine Set.inter_subset_inter_right _ (Metric.ball_subset_ball ?_)
    have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    linarith
  have hUn : (⋃ n, s n) = S ∩ Metric.ball 0 ρ := by
    ext z
    simp only [s, Set.mem_iUnion, Set.mem_inter_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨n, hz, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hz, by linarith⟩
    · rintro ⟨hz, hn⟩
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr hn)
      exact ⟨n, hz, by linarith⟩
  have hsup : H1 (S ∩ Metric.ball 0 ρ) = ⨆ n, H1 (s n) := by
    rw [← hUn]
    exact hmono.measure_iUnion
  have hballfin : ∀ r : ℝ, H1 (S ∩ Metric.ball 0 r) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.inter_subset_left)
  have hdiffin : ∀ r : ℝ, H1 (S \ Metric.ball 0 r) ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.sdiff_subset)
  have hreal : ∀ r : ℝ, H1Real (S ∩ Metric.ball 0 r) + H1Real (S \ Metric.ball 0 r) = H1Real S := by
    intro r
    unfold H1Real
    rw [← ENNReal.toReal_add (hballfin r) (hdiffin r)]
    congr 1
    exact MeasureTheory.measure_inter_add_sdiff S Metric.isOpen_ball.measurableSet
  obtain ⟨n, hn⟩ : ∃ n, H1Real (S ∩ Metric.ball 0 ρ) - ε ≤ H1Real (s n) := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ n, H1 (s n) ≤ ENNReal.ofReal (H1Real (S ∩ Metric.ball 0 ρ) - ε) := by
      intro n
      have h1 : H1 (s n) = ENNReal.ofReal (H1Real (s n)) := (ENNReal.ofReal_toReal (hballfin _)).symm
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (hcon n).le
    have h2 : H1 (S ∩ Metric.ball 0 ρ) ≤ ENNReal.ofReal (H1Real (S ∩ Metric.ball 0 ρ) - ε) := by
      rw [hsup]
      exact iSup_le hle
    have h3 : 0 ≤ H1Real (s 0) := ENNReal.toReal_nonneg
    have h4 := hcon 0
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by linarith)] at h5
    change H1Real (S ∩ Metric.ball 0 ρ) ≤ _ at h5
    linarith
  refine ⟨ρ - 1 / ((n : ℝ) + 1), by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                    linarith, fun t ht => ?_⟩
  have h1 := hreal ρ
  have h2 := hreal t
  have h3 : H1Real (s n) ≤ H1Real (S ∩ Metric.ball 0 t) :=
    ENNReal.toReal_mono (hballfin t)
      (MeasureTheory.measure_mono (Set.inter_subset_inter_right _ (Metric.ball_subset_ball ht)))
  linarith

/-- The radial pushout moves points outside the disk of radius `t` by at most `ρ - t`. -/
theorem dist_pushOut_le {ρ t : ℝ} (ht : 0 < t) (htρ : t < ρ) {z : ℂ} (hz : t ≤ ‖z‖) :
    dist (pushOut ρ t z) z ≤ ρ - t := by
  have hz0 : 0 < ‖z‖ := ht.trans_le hz
  have hkey : ∀ c : ℝ, 1 ≤ c → dist (c • z) z = c * ‖z‖ - ‖z‖ := by
    intro c hc
    have h1 : c • z - z = (c - 1) • z := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by linarith)]
    ring
  unfold pushOut
  split_ifs with h1 h2
  · have heq : ‖z‖ = t := le_antisymm h1 hz
    rw [hkey _ ((one_le_div ht).mpr htρ.le), heq, div_mul_cancel₀ _ ht.ne']
  · rw [hkey _ ((one_le_div hz0).mpr h2), div_mul_cancel₀ _ hz0.ne']
    linarith
  · rw [dist_self]
    linarith

/-- Every compact connected covering set of finite length in the closed disk has finite forests that are almost not
    longer, with outer parts near the set. -/
theorem exists_forest {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S)
    (hsub : S ⊆ closedDisk R) (hfin : H1 S ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : FiniteForest R, F.totalLen ≤ H1Real S + ε ∧
      (∑ j : Fin F.m, H1Real (F.extComp j)) ≤ H1Real (S \ openDisk (R - 1)) + ε ∧
      ∀ j, ∀ z ∈ F.extComp j, ∃ s ∈ S, dist z s ≤ ε := by
  have hρ0 : 0 < R - 1 := by linarith
  by_cases hdis : Disjoint S (openDisk (R - 1))
  · obtain ⟨F, h1, h2, h3⟩ := exists_forest_of_disjoint hR hS hsub hfin hdis
    refine ⟨F, by rw [h1]; linarith, ?_, fun j z hz => ⟨z, h3 j ▸ hz, by rw [dist_self]; exact hε.le⟩⟩
    rw [h2, hdis.sdiff_eq_left]
    linarith
  · obtain ⟨x₀, hx₀, hx₀ρ⟩ := Set.not_disjoint_iff.mp hdis
    have hx₀n : ‖x₀‖ < R - 1 := by simpa [openDisk] using hx₀ρ
    have hH0 : 0 ≤ H1Real S := ENNReal.toReal_nonneg
    obtain ⟨t₀, ht₀, hnear⟩ := exists_radius_near hS.1.measurableSet hfin (ρ := R - 1) (half_pos hε)
    have hq : (R - 1) * H1Real S / (H1Real S + ε / 2) < R - 1 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos hρ0 hε]
    have hlow : max ‖x₀‖ (max (max t₀ (R - 1 - ε)) ((R - 1) * H1Real S / (H1Real S + ε / 2))) < R - 1 :=
      max_lt hx₀n (max_lt (max_lt ht₀ (by linarith)) hq)
    obtain ⟨t, ⟨htl, htρ⟩, hslice⟩ := exists_finite_slice hS.1 hfin 0 hlow
    have ht1 : ‖x₀‖ < t := (le_max_left _ _).trans_lt htl
    have ht2 : t₀ < t := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt htl
    have ht4 : R - 1 - ε < t := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt htl
    have ht3 : (R - 1) * H1Real S / (H1Real S + ε / 2) < t :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt htl
    have ht0 : 0 < t := (norm_nonneg _).trans_lt ht1
    have hkey : (R - 1) / t * H1Real S ≤ H1Real S + ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
      rw [div_lt_iff₀ (by linarith)] at ht3
      linarith
    obtain ⟨F, hF1, hF2, hF3⟩ := exists_forest_of_slice hR hS hsub hfin hx₀ ht1 htρ hslice
    refine ⟨F, by linarith, hF2.trans ?_, fun j z hz => ?_⟩
    swap
    · obtain ⟨s, ⟨hs, hst⟩, rfl⟩ := hF3 j hz
      have hst' : t ≤ ‖s‖ := by simpa using hst
      exact ⟨s, hs, (dist_pushOut_le ht0 htρ hst').trans (by linarith)⟩
    have hHt := hnear t ht2.le
    have hHtS : H1Real (S \ Metric.ball 0 t) ≤ H1Real S :=
      ENNReal.toReal_mono hfin (MeasureTheory.measure_mono Set.sdiff_subset)
    have hfac : 0 ≤ (R - 1) / t - 1 := by
      rw [sub_nonneg, le_div_iff₀ ht0]
      linarith
    have h5 := mul_le_mul_of_nonneg_left hHtS hfac
    have h6 : H1Real (S \ openDisk (R - 1)) = H1Real (S \ Metric.ball 0 (R - 1)) := rfl
    rw [h6]
    nlinarith

section Carrier

variable {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S)

/-- Every vertex of a full tree has a neighbour. -/
theorem exists_adj_of_isFull (hT : T.IsFull) (v : Fin (k + T.nSteiner)) : ∃ w, T.graph.Adj v w := by
  classical
  have key : 0 < T.deg v := by
    rcases lt_or_ge v.val k with h | h
    · have h1 := hT.2.1 ⟨v.val, h⟩
      have h2 : (⟨(⟨v.val, h⟩ : Fin k).val, Nat.lt_add_right T.nSteiner h⟩ : Fin (k + T.nSteiner)) = v := Fin.ext rfl
      rw [h2] at h1
      omega
    · have hj : v.val - k < T.nSteiner := by have := v.isLt; omega
      have h1 := (hT.2.2 ⟨v.val - k, hj⟩).2.1
      have h2 : (⟨k + (⟨v.val - k, hj⟩ : Fin T.nSteiner).val, Nat.add_lt_add_left hj k⟩ :
          Fin (k + T.nSteiner)) = v := Fin.ext (by simp; omega)
      simp only [h2] at h1
      omega
  unfold CircleSteinerTree.deg at key
  obtain ⟨w, hw⟩ := Finset.card_pos.mp key
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

/-- The vertices lie on the drawn tree. -/
theorem pos_mem_carrier (hT : T.IsFull) (v : Fin (k + T.nSteiner)) : T.pos v ∈ T.carrier := by
  obtain ⟨w, hw⟩ := exists_adj_of_isFull T hT v
  exact ⟨v, w, hw, left_mem_segment ℝ _ _⟩

/-- The terminals lie on the drawn tree. -/
theorem terminal_mem_carrier (hT : T.IsFull) (i : Fin k) : unitPt (S.angle i) ∈ T.carrier := by
  rw [← T.pos_terminal i]
  exact pos_mem_carrier T hT _

/-- A closed segment in the plane is compact. -/
theorem isCompact_segment_plane (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- The drawn tree is compact. -/
theorem isCompact_carrier : IsCompact T.carrier := by
  have h : T.carrier = ⋃ e : {p : Fin (k + T.nSteiner) × Fin (k + T.nSteiner) // T.graph.Adj p.1 p.2},
      segment ℝ (T.pos e.1.1) (T.pos e.1.2) := by
    ext z
    simp only [CircleSteinerTree.carrier, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨u, v, huv, hz⟩
      exact ⟨⟨(u, v), huv⟩, hz⟩
    · rintro ⟨⟨⟨u, v⟩, huv⟩, hz⟩
      exact ⟨u, v, huv, hz⟩
  rw [h]
  exact isCompact_iUnion fun e => isCompact_segment_plane _ _

/-- The drawn tree is connected. -/
theorem isConnected_carrier (hT : T.IsFull) : IsConnected T.carrier := by
  have hk := S.hk
  let v₀ : Fin (k + T.nSteiner) := ⟨0, by omega⟩
  have hedge : ∀ u v, T.graph.Adj u v → segment ℝ (T.pos u) (T.pos v) ⊆ T.carrier :=
    fun u v huv z hz => ⟨u, v, huv, hz⟩
  have hjoin : ∀ v, JoinedIn T.carrier (T.pos v₀) (T.pos v) := by
    have key : ∀ (a b : Fin (k + T.nSteiner)) (_ : T.graph.Walk a b), JoinedIn T.carrier (T.pos a) (T.pos b) := by
      intro a b p
      induction p with
      | nil => exact JoinedIn.refl (pos_mem_carrier T hT _)
      | cons h p ih => exact (JoinedIn.of_segment_subset (hedge _ _ h)).trans ih
    intro v
    obtain ⟨p⟩ := T.isTree.connected.preconnected v₀ v
    exact key _ _ p
  refine IsPathConnected.isConnected ⟨T.pos v₀, pos_mem_carrier T hT _, ?_⟩
  rintro z ⟨u, v, huv, hz⟩
  refine (hjoin u).trans (JoinedIn.of_segment_subset ?_)
  exact ((convex_segment (T.pos u) (T.pos v)).segment_subset (left_mem_segment ℝ _ _) hz).trans (hedge u v huv)

/-- The drawn tree lies in the closed unit disk. -/
theorem norm_le_one_of_mem_carrier {z : ℂ} (hz : z ∈ T.carrier) : ‖z‖ ≤ 1 := by
  obtain ⟨u, v, -, hz⟩ := hz
  have h := (convex_closedBall (0 : ℂ) 1).segment_subset (mem_closedBall_zero_iff.mpr (T.pos_in_disk u))
    (mem_closedBall_zero_iff.mpr (T.pos_in_disk v)) hz
  exact mem_closedBall_zero_iff.mp h

/-- The drawn tree meets the unit circle only in its terminals. -/
theorem finite_carrier_circle (hP : T.IsPlanar) : {z ∈ T.carrier | 1 ≤ ‖z‖}.Finite := by
  refine (Set.finite_range T.pos).subset ?_
  rintro z ⟨⟨u, v, huv, hz⟩, hn⟩
  rw [segment_eq_image] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  rcases h0.eq_or_lt with h0 | h0
  · exact ⟨u, by simp [← h0]⟩
  rcases h1.eq_or_lt with h1 | h1
  · exact ⟨v, by simp [h1]⟩
  · exact absurd (hP.2 u v huv θ ⟨h0, h1⟩) (not_lt.mpr hn)

/-- Two edges of a full tree at one vertex meet only there: the vertex is a free point with three directions
    at 120 degrees. -/
theorem segment_inter_at_vertex (hT : T.IsFull) {u v w : Fin (k + T.nSteiner)} (hv : T.graph.Adj u v)
    (hw : T.graph.Adj u w) (hvw : v ≠ w) :
    segment ℝ (T.pos u) (T.pos v) ∩ segment ℝ (T.pos u) (T.pos w) ⊆ {T.pos u} := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin (k + T.nSteiner)), N = Finset.univ.filter (fun x => T.graph.Adj u x) :=
    ⟨_, rfl⟩
  have hvN : v ∈ N := by rw [hN]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hwN : w ∈ N := by rw [hN]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  have hdeg : T.deg u = N.card := by
    rw [hN]
    unfold CircleSteinerTree.deg
    congr 1
  have htwo : 2 ≤ N.card := by
    have : ({v, w} : Finset _).card = 2 := Finset.card_pair hvw
    rw [← this]
    exact Finset.card_le_card (Finset.insert_subset hvN (Finset.singleton_subset_iff.mpr hwN))
  -- `u` is a free point
  have hku : k ≤ u.val := by
    by_contra hlt
    push Not at hlt
    have h1 := hT.2.1 ⟨u.val, hlt⟩
    have h2 : (⟨(⟨u.val, hlt⟩ : Fin k).val, Nat.lt_add_right T.nSteiner hlt⟩ : Fin (k + T.nSteiner)) = u := Fin.ext rfl
    rw [h2] at h1
    omega
  have hj : u.val - k < T.nSteiner := by have := u.isLt; omega
  have hfree := hT.2.2 ⟨u.val - k, hj⟩
  have hu : (⟨k + (⟨u.val - k, hj⟩ : Fin T.nSteiner).val, Nat.add_lt_add_left hj k⟩ :
      Fin (k + T.nSteiner)) = u := Fin.ext (by simp; omega)
  simp only [hu] at hfree
  obtain ⟨-, hdeg3, hbal⟩ := hfree
  let e : Fin (k + T.nSteiner) → ℂ := fun x => (1 / dist (T.pos x) (T.pos u)) • (T.pos x - T.pos u)
  have hbal' : ∑ x ∈ N, e x = 0 := by
    rw [hN]
    convert hbal using 2
  have hpos : ∀ x ∈ N, 0 < dist (T.pos x) (T.pos u) := by
    intro x hx
    rw [hN] at hx
    exact dist_pos.mpr (hT.1 _ _ (Finset.mem_filter.mp hx).2).symm
  have hnorm : ∀ x ∈ N, ‖e x‖ = 1 := by
    intro x hx
    have h := hpos x hx
    simp only [e]
    rw [norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity), one_div_mul_cancel h.ne']
  have hwN' : w ∈ N.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwN⟩
  have hcard1 : ((N.erase v).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hwN', Finset.card_erase_of_mem hvN]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
  have hxN : x ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x))
  have hsum : e v + (e w + e x) = 0 := by
    rw [← hbal', ← Finset.add_sum_erase N e hvN, ← Finset.add_sum_erase (N.erase v) e hwN', hx,
      Finset.sum_singleton]
  rintro z ⟨hz1, hz2⟩
  rw [segment_eq_image'] at hz1 hz2
  obtain ⟨a, ⟨ha0, -⟩, haz⟩ := hz1
  obtain ⟨b, ⟨hb0, -⟩, hbz⟩ := hz2
  rw [Set.mem_singleton_iff]
  by_contra hne
  have haz' : z - T.pos u = (a * dist (T.pos v) (T.pos u)) • e v := by
    have h := (hpos v hvN).ne'
    simp only [e]
    rw [smul_smul, mul_assoc, mul_one_div_cancel h, mul_one, ← haz]
    simp
  have hbz' : z - T.pos u = (b * dist (T.pos w) (T.pos u)) • e w := by
    have h := (hpos w hwN).ne'
    simp only [e]
    rw [smul_smul, mul_assoc, mul_one_div_cancel h, mul_one, ← hbz]
    simp
  have hzpos : 0 < ‖z - T.pos u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hna : ‖z - T.pos u‖ = a * dist (T.pos v) (T.pos u) := by
    rw [haz', norm_smul, hnorm v hvN, mul_one, Real.norm_of_nonneg (mul_nonneg ha0 dist_nonneg)]
  have hnb : ‖z - T.pos u‖ = b * dist (T.pos w) (T.pos u) := by
    rw [hbz', norm_smul, hnorm w hwN, mul_one, Real.norm_of_nonneg (mul_nonneg hb0 dist_nonneg)]
  rw [← hna] at haz'
  rw [← hnb] at hbz'
  have hevw : e v = e w := smul_right_injective ℂ hzpos.ne' (haz'.symm.trans hbz')
  have hex : e x = -((2 : ℝ) • e v) := by
    rw [← hevw] at hsum
    have h2 : (2 : ℝ) • e v = e v + e v := two_smul ℝ _
    rw [h2]
    linear_combination hsum
  have hc := hnorm x hxN
  rw [hex, norm_neg, norm_smul, hnorm v hvN] at hc
  norm_num at hc

/-- The length of a tree is the sum over its edges, each counted once. -/
theorem length_eq_sum_lt [DecidableRel T.graph.Adj] :
    T.length = ∑ p ∈ (Finset.univ : Finset (Fin (k + T.nSteiner) × Fin (k + T.nSteiner))).filter
      (fun p => p.1 < p.2 ∧ T.graph.Adj p.1 p.2), dist (T.pos p.1) (T.pos p.2) := by
  let g : Fin (k + T.nSteiner) × Fin (k + T.nSteiner) → ℝ := fun p =>
    if T.graph.Adj p.1 p.2 then dist (T.pos p.1) (T.pos p.2) else 0
  have hsym : ∀ p, g p.swap = g p := by
    intro p
    simp only [g, Prod.fst_swap, Prod.snd_swap, T.graph.adj_comm p.2 p.1, dist_comm (T.pos p.2)]
  have hlen : T.length = (1 / 2 : ℝ) * ∑ p, g p := by
    rw [Fintype.sum_prod_type]
    unfold CircleSteinerTree.length
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [g]
    congr
  have hsplit : ∑ p, g p = ∑ p, (if p.1 < p.2 then g p else 0) + ∑ p, (if p.2 < p.1 then g p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.not_gt]
    · simp [g, h]
    · simp [h, h.not_gt]
  have hswap : ∑ p, (if p.2 < p.1 then g p else 0) = ∑ p, (if p.1 < p.2 then g p else 0) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin (k + T.nSteiner)) (Fin (k + T.nSteiner)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsym]
  rw [hlen, hsplit, hswap, Finset.sum_filter]
  have : ∀ p : Fin (k + T.nSteiner) × Fin (k + T.nSteiner), (if p.1 < p.2 then g p else 0) =
      if p.1 < p.2 ∧ T.graph.Adj p.1 p.2 then dist (T.pos p.1) (T.pos p.2) else 0 := by
    intro p
    by_cases h1 : p.1 < p.2 <;> by_cases h2 : T.graph.Adj p.1 p.2 <;> simp [g, h1, h2]
  simp only [this]
  ring

/-- The length of the drawn tree is the length of the tree. -/
theorem H1_carrier (hT : T.IsFull) (hP : T.IsPlanar) : H1 T.carrier = ENNReal.ofReal T.length := by
  classical
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (one_pos : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin (k + T.nSteiner) × Fin (k + T.nSteiner)), E = Finset.univ.filter
      (fun p => p.1 < p.2 ∧ T.graph.Adj p.1 p.2) := ⟨_, rfl⟩
  have hmem : ∀ p, p ∈ E ↔ p.1 < p.2 ∧ T.graph.Adj p.1 p.2 := by
    intro p
    rw [hE]
    simp
  have hcar : T.carrier = ⋃ p ∈ E, segment ℝ (T.pos p.1) (T.pos p.2) := by
    ext z
    simp only [CircleSteinerTree.carrier, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hmem]
    constructor
    · rintro ⟨u, v, huv, hz⟩
      rcases lt_trichotomy u v with h | h | h
      · exact ⟨(u, v), ⟨h, huv⟩, hz⟩
      · exact absurd h huv.ne
      · exact ⟨(v, u), ⟨h, huv.symm⟩, by rwa [segment_symm]⟩
    · rintro ⟨p, ⟨-, hp⟩, hz⟩
      exact ⟨p.1, p.2, hp, hz⟩
  have hdis : Set.Pairwise (E : Set (Fin (k + T.nSteiner) × Fin (k + T.nSteiner)))
      (Function.onFun (MeasureTheory.AEDisjoint (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)))
        fun p => segment ℝ (T.pos p.1) (T.pos p.2)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
    rw [Finset.mem_coe, hmem] at hp hq
    obtain ⟨hab, hAab⟩ := hp
    obtain ⟨hcd, hAcd⟩ := hq
    simp only at hab hcd hAab hAcd
    have hfin : ∀ x : ℂ, segment ℝ (T.pos a) (T.pos b) ∩ segment ℝ (T.pos c) (T.pos d) ⊆ {x} →
        (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ))
          (segment ℝ (T.pos a) (T.pos b) ∩ segment ℝ (T.pos c) (T.pos d)) = 0 := fun x hx =>
      ((Set.finite_singleton x).subset hx).measure_zero _
    change (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ))
      (segment ℝ (T.pos a) (T.pos b) ∩ segment ℝ (T.pos c) (T.pos d)) = 0
    by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h => hpq (by rw [h])
      exact hfin _ (segment_inter_at_vertex T hT hAab hAcd hbd)
    by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => absurd (h ▸ hab) hcd.not_gt
      apply hfin (T.pos a)
      rw [segment_symm ℝ (T.pos c)]
      exact segment_inter_at_vertex T hT hAab hAcd.symm hbc
    by_cases hbc : b = c
    · subst hbc
      apply hfin (T.pos b)
      rw [segment_symm ℝ (T.pos a)]
      exact segment_inter_at_vertex T hT hAab.symm hAcd had
    by_cases hbd : b = d
    · subst hbd
      apply hfin (T.pos b)
      rw [segment_symm ℝ (T.pos a), segment_symm ℝ (T.pos c)]
      exact segment_inter_at_vertex T hT hAab.symm hAcd.symm hac
    · have hnone : ({a, b} : Set (Fin (k + T.nSteiner))) ∩ {c, d} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and, not_or]
        rintro (rfl | rfl)
        · exact ⟨hac, had⟩
        · exact ⟨hbc, hbd⟩
      have hempty : segment ℝ (T.pos a) (T.pos b) ∩ segment ℝ (T.pos c) (T.pos d) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨h1, h2⟩
        rw [segment_eq_image] at h1 h2
        obtain ⟨t₁, ht₁, h1⟩ := h1
        obtain ⟨t₂, ht₂, h2⟩ := h2
        exact hP.1 a b c d hAab hAcd hnone t₁ ht₁ t₂ ht₂ (h1.trans h2.symm)
      rw [hempty, MeasureTheory.measure_empty]
  have hmeas := MeasureTheory.measure_biUnion_finset₀ hdis fun p _ =>
    (isCompact_segment_plane (T.pos p.1) (T.pos p.2)).measurableSet.nullMeasurableSet
  unfold H1
  rw [hcar, hmeas, length_eq_sum_lt T, ENNReal.ofReal_sum_of_nonneg fun p _ => dist_nonneg, ← hE]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MeasureTheory.hausdorffMeasure_segment, edist_dist]

/-- Lengths of trees are not negative. -/
theorem length_nonneg : 0 ≤ T.length := by
  classical
  rw [length_eq_sum_lt T]
  exact Finset.sum_nonneg fun p _ => dist_nonneg

end Carrier

/-- The planar set of a finite forest is a compact connected covering set, and its length is the total length. -/
theorem toSet_isCompetitor {R : ℝ} (hR : 1 < R) (F : FiniteForest R) :
    IsCompetitor R 1 F.toSet ∧ F.toSet ⊆ closedDisk R ∧ H1Real F.toSet = F.totalLen := by
  classical
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (one_pos : (0 : ℝ) < 1)
  have hρ0 : 0 < R - 1 := by linarith
  let σ : ℂ → ℂ := fun z => (R - 1) • z
  have hσc : Continuous σ := continuous_const_smul _
  have hσn : ∀ z, ‖σ z‖ = (R - 1) * ‖z‖ := fun z => by
    simp only [σ]
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
  have hσinj : Function.Injective σ := smul_right_injective ℂ hρ0.ne'
  let P : Fin F.m ⊕ Fin F.r → Set ℂ := Sum.elim F.extComp fun i => σ '' (F.tree i).carrier
  have hset : F.toSet = ⋃ a, P a := by
    ext z
    simp only [FiniteForest.toSet, Set.mem_union, Set.mem_iUnion, Sum.exists, P, Sum.elim_inl, Sum.elim_inr, σ]
  have hPc : ∀ a, IsCompact (P a) := by
    rintro (j | i)
    · exact F.ext_compact j
    · exact (isCompact_carrier (F.tree i)).image hσc
  have hPconn : ∀ a, IsConnected (P a) := by
    rintro (j | i)
    · exact F.ext_connected j
    · exact (isConnected_carrier (F.tree i) (F.tree_full i)).image _ hσc.continuousOn
  have hPdisk : ∀ a, P a ⊆ closedDisk R := by
    rintro (j | i)
    · exact (F.ext_in_annulus j).trans Set.inter_subset_left
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := norm_le_one_of_mem_carrier (F.tree i) hz
      rw [closedDisk, mem_closedBall_zero_iff, hσn]
      nlinarith [norm_nonneg z]
  have hcircle : ∀ i, (σ '' {z ∈ (F.tree i).carrier | 1 ≤ ‖z‖}).Finite := fun i =>
    (finite_carrier_circle (F.tree i) (F.tree_planar i)).image _
  have hadj : ∀ a b, (incidenceGraph F.owner).Adj a b → (P a ∩ P b).Nonempty := by
    have hpt : ∀ i ℓ, (R - 1) • unitPt ((F.terms i).angle ℓ) ∈ P (Sum.inl (F.owner i ℓ)) ∩ P (Sum.inr i) :=
      fun i ℓ => ⟨F.attached i ℓ, ⟨_, terminal_mem_carrier (F.tree i) (F.tree_full i) ℓ, rfl⟩⟩
    rintro a b (⟨i, ℓ, rfl, rfl⟩ | ⟨i, ℓ, rfl, rfl⟩)
    · exact ⟨_, hpt i ℓ⟩
    · exact ⟨_, (hpt i ℓ).symm⟩
  have : Nonempty (Fin F.m ⊕ Fin F.r) := F.isTree.connected.nonempty
  have hconn : IsConnected F.toSet := by
    rw [hset]
    refine IsConnected.iUnion_of_reflTransGen hPconn fun a b => ?_
    have h := (SimpleGraph.reachable_iff_reflTransGen a b).mp (F.isTree.connected.preconnected a b)
    exact Relation.ReflTransGen.mono hadj _ _ h
  have hdisj : Pairwise (Function.onFun
      (MeasureTheory.AEDisjoint (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ))) P) := by
    have hmixed : ∀ j i, (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ))
        (F.extComp j ∩ σ '' (F.tree i).carrier) = 0 := by
      intro j i
      refine ((hcircle i).subset ?_).measure_zero _
      rintro _ ⟨hz1, ⟨z, hz, rfl⟩⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have h1 : R - 1 ≤ ‖σ z‖ := by simpa [omegaExt, openDisk] using (F.ext_in_annulus j hz1).2
      rw [hσn] at h1
      nlinarith
    rintro (j | i) (j' | i') hab
    · have h := F.ext_disjoint (fun h => hab (by rw [h]) : j ≠ j')
      exact h.aedisjoint
    · exact hmixed j i'
    · change (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ)) (σ '' (F.tree i).carrier ∩ F.extComp j') = 0
      rw [Set.inter_comm]
      exact hmixed j' i
    · change (MeasureTheory.Measure.hausdorffMeasure (1 : ℝ))
        (σ '' (F.tree i).carrier ∩ σ '' (F.tree i').carrier) = 0
      have hii : i ≠ i' := fun h => hab (by rw [h])
      refine ((hcircle i).subset ?_).measure_zero _
      rintro _ ⟨⟨z, hz, rfl⟩, ⟨w, hw, hwz⟩⟩
      have hwz' : w = z := hσinj hwz
      subst hwz'
      refine ⟨w, ⟨hz, ?_⟩, rfl⟩
      by_contra hlt
      push Not at hlt
      have hball : w ∈ openDisk 1 := by simpa [openDisk] using hlt
      exact Set.disjoint_left.mp (F.trees_disjoint hii) ⟨hz, hball⟩ ⟨hw, hball⟩
  have hH1 : H1 F.toSet = ∑ j, H1 (F.extComp j) + ∑ i, H1 (σ '' (F.tree i).carrier) := by
    unfold H1
    rw [hset, MeasureTheory.measure_iUnion₀ hdisj fun a => (hPc a).measurableSet.nullMeasurableSet,
      tsum_fintype, Fintype.sum_sum_type]
    rfl
  have htree : ∀ i, H1 (σ '' (F.tree i).carrier) = ENNReal.ofReal ((R - 1) * (F.tree i).length) := by
    intro i
    rw [H1_smulSet hρ0, H1_carrier (F.tree i) (F.tree_full i) (F.tree_planar i), ENNReal.ofReal_mul hρ0.le]
  refine ⟨⟨?_, hconn, ?_⟩, ?_, ?_⟩
  · rw [hset]
    exact isCompact_iUnion hPc
  · intro Q hQ
    obtain ⟨p, hp, hpQ⟩ := F.ext_covers Q hQ
    exact ⟨p, Or.inl hp, hpQ⟩
  · rw [hset]
    exact Set.iUnion_subset hPdisk
  · unfold H1Real FiniteForest.totalLen
    rw [hH1]
    simp only [htree]
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun j _ => F.ext_finite j)
        (ENNReal.sum_ne_top.mpr fun i _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum fun j _ => F.ext_finite j, ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg hρ0.le (length_nonneg _))

end MPSHorseshoe.Forest
end
