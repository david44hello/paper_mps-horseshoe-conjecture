/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Planar.Pieces
public import MPSHorseshoe.Planar.Slices
public import MPSHorseshoe.Planar.Radial
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets

/-!
# Outer parts and inner set of a covering set that enters the inner disk
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Planar

/-- The norm of the radial pushout. -/
theorem norm_pushOut {ρ t : ℝ} (ht : 0 < t) (htρ : t < ρ) (z : ℂ) :
    ‖pushOut ρ t z‖ = if ‖z‖ ≤ t then ρ / t * ‖z‖ else max ρ ‖z‖ := by
  have hρ : 0 < ρ := ht.trans htρ
  unfold pushOut
  split_ifs with h1 h2
  · rw [norm_smul, Real.norm_of_nonneg (div_pos hρ ht).le]
  · have hz : 0 < ‖z‖ := ht.trans (not_le.mp h1)
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hz).le, div_mul_cancel₀ _ hz.ne', max_eq_left h2]
  · rw [max_eq_right (not_le.mp h2).le]

/-- The radial pushout does not move points outside the open disk of radius `ρ`. -/
theorem pushOut_of_le {ρ t : ℝ} (ht : 0 < t) (htρ : t < ρ) {z : ℂ} (hz : ρ ≤ ‖z‖) :
    pushOut ρ t z = z := by
  have hρ : 0 < ρ := ht.trans htρ
  unfold pushOut
  split_ifs with h1 h2
  · exact absurd (h1.trans_lt htρ) (not_lt.mpr hz)
  · rw [le_antisymm h2 hz, div_self hρ.ne', one_smul]
  · rfl

/-- The projection to a closed disk lands in the closed disk. -/
theorem norm_projClosedDisk_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖projClosedDisk ρ z‖ ≤ ρ := by
  unfold projClosedDisk
  split_ifs with h
  · exact h
  · have hz : 0 < ‖z‖ := hρ.trans (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hz).le, div_mul_cancel₀ _ hz.ne']

/-- The length of the image under the radial pushout. -/
theorem H1_pushOut_le {ρ t : ℝ} (ht : 0 < t) (htρ : t < ρ) (A : Set ℂ) :
    H1 (pushOut ρ t '' A) ≤ ENNReal.ofReal (ρ / t) * H1 A := by
  have h := (lipschitz_pushOut ht htρ.le).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) A
  rw [ENNReal.rpow_one] at h
  exact h

/-- A set of finite length is divided by a circle that it meets in finitely many points. -/
theorem H1_split_ball {S : Set ℂ} {t : ℝ} (hslice : (S ∩ Metric.sphere 0 t).Finite) :
    H1 (S \ Metric.ball 0 t) + H1 (S ∩ Metric.closedBall 0 t) = H1 S := by
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (one_pos : (0 : ℝ) < 1)
  have hzero : H1 (S ∩ Metric.sphere 0 t) = 0 := hslice.measure_zero _
  have hsplit : H1 (S ∩ Metric.ball 0 t) + H1 (S \ Metric.ball 0 t) = H1 S :=
    MeasureTheory.measure_inter_add_sdiff S Metric.isOpen_ball.measurableSet
  have hball : H1 (S ∩ Metric.closedBall 0 t) = H1 (S ∩ Metric.ball 0 t) := by
    apply le_antisymm
    · have hset : S ∩ Metric.closedBall 0 t = (S ∩ Metric.ball 0 t) ∪ (S ∩ Metric.sphere 0 t) := by
        rw [← Set.inter_union_distrib_left, Metric.ball_union_sphere]
      calc H1 (S ∩ Metric.closedBall 0 t)
          ≤ H1 (S ∩ Metric.ball 0 t) + H1 (S ∩ Metric.sphere 0 t) := by
            rw [hset]; exact MeasureTheory.measure_union_le _ _
        _ = H1 (S ∩ Metric.ball 0 t) := by rw [hzero, add_zero]
    · exact MeasureTheory.measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  rw [hball, add_comm, hsplit]

/-- Let `S` be a compact connected covering set of finite length in the closed disk that contains a point `x₀` with
    `‖x₀‖ < t < ρ = R - 1` and meets the circle of radius `t` in finitely many points. After the radial pushout from `t` to
    `ρ` there are finitely many disjoint compact connected outer parts `D j` that cover the outer circle, none of which can
    be left out, and a compact inner set `I` in the closed disk of radius `ρ` such that everything together is connected and
    not longer than `(ρ / t) ℋ¹(S)`. The outer parts come from the part of `S` outside the open disk of radius `t`. -/
theorem exists_split {R : ℝ} (hR : 1 < R) {S : Set ℂ} (hS : IsCompetitor R 1 S) (hsub : S ⊆ closedDisk R)
    (hfin : H1 S ≠ ⊤) {x₀ : ℂ} (hx₀ : x₀ ∈ S) {t : ℝ} (ht : ‖x₀‖ < t) (htρ : t < R - 1)
    (hslice : (S ∩ Metric.sphere 0 t).Finite) :
    ∃ (m : ℕ) (D : Fin m → Set ℂ) (I : Set ℂ), 1 ≤ m ∧
      (∀ j, IsCompact (D j)) ∧ (∀ j, IsConnected (D j)) ∧
      (∀ j, D j ⊆ closedDisk R ∩ omegaExt (R - 1)) ∧ (∀ j, H1 (D j) ≠ ⊤) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧ CoversCircle R 1 (⋃ j, D j) ∧
      (∀ j, ¬CoversCircle R 1 (⋃ j' ∈ Finset.univ.erase j, D j')) ∧
      IsCompact I ∧ I ⊆ closedDisk (R - 1) ∧ IsConnected ((⋃ j, D j) ∪ I) ∧ H1 I ≠ ⊤ ∧
      (∑ j, H1Real (D j)) + H1Real I ≤ (R - 1) / t * H1Real S ∧
      (∑ j, H1Real (D j)) ≤ (R - 1) / t * H1Real (S \ Metric.ball 0 t) ∧
      (∀ j, D j ⊆ pushOut (R - 1) t '' (S \ Metric.ball 0 t)) := by
  classical
  have ht0 : 0 < t := lt_of_le_of_lt (norm_nonneg _) ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R - 1 := ⟨_, rfl⟩
  rw [← hρ] at htρ ⊢
  have hρ0 : 0 < ρ := ht0.trans htρ
  have hRpos : 0 < R := by linarith
  have hρR : ρ ≤ R := by linarith
  have hc0 : 0 ≤ ρ / t := (div_pos hρ0 ht0).le
  have hcont : Continuous (pushOut ρ t) := (lipschitz_pushOut ht0 htρ.le).continuous
  -- the pushed set and its parts
  obtain ⟨St, hSt⟩ : ∃ St : Set ℂ, St = pushOut ρ t '' S := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Set ℂ, A = St ∩ omegaExt ρ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set ℂ, B = pushOut ρ t '' (S ∩ Metric.closedBall 0 t) := ⟨_, rfl⟩
  have hmemΩ : ∀ z : ℂ, z ∈ omegaExt ρ ↔ ρ ≤ ‖z‖ := by
    intro z
    simp [omegaExt, openDisk]
  have hStc : IsCompact St := hSt ▸ hS.1.image hcont
  have hStconn : IsConnected St := hSt ▸ hS.2.1.image _ hcont.continuousOn
  have hAcl : IsClosed A := hA ▸ hStc.isClosed.inter Metric.isOpen_ball.isClosed_compl
  have hAc : IsCompact A := hStc.of_isClosed_subset hAcl (hA ▸ Set.inter_subset_left)
  have hBc : IsCompact B := hB ▸ (hS.1.inter_right Metric.isClosed_closedBall).image hcont
  have hsmall : ∀ s : ℂ, ‖s‖ ≤ t → ‖pushOut ρ t s‖ = ρ / t * ‖s‖ := by
    intro s hs
    rw [norm_pushOut ht0 htρ, ite_eq_left hs]
  have hlarge : ∀ s : ℂ, t < ‖s‖ → ρ ≤ ‖pushOut ρ t s‖ := by
    intro s hs
    rw [norm_pushOut ht0 htρ, ite_eq_right (not_le.mpr hs)]
    exact le_max_left _ _
  have hscale : ∀ x : ℝ, ρ ≤ ρ / t * x ↔ t ≤ x := by
    intro x
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
    exact mul_le_mul_iff_right₀ hρ0
  have hAsub : A ⊆ pushOut ρ t '' (S \ Metric.ball 0 t) := by
    rw [hA, hSt]
    rintro z ⟨⟨s, hs, rfl⟩, hz⟩
    refine ⟨s, ⟨hs, fun hst => ?_⟩, rfl⟩
    rw [mem_ball_zero_iff] at hst
    rw [hmemΩ, hsmall s hst.le, hscale] at hz
    exact absurd hst (not_lt.mpr hz)
  have hBdisk : B ⊆ closedDisk ρ := by
    rw [hB]
    rintro z ⟨s, ⟨-, hst⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hst
    rw [closedDisk, mem_closedBall_zero_iff, hsmall s hst]
    calc ρ / t * ‖s‖ ≤ ρ / t * t := mul_le_mul_of_nonneg_left hst hc0
      _ = ρ := div_mul_cancel₀ _ ht0.ne'
  have hStBA : St = B ∪ A := by
    apply Set.Subset.antisymm
    · intro z hz
      have hz' := hz
      rw [hSt] at hz'
      obtain ⟨s, hs, rfl⟩ := hz'
      rcases le_or_gt ‖s‖ t with h | h
      · exact Or.inl (hB ▸ ⟨s, ⟨hs, mem_closedBall_zero_iff.mpr h⟩, rfl⟩)
      · exact Or.inr (hA ▸ ⟨hz, (hmemΩ _).mpr (hlarge s h)⟩)
    · apply Set.union_subset
      · rw [hB, hSt]
        exact Set.image_mono Set.inter_subset_left
      · rw [hA]
        exact Set.inter_subset_left
  have hdiffB : St \ A ⊆ B := by
    rintro z ⟨hz, hzA⟩
    rw [hStBA] at hz
    exact hz.resolve_right hzA
  have hPfin : (pushOut ρ t '' (S ∩ Metric.sphere 0 t)).Finite := hslice.image _
  have hclP : closure (St \ A) ∩ A ⊆ pushOut ρ t '' (S ∩ Metric.sphere 0 t) := by
    rintro z ⟨hz, hzA⟩
    have hzB : z ∈ B := closure_minimal hdiffB hBc.isClosed hz
    rw [hB] at hzB
    obtain ⟨s, ⟨hs, hst⟩, rfl⟩ := hzB
    rw [mem_closedBall_zero_iff] at hst
    rw [hA] at hzA
    have h2 := hzA.2
    rw [hmemΩ, hsmall s hst, hscale] at h2
    exact ⟨s, ⟨hs, mem_sphere_zero_iff_norm.mpr (le_antisymm hst h2)⟩, rfl⟩
  have hne : (St \ A).Nonempty := by
    refine ⟨pushOut ρ t x₀, hSt ▸ ⟨x₀, hx₀, rfl⟩, fun h => ?_⟩
    rw [hA] at h
    have h2 := h.2
    rw [hmemΩ, hsmall x₀ ht.le, hscale] at h2
    exact absurd ht (not_lt.mpr h2)
  obtain ⟨n, D', -, hDc, hDconn, hDdisj, hDU, -⟩ :=
    exists_pieces hStc hStconn hAcl (hA ▸ Set.inter_subset_left) hPfin hclP hne
  have hDA : ∀ k, D' k ⊆ A := fun k => hDU ▸ Set.subset_iUnion D' k
  -- the pieces cover the outer circle
  have hcovA : CoversCircle R 1 A := by
    intro Q hQ
    obtain ⟨p, hp, hpQ⟩ := hS.2.2 Q hQ
    have hQn : ‖Q‖ = R := by simpa [circleSet] using hQ
    have hpn : ρ ≤ ‖p‖ := by
      have h1 : ‖Q‖ - ‖p‖ ≤ ‖Q - p‖ := norm_sub_norm_le Q p
      rw [← dist_eq_norm, dist_comm, hQn] at h1
      linarith
    refine ⟨p, ?_, hpQ⟩
    rw [hA, hSt]
    exact ⟨⟨p, hp, pushOut_of_le ht0 htρ hpn⟩, (hmemΩ p).mpr hpn⟩
  -- a smallest family of pieces that covers
  obtain ⟨J, hJcov, hJmin⟩ : ∃ J : Finset (Fin n), CoversCircle R 1 (⋃ k ∈ J, D' k) ∧
      ∀ J' : Finset (Fin n), CoversCircle R 1 (⋃ k ∈ J', D' k) → J.card ≤ J'.card := by
    have hun : (⋃ k ∈ (Finset.univ : Finset (Fin n)), D' k) = A := by
      rw [← hDU]
      simp
    have hnon : ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun J => CoversCircle R 1 (⋃ k ∈ J, D' k))).Nonempty :=
      ⟨Finset.univ, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hun]; exact hcovA⟩⟩
    obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image _ Finset.card hnon
    refine ⟨J, (Finset.mem_filter.mp hJ).2, fun J' hJ' => hmin J' ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩
  have hJone : 1 ≤ J.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro h
    rw [h] at hJcov
    obtain ⟨p, hp, -⟩ := hJcov (R : ℂ) (by simp [circleSet, abs_of_pos hRpos])
    simp at hp
  let e : Fin J.card ≃ J := J.equivFin.symm
  -- the other pieces
  obtain ⟨C, hC⟩ : ∃ C : Set ℂ, C = ⋃ k ∈ Jᶜ, D' k := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = ⋃ k ∈ J, D' k := ⟨_, rfl⟩
  have hCc : IsCompact C := hC ▸ Jᶜ.isCompact_biUnion fun k _ => hDc k
  have hUc : IsCompact U := hU ▸ J.isCompact_biUnion fun k _ => hDc k
  have hAUC : A = U ∪ C := by
    rw [← hDU, hU, hC]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_compl, exists_prop]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h : k ∈ J
      · exact Or.inl ⟨k, h, hk⟩
      · exact Or.inr ⟨k, h, hk⟩
    · rintro (⟨k, -, hk⟩ | ⟨k, -, hk⟩) <;> exact ⟨k, hk⟩
  have hUCdisj : ∀ z ∈ U, z ∉ C := by
    intro z hzU hzC
    rw [hU] at hzU
    rw [hC] at hzC
    simp only [Set.mem_iUnion, Finset.mem_compl, exists_prop] at hzU hzC
    obtain ⟨k, hk, hzk⟩ := hzU
    obtain ⟨l, hl, hzl⟩ := hzC
    have hkl : k ≠ l := fun h => hl (h ▸ hk)
    exact Set.disjoint_left.mp (hDdisj hkl) hzk hzl
  have hUe : (⋃ j, D' (e j)) = U := by
    rw [hU]
    ext z
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, (e j).2, hj⟩
    · rintro ⟨k, hk, hz⟩
      exact ⟨e.symm ⟨k, hk⟩, by simpa using hz⟩
  have hprojcont : Continuous (projClosedDisk ρ) := (Lane2.projClosedDisk_lipschitz_one hρ0).continuous
  -- lengths
  have hHA : H1 A ≤ ENNReal.ofReal (ρ / t) * H1 (S \ Metric.ball 0 t) :=
    (MeasureTheory.measure_mono hAsub).trans (H1_pushOut_le ht0 htρ _)
  have hHB : H1 B ≤ ENNReal.ofReal (ρ / t) * H1 (S ∩ Metric.closedBall 0 t) :=
    hB ▸ H1_pushOut_le ht0 htρ _
  have hsumD : ∑ k, H1 (D' k) = H1 A := by
    rw [← hDU]
    unfold H1
    rw [MeasureTheory.measure_iUnion hDdisj fun k => (hDc k).measurableSet, tsum_fintype]
  have hsumJ : ∑ j, H1 (D' (e j)) = ∑ k ∈ J, H1 (D' k) := by
    rw [Equiv.sum_comp e fun k : J => H1 (D' k), Finset.sum_coe_sort J fun k => H1 (D' k)]
  have hHC : H1 (projClosedDisk ρ '' C) ≤ ∑ k ∈ Jᶜ, H1 (D' k) := by
    refine (Lane2.projClosedDisk_H1_le hρ0 C).trans ?_
    rw [hC]
    exact MeasureTheory.measure_biUnion_finset_le _ _
  have hHI : H1 (B ∪ projClosedDisk ρ '' C) ≤ H1 B + ∑ k ∈ Jᶜ, H1 (D' k) :=
    (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl hHC)
  have hsumJA : ∑ j, H1 (D' (e j)) ≤ H1 A := by
    rw [hsumJ, ← hsumD]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
  have htotal : ∑ j, H1 (D' (e j)) + H1 (B ∪ projClosedDisk ρ '' C) ≤ ENNReal.ofReal (ρ / t) * H1 S := by
    calc ∑ j, H1 (D' (e j)) + H1 (B ∪ projClosedDisk ρ '' C)
        ≤ ∑ k ∈ J, H1 (D' k) + (H1 B + ∑ k ∈ Jᶜ, H1 (D' k)) := by
          rw [hsumJ]; exact add_le_add le_rfl hHI
      _ = H1 A + H1 B := by
          rw [← hsumD, ← Finset.sum_add_sum_compl J fun k => H1 (D' k)]
          ring
      _ ≤ ENNReal.ofReal (ρ / t) * H1 (S \ Metric.ball 0 t) +
            ENNReal.ofReal (ρ / t) * H1 (S ∩ Metric.closedBall 0 t) := add_le_add hHA hHB
      _ = ENNReal.ofReal (ρ / t) * H1 S := by rw [← mul_add, H1_split_ball hslice]
  have hcfin : ENNReal.ofReal (ρ / t) * H1 S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hsumfin : ∑ j, H1 (D' (e j)) ≠ ⊤ :=
    ne_top_of_le_ne_top hcfin (le_self_add.trans htotal)
  have hDfin : ∀ j, H1 (D' (e j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hsumfin (Finset.single_le_sum (f := fun j => H1 (D' (e j)))
      (fun _ _ => zero_le) (Finset.mem_univ j))
  have hIfin : H1 (B ∪ projClosedDisk ρ '' C) ≠ ⊤ :=
    ne_top_of_le_ne_top hcfin (le_add_self.trans htotal)
  have hsumReal : ∑ j, H1Real (D' (e j)) = (∑ j, H1 (D' (e j))).toReal := by
    rw [ENNReal.toReal_sum fun j _ => hDfin j]
    rfl
  refine ⟨J.card, fun j => D' (e j), B ∪ projClosedDisk ρ '' C, hJone, fun j => hDc _, fun j => hDconn _,
    ?_, hDfin, ?_, ?_, ?_, ?_, ?_, ?_, hIfin, ?_, ?_, ?_⟩
  · intro j z hz
    have hzA := hDA _ hz
    rw [hA] at hzA
    refine ⟨?_, hzA.2⟩
    have h1 := hzA.1
    rw [hSt] at h1
    obtain ⟨s, hs, rfl⟩ := h1
    have hsR : ‖s‖ ≤ R := by simpa [closedDisk] using hsub hs
    rw [closedDisk, mem_closedBall_zero_iff]
    rcases le_or_gt ‖s‖ t with h | h
    · have h3 : pushOut ρ t s ∈ B := hB ▸ ⟨s, ⟨hs, mem_closedBall_zero_iff.mpr h⟩, rfl⟩
      have h4 : ‖pushOut ρ t s‖ ≤ ρ := by simpa [closedDisk] using hBdisk h3
      exact h4.trans hρR
    · rw [norm_pushOut ht0 htρ, ite_eq_right (not_le.mpr h)]
      exact max_le hρR hsR
  · intro i j hij
    exact hDdisj fun h => hij (e.injective (Subtype.ext h))
  · rw [hUe, hU]
    exact hJcov
  · intro j hcov
    have hsub' : (⋃ j' ∈ Finset.univ.erase j, D' (e j')) ⊆ ⋃ k ∈ J.erase (e j), D' k := by
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨j', hj', hz⟩ := hz
      refine ⟨e j', Finset.mem_erase.mpr ⟨fun h => ?_, (e j').2⟩, hz⟩
      exact (Finset.mem_erase.mp hj').1 (e.injective (Subtype.ext h))
    have hcov' : CoversCircle R 1 (⋃ k ∈ J.erase (e j), D' k) := by
      intro Q hQ
      obtain ⟨p, hp, hpQ⟩ := hcov Q hQ
      exact ⟨p, hsub' hp, hpQ⟩
    have h1 := hJmin _ hcov'
    have h2 := Finset.card_erase_lt_of_mem (e j).2
    omega
  · exact hBc.union (hCc.image hprojcont)
  · refine Set.union_subset hBdisk ?_
    rintro _ ⟨z, -, rfl⟩
    rw [closedDisk, mem_closedBall_zero_iff]
    exact norm_projClosedDisk_le hρ0 z
  · -- one continuous map sends the pushed set onto the new set
    let g : ℂ → ℂ := fun z => if z ∈ C then projClosedDisk ρ z else z
    have hgid : ∀ z ∈ B ∪ U, g z = z := by
      intro z hz
      by_cases hzC : z ∈ C
      · have hzB : z ∈ B := hz.resolve_right fun h => hUCdisj z h hzC
        have hzn : ‖z‖ ≤ ρ := by simpa [closedDisk] using hBdisk hzB
        simp only [g, hzC, ite_true, projClosedDisk, hzn]
      · simp only [g, hzC, ite_false]
    have hgproj : ∀ z ∈ C, g z = projClosedDisk ρ z := fun z hz => by
      simp only [g, hz, ite_true]
    have hStU : St = (B ∪ U) ∪ C := by rw [hStBA, hAUC, Set.union_assoc]
    have hgcont : ContinuousOn g St := by
      rw [hStU]
      refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hgid)
        (hprojcont.continuousOn.congr hgproj) (hBc.union hUc).isClosed hCc.isClosed
    have himg : g '' St = (⋃ j, D' (e j)) ∪ (B ∪ projClosedDisk ρ '' C) := by
      rw [hStU, Set.image_union, Set.image_congr hgid, Set.image_congr hgproj, Set.image_id', hUe,
        ← Set.union_assoc, Set.union_comm U B]
    rw [← himg]
    exact hStconn.image g hgcont
  · rw [hsumReal]
    unfold H1Real
    rw [← ENNReal.toReal_add hsumfin hIfin]
    refine (ENNReal.toReal_mono hcfin htotal).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
  · rw [hsumReal]
    unfold H1Real
    have hfin' : ENNReal.ofReal (ρ / t) * H1 (S \ Metric.ball 0 t) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono Set.sdiff_subset))
    refine (ENNReal.toReal_mono hfin' (hsumJA.trans hHA)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
  · intro j
    exact (hDA _).trans hAsub

end MPSHorseshoe.Forest
end
