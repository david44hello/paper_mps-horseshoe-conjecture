/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Forest.LowerBound
public import MPSHorseshoe.Cover.Paths

/-!
# The outer parts in the annulus (Theorem 6.4)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Planar MPSHorseshoe.Cover MPSHorseshoe.Forest

/-- A periodic sequence of gaps has a largest one. -/
theorem exists_largest_gap {m : ℕ} (hm : 0 < m) (g : ℤ → ℝ) (hg : ∀ i, g (i + m) = g i) : ∃ x₀, ∀ x, g x ≤ g x₀ := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hper : ∀ x (d : ℤ), g (x + m * d) = g x := by
    intro x d
    induction d using Int.induction_on with
    | zero => simp
    | succ d ih => rw [show x + (m : ℤ) * ((d : ℤ) + 1) = (x + m * d) + m by ring, hg, ih]
    | pred d ih =>
        have h := hg (x + m * (-(d : ℤ) - 1))
        rw [show x + (m : ℤ) * (-(d : ℤ) - 1) + m = x + m * (-(d : ℤ)) by ring, ih] at h
        exact h.symm
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image (Finset.Ico (0 : ℤ) m) g ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hm0⟩⟩
  refine ⟨x₀, fun x => ?_⟩
  have h1 := hx₀ (x % m) (Finset.mem_Ico.mpr ⟨Int.emod_nonneg x hm0.ne', Int.emod_lt_of_pos x hm0⟩)
  have h2 := hper (x % m) (x / m)
  rw [Int.emod_add_mul_ediv] at h2
  rwa [h2]

/-- A point in a lifted covering disk covers the point of the outer circle. -/
theorem mem_coveredArc_of_inDiskExt {R θ : ℝ} (hR : 1 < R) {K : Set (ℝ × ℝ)} {D : Set ℂ}
    (hD : (fun X => (R - 1) • projExt X) '' K = D) (h : ∃ X ∈ K, InDiskExt R θ X) :
    R • unitPt θ ∈ coveredArc R D := by
  have hρ : 0 < R - 1 := by linarith
  obtain ⟨X, hX, -, -, hd⟩ := h
  refine ⟨?_, (R - 1) • projExt X, hD ▸ ⟨X, hX, rfl⟩, ?_⟩
  · rw [circleSet, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by linarith), Proofs.norm_unitPt, mul_one]
  · have h1 : R • unitPt θ = (R - 1) • (R1Val R • unitPt θ) := by
      rw [smul_smul, R1Val, mul_div_cancel₀ _ hρ.ne']
    rw [h1, dist_smul₀, Real.norm_of_nonneg hρ.le]
    have h2 := mul_le_mul_of_nonneg_left hd hρ.le
    rwa [r1Val, mul_one_div_cancel hρ.ne'] at h2

/-- **Theorem 6.4 (Attachment hulls and non-crossing annulus ordering):**
Let a finite forest have at least two outer parts, `ρ = R - 1`. (Then none of them goes all around `∂B_ρ(0)`.)
Its outer parts can be numbered `C_0, …, C_{m-1}` (by the permutation `c`) such that, with angles in one
window of length `2π`:
(1) the attachment hulls `[uL j, uR j]` are pairwise disjoint and follow each other in this order; both ends of
    a hull are terminals of the forest that lie in `C_j`, every terminal owned by `C_j` lies in the hull, and
    `C_j` covers all of the arc of `∂B_R(0)` over its hull;
(2) between two consecutive hulls there is a transition angle `ψ j` whose point of `∂B_R(0)` is covered by both
    neighbours. So all reaches `uL j - ψ (j-1)` and `ψ j - uR j` are non-negative and add up to the gaps.
(3) each `C_j` has a lift `K j` to the cover `Ω̃_1` on which the projection is injective, which contains the ends of the
    hull and points in the covering disks at both neighbouring transition angles, and whose length in the path
    metric is at most `ℋ¹(C_j) / ρ`. Theorems 5.1, 5.5 and Lemma 5.6
    can be applied to it where their conditions hold: reaches to half-planes of at most `π`, and for Theorem 5.5
    a hull of positive width.
The numbering is such that the gap after the last hull is a largest one. -/
theorem thm_6_4_annulus_order (R : ℝ) (hR : 1 < R) (F : FiniteForest R) (hm : 2 ≤ F.m) :
    ∃ (c : Fin F.m ≃ Fin F.m) (uL uR ψ : Fin F.m → ℝ),
      (∀ j, uL j ≤ uR j) ∧
      (∀ (j : Fin F.m) (h : j.val + 1 < F.m), uR j < uL ⟨j.val + 1, h⟩) ∧
      uR ⟨F.m - 1, by omega⟩ < uL ⟨0, by omega⟩ + 2 * Real.pi ∧
      (∀ j, (∃ (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = c j ∧
          unitPt ((F.terms i).angle ℓ) = unitPt (uL j)) ∧
        (∃ (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = c j ∧
          unitPt ((F.terms i).angle ℓ) = unitPt (uR j))) ∧
      (∀ (i : Fin F.r) (ℓ : Fin (F.k i)) (j : Fin F.m), F.owner i ℓ = c j →
        ∃ θ ∈ Set.Icc (uL j) (uR j), unitPt ((F.terms i).angle ℓ) = unitPt θ) ∧
      (∀ j, ∀ θ ∈ Set.Icc (uL j) (uR j), R • unitPt θ ∈ coveredArc R (F.extComp (c j))) ∧
      (∀ (j : Fin F.m) (h : j.val + 1 < F.m), uR j ≤ ψ j ∧ ψ j ≤ uL ⟨j.val + 1, h⟩ ∧
        R • unitPt (ψ j) ∈ coveredArc R (F.extComp (c j)) ∩
          coveredArc R (F.extComp (c ⟨j.val + 1, h⟩))) ∧
      (uR ⟨F.m - 1, by omega⟩ ≤ ψ ⟨F.m - 1, by omega⟩ ∧
        ψ ⟨F.m - 1, by omega⟩ ≤ uL ⟨0, by omega⟩ + 2 * Real.pi ∧
        R • unitPt (ψ ⟨F.m - 1, by omega⟩) ∈ coveredArc R (F.extComp (c ⟨F.m - 1, by omega⟩)) ∩
          coveredArc R (F.extComp (c ⟨0, by omega⟩))) ∧
      (∀ (j : Fin F.m) (h : j.val + 1 < F.m), uL ⟨j.val + 1, h⟩ - uR j ≤
        uL ⟨0, by omega⟩ + 2 * Real.pi - uR ⟨F.m - 1, by omega⟩) ∧
      ∃ K : Fin F.m → Set (ℝ × ℝ), ∀ j,
        IsCompact (K j) ∧ IsConnected (K j) ∧ (∀ X ∈ K j, InOtildeOne X) ∧ Set.InjOn projExt (K j) ∧
        (fun X => (R - 1) • projExt X) '' K j = F.extComp (c j) ∧
        ((1 : ℝ), uL j) ∈ K j ∧ ((1 : ℝ), uR j) ∈ K j ∧
        (∃ X ∈ K j, InDiskExt R (ψ j) X) ∧
        (∃ X ∈ K j, InDiskExt R (if h : 0 < j.val then ψ ⟨j.val - 1, by omega⟩
          else ψ ⟨F.m - 1, by omega⟩ - 2 * Real.pi) X) ∧
        ENNReal.ofReal (R - 1) * H1Ext (K j) ≤ H1 (F.extComp (c j)) := by
  classical
  have hpi := Real.pi_pos
  have hρ : 0 < R - 1 := by linarith
  have hm0 : 0 < F.m := by omega
  -- every outer part owns a terminal
  have hown : ∀ j, ∃ (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = j := by
    intro j
    obtain ⟨j', hj'⟩ : ∃ j' : Fin F.m, j' ≠ j := by
      have : Nontrivial (Fin F.m) := Fin.nontrivial_iff_two_le.mpr hm
      exact exists_ne j
    obtain ⟨p⟩ := F.isTree.connected.preconnected (Sum.inl j) (Sum.inl j')
    cases p with
    | nil => exact absurd rfl hj'
    | cons h p =>
        rcases h with ⟨i, ℓ, h1, -⟩ | ⟨i, ℓ, h1, -⟩
        · exact ⟨i, ℓ, (Sum.inl.inj h1).symm⟩
        · cases h1
  have hterm : ∀ (i : Fin F.r) (ℓ : Fin (F.k i)), ‖(R - 1) • unitPt ((F.terms i).angle ℓ)‖ = R - 1 := by
    intro i ℓ
    rw [norm_smul, Real.norm_of_nonneg hρ.le, Proofs.norm_unitPt, mul_one]
  obtain ⟨c, K, ψ, hcper, hcbij, hKper, hψper, hK, hψatt, hattlt, hdisk, harc⟩ :=
    exists_cyclic_order hR hm F.ext_compact F.ext_connected F.ext_in_annulus F.ext_finite F.ext_disjoint F.ext_covers
      F.ext_essential (exists_missed_ray hR F hm)
      (fun j => by
        obtain ⟨i, ℓ, h⟩ := hown j
        exact ⟨_, h ▸ F.attached i ℓ, hterm i ℓ⟩)
  -- the angles of the terminals in the lifted parts
  let P : ℤ → Set ℝ := fun x => {p | ((1 : ℝ), p) ∈ K x ∧
    ∃ (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = c x ∧ unitPt ((F.terms i).angle ℓ) = unitPt p}
  have hlift : ∀ x (i : Fin F.r) (ℓ : Fin (F.k i)), F.owner i ℓ = c x →
      ∃ p, ((1 : ℝ), p) ∈ K x ∧ unitPt ((F.terms i).angle ℓ) = unitPt p := by
    intro x i ℓ hi
    have h1 : (R - 1) • unitPt ((F.terms i).angle ℓ) ∈ (fun X => (R - 1) • projExt X) '' K x := by
      rw [(hK x).2.2.2.1, ← hi]
      exact F.attached i ℓ
    obtain ⟨X, hX, hXeq⟩ := h1
    simp only at hXeq
    obtain ⟨h2, h3⟩ := lift_attachment hR ((hK x).2.2.1 X hX).1 (hXeq ▸ hterm i ℓ)
    refine ⟨X.2, h2 ▸ hX, ?_⟩
    rw [h3] at hXeq
    exact (smul_right_injective ℂ hρ.ne' hXeq).symm
  have hinj : ∀ x, ∀ X ∈ K x, ∀ Y ∈ K x, projExt X = projExt Y → X = Y := by
    intro x X hX Y hY h
    have hX1 := ((hK x).2.2.1 X hX).1
    have hY1 := ((hK x).2.2.1 Y hY).1
    have hX1' : 1 ≤ X.1 := hX1
    have hY1' : 1 ≤ Y.1 := hY1
    have h1 : X.1 = Y.1 := by
      have := congrArg norm h
      rwa [Proofs.norm_projExt (by linarith), Proofs.norm_projExt (by linarith)] at this
    have h2 : unitPt X.2 = unitPt Y.2 := by
      unfold projExt at h
      rw [h1] at h
      exact smul_right_injective ℂ (by linarith : Y.1 ≠ 0) h
    have h3 : Real.cos (X.2 - Y.2) = 1 := by
      have hc : Real.cos X.2 = Real.cos Y.2 := by rw [← Proofs.unitPt_re, h2, Proofs.unitPt_re]
      have hs : Real.sin X.2 = Real.sin Y.2 := by rw [← Proofs.unitPt_im, h2, Proofs.unitPt_im]
      rw [Real.cos_sub, hc, hs]
      nlinarith [Real.sin_sq_add_cos_sq Y.2]
    have h4 := abs_lt.mp ((hK x).2.2.2.2.2 X hX Y hY)
    have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h4.1]) (by linarith [h4.2])).mp h3
    exact Prod.ext h1 (by linarith)
  have hPne : ∀ x, (P x).Nonempty := by
    intro x
    obtain ⟨i, ℓ, h⟩ := hown (c x)
    obtain ⟨p, hp, hpu⟩ := hlift x i ℓ h
    exact ⟨p, hp, i, ℓ, h, hpu⟩
  have hPfin : ∀ x, (P x).Finite := by
    intro x
    have hfin : (Set.range fun q : Σ i : Fin F.r, Fin (F.k i) => unitPt ((F.terms q.1).angle q.2)).Finite :=
      Set.finite_range _
    refine Set.Finite.of_finite_image (f := fun p => unitPt p) (hfin.subset ?_) ?_
    · rintro _ ⟨p, ⟨-, i, ℓ, -, h⟩, rfl⟩
      exact ⟨⟨i, ℓ⟩, h⟩
    · intro p hp q hq h
      have h1 := hinj x _ hp.1 _ hq.1 (by simp only [projExt]; rw [show unitPt p = unitPt q from h])
      exact congrArg Prod.snd h1
  have hmin : ∀ x, ∃ a, IsLeast (P x) a := fun x => by
    obtain ⟨a, ha, h⟩ := Set.exists_min_image (P x) id (hPfin x) (hPne x)
    exact ⟨a, ha, fun b hb => h b hb⟩
  have hmax : ∀ x, ∃ a, IsGreatest (P x) a := fun x => by
    obtain ⟨a, ha, h⟩ := Set.exists_max_image (P x) id (hPfin x) (hPne x)
    exact ⟨a, ha, fun b hb => h b hb⟩
  choose uL huL using hmin
  choose uR huR using hmax
  have hPper : ∀ x p, p ∈ P x → p + 2 * Real.pi ∈ P (x + F.m) := by
    rintro x p ⟨hp, i, ℓ, h, hu⟩
    refine ⟨?_, i, ℓ, by rw [h, hcper], ?_⟩
    · rw [hKper]
      exact ⟨(1, p), hp, rfl⟩
    · have := unitPt_add_int_mul p 1
      rw [Int.cast_one, mul_one] at this
      rw [this, hu]
  have hPper' : ∀ x p, p ∈ P (x + F.m) → p - 2 * Real.pi ∈ P x := by
    rintro x p ⟨hp, i, ℓ, h, hu⟩
    rw [hKper] at hp
    obtain ⟨X, hX, hXp⟩ := hp
    have h1 : X.1 = 1 := congrArg Prod.fst hXp
    have h2 : X.2 + 2 * Real.pi = p := congrArg Prod.snd hXp
    have h3 : p - 2 * Real.pi = X.2 := by linarith
    refine ⟨?_, i, ℓ, by rw [h, hcper], ?_⟩
    · rw [h3, ← h1]
      exact hX
    · have := unitPt_add_int_mul (p - 2 * Real.pi) 1
      rw [Int.cast_one, mul_one, sub_add_cancel] at this
      rw [← this, hu]
  have huLper : ∀ x, uL (x + F.m) = uL x + 2 * Real.pi := by
    intro x
    apply le_antisymm
    · exact (huL (x + F.m)).2 (hPper x _ (huL x).1)
    · have := (huL x).2 (hPper' x _ (huL (x + F.m)).1)
      linarith
  have huRper : ∀ x, uR (x + F.m) = uR x + 2 * Real.pi := by
    intro x
    apply le_antisymm
    · have := (huR x).2 (hPper' x _ (huR (x + F.m)).1)
      linarith
    · exact (huR (x + F.m)).2 (hPper x _ (huR x).1)
  -- the largest gap goes to the end
  obtain ⟨x₀, hx₀⟩ := exists_largest_gap hm0 (fun x => uL (x + 1) - uR x) (by
    intro i
    rw [show i + (F.m : ℤ) + 1 = (i + 1) + F.m by ring, huLper, huRper]
    ring)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, i₀ = x₀ + 1 := ⟨_, rfl⟩
  have hlastidx : i₀ + ((F.m - 1 : ℕ) : ℤ) = x₀ + F.m := by
    rw [hi₀]
    push_cast [Nat.cast_sub (by omega : 1 ≤ F.m)]
    ring
  have hzero : i₀ + ((0 : ℕ) : ℤ) = i₀ := by simp
  have hsucc : ∀ j : ℕ, i₀ + ((j + 1 : ℕ) : ℤ) = (i₀ + (j : ℤ)) + 1 := fun j => by push_cast; ring
  have hlast1 : x₀ + (F.m : ℤ) + 1 = i₀ + F.m := by rw [hi₀]; ring
  have hcovL : ∀ x, R • unitPt (ψ x) ∈ coveredArc R (F.extComp (c x)) := fun x =>
    mem_coveredArc_of_inDiskExt hR (hK x).2.2.2.1 (hdisk x).1
  have hcovR : ∀ x, R • unitPt (ψ x) ∈ coveredArc R (F.extComp (c (x + 1))) := fun x => by
    have h := (hdisk (x + 1)).2
    rw [add_sub_cancel_right] at h
    exact mem_coveredArc_of_inDiskExt hR (hK (x + 1)).2.2.2.1 h
  have hψR : ∀ x, uR x ≤ ψ x := fun x => (hψatt x _ (huR x).1.1).2
  have hψL : ∀ x, ψ x ≤ uL (x + 1) := fun x => by
    have h := (hψatt (x + 1) _ (huL (x + 1)).1.1).1
    rwa [add_sub_cancel_right] at h
  have hltnext : ∀ x, uR x < uL (x + 1) := fun x => hattlt x _ _ (huR x).1.1 (huL (x + 1)).1.1
  refine ⟨Equiv.ofBijective _ (hcbij i₀), fun j => uL (i₀ + (j : ℕ)), fun j => uR (i₀ + (j : ℕ)),
    fun j => ψ (i₀ + (j : ℕ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => K (i₀ + (j : ℕ)), ?_⟩
  · exact fun j => (huL _).2 (huR _).1
  · intro j h
    simp only [hsucc]
    exact hltnext _
  · simp only [hlastidx, hzero]
    rw [← huLper, ← hlast1]
    exact hltnext _
  · intro j
    obtain ⟨-, i, ℓ, h, hu⟩ := (huL (i₀ + (j : ℕ))).1
    obtain ⟨-, i', ℓ', h', hu'⟩ := (huR (i₀ + (j : ℕ))).1
    exact ⟨⟨i, ℓ, h, hu⟩, ⟨i', ℓ', h', hu'⟩⟩
  · intro i ℓ j h
    obtain ⟨p, hp, hpu⟩ := hlift (i₀ + (j : ℕ)) i ℓ h
    have hpP : p ∈ P (i₀ + (j : ℕ)) := ⟨hp, i, ℓ, h, hpu⟩
    exact ⟨p, ⟨(huL _).2 hpP, (huR _).2 hpP⟩, hpu⟩
  · intro j θ hθ
    exact harc _ _ _ (huL _).1.1 (huR _).1.1 θ hθ
  · intro j h
    simp only [hsucc]
    refine ⟨hψR _, hψL _, hcovL _, ?_⟩
    have := hcovR (i₀ + (j : ℕ))
    simp only [Equiv.ofBijective_apply, hsucc]
    exact this
  · simp only [hlastidx, hzero, Equiv.ofBijective_apply]
    refine ⟨hψR _, ?_, hcovL _, ?_⟩
    · rw [← huLper, ← hlast1]
      exact hψL _
    · have := hcovR (x₀ + F.m)
      rwa [hlast1, hcper] at this
  · intro j h
    simp only [hsucc, hlastidx, hzero]
    have h1 := hx₀ (i₀ + (j : ℕ))
    rw [← huLper, ← hlast1]
    have h2 : uL (x₀ + F.m + 1) - uR (x₀ + F.m) = uL (x₀ + 1) - uR x₀ := by
      rw [show x₀ + (F.m : ℤ) + 1 = (x₀ + 1) + F.m by ring, huLper, huRper]
      ring
    linarith
  · intro j
    obtain ⟨hKc, hKconn, hKin, hKproj, hKcov, -⟩ := hK (i₀ + (j : ℕ))
    refine ⟨hKc, hKconn, fun X hX => (hKin X hX).1, fun X hX Y hY h => hinj _ X hX Y hY h, hKproj, (huL _).1.1,
      (huR _).1.1, (hdisk _).1, ?_, ?_⟩
    · have h := (hdisk (i₀ + (j : ℕ))).2
      split_ifs with hj
      · have h1 : i₀ + ((j.val - 1 : ℕ) : ℤ) = i₀ + (j : ℕ) - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ j.val)]
          ring
        simp only [h1]
        exact h
      · have hj0 : j.val = 0 := by omega
        have h1 : ψ (i₀ + ((F.m - 1 : ℕ) : ℤ)) - 2 * Real.pi = ψ (i₀ + (j : ℕ) - 1) := by
          rw [hlastidx, hψper, hi₀, hj0]
          push_cast
          ring_nf
        simp only [h1]
        exact h
    · have h1 := H1Ext_le_of_hasSmallCovers hKcov
      have h2 : ENNReal.ofReal (R - 1) * H1Ext (K (i₀ + (j : ℕ))) ≤
          ENNReal.ofReal (R - 1) * ENNReal.ofReal (H1Real (F.extComp (c (i₀ + (j : ℕ)))) / (R - 1)) := by gcongr
      refine h2.trans ?_
      rw [← ENNReal.ofReal_mul hρ.le, mul_div_cancel₀ _ hρ.ne']
      exact ENNReal.ofReal_toReal_le

end MPSHorseshoe.Rows
end
