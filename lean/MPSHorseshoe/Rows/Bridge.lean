/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible
public import MPSHorseshoe.Proofs.TaylorBounds
public import Mathlib.Tactic.FieldSimp

/-!
# The least concave majorant and its unique bridge (Theorem 4.3)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Lane2
open Filter
open scoped Topology

/-- The golden-ratio identities give the transition-angle equation. -/
private lemma sec_psi0_mul_tan :
    1 / Real.cos psi0 * Real.tan psi0 = 1 := by
  have hc : Real.cos psi0 ≠ 0 := ne_of_gt cos_psi0_pos
  have hs : Real.sin psi0 = Real.cos psi0 ^ 2 :=
    sin_psi0.trans cos_psi0_sq.symm
  rw [Real.tan_eq_sin_div_cos, hs]
  field_simp [hc] <;> ring

/-- Above the cap point, the capped potential is constant. -/
private lemma c064_eq_sub_cap {u : ℝ} (hu : uCap ≤ u) :
    c064 u = u - 64 / 100 := by
  obtain ⟨a, b, m, haL, haU, hbL, hbU, hmL, hmU,
    hga, hpb, hjoin, hleft, hline, hright⟩ := Fmaster_eq_three_piece
  have hbu : b ≤ u := by
    linarith [uCap_bounds.1]
  have hpsi : ¬ u ≤ psi0 := by
    linarith [uCap_bounds.1, psi0_bounds.2]
  have hF : Fmaster u = bSuper + u := by
    simpa [Phi0Func, hpsi] using hright u hbu
  have hcap : (64 / 100 : ℝ) ≤ phiMaster u := by
    change (64 / 100 : ℝ) ≤ Fmaster u / 2
    rw [hF]
    have hu' : (128 / 100 : ℝ) - bSuper ≤ u := hu
    linarith
  change u - min (phiMaster u) (64 / 100 : ℝ) = u - 64 / 100
  rw [min_eq_right hcap]

/-- A strictly decreasing derivative excludes every nontrivial affine interval. -/
private lemma no_affine_piece
    {f df : ℝ → ℝ} {l r x y c m q : ℝ}
    (hderiv : ∀ t ∈ Set.Icc l r, HasDerivAt f (df t) t)
    (hanti : StrictAntiOn df (Set.Icc l r))
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r)
    (heq : ∀ t ∈ Set.Icc x y, f t = c + m * (t - q)) :
    False := by
  have hd : ∀ t ∈ Set.Ioo x y, df t = m := by
    intro t ht
    have hlocal :
        (fun s : ℝ => c + m * (s - q)) =ᶠ[𝓝 t] f := by
      apply Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2)
      intro s hs
      exact (heq s ⟨hs.1.le, hs.2.le⟩).symm
    have hlin :
        HasDerivAt (fun s : ℝ => c + m * (s - q)) m t := by
      simpa using
        ((((hasDerivAt_id t).sub_const q).const_mul m).const_add c)
    have hf : HasDerivAt f m t := by
      first
      | exact hlin.congr_of_eventuallyEq hlocal
      | exact hlin.congr_of_eventuallyEq hlocal.symm
    exact (hderiv t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩).unique hf
  let p : ℝ := (2 * x + y) / 3
  let z : ℝ := (x + 2 * y) / 3
  have hp : p ∈ Set.Ioo x y := by
    dsimp [p]
    constructor <;> linarith
  have hz : z ∈ Set.Ioo x y := by
    dsimp [z]
    constructor <;> linarith
  have hpz : p < z := by
    dsimp [p, z]
    linarith
  have hp' : p ∈ Set.Icc l r :=
    ⟨hx.trans hp.1.le, hp.2.le.trans hy⟩
  have hz' : z ∈ Set.Icc l r :=
    ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
  have hlt := hanti hp' hz' hpz
  rw [hd p hp, hd z hz] at hlt
  exact (lt_irrefl m) hlt

/-- The small-angle branch has no nontrivial affine subinterval. -/
private lemma g1_no_affine_piece
    {x y c m q : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 3 / 10)
    (heq : ∀ t ∈ Set.Icc x y, g1Func t = c + m * (t - q)) :
    False := by
  exact no_affine_piece
    (fun t _ => g1Func_hasDerivAt t)
    g1Deriv_strictAntiOn hx hxy hy heq

/-- The nonlinear part of the base potential has no affine subinterval. -/
private lemma Phi0_no_affine_piece
    {x y c m q : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ psi0)
    (heq : ∀ t ∈ Set.Icc x y, Phi0Func t = c + m * (t - q)) :
    False := by
  exact no_affine_piece
    (fun t ht => Phi0Func_hasDerivAt ht.1)
    Phi0Deriv_strictAntiOn_Icc hx hxy hy heq

/-- Overlaps with the two strictly concave branches determine the bridge uniquely. -/
private lemma bridge_unique
    {a b m : ℝ}
    (ha0 : 0 < a) (ha30 : a < 3 / 10)
    (hb30 : 3 / 10 < b) (hbpsi0 : b < psi0)
    (hleft : ∀ t ∈ Set.Icc (0 : ℝ) a, Fmaster t = g1Func t)
    (hline : ∀ t ∈ Set.Icc a b,
      Fmaster t = g1Func a + m * (t - a))
    (hright : ∀ t : ℝ, b ≤ t → Fmaster t = Phi0Func t)
    (a' b' m' : ℝ)
    (ha'0 : 0 ≤ a') (hab' : a' < b') (ha'30 : a' ≤ 3 / 10)
    (hleft' : ∀ t ∈ Set.Icc (0 : ℝ) a', Fmaster t = g1Func t)
    (hline' : ∀ t ∈ Set.Icc a' b',
      Fmaster t = g1Func a' + m' * (t - a'))
    (hright' : ∀ t : ℝ, b' ≤ t → Fmaster t = Phi0Func t) :
    a' = a ∧ b' = b ∧ m' = m := by
  have hab : a < b := ha30.trans hb30
  have haa : a' = a := by
    apply le_antisymm
    · by_contra h
      have haa' : a < a' := lt_of_not_ge h
      apply g1_no_affine_piece (x := a) (y := a')
        (c := g1Func a) (m := m) (q := a) ha0.le haa' ha'30
      intro t ht
      calc
        g1Func t = Fmaster t :=
          (hleft' t ⟨ha0.le.trans ht.1, ht.2⟩).symm
        _ = g1Func a + m * (t - a) :=
          hline t ⟨ht.1, ht.2.trans (ha'30.trans hb30.le)⟩
    · by_contra h
      have ha'a : a' < a := lt_of_not_ge h
      apply g1_no_affine_piece (x := a') (y := min a b')
        (c := g1Func a') (m := m') (q := a')
        ha'0 (lt_min ha'a hab') ((min_le_left a b').trans ha30.le)
      intro t ht
      calc
        g1Func t = Fmaster t :=
          (hleft t
            ⟨ha'0.trans ht.1, ht.2.trans (min_le_left a b')⟩).symm
        _ = g1Func a' + m' * (t - a') :=
          hline' t ⟨ht.1, ht.2.trans (min_le_right a b')⟩
  subst a'
  have hbb : b' = b := by
    apply le_antisymm
    · by_contra h
      have hbb' : b < b' := lt_of_not_ge h
      apply Phi0_no_affine_piece (x := b) (y := min psi0 b')
        (c := g1Func a) (m := m') (q := a)
        (ha0.trans hab).le (lt_min hbpsi0 hbb')
        (min_le_left psi0 b')
      intro t ht
      calc
        Phi0Func t = Fmaster t := (hright t ht.1).symm
        _ = g1Func a + m' * (t - a) :=
          hline' t
            ⟨hab.le.trans ht.1, ht.2.trans (min_le_right psi0 b')⟩
    · by_contra h
      have hb'b : b' < b := lt_of_not_ge h
      apply Phi0_no_affine_piece (x := b') (y := b)
        (c := g1Func a) (m := m) (q := a)
        (ha0.trans hab').le hb'b hbpsi0.le
      intro t ht
      calc
        Phi0Func t = Fmaster t := (hright' t ht.1).symm
        _ = g1Func a + m * (t - a) :=
          hline t ⟨hab'.le.trans ht.1, ht.2⟩
  subst b'
  refine ⟨rfl, rfl, ?_⟩
  have heq :
      g1Func a + m' * (b - a) = g1Func a + m * (b - a) :=
    (hline' b ⟨hab.le, le_rfl⟩).symm.trans
      (hline b ⟨hab.le, le_rfl⟩)
  have hprod : (m' - m) * (b - a) = 0 := by
    nlinarith only [heq]
  rcases mul_eq_zero.mp hprod with hzero | hzero
  · linarith
  · exfalso
    linarith

/-- **Theorem 4.3 (Admissibility and Outward Breakpoints of `F_master`):**
`ψ_0 ∈ (0.666239, 0.666240)`, `sec ψ_0 tan ψ_0 = 1`, `sec ψ_0 > 1.2720196`, `b_super ∈ (0.394219, 0.394220)`,
`u_C ∈ (0.885780, 0.885781)`, `c_{0.64}(u) = u - 0.64` for `u ≥ u_C`, `F_master` is the exact least concave majorant of
`max(g_1 1_{[0, 0.30]}, Φ_0)` on `[0, ∞)` bridging `g_1` to `Φ_0` along a unique common tangent
segment `[ψ_a, ψ_b]` with `ψ_a ∈ (0.235603, 0.235604)`, `ψ_b ∈ (0.301291, 0.301292)`, and slope
`m_ab ∈ (1.674589, 1.674590)`, and satisfies `AdmissibleW Fmaster`. -/
theorem thm_4_3_Fmaster_admissible :
    (666239 / 1000000 : ℝ) < psi0 ∧ psi0 < (666240 / 1000000 : ℝ) ∧
    1 / Real.cos psi0 * Real.tan psi0 = 1 ∧ (12720196 / 10000000 : ℝ) < 1 / Real.cos psi0 ∧
    (394219 / 1000000 : ℝ) < bSuper ∧ bSuper < (394220 / 1000000 : ℝ) ∧
    (885780 / 1000000 : ℝ) < uCap ∧ uCap < (885781 / 1000000 : ℝ) ∧
    (∀ u : ℝ, uCap ≤ u → c064 u = u - 64 / 100) ∧
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) Fmaster ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ Fmaster t) ∧ (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ Fmaster t) ∧
    (∀ h : ℝ → ℝ, ConcaveOn ℝ (Set.Ici (0 : ℝ)) h →
      (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ h t) →
      (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ h t) →
      ∀ t : ℝ, 0 ≤ t → Fmaster t ≤ h t) ∧
    (∃ ψa ψb mab : ℝ,
      (235603 / 1000000 : ℝ) < ψa ∧ ψa < (235604 / 1000000 : ℝ) ∧
      (301291 / 1000000 : ℝ) < ψb ∧ ψb < (301292 / 1000000 : ℝ) ∧
      (1674589 / 1000000 : ℝ) < mab ∧ mab < (1674590 / 1000000 : ℝ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ψa, Fmaster t = g1Func t) ∧
      (∀ t ∈ Set.Icc ψa ψb, Fmaster t = g1Func ψa + mab * (t - ψa)) ∧
      (∀ t : ℝ, ψb ≤ t → Fmaster t = Phi0Func t) ∧
      (∀ ψa' ψb' m' : ℝ, 0 ≤ ψa' → ψa' < ψb' → ψa' ≤ 3 / 10 →
        (∀ t ∈ Set.Icc (0 : ℝ) ψa', Fmaster t = g1Func t) →
        (∀ t ∈ Set.Icc ψa' ψb', Fmaster t = g1Func ψa' + m' * (t - ψa')) →
        (∀ t : ℝ, ψb' ≤ t → Fmaster t = Phi0Func t) →
        ψa' = ψa ∧ ψb' = ψb ∧ m' = mab)) ∧
    AdmissibleW Fmaster := by
  obtain ⟨hpsiL, hpsiU, hbL, hbU, huL, huU,
    hconc, hleast, hbridge, hadm⟩ :=
    thm_4_3_Fmaster_admissible_proof
  refine ⟨hpsiL, hpsiU, sec_psi0_mul_tan, inv_cos_psi0_bounds.1,
    hbL, hbU, huL, huU, ?_, hconc, fun _ ht => Proofs.Fmaster_ge_g1 ht, fun _ ht => Proofs.Fmaster_ge_Phi0 ht, hleast, ?_, hadm⟩
  · intro u hu
    exact c064_eq_sub_cap hu
  · obtain ⟨a, b, m, haL, haU, hbL', hbU', hmL, hmU,
      hleft, hline, hright⟩ := hbridge
    refine ⟨a, b, m, haL, haU, hbL', hbU', hmL, hmU,
      hleft, hline, hright, ?_⟩
    have ha0 : 0 < a := by linarith
    have ha30 : a < (3 / 10 : ℝ) := by linarith
    have hb30 : (3 / 10 : ℝ) < b := by linarith
    have hbpsi0 : b < psi0 := by linarith
    exact bridge_unique ha0 ha30 hb30 hbpsi0 hleft hline hright

end MPSHorseshoe.Rows
end
