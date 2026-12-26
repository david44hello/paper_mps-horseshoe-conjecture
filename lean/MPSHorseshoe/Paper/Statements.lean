/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs
import MPSHorseshoe.Rows.Annulus
import MPSHorseshoe.Rows.Bridge
import MPSHorseshoe.Rows.Calibrations
import MPSHorseshoe.Rows.Components
import MPSHorseshoe.Rows.Dual
import MPSHorseshoe.Rows.GivenCut
import MPSHorseshoe.Rows.Main
import MPSHorseshoe.Rows.Master
import MPSHorseshoe.Rows.Reduction
import MPSHorseshoe.Rows.Splitting
import MPSHorseshoe.Proofs.MiddleMulti
import MPSHorseshoe.Proofs.Lane2.SteinerSurplus

/-!
# The 29 numbered results of the paper

In Theorem 1.1 `R > r > 0`. In every other statement with `R` the distance is `r = 1`, `R > 1` and `ρ = R - 1`.

Theorem 1.1 and Corollary 1.2 come first, then the results of Sections 2 to 8 and Appendix B. No theorem has a statement of the
literature or of the paper as a hypothesis.
-/

@[expose] public section

namespace MPSHorseshoe

/-- **Theorem 1.1 (The Miranda–Paolini–Stepanov horseshoe conjecture, all `R > r > 0`):**
The horseshoe `Σ_H(R, r)` is a maximal distance minimizer of `∂B_R(0)` at distance `r`, its length is
`L_H(R, r) = 2(π - α^*)ρ + 2(√(2Rr - r²) - r)`, and every maximal distance minimizer is a rotated copy of it.
In particular a minimizer exists. -/
theorem thm_1_1_main (R r : ℝ) (hr : 0 < r) (hR : r < R) :
    IsMDM R r (horseshoeSet R r) ∧
    H1 (horseshoeSet R r) = ENNReal.ofReal (horseshoeLen R r) ∧
    ∀ S : Set ℂ, IsMDM R r S → ∃ φ : ℝ, S = rotSet φ (horseshoeSet R r) :=
  Rows.thm_1_1_main R r hr hR

/-- **Corollary 1.2 (Connected opaque-disk bound via `R → r⁺`):**
Every compact connected set `Γ` whose convex hull contains the open unit disk has length at least `π + 2`. -/
theorem cor_1_2_opaque (Γ : Set ℂ) (hComp : IsCompact Γ) (hConn : IsConnected Γ)
    (hOpaque : openDisk 1 ⊆ convexHull ℝ Γ) :
    ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ :=
  Rows.cor_1_2_opaque Γ hComp hConn hOpaque

/-- **Proposition 2.1 (Outer-Disk Containment):**
every maximal distance minimizer `S ⊂ ℂ` of
`M = ∂B_R(0)` at distance `r = 1` (`R > 1`) satisfies `S ⊆ cl(B_R(0))` and
`H1 S ≤ ENNReal.ofReal (L_H(R, 1))`, with `L_H(R, 1) < 2π(R - 1)`. -/
theorem prop_2_1_outer_disk
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    S ⊆ closedDisk R ∧
    H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) ∧
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) :=
  Rows.prop_2_1_outer_disk R hR S hS

/-- **Lemma 2.2 (Universal Calibration Bound on Disks and Half-Planes):**
In the cover `Ω̃_1 = [1, ∞) × ℝ` with its path metric `dExt`, for `R > 1` and `X = (s, φ)`:
(1) for `u ≥ 0`: `dExt(X, D_{-u}(R)) ≥ u + φ - F_1(s) - (1/2) G_1(R)`, with `Ψ_-^{(1)}(Q) ≤ -u + (1/2) G_1(R)`
    on `D_{-u}(R)` attaining equality uniquely at the point `Q_{-u}^*` of this disk, and symmetrically for `Ψ_+^{(1)}`
    on `D_b(R)` at `Q_b^*` for every real `b`, with `t_1^* = α^* - (1/2) G_1(R) > 0`; equality holds in the first bound on the calibrated tangent segment from
    `e^{i(-u + α)}` to `Q_{-u}^*` and on the arc `{(1, φ) : φ ≥ -u + α}`;
(2) Exact wrapping / non-wrapping distance formula `dExt(X, D_{-u}(R))` for `u ≥ 0` and `δ = u + φ ≥ 0`;
(3) `dExt(X, H̃_{+v}) ≥ v - φ - F_1(s) + 1 - π/2` for all `v ≥ 0`. -/
theorem lem_2_2_calibrations
    (R : ℝ) (hR : 1 < R) (X : ℝ × ℝ) (hX : InOtildeOne X) :
    (t1Star R = alphaStar R 1 - halfG1 R ∧ 0 < t1Star R) ∧
    (∀ u : ℝ, 0 ≤ u →
      u + X.2 - F1 X.1 - halfG1 R ≤ distDiskExt R (-u) X ∧
      InDiskExt R (-u) (qStarMinus R u) ∧
      (∀ Q : ℝ × ℝ, InDiskExt R (-u) Q →
        psiMinus1 Q ≤ -u + halfG1 R ∧
        (psiMinus1 Q = -u + halfG1 R ↔ Q = qStarMinus R u)) ∧
      ((∃ t ∈ Set.Icc 0 (t1Star R),
          X = (Real.sqrt (1 + t ^ 2), -u + alphaStar R 1 - Real.arctan t)) ∨
        (X.1 = 1 ∧ -u + alphaStar R 1 ≤ X.2) →
        distDiskExt R (-u) X = u + X.2 - F1 X.1 - halfG1 R)) ∧
    (∀ b : ℝ, InDiskExt R b (qStarPlus R b) ∧ ∀ Q : ℝ × ℝ, InDiskExt R b Q →
      psiPlus1 Q ≤ -b + halfG1 R ∧
      (psiPlus1 Q = -b + halfG1 R ↔ Q = qStarPlus R b)) ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ u + X.2 →
      distDiskExt R (-u) X =
        if alphaStar R 1 + gammaRad X.1 ≤ u + X.2 then
          u + X.2 + F1 X.1 - halfG1 R
        else
          max 0 (Real.sqrt (X.1 ^ 2 + R1Val R ^ 2 - 2 * X.1 * R1Val R * Real.cos (u + X.2)) - r1Val R)) ∧
    (∀ v : ℝ, 0 ≤ v →
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X) :=
  Rows.lem_2_2_calibrations R hR X hX

/-- **Theorem 3.1 (Exterior rigidity for all `R > 1`):**
Every compact connected set `Σ ⊆ Ω_ext(R - 1)` of finite length that covers `∂B_R(0)` at distance `1` has
length at least `L_H(R, 1)`, with equality if and only if it is a rotated copy of the horseshoe. -/
theorem thm_3_1_exterior_rigidity (R : ℝ) (hR : 1 < R) (S : Set ℂ)
    (hComp : IsCompetitor R 1 S) (hExt : S ⊆ omegaExt (R - 1)) (hFin : H1 S ≠ ⊤) :
    horseshoeLen R 1 ≤ H1Real S ∧
    (H1Real S = horseshoeLen R 1 ↔ ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) :=
  Rows.thm_3_1_exterior_rigidity R hR S hComp hExt hFin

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
        gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ :=
  Rows.lem_4_1_nonfull_split W hW_mono hk3 S T hT p hp iMax hiMax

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
    (len false - gapSumOmit W A ma) + (len true - gapSumOmit W B mb) ≤ T.length - gapSumOmit W S m :=
  Rows.lem_4_1_given_cut W hW hk S T hP hne hshort side cut A B a b ha hb sa sb m ma mb hm hma hmb

/-- **Theorem 4.2 (Concave-potential lower bound for circle-inscribed Steiner trees):**
For every `W` with (A1)–(A4), every `k ≥ 2` points of `S¹` and every compact connected set `T` that
contains them, `ℋ¹(T)` is larger than the sum of `W` over all half-gaps except one largest one. -/
theorem thm_4_2_master_engine
    (W : ℝ → ℝ) (hW : AdmissibleW W) {k : ℕ} (S : CircleTerminals k)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax)
    (T : Set ℂ) (hComp : IsCompact T) (hConn : IsConnected T)
    (hSpan : ∀ i : Fin k, unitPt (S.angle i) ∈ T) :
    ENNReal.ofReal (gapSumOmit W S iMax) < H1 T :=
  Rows.thm_4_2_master_engine W hW S iMax hiMax T hComp hConn hSpan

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
    AdmissibleW Fmaster :=
  Rows.thm_4_3_Fmaster_admissible

/-- **Lemma B.1 (Four-regime dual lower bound for `M(α, β)` and dominance of `Λ̃`):**
(1) For `α, β ∈ [0, π/2]`, `A = 1 - cos α`, `B = 1 - cos β`, `θ = α + β`: `M_dual(α, β)`, given by its four
regimes, is the maximum of `λA + μB` over `λ, μ ∈ [0, 1]` with `λ² + μ² + 2λμ cos θ ≤ 1`, and it is a lower bound
for `M(α, β)`; for `0 < θ < π` the fourth regime is the distance from `(1, 0)` to the point where the lines `∂H_{-α}` and `∂H_β`
meet; for `w = θ/2 ≤ π/3`, `M(α, β) ≥ (A + B)/(2 cos w) ≥ sec w - 1`; and `M(0, 0) = 0`.
(2) `Λ̃(u) ≥ c_{0.64}(u)` for all `u ≥ 0`. -/
theorem lem_B_1_M_dual :
    (∀ α β : ℝ, 0 ≤ α → α ≤ Real.pi / 2 → 0 ≤ β → β ≤ Real.pi / 2 →
      IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)} (Mdual α β) ∧
      Mdual α β ≤ Mfunc α β ∧
      (∀ P : ℂ, 0 < α + β → α + β < Real.pi →
        P.re * Real.cos α - P.im * Real.sin α = 1 → P.re * Real.cos β + P.im * Real.sin β = 1 →
        ‖P - 1‖ = Real.sqrt ((1 - Real.cos α) ^ 2 + (1 - Real.cos β) ^ 2 -
          2 * (1 - Real.cos α) * (1 - Real.cos β) * Real.cos (α + β)) / Real.sin (α + β)) ∧
      ((α + β) / 2 ≤ Real.pi / 3 →
        ((1 - Real.cos α) + (1 - Real.cos β)) / (2 * Real.cos ((α + β) / 2)) ≤ Mfunc α β ∧
        1 / Real.cos ((α + β) / 2) - 1 ≤
          ((1 - Real.cos α) + (1 - Real.cos β)) / (2 * Real.cos ((α + β) / 2)))) ∧
    Mfunc 0 0 = 0 ∧
    (∀ u : ℝ, 0 ≤ u → c064 u ≤ LambdaTilde u) :=
  Rows.lem_B_1_M_dual

/-- **Lemma B.2 (Exact Value of `M(π/2, v)`):**
for every `v ∈ [0, π]`, `Mfunc (Real.pi / 2) v = 1 + LambdaTilde v`. -/
theorem lem_B_2_M_half_pi (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Mfunc (Real.pi / 2) v = 1 + LambdaTilde v :=
  Proofs.lem_B_2_M_half_pi v hv0 hvpi

/-- **Theorem B.3 (Zero-Wrapping Bound Outside the Trapezoid `ℬ(R)`):**
for every `R > 1` and `(u, v) ∈ ([0, ∞) × [0, π]) \ ℬ(R)`,
`u - halfG1 R + LambdaTilde v ≤ Lend u v R`. -/
theorem thm_B_3_outside_B
    (R u v : ℝ) (hR : 1 < R) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    (hOut : ¬TrapezoidB R u v) :
    u - halfG1 R + LambdaTilde v ≤ Lend u v R :=
  Proofs.thm_B_3_outside_B R u v hR hu hv0 hvpi hOut

/-- **Corollary B.4 (Half-Plane Limit of Theorem B.3):**
for every `u ≥ 0` and `v ∈ [0, π]`,
`Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v))`,
and outside `ℬ_0`, `LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1`. -/
theorem cor_B_4_halfplane_limit
    (u v : ℝ) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v)) ∧
    (¬TrapezoidB0 u v → LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1) :=
  Proofs.cor_B_4_halfplane_limit u v hu hv0 hvpi

/-- **Lemma B.5 (Closed-Form Dual Lower Bound for `Λ_*(v)`):**
for every `v ∈ (0, π/2]` and `ψ ∈ [π/3, π/2]` satisfying the
lower- and upper-range admissibility conditions, `min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v`. -/
theorem lem_B_5_lambda_dual
    (v ψ : ℝ) (hv0 : 0 < v) (hv : v ≤ Real.pi / 2)
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2)
    (hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2)
    (hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ Real.sqrt 3 * (1 - Real.cos v)) :
    min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v :=
  Proofs.lem_B_5_lambda_dual v ψ hv0 hv hψ1 hψ2 hLow hHigh

/-- **Theorem 5.1 (Multi-attachment end-component reduction):**
Let `C ⊆ Ω̃_1` be compact and connected, of finite length in the path metric, and contain `(1, 0)` and
`(1, Δ)`, with `R > 1` and `Δ, θ⁻, θ⁺ ≥ 0`. If `θ⁺ ≤ π` and `C` meets the covering disk `D_{-θ⁻}(R)` and the
half-plane `H̃_{Δ + θ⁺}`, then `ℋ¹(C) - Δ - θ⁻ + G_1/2 ≥ L_end(θ⁻ + Δ, θ⁺; R) - (θ⁻ + Δ) + G_1/2`.
The second part is the reflected statement: if `θ⁻ ≤ π` and `C` meets `D_{Δ + θ⁺}(R)` and `H̃_{-θ⁻}`, then
`ℋ¹(C) - Δ - θ⁺ + G_1/2 ≥ L_end(θ⁺ + Δ, θ⁻; R) - (θ⁺ + Δ) + G_1/2`. -/
theorem thm_5_1_end_reduction
    (R Δ θm θp : ℝ) (hR : 1 < R) (hΔ : 0 ≤ Δ) (hm0 : 0 ≤ θm) (hp0 : 0 ≤ θp)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C) :
    (θp ≤ Real.pi → (∃ X ∈ C, InDiskExt R (-θm) X) → (∃ X ∈ C, InHalfPlaneExt (Δ + θp) X) →
      Lend (θm + Δ) θp R - (θm + Δ) + halfG1 R ≤ (H1Ext C).toReal - Δ - θm + halfG1 R) ∧
    (θm ≤ Real.pi → (∃ X ∈ C, InHalfPlaneExt (-θm) X) → (∃ X ∈ C, InDiskExt R (Δ + θp) X) →
      Lend (θp + Δ) θm R - (θp + Δ) + halfG1 R ≤ (H1Ext C).toReal - Δ - θp + halfG1 R) :=
  Rows.thm_5_1_end_reduction R Δ θm θp hR hΔ hm0 hp0 C hComp hConn hIn hFin h0 h1

/-- **Theorem 5.2 (Universal `R`-Elimination Theorem):**
(1) `φ + xiElim s ≤ distDiskExt R (-u) (s, φ) - u + halfG1 R` for all `s ≥ 1, R > 1, u ≥ 0`;
(2) for `φ ≤ deltaStar s`, setting `ũ_* = deltaStar s - φ ≥ 0` gives
    `distHalfPlaneExt (-ũ_*) (s, φ) - ũ_* + π/2 - 1 ≤ φ + xiElim s`;
(3) consequently `LambdaStar v ≤ Lend u v R - u + halfG1 R` for all `R > 1, u ≥ 0, v ∈ [0, π]`. -/
theorem thm_5_2_R_elim :
    (∀ (X : ℝ × ℝ) (R u : ℝ), InOtildeOne X → 1 < R → 0 ≤ u →
      X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R) ∧
    (∀ (X : ℝ × ℝ), InOtildeOne X → X.2 ≤ deltaStar X.1 →
      let uStar := deltaStar X.1 - X.2
      0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1) ∧
    (∀ (R u v : ℝ), 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      LambdaStar v ≤ Lend u v R - u + halfG1 R) :=
  Proofs.thm_5_2_R_elim

/-- **Theorem 5.3 (Properties of `Λ_*(v)`, Uniform Strictness, and `ℬ(R)` Deficit Bound):**
(1) `Λ_*(v) = Λ̃(v) = v + 1 - π/2` on `[π/2, π]`;
(2) `Λ_*(v) = Λ̃(v) = 1 - cos v` on `[3π/8, π/2]`;
(3) `etaEnd v ≤ LambdaStar v - (v - Real.sin v)` and `0 < etaEnd v` on `(0, π/2]`, with
    `StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2))`;
(4) for `R > 1`, `u ≥ 0` and `v ∈ [0, π]`: `deficitE u v R = 0` outside `ℬ(R)`, and always
    `deficitE u v R ≤ max 0 (c064 v - LambdaStar v) < 389 / 10000`. -/
theorem thm_5_3_lambda_star_props :
    (∀ v : ℝ, Real.pi / 2 ≤ v → v ≤ Real.pi →
      LambdaStar v = v + 1 - Real.pi / 2 ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 3 * Real.pi / 8 ≤ v → v ≤ Real.pi / 2 →
      LambdaStar v = 1 - Real.cos v ∧ LambdaStar v = LambdaTilde v) ∧
    (∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      0 < etaEnd v ∧ etaEnd v ≤ LambdaStar v - (v - Real.sin v)) ∧
    StrictMonoOn etaEnd (Set.Ioc 0 (Real.pi / 2)) ∧
    (∀ R u v : ℝ, 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      (¬TrapezoidB R u v → deficitE u v R = 0) ∧
      deficitE u v R ≤ max 0 (c064 v - LambdaStar v) ∧
      max 0 (c064 v - LambdaStar v) < (389 / 10000 : ℝ)) :=
  Proofs.thm_5_3_lambda_star_props

/-- **Theorem 5.4 (Single-Attachment Middle-Component Separation):**
for every `α, β ≥ 0`, `c064 α + c064 β ≤ Mfunc α β`. -/
theorem thm_5_4_single_attach (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    c064 α + c064 β ≤ Mfunc α β :=
  Proofs.thm_5_4_single_attach α β hα hβ

/-- **Corollary B.6 (Global Uncapped Separation):**
for every `α, β ≥ 0`, `muBar α + muBar β ≤ Mfunc α β`. -/
theorem cor_B_6_uncapped_sep (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    muBar α + muBar β ≤ Mfunc α β :=
  Proofs.cor_B_6_uncapped_sep α β hα hβ

/-- **Lemma B.7 (Elimination of crossing Pairing 3 in the relaxed free-contact problem):**
For `α, β ∈ [0, π]` let `C ⊆ Ω̃_1` be compact and connected, of finite length, contain `u₁ = (1, 0)` and `u_d = (1, Δ)` with `Δ > 0`, and meet
`H̃_{-α}` and `H̃_{Δ + β}`. Then there are a compact connected `C' ⊆ C` with `ℋ¹(C') ≤ ℋ¹(C)` and contact points
`P⁻ ∈ H̃_{-α}`, `P⁺ ∈ H̃_{Δ + β}` in `C'` such that `C'` has the type Pairing 1 (`{u₁, P⁻} | {u_d, P⁺}`) or Pairing 2
(`{u₁, u_d} | {P⁻, P⁺}`), and no compact connected proper subset of `C'` contains `u₁`, `u_d`, `P⁻` and `P⁺`. So the crossing type
Pairing 3 is never needed. Moreover `C'` is a shortest one among all compact connected subsets of `C` that contain `u₁` and `u_d`
and meet both half-planes. -/
theorem lem_B_7_pairing3
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    ∃ C' ⊆ C, IsCompact C' ∧ IsConnected C' ∧ H1Ext C' ≤ H1Ext C ∧
      (∃ Pm ∈ C', ∃ Pp ∈ C', InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
        (IsTwoBranchTree C' (1, 0) Pm (1, Δ) Pp ∨ IsTwoBranchTree C' (1, 0) (1, Δ) Pm Pp) ∧
        ∀ D ⊆ C', IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D → Pm ∈ D → Pp ∈ D →
          D = C') ∧
      ∀ D ⊆ C, IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D →
        (∃ X ∈ D, InHalfPlaneExt (-α) X) → (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → H1Ext C' ≤ H1Ext D :=
  Rows.lem_B_7_pairing3 Δ α β hΔ hα0 hαpi hβ0 hβpi C hComp hConn hIn hFin h0 h1 hMinus hPlus

/-- **Theorem 5.5 (Multi-attachment middle-component separation):**
Every compact connected `C ⊆ Ω̃_1` of finite length that contains `(1, 0)` and `(1, Δ)` with `Δ > 0` and
meets `H̃_{-α}` and `H̃_{Δ + β}`, where `α, β ∈ [0, π]`, satisfies `ℋ¹(C) - Δ ≥ c_{0.64}(α) + c_{0.64}(β)`. -/
theorem thm_5_5_multi_attach
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    c064 α + c064 β ≤ (H1Ext C).toReal - Δ :=
  Rows.thm_5_5_multi_attach Δ α β hΔ hα0 hαpi hβ0 hβpi C hComp hConn hIn hFin h0 h1 hMinus hPlus

/-- **Lemma 5.6 (Global non-negative and uniform strict `Λ_loose` bounds for middle components):**
Let `C ⊆ Ω̃_1` be compact and connected, of finite length, contain `(1, 0)` and `(1, Δ)` (`Δ ≥ 0`, one
attachment for `Δ = 0`), and meet `H̃_{-α}` and `H̃_{Δ + β}`, where `α, β ∈ [0, π]`. Then
(1) `ℋ¹(C) - Δ ≥ Λ_loose(α) + Λ_loose(β)`;
(2) for `θ_* ∈ (0, π/2]` the margin `η_mid(θ_*)` is positive, and it is gained whenever
    `max α β ∈ [θ_*, 2.20]`. -/
theorem lem_5_6_lambda_loose
    (Δ α β : ℝ) (hΔ : 0 ≤ Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    LambdaLoose α + LambdaLoose β ≤ (H1Ext C).toReal - Δ ∧
    ∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 →
      0 < etaMid θs ∧
      (θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
        etaMid θs ≤ (H1Ext C).toReal - Δ - LambdaLoose α - LambdaLoose β) :=
  Rows.lem_5_6_lambda_loose Δ α β hΔ hα0 hαpi hβ0 hβpi C hComp hConn hIn hFin h0 h1 hMinus hPlus

/-- **Lemma 6.1 (Connected covered arcs and closed trapped exterior pockets):**
For compact connected `C ⊆ cl(B_R(0)) \ B_{R-1}(0)`: (1) the covered set `q(C)` is compact and connected;
(2) for every bounded connected component `𝒫` of the complement of `C ∪ cl(B_{R-1}(0))`, the closure of
`𝒫` covers no point of `∂B_R(0)` that `C` does not cover. -/
theorem lem_6_1_pockets
    (R : ℝ) (hR : 1 < R) (C : Set ℂ) (hC_comp : IsCompact C) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ closedDisk R ∩ omegaExt (R - 1)) :
    (IsCompact (coveredArc R C) ∧ IsConnected (coveredArc R C)) ∧
    ∀ x ∈ (C ∪ closedDisk (R - 1))ᶜ,
      Bornology.IsBounded (connectedComponentIn (C ∪ closedDisk (R - 1))ᶜ x) →
      coveredArc R (closure (connectedComponentIn (C ∪ closedDisk (R - 1))ᶜ x)) ⊆ coveredArc R C :=
  Rows.lem_6_1_pockets R hR C hC_comp hC_conn hC_sub

/-- **Lemma 6.2 (No two-component exterior cover):**
Let `Σ̃ ⊆ cl(B_R(0))` be a compact connected covering set of finite length. Suppose its part outside
`B_ρ(0)`, `ρ = R - 1`, contains two disjoint compact connected sets `C₁, C₂` that together cover `∂B_R(0)`,
and a connected `T ⊆ Σ̃ ∩ cl(B_ρ(0))` with `ℋ¹(T ∩ (C₁ ∪ C₂)) = 0` contains a point `u₁` of `C₁` and a point
`u₂` of `C₂` on `∂B_ρ(0)`. Then `ℋ¹(Σ̃) > L_H(R)`, and if the shorter central angle `2ψ₁` between `u₁` and
`u₂` has `ψ₁ ≥ ψ_min > 0`, the excess is at least `ρ η_2(R, ψ_min) > 0`. -/
theorem lem_6_2_no_two_comp
    (R : ℝ) (hR : 1 < R) (S C₁ C₂ T : Set ℂ)
    (hS : IsCompetitor R 1 S) (hSsub : S ⊆ closedDisk R) (hFin : H1 S ≠ ⊤)
    (hC1_comp : IsCompact C₁) (hC1_conn : IsConnected C₁) (hC1_sub : C₁ ⊆ S ∩ omegaExt (R - 1))
    (hC2_comp : IsCompact C₂) (hC2_conn : IsConnected C₂) (hC2_sub : C₂ ⊆ S ∩ omegaExt (R - 1))
    (hDisj : Disjoint C₁ C₂) (hCov : CoversCircle R 1 (C₁ ∪ C₂))
    (hT_conn : IsConnected T) (hT_sub : T ⊆ S ∩ closedDisk (R - 1)) (hT_zero : H1 (T ∩ (C₁ ∪ C₂)) = 0)
    (u₁ u₂ : ℂ) (hu₁ : u₁ ∈ C₁ ∩ T ∩ circleSet (R - 1)) (hu₂ : u₂ ∈ C₂ ∩ T ∩ circleSet (R - 1)) :
    horseshoeLen R 1 < H1Real S ∧
    ∀ ψ₁ ψmin : ℝ, 0 < ψmin → ψmin ≤ ψ₁ → ψ₁ ≤ Real.pi / 2 → dist u₁ u₂ = 2 * (R - 1) * Real.sin ψ₁ →
      0 < etaTwoComp R ψmin ∧ horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real S :=
  Rows.lem_6_2_no_two_comp R hR S C₁ C₂ T hS hSsub hFin hC1_comp hC1_conn hC1_sub hC2_comp hC2_conn hC2_sub hDisj hCov hT_conn hT_sub hT_zero u₁ u₂ hu₁ hu₂

/-- **Theorem 6.3 (Finite-forest full-component reduction):**
(1) Every compact connected covering set `Σ ⊆ cl(B_R(0))` of finite length has, for every `ε > 0`, a finite
full-component forest `Σ̃` of length at most `ℋ¹(Σ) + ε` which is again a compact connected covering set. Its outer
parts lie within `ε` of `Σ` and are together at most `ε` longer than the part of `Σ` outside `B_ρ(0)`, `ρ = R - 1`, and
`m = 1 + ∑ (k_i - 1)`. The case of one outer part and no tree is allowed: it occurs when one part covers alone.
This holds without any minimality.
(2) If `Σ` is a maximal distance minimizer and contains a point `x₀` with `‖x₀‖ < ρ`, then for every
`0 < ε < ε₀(ρ - ‖x₀‖, R)` there is such a forest with at least three outer parts and `ℋ¹(Σ) ≤ ℋ¹(Σ̃) ≤ ℋ¹(Σ) + ε`. By Theorem 8.2
there is no such `Σ`. -/
theorem thm_6_3_forest_reduction (R : ℝ) (hR : 1 < R) (S : Set ℂ) :
    (IsCompetitor R 1 S → S ⊆ closedDisk R → H1 S ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
      ∃ F : FiniteForest R, IsCompetitor R 1 F.toSet ∧ F.toSet ⊆ closedDisk R ∧
        H1Real F.toSet = F.totalLen ∧ F.totalLen ≤ H1Real S + ε ∧
        (∑ j : Fin F.m, H1Real (F.extComp j)) ≤ H1Real (S \ openDisk (R - 1)) + ε ∧
        (∀ j, ∀ z ∈ F.extComp j, ∃ s ∈ S, dist z s ≤ ε) ∧
        F.m = 1 + ∑ i : Fin F.r, (F.k i - 1)) ∧
    (IsMDM R 1 S → ∀ x₀ ∈ S, ‖x₀‖ < R - 1 →
      0 < epsZero (R - 1 - ‖x₀‖) R ∧
      ∀ ε : ℝ, 0 < ε → ε < epsZero (R - 1 - ‖x₀‖) R →
        ∃ F : FiniteForest R, 3 ≤ F.m ∧ IsCompetitor R 1 F.toSet ∧ F.toSet ⊆ closedDisk R ∧
          H1Real F.toSet = F.totalLen ∧ H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε) :=
  Rows.thm_6_3_forest_reduction R hR S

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
      uR ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩ < uL ⟨0, Nat.zero_lt_of_lt hm⟩ + 2 * Real.pi ∧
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
      (uR ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩ ≤ ψ ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩ ∧
        ψ ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩ ≤ uL ⟨0, Nat.zero_lt_of_lt hm⟩ + 2 * Real.pi ∧
        R • unitPt (ψ ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩) ∈ coveredArc R (F.extComp (c ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩)) ∩
          coveredArc R (F.extComp (c ⟨0, Nat.zero_lt_of_lt hm⟩))) ∧
      (∀ (j : Fin F.m) (h : j.val + 1 < F.m), uL ⟨j.val + 1, h⟩ - uR j ≤
        uL ⟨0, Nat.zero_lt_of_lt hm⟩ + 2 * Real.pi - uR ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩) ∧
      ∃ K : Fin F.m → Set (ℝ × ℝ), ∀ j,
        IsCompact (K j) ∧ IsConnected (K j) ∧ (∀ X ∈ K j, InOtildeOne X) ∧ Set.InjOn projExt (K j) ∧
        (fun X => (R - 1) • projExt X) '' K j = F.extComp (c j) ∧
        ((1 : ℝ), uL j) ∈ K j ∧ ((1 : ℝ), uR j) ∈ K j ∧
        (∃ X ∈ K j, InDiskExt R (ψ j) X) ∧
        (∃ X ∈ K j, InDiskExt R (if h : 0 < j.val then ψ ⟨j.val - 1, Nat.sub_lt_of_lt j.isLt⟩
          else ψ ⟨F.m - 1, Nat.sub_one_lt_of_lt hm⟩ - 2 * Real.pi) X) ∧
        ENNReal.ofReal (R - 1) * H1Ext (K j) ≤ H1 (F.extComp (c j)) :=
  Rows.thm_6_4_annulus_order R hR F hm

/-- **Theorem 6.5 (Planar forest gap-assignment bijection and forest-to-single-tree lift):**
(1) There is a bijection between the non-omitted gaps `β_j` and the non-root gaps `G_{i, ℓ}` of the terminal
    sets with `β_j ⊆ G_{i, ℓ}`;
(2) for every non-decreasing `W` on `[0, π/2]`, when the omitted gap is a largest one,
    `∑_j W(|β_j| / 2) ≤ ∑_i ∑_{ℓ ≠ ℓ_max(i)} W(|G_{i, ℓ}| / 2)`.
The paper also assumes that the trees do not cross and that the arcs are attachment hulls. Neither is needed. -/
theorem thm_6_5_forest_bijection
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
            W ((if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) / 2)) :=
  Forest.thm_6_5_forest_bijection_proof F

/-- **Theorem 7.1 (Exclusion of chord-only interior forests):**
(1) A chord-only finite forest with a chord of half-gap at least `ψ ∈ (0, π/2]` has length at least
    `L_H(R) + ρ η` with `η = etaChordOf ψ > 0`, which depends on `ψ` alone (step 3 of the proof);
(2) every chord-only finite forest has length at least `L_H(R)`;
(3) if `Σ` is a maximal distance minimizer that contains a point `x₀` with `‖x₀‖ < ρ`, `δ = 1 - ‖x₀‖ / ρ`, then
    every chord-only finite forest with length between `ℋ¹(Σ)` and `ℋ¹(Σ) + ε`, `0 < ε` below the printed bound, has
    length at least `L_H(R) + ρ η_chord(δ)`. By Theorem 8.2 there is no such `Σ`. -/
theorem thm_7_1_chord_only (R : ℝ) (hR : 1 < R) :
    (∀ F : FiniteForest R, (∀ i, F.k i = 2) → ∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 →
      (∃ i : Fin F.r, ∀ ℓ : Fin (F.k i), ψ ≤ halfGap (F.terms i) ℓ) →
      0 < etaChordOf ψ ∧ horseshoeLen R 1 + (R - 1) * etaChordOf ψ ≤ F.totalLen) ∧
    (∀ F : FiniteForest R, (∀ i, F.k i = 2) → horseshoeLen R 1 ≤ F.totalLen) ∧
    (∀ S : Set ℂ, IsMDM R 1 S → ∀ x₀ ∈ S, ‖x₀‖ < R - 1 → ∀ ε : ℝ, 0 < ε →
      ε < min (epsZero (R - 1 - ‖x₀‖) R)
        ((R - 1 - ‖x₀‖) / (32 * Real.log (16 * Real.pi / ((R - 1 - ‖x₀‖) / (R - 1))))) →
      ∀ F : FiniteForest R, H1Real S ≤ F.totalLen → F.totalLen ≤ H1Real S + ε → (∀ i, F.k i = 2) →
        0 < etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ∧
        horseshoeLen R 1 + (R - 1) * etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤ F.totalLen) :=
  Rows.thm_7_1_chord_only R hR

/-- **Theorem 8.1 (Quantitative Circle-Steiner Surplus):**
for every `κ ≥ 3`, every `S : CircleTerminals κ`, and every planar
embedded straight-line tree `T` spanning `S` with nonzero edges, degree-1 terminal leaves on `S¹`,
and `120°` force-balanced trivalent interior vertices in `B_1(0)` (`T.IsFull` and `T.IsPlanar`,
covering both full length-minimizing Euclidean Steiner trees and stationary non-minimizing
configurations satisfying the same hypotheses), omitting one maximum gap `iMax`,
`(780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax`. -/
theorem thm_8_1_steiner_surplus
    {κ : ℕ} (hκ : 3 ≤ κ) (S : CircleTerminals κ)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin κ) (hiMax : IsMaxGapIdx S iMax) :
    (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax :=
  Lane2.thm_8_1_steiner_surplus_proof hκ S T hFull hPlanar iMax hiMax

/-- **Theorem 8.2 (No interior penetration and proof of Theorem 1.1 for `R > 1`, `r = 1`):**
(1) Every compact connected covering set has length at least `L_H(R)`;
(2) no maximal distance minimizer of `∂B_R(0)` at distance `1` meets `B_{R-1}(0)`, and every one is a rotated
    copy of the horseshoe and has length `L_H(R)`. -/
theorem thm_8_2_completion (R : ℝ) (hR : 1 < R) (S : Set ℂ) :
    (IsCompetitor R 1 S → ENNReal.ofReal (horseshoeLen R 1) ≤ H1 S) ∧
    (IsMDM R 1 S → Disjoint S (openDisk (R - 1)) ∧
      (∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) ∧ H1Real S = horseshoeLen R 1) :=
  Rows.thm_8_2_completion R hR S

end MPSHorseshoe
end
