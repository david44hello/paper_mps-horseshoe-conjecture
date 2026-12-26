/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.Basic

/-!
# The Miranda-Paolini-Stepanov horseshoe conjecture: 30 statements for 29 numbered results

The definitions have the same imports and the same text as in `MPSHorseshoe/Defs.lean`. The 29 numbered results of the paper follow
with open proofs, Theorem 1.1 first. The library `MPSHorseshoe` proves them under the same names, without any assumed statement.
Definitions: distance minimizers and the horseshoe, the exterior cover `[1, ∞) × ℝ` with its path
metric, the cost functions of the outer parts, planar trees with terminals on the unit circle, and finite forests of outer parts and trees.
-/

@[expose] public section

namespace MPSHorseshoe
/-- Unit circle point `e^{iθ}` in `ℂ ≃ ℝ²`. -/
noncomputable def unitPt (θ : ℝ) : ℂ :=
  ⟨Real.cos θ, Real.sin θ⟩
/-- Circle of radius `R` centered at the origin in `ℂ`. -/
def circleSet (R : ℝ) : Set ℂ :=
  Metric.sphere (0 : ℂ) R
/-- Closed disk of radius `R` centered at the origin in `ℂ`. -/
def closedDisk (R : ℝ) : Set ℂ :=
  Metric.closedBall (0 : ℂ) R
/-- Open disk of radius `R` centered at the origin in `ℂ`. -/
def openDisk (R : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) R
/-- Closed exterior `Ω_ext(ρ) = ℝ² \ Int(B_ρ(0))`. -/
def omegaExt (ρ : ℝ) : Set ℂ :=
  (openDisk ρ)ᶜ
/-- One-dimensional Hausdorff measure `ℋ¹` on `ℂ`. -/
noncomputable def H1 (S : Set ℂ) : ENNReal :=
  MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) S
/-- Real-valued `ℋ¹(S)` (used when `H1 S ≠ ⊤`). -/
noncomputable def H1Real (S : Set ℂ) : ℝ :=
  (H1 S).toReal
/-- Covering constraint: every point of `∂B_R(0)` lies within distance `r` of some point of `S`. For compact `S` and `r > 0`
this is `M ⊆ cl(B_r(S))`. -/
def CoversCircle (R r : ℝ) (S : Set ℂ) : Prop :=
  ∀ Q ∈ circleSet R, ∃ p ∈ S, dist p Q ≤ r
/-- A compact connected planar competitor covering `∂B_R(0)` at distance `r`. -/
def IsCompetitor (R r : ℝ) (S : Set ℂ) : Prop :=
  IsCompact S ∧ IsConnected S ∧ CoversCircle R r S
/-- A maximal distance minimizer (MDM) for `(∂B_R(0), r)`. -/
def IsMDM (R r : ℝ) (S : Set ℂ) : Prop :=
  IsCompetitor R r S ∧ ∀ S' : Set ℂ, IsCompetitor R r S' → H1 S ≤ H1 S'
/-- Optimal horseshoe half-mouth angle `α^*(R, r) = arccos((R - r) / R)`. -/
noncomputable def alphaStar (R r : ℝ) : ℝ :=
  Real.arccos ((R - r) / R)
/-- Optimal horseshoe tangent segment length `t^*(R, r) = √(2 R r - r²) - r`. -/
noncomputable def tStar (R r : ℝ) : ℝ :=
  Real.sqrt (2 * R * r - r ^ 2) - r
/-- Exact length `L_H(R, r) = 2(π - α^*)ρ + 2 t^*` of the optimal horseshoe. -/
noncomputable def horseshoeLen (R r : ℝ) : ℝ :=
  2 * (Real.pi - alphaStar R r) * (R - r) + 2 * tStar R r
/-- Symmetric optimal horseshoe `Σ_H(R, r)` with mouth centered on the positive real axis. -/
noncomputable def horseshoeSet (R r : ℝ) : Set ℂ :=
  {z : ℂ | ∃ θ ∈ Set.Icc (alphaStar R r) (2 * Real.pi - alphaStar R r),
      z = (R - r) • unitPt θ} ∪
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) (tStar R r),
      z = (R - r) • unitPt (alphaStar R r) + t • unitPt (alphaStar R r - Real.pi / 2)} ∪
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) (tStar R r),
      z = (R - r) • unitPt (-alphaStar R r) + t • unitPt (-alphaStar R r + Real.pi / 2)}
/-- Counterclockwise rotation of a planar set by angle `φ`. -/
noncomputable def rotSet (φ : ℝ) (S : Set ℂ) : Set ℂ :=
  (fun z : ℂ => unitPt φ * z) '' S

/-! ### Dimensionless Universal Exterior Cover `Ω̃_1 = [1, ∞) × ℝ` -/
/-- Membership predicate `s ≥ 1` for polar coordinates `X = (s, φ) ∈ Ω̃_1`. -/
def InOtildeOne (X : ℝ × ℝ) : Prop :=
  1 ≤ X.1
/-- Covering projection `π(s, φ) = s e^{iφ}` from `Ω̃_1` to `ℂ`. -/
noncomputable def projExt (X : ℝ × ℝ) : ℂ :=
  X.1 • unitPt X.2
/-- Tangent half-angle `γ(s) = arccos(1 / s)` for `s ≥ 1`. -/
noncomputable def gammaRad (s : ℝ) : ℝ :=
  Real.arccos (1 / s)
/-- Dimensionless involute excess `F_1(s) = √(s² - 1) - arccos(1 / s)`. -/
noncomputable def F1 (s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 - 1) - Real.arccos (1 / s)
/-- Normalized outer radius `R_1 = R / (R - 1)`. -/
noncomputable def R1Val (R : ℝ) : ℝ :=
  R / (R - 1)
/-- Normalized covering disk radius `r_1 = 1 / (R - 1)`. -/
noncomputable def r1Val (R : ℝ) : ℝ :=
  1 / (R - 1)
/-- Dimensionless half gap saving `(1/2) G_1(R) = r_1 - F_1(R_1)`. -/
noncomputable def halfG1 (R : ℝ) : ℝ :=
  r1Val R - F1 (R1Val R)
/-- Dimensionless gap saving `G_1(R) = G(R) / ρ`. -/
noncomputable def G1 (R : ℝ) : ℝ :=
  2 * halfG1 R
/-- Normalized tangent segment length `t_1^* = tan(α^*) - r_1 = α^* - (1/2) G_1(R)`. -/
noncomputable def t1Star (R : ℝ) : ℝ :=
  Real.tan (alphaStar R 1) - r1Val R
/-- Exact intrinsic path metric `d_{Ω̃_1}(X, Y)` on the universal exterior cover `Ω̃_1`. -/
noncomputable def dExt (X Y : ℝ × ℝ) : ℝ :=
  let dphi := |X.2 - Y.2|
  if dphi ≤ gammaRad X.1 + gammaRad Y.1 then
    Real.sqrt (X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos dphi)
  else
    dphi + F1 X.1 + F1 Y.1
/-- Diameter of a set of the cover in the path metric `dExt`. -/
noncomputable def diamExt (U : Set (ℝ × ℝ)) : ENNReal :=
  ⨆ X ∈ U, ⨆ Y ∈ U, ENNReal.ofReal (dExt X Y)

/-- One-dimensional Hausdorff measure on the cover `Ω̃_1` with its path metric `dExt`: the limit for
    `δ → 0` of the smallest sums of diameters of countable covers by sets of diameter at most `δ`. -/
noncomputable def H1Ext (K : Set (ℝ × ℝ)) : ENNReal :=
  ⨆ (δ : ENNReal) (_ : 0 < δ), ⨅ (U : ℕ → Set (ℝ × ℝ)) (_ : K ⊆ ⋃ n, U n)
    (_ : ∀ n, diamExt (U n) ≤ δ), ∑' n, diamExt (U n)

/-- For sets in the cover: `A` is a path from `P` to `Q` of length at most `ℓ`, the image of `[0, ℓ]` under a map that does
    not increase distances. -/
def IsPathExt (A : Set (ℝ × ℝ)) (P Q : ℝ × ℝ) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∃ g : ℝ → ℝ × ℝ, g 0 = P ∧ g ℓ = Q ∧ g '' Set.Icc 0 ℓ = A ∧
    ∀ s ∈ Set.Icc 0 ℓ, ∀ t ∈ Set.Icc 0 ℓ, dExt (g s) (g t) ≤ |s - t|

/-- `S` has the type `{a, b} | {c, d}`: it is the union of five paths, from `a` and `b` to a branch point `Y`, from `Y` to a
    branch point `X`, and from `c` and `d` to `X`. The length of `S` is the sum of the five lengths, so the paths overlap only
    in length zero. A cycle is not excluded here, but the minimality in Lemma B.7 excludes it. `Y` and `X` may coincide. -/
def IsTwoBranchTree (S : Set (ℝ × ℝ)) (a b c d : ℝ × ℝ) : Prop :=
  ∃ (Y X : ℝ × ℝ) (A₁ A₂ A₃ A₄ A₅ : Set (ℝ × ℝ)) (ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ : ℝ),
    IsPathExt A₁ a Y ℓ₁ ∧ IsPathExt A₂ b Y ℓ₂ ∧ IsPathExt A₃ Y X ℓ₃ ∧ IsPathExt A₄ c X ℓ₄ ∧ IsPathExt A₅ d X ℓ₅ ∧
    S = A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∧ H1Ext S = ENNReal.ofReal (ℓ₁ + ℓ₂ + ℓ₃ + ℓ₄ + ℓ₅)
/-- Involute calibration `Ψ_-^{(1)}(s, φ) = φ - F_1(s)`. -/
noncomputable def psiMinus1 (X : ℝ × ℝ) : ℝ := X.2 - F1 X.1
/-- Involute calibration `Ψ_+^{(1)}(s, φ) = -φ - F_1(s)`. -/
noncomputable def psiPlus1 (X : ℝ × ℝ) : ℝ := -X.2 - F1 X.1
/-- Lifted covering disk `D_θ(R) = cl(B_{r_1}(R_1 e^{iθ}))` at angle `θ` in `Ω̃_1`. -/
def InDiskExt (R θ : ℝ) (X : ℝ × ℝ) : Prop :=
  1 ≤ X.1 ∧ |X.2 - θ| ≤ alphaStar R 1 ∧ dist (projExt X) (R1Val R • unitPt θ) ≤ r1Val R
/-- Lifted supporting half-plane `H̃_θ = {X ∈ Ω̃_1 : |φ - θ| < π/2, s cos(φ - θ) ≥ 1}`. -/
def InHalfPlaneExt (θ : ℝ) (X : ℝ × ℝ) : Prop :=
  1 ≤ X.1 ∧ |X.2 - θ| < Real.pi / 2 ∧ 1 ≤ X.1 * Real.cos (X.2 - θ)
/-- Unique radial-gradient contact point `Q_{-u}^* ∈ ∂D_{-u}(R)` in `Ω̃_1` polar coordinates. -/
noncomputable def qStarMinus (R u : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1 + (t1Star R) ^ 2), -u + alphaStar R 1 - Real.arctan (t1Star R))
/-- Unique symmetric contact point `Q_b^* ∈ ∂D_b(R)` in `Ω̃_1` polar coordinates. -/
noncomputable def qStarPlus (R b : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1 + (t1Star R) ^ 2), b - alphaStar R 1 + Real.arctan (t1Star R))
/-- Point-to-set intrinsic distance in `Ω̃_1`. -/
noncomputable def distExtSet (X : ℝ × ℝ) (S : Set (ℝ × ℝ)) : ℝ :=
  sInf ((fun Q => dExt X Q) '' S)
/-- Intrinsic distance `d_{Ω̃_1}(X, D_θ(R))`. -/
noncomputable def distDiskExt (R θ : ℝ) (X : ℝ × ℝ) : ℝ :=
  distExtSet X {Q : ℝ × ℝ | InDiskExt R θ Q}
/-- Intrinsic distance `d_{Ω̃_1}(X, H̃_θ)`. -/
noncomputable def distHalfPlaneExt (θ : ℝ) (X : ℝ × ℝ) : ℝ :=
  distExtSet X {Q : ℝ × ℝ | InHalfPlaneExt θ Q}

/-! ### End-Component and Middle-Component Functionals (Section 5 & Appendix B) -/
/-- `R`-independent three-leg half-plane functional `M(u, v)`. -/
noncomputable def Mfunc (u v : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
    L = dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt v X}
/-- Exact end-component three-leg functional `L_end(u, v; R)`. -/
noncomputable def Lend (u v R : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
    L = dExt (1, 0) X + distDiskExt R (-u) X + distHalfPlaneExt v X}
/-- Piecewise explicit reference bound `Λ̃(v)`. -/
noncomputable def LambdaTilde (v : ℝ) : ℝ :=
  if v ≤ Real.pi / 6 then
    2 * Real.sin v * (1 - Real.cos v)
  else if v ≤ Real.pi / 2 then
    1 - Real.cos v
  else
    v + 1 - Real.pi / 2
/-- Universal `R`-independent end-component functional `Λ_*(v)`. -/
noncomputable def LambdaStar (v : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ u : ℝ, 0 ≤ u ∧ L = Mfunc u v - u + Real.pi / 2 - 1}
/-- Non-wrapping right trapezoid `ℬ(R)`. -/
def TrapezoidB (R u v : ℝ) : Prop :=
  halfG1 R < u ∧ u < alphaStar R 1 ∧ 0 < v ∧ v < alphaStar R 1 + Real.pi / 6 - u
/-- Limiting trapezoid `ℬ_0` as `R → 1⁺`. -/
def TrapezoidB0 (u v : ℝ) : Prop :=
  Real.pi / 2 - 1 < u ∧ u < Real.pi / 2 ∧ 0 < v ∧ v < 2 * Real.pi / 3 - u
/-- Localization function `ξ(s)` in Theorem 5.2. -/
noncomputable def xiElim (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 2 then -F1 s else Real.pi / 2 - 1 - gammaRad s
/-- Localization function `δ_*(s) = max (π/2 - γ(s)) (γ(s))` in Theorem 5.2. -/
noncomputable def deltaStar (s : ℝ) : ℝ :=
  max (Real.pi / 2 - gammaRad s) (gammaRad s)
/-- Uniform strict end-component margin `η_end(v)`. -/
noncomputable def etaEnd (v : ℝ) : ℝ :=
  min (LambdaTilde v - (v - Real.sin v)) ((1 / 5 : ℝ) * (1 - Real.cos v) ^ 2)
/-- Switching point `u_sw = π - arcsin(π/2 - 1)` for `Λ_loose`. -/
noncomputable def uSw : ℝ :=
  Real.pi - Real.arcsin (Real.pi / 2 - 1)
/-- Loose global lower potential `Λ_loose(u)`. -/
noncomputable def LambdaLoose (u : ℝ) : ℝ :=
  if u ≤ uSw then u - Real.sin u else u + 1 - Real.pi / 2
/-- Auxiliary `C¹` potential `φ_{1/2}(u)` in Lemma 5.6. -/
noncomputable def phiHalf (u : ℝ) : ℝ :=
  if u ≤ Real.arctan 2 then
    (1 / 2 : ℝ) * (Real.tan u - u)
  else if u ≤ Real.pi / 2 then
    1 - (1 / 2 : ℝ) * Real.arcsin (2 * Real.cos u)
  else
    u + 1 - Real.pi / 2
/-- Uniform strict middle-component margin `η_mid(θ_*)`. -/
noncomputable def etaMid (θs : ℝ) : ℝ :=
  min (min (Real.sin (θs / 2) * Real.tan (θs / 2) - (θs - Real.sin θs))
           (phiHalf θs - (θs - Real.sin θs)))
      (min (Real.sin θs) (82 / 1000 : ℝ))
/-- Four-regime Cauchy–Schwarz dual lower bound `M_dual(α, β)` (Lemma B.1). -/
noncomputable def Mdual (α β : ℝ) : ℝ :=
  let A := min (1 - Real.cos α) (1 - Real.cos β)
  let B := max (1 - Real.cos α) (1 - Real.cos β)
  let θ := α + β
  if θ = 0 then 0
  else if 2 * Real.pi / 3 ≤ θ then A + B
  else if Real.pi / 2 < θ ∧ B * Real.cos θ ≤ A * Real.cos (2 * θ) then B - 2 * A * Real.cos θ
  else if θ ≤ Real.pi / 2 ∧ A ≤ B * Real.cos θ then B
  else Real.sqrt (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ) / Real.sin θ
/-- Closed-form dual kernel `K(ψ)` (Lemma B.5). -/
noncomputable def Kdual (ψ : ℝ) : ℝ :=
  1 - Real.cos ψ - Real.sqrt (2 * Real.sin ψ - (Real.sin ψ) ^ 2) + Real.arcsin (1 - Real.sin ψ)
/-- Dual lower bound `𝒟(v, ψ) = v - cos (v - ψ) - K(ψ)` (Lemma B.5). -/
noncomputable def Ddual (v ψ : ℝ) : ℝ :=
  v - Real.cos (v - ψ) - Kdual ψ
/-- Outward equilateral apex radius `ρ_△(ψ) = cos ψ + √3 sin ψ = 2 sin(ψ + π/6)`. -/
noncomputable def rhoTri (ψ : ℝ) : ℝ :=
  Real.cos ψ + Real.sqrt 3 * Real.sin ψ
/-- Strictly concave Melzak–Ptolemy cherry barrier `B(ψ)` on `[0, π/2]`. -/
noncomputable def melzakB (ψ : ℝ) : ℝ :=
  Real.sqrt (rhoTri ψ ^ 2 - 1 / 4) - Real.sqrt 3 / 2 + ψ / 2 - Real.pi / 12 +
    (1 / 2) * Real.arcsin (1 / (2 * rhoTri ψ))
/-- The four admissibility conditions `(A1)–(A4)` on a continuous increasing potential `W`. -/
def AdmissibleW (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Set.Icc 0 (Real.pi / 2)) ∧
  W 0 = 0 ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → y - x ≤ W y - W x) ∧
  (∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 → W ψ < 2 * Real.sin ψ) ∧
  (∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 3 → W ψ < melzakB ψ) ∧
  (∀ ψ : ℝ, Real.pi / 3 ≤ ψ → ψ ≤ Real.pi / 2 → W ψ - ψ < melzakB (Real.pi / 3) - Real.pi / 3)
/-- Transition angle `ψ_0 = arcsin((√5 - 1) / 2)`. -/
noncomputable def psi0 : ℝ :=
  Real.arcsin ((Real.sqrt 5 - 1) / 2)
/-- Superlinear intercept `b_super = ψ_0 - (sec ψ_0 - 1)`. -/
noncomputable def bSuper : ℝ :=
  psi0 - (1 / Real.cos psi0 - 1)
/-- Small-angle potential `g_1(ψ) = 2ψ - 4 sin ψ (1 - cos ψ)`. -/
noncomputable def g1Func (ψ : ℝ) : ℝ :=
  2 * ψ - 4 * Real.sin ψ * (1 - Real.cos ψ)
/-- Base potential `Φ_0(ψ)`. -/
noncomputable def Phi0Func (ψ : ℝ) : ℝ :=
  if ψ ≤ psi0 then 2 * ψ - (1 / Real.cos ψ - 1) else bSuper + ψ

/-- Least concave majorant `F_master` of `max(g_1 1_{[0, 0.30]}, Φ_0)` on `[0, ∞)`,
    defined as the pointwise infimum of all affine majorants `t ↦ a * t + b` on `[0, ∞)`. -/
noncomputable def Fmaster (ψ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ a b : ℝ,
    (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
    (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧
    a * ψ + b = y}
/-- Half potential `φ(u) = F_master(u) / 2`. -/
noncomputable def phiMaster (u : ℝ) : ℝ := Fmaster u / 2
/-- Half base potential `φ̄(u) = Φ_0(u) / 2`. -/
noncomputable def phiBar (u : ℝ) : ℝ := Phi0Func u / 2
/-- Capped half potential `φ_{0.64}(u) = min (φ(u)) 0.64`. -/
noncomputable def phi064 (u : ℝ) : ℝ := min (phiMaster u) (64 / 100 : ℝ)
/-- Capped potential `Φ_{0.64}(u) = 2 φ_{0.64}(u)`. -/
noncomputable def Phi064 (u : ℝ) : ℝ := 2 * phi064 u
/-- Capped cost `c_{0.64}(u) = u - φ_{0.64}(u)` of a reach `u`. -/
noncomputable def c064 (u : ℝ) : ℝ := u - phi064 u
/-- Uncapped cost `μ̄(u) = u - φ̄(u)` (Corollary B.6). -/
noncomputable def muBar (u : ℝ) : ℝ := u - phiBar u
/-- Cap angle `u_C = 1.28 - b_super`, from which on `φ_{0.64}` is constant. -/
noncomputable def uCap : ℝ := (128 / 100 : ℝ) - bSuper
/-- End-component deficit `ℰ(u, v; R)` relative to `φ_{0.64}`. -/
noncomputable def deficitE (u v R : ℝ) : ℝ :=
  max 0 (v - (Lend u v R - u + halfG1 R) - phi064 v)

/-! ### Ordered Circle Terminals and Finite Euclidean Steiner Trees on `S¹` -/
/-- `k ≥ 2` distinct points on `S¹` specified by strictly increasing polar angles inside a `2π`-window. -/
structure CircleTerminals (k : ℕ) where
  hk : 2 ≤ k
  angle : Fin k → ℝ
  strictMono : StrictMono angle
  span_lt : angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ <
    angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ + 2 * Real.pi
/-- Consecutive gap half-angle `ψ_i = |I_i| / 2 > 0` between terminal `i` and terminal `i + 1 (mod k)`. -/
noncomputable def halfGap {k : ℕ} (S : CircleTerminals k) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then
    (S.angle ⟨i.val + 1, h⟩ - S.angle i) / 2
  else
    (S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ + 2 * Real.pi - S.angle i) / 2
/-- Index `iMax` attaining the maximum consecutive gap half-angle. -/
def IsMaxGapIdx {k : ℕ} (S : CircleTerminals k) (iMax : Fin k) : Prop :=
  ∀ j : Fin k, halfGap S j ≤ halfGap S iMax
/-- Gap-potential sum `𝒲(S) = ∑_{i ≠ iMax} W(ψ_i)` omitting one maximum gap. -/
noncomputable def gapSumOmit {k : ℕ} (W : ℝ → ℝ) (S : CircleTerminals k) (iMax : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.erase iMax, W (halfGap S i)

/-- A finite tree with straight edges in `cl(B_1(0))` whose first `k` nodes are the terminals `S` and whose other nodes are
    free. That its edges do not cross is a separate condition, `IsPlanar`. -/
structure CircleSteinerTree {k : ℕ} (S : CircleTerminals k) where
  nSteiner : ℕ
  graph : SimpleGraph (Fin (k + nSteiner))
  isTree : graph.IsTree
  pos : Fin (k + nSteiner) → ℂ
  pos_terminal : ∀ i : Fin k, pos ⟨i.val, Nat.lt_add_right nSteiner i.isLt⟩ = unitPt (S.angle i)
  pos_in_disk : ∀ v : Fin (k + nSteiner), ‖pos v‖ ≤ 1
/-- Total Euclidean length of a `CircleSteinerTree`. -/
noncomputable def CircleSteinerTree.length {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : ℝ :=
  open Classical in
  (1 / 2 : ℝ) * ∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner),
    if T.graph.Adj u v then dist (T.pos u) (T.pos v) else 0
/-- Degree of vertex `v` in a `CircleSteinerTree`. -/
noncomputable def CircleSteinerTree.deg {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) (v : Fin (k + T.nSteiner)) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun w => T.graph.Adj v w)).card

/-- Full `120°` trivalent tree on `k ≥ 2` terminals of `S¹`:
    every terminal has degree `1`, every Steiner vertex lies strictly in `B_1(0)` with
    degree `3` and exact `120°` unit-vector force balance `∑_{w ~ s} (w - s)/‖w - s‖ = 0`,
    and adjacent vertices are different points of `ℂ` (covering both full length-minimizing
    Euclidean Steiner trees and stationary non-minimizing configurations satisfying the same
    local hypotheses). -/
def CircleSteinerTree.IsFull {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  open Classical in
  (∀ u v, T.graph.Adj u v → T.pos u ≠ T.pos v) ∧
  (∀ i : Fin k, T.deg ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ = 1) ∧
  (∀ j : Fin T.nSteiner,
    let s : Fin (k + T.nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    ‖T.pos s‖ < 1 ∧
    T.deg s = 3 ∧
    (∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj s w),
      (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s)) = 0)

/-- Non-crossing planar embedding condition for a `CircleSteinerTree`:
    two closed edges without a common vertex are disjoint, and the inner points of every edge lie in `B_1(0)`. -/
def CircleSteinerTree.IsPlanar {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  (∀ u v w z : Fin (k + T.nSteiner),
    T.graph.Adj u v → T.graph.Adj w z →
    ({u, v} : Set (Fin (k + T.nSteiner))) ∩ {w, z} = ∅ →
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - t₁) • T.pos u + t₁ • T.pos v ≠ (1 - t₂) • T.pos w + t₂ • T.pos z) ∧
  (∀ u v : Fin (k + T.nSteiner), T.graph.Adj u v →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖(1 - t) • T.pos u + t • T.pos v‖ < 1)

/-- The local conditions that every planar Euclidean Steiner minimal tree on `S` satisfies and that the proofs use:
    planar, edges of positive length, every free vertex in `B_1(0)` of degree `3` with `120°` force balance, and every
    terminal of degree `1` or `2`. It is not asked that the tree is shortest, and nothing is said about the angle
    between two edges at a terminal, so theorems with this hypothesis cover more trees than the minimal ones. -/
def CircleSteinerTree.IsMinimalPlanar {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  open Classical in
  T.IsPlanar ∧
  (∀ u v, T.graph.Adj u v → T.pos u ≠ T.pos v) ∧
  (∀ i : Fin k, 1 ≤ T.deg ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ ∧
                T.deg ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ ≤ 2) ∧
  (∀ j : Fin T.nSteiner,
    let s : Fin (k + T.nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    ‖T.pos s‖ < 1 ∧
    T.deg s = 3 ∧
    (∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj s w),
      (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s)) = 0)

/-- Bipartite incidence graph of `m` outer parts and `r` terminal sets: part `j` and terminal set `i`
    are joined when some terminal of `i` is owned by `j`. -/
def incidenceGraph {m r : ℕ} {k : Fin r → ℕ} (owner : (i : Fin r) → Fin (k i) → Fin m) :
    SimpleGraph (Fin m ⊕ Fin r) where
  Adj a b :=
    (∃ (i : Fin r) (ℓ : Fin (k i)), a = Sum.inl (owner i ℓ) ∧ b = Sum.inr i) ∨
    (∃ (i : Fin r) (ℓ : Fin (k i)), a = Sum.inr i ∧ b = Sum.inl (owner i ℓ))
  symm.symm := by
    rintro a b (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩)
    · exact Or.inr ⟨i, ℓ, h2, h1⟩
    · exact Or.inl ⟨i, ℓ, h2, h1⟩
  loopless.irrefl := by
    rintro a (⟨i, ℓ, h1, h2⟩ | ⟨i, ℓ, h1, h2⟩) <;> rw [h1] at h2 <;> cases h2

/-- `m` pairwise disjoint closed arcs `I_j = [arcL j, arcR j]` on `S¹`, in cyclic order and cut at the gap
    after the last one, joined by `r` terminal sets `V_i` of `k i ≥ 2` points of these arcs whose
    incidence graph with the arcs is a tree. Nothing is asked about crossings of the terminal sets. -/
structure PlanarArcForest (m r : ℕ) where
  hm : 2 ≤ m
  arcL : Fin m → ℝ
  arcR : Fin m → ℝ
  arc_le : ∀ j : Fin m, arcL j ≤ arcR j
  arc_lt_next : ∀ j : Fin m, (h : j.val + 1 < m) → arcR j < arcL ⟨j.val + 1, h⟩
  arc_span : arcR ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hm) Nat.zero_lt_one⟩ <
    arcL ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ + 2 * Real.pi
  k : Fin r → ℕ
  hk : ∀ i : Fin r, 2 ≤ k i
  term : (i : Fin r) → Fin (k i) → ℝ
  term_strictMono : ∀ i : Fin r, StrictMono (term i)
  term_owner : (i : Fin r) → Fin (k i) → Fin m
  term_in_arc : ∀ i : Fin r, ∀ ℓ : Fin (k i),
    arcL (term_owner i ℓ) ≤ term i ℓ ∧ term i ℓ ≤ arcR (term_owner i ℓ)
  /-- Each terminal set meets each arc at most once. -/
  owner_injective : ∀ i : Fin r, Function.Injective (term_owner i)
  isTree : (incidenceGraph term_owner).IsTree
/-- Left end `arcR j` of the non-omitted gap `β_j = (arcR j, arcL (j+1))` for `j : Fin (m - 1)`. -/
def PlanarArcForest.gapLeft {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.arcR ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩
/-- Right end `arcL (j+1)` of the gap `β_j`. -/
def PlanarArcForest.gapRight {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.arcL ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
/-- Length of the gap `β_j`. -/
def PlanarArcForest.gapLen {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.gapRight j - F.gapLeft j
/-- The designated omitted gap length `β_{m-1} = (arcL 0 + 2π) - arcR (m - 1)`. -/
noncomputable def PlanarArcForest.omittedGapLen {m r : ℕ} (F : PlanarArcForest m r) : ℝ :=
  F.arcL ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two F.hm⟩ + 2 * Real.pi -
  F.arcR ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two F.hm) Nat.zero_lt_one⟩
/-- Left end `term i ℓ` of the non-root gap `G_{i, ℓ} = (term i ℓ, term i (ℓ+1))` of `S¹ \ V_i`, `ℓ : Fin (k i - 1)`. -/
def PlanarArcForest.compGapLeft {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.term i ⟨ℓ.val, Nat.lt_of_lt_of_le ℓ.isLt (Nat.sub_le (F.k i) 1)⟩
/-- Right end `term i (ℓ+1)` of the gap `G_{i, ℓ}`. -/
def PlanarArcForest.compGapRight {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.term i ⟨ℓ.val + 1, Nat.add_lt_of_lt_sub ℓ.isLt⟩
/-- Length of the gap `G_{i, ℓ}`. -/
def PlanarArcForest.compGapLen {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.compGapRight i ℓ - F.compGapLeft i ℓ
/-- The root gap length `|G_{i, k_i}|` of `S¹ \ V_i` containing the omitted gap. -/
noncomputable def PlanarArcForest.compRootGapLen {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) : ℝ :=
  F.term i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩ + 2 * Real.pi -
  F.term i ⟨F.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)) Nat.zero_lt_one⟩
/-- Covered subset `q(C)` of the outer circle `M = ∂B_R(0)`: the points within distance `1` of some point of `C`. For compact `C`
this is `cl(B_1(C)) ∩ ∂B_R(0)`. -/
def coveredArc (R : ℝ) (C : Set ℂ) : Set ℂ :=
  {Q ∈ circleSet R | ∃ x ∈ C, dist x Q ≤ 1}
/-- The planar set drawn by a tree: the union of its closed edges. -/
def CircleSteinerTree.carrier {k : ℕ} {S : CircleTerminals k} (T : CircleSteinerTree S) : Set ℂ :=
  {z : ℂ | ∃ u v : Fin (k + T.nSteiner), T.graph.Adj u v ∧ z ∈ segment ℝ (T.pos u) (T.pos v)}

/-- A finite full-component forest `Σ̃` (Theorem 6.3): pairwise disjoint compact connected outer parts
    `C_1, …, C_m` of finite length in the closed annulus, which together cover `∂B_R(0)` and of which none
    can be left out, joined by full Steiner trees `T_1, …, T_r` inside the inner disk. The trees are
    normalized to the unit circle: the drawn tree is `(R - 1) • T_i`. Every terminal of `T_i` lies in the
    outer part that owns it, different terminals of one tree have different owners, trees meet at most in
    terminals, and the incidence graph of outer parts and trees is a tree. One outer part without a tree is
    allowed: then this part covers the circle alone. -/
structure FiniteForest (R : ℝ) where
  m : ℕ
  r : ℕ
  extComp : Fin m → Set ℂ
  ext_compact : ∀ j, IsCompact (extComp j)
  ext_connected : ∀ j, IsConnected (extComp j)
  ext_in_annulus : ∀ j, extComp j ⊆ closedDisk R ∩ omegaExt (R - 1)
  ext_finite : ∀ j, H1 (extComp j) ≠ ⊤
  ext_disjoint : Pairwise fun j₁ j₂ => Disjoint (extComp j₁) (extComp j₂)
  ext_covers : CoversCircle R 1 (⋃ j, extComp j)
  ext_essential : ∀ j, ¬CoversCircle R 1 (⋃ j' ∈ Finset.univ.erase j, extComp j')
  k : Fin r → ℕ
  hk : ∀ i, 2 ≤ k i
  terms : (i : Fin r) → CircleTerminals (k i)
  tree : (i : Fin r) → CircleSteinerTree (terms i)
  tree_full : ∀ i, (tree i).IsFull
  tree_planar : ∀ i, (tree i).IsPlanar
  /-- The outer part in which a terminal lies. -/
  owner : (i : Fin r) → Fin (k i) → Fin m
  attached : ∀ (i : Fin r) (ℓ : Fin (k i)), (R - 1) • unitPt ((terms i).angle ℓ) ∈ extComp (owner i ℓ)
  /-- The tree `T_i` meets `k_i` different outer parts. -/
  owner_injective : ∀ i, Function.Injective (owner i)
  /-- Different trees meet at most on the circle. -/
  trees_disjoint : Pairwise fun i₁ i₂ =>
    Disjoint ((tree i₁).carrier ∩ openDisk 1) ((tree i₂).carrier ∩ openDisk 1)
  isTree : (incidenceGraph owner).IsTree
/-- The planar set `Σ̃ = ⋃ C_j ∪ ⋃ T_i` of a finite forest. -/
def FiniteForest.toSet {R : ℝ} (F : FiniteForest R) : Set ℂ :=
  (⋃ j : Fin F.m, F.extComp j) ∪ ⋃ i : Fin F.r, (fun z : ℂ => (R - 1) • z) '' (F.tree i).carrier
/-- Total length `∑ ℋ¹(C_j) + (R - 1) ∑ len(T_i)` of a finite forest. -/
noncomputable def FiniteForest.totalLen {R : ℝ} (F : FiniteForest R) : ℝ :=
  (∑ j : Fin F.m, H1Real (F.extComp j)) + (R - 1) * ∑ i : Fin F.r, (F.tree i).length
/-- Dimensionless chord-only threshold `ψ_*(δ) = δ / (64 ln(16π / δ))`. -/
noncomputable def psiStarChord (δ : ℝ) : ℝ :=
  δ / (64 * Real.log (16 * Real.pi / δ))
/-- Excess of a chord-only forest that has a chord with half-gap at least `ψ` (step 3 of Theorem 7.1). -/
noncomputable def etaChordOf (ψ : ℝ) : ℝ :=
  min (min ((1 / 2 : ℝ) * Real.sin ψ) (min (etaMid (ψ / 2)) (etaEnd (ψ / 2)))) (341 / 1000 : ℝ)
/-- Explicit uniform chord-only excess `η_chord(δ)` (Theorem 7.1). -/
noncomputable def etaChord (δ : ℝ) : ℝ :=
  etaChordOf (psiStarChord δ)
/-- Explicit two-component uniform excess `η_2(R, ψ_min)` (Lemma 6.2). -/
noncomputable def etaTwoComp (R ψmin : ℝ) : ℝ :=
  min (min (G1 R) (2 * Real.sin ψmin)) (min (etaEnd ψmin) (429 / 1000 : ℝ))
/-- Exact `ε_0(d_0, R)` threshold for Theorem 6.3. -/
noncomputable def epsZero (d0 R : ℝ) : ℝ :=
  min ((1 / 4 : ℝ) * d0) ((R - 1) * etaTwoComp R (Real.arcsin (d0 / (2 * (R - 1)))))

/-! ## The 29 numbered results

In Theorem 1.1 `R > r > 0`. In every other statement with `R` the distance is `r = 1`, `R > 1` and `ρ = R - 1`. -/
/-- **Theorem 1.1 (The Miranda–Paolini–Stepanov horseshoe conjecture, all `R > r > 0`):**
The horseshoe `Σ_H(R, r)` is a maximal distance minimizer of `∂B_R(0)` at distance `r`, its length is
`L_H(R, r) = 2(π - α^*)ρ + 2(√(2Rr - r²) - r)`, and every maximal distance minimizer is a rotated copy of it.
In particular a minimizer exists. -/
theorem thm_1_1_main (R r : ℝ) (hr : 0 < r) (hR : r < R) :
    IsMDM R r (horseshoeSet R r) ∧
    H1 (horseshoeSet R r) = ENNReal.ofReal (horseshoeLen R r) ∧
    ∀ S : Set ℂ, IsMDM R r S → ∃ φ : ℝ, S = rotSet φ (horseshoeSet R r) := by sorry

/-- **Corollary 1.2 (Connected opaque-disk bound via `R → r⁺`):**
Every compact connected set `Γ` whose convex hull contains the open unit disk has length at least `π + 2`. -/
theorem cor_1_2_opaque (Γ : Set ℂ) (hComp : IsCompact Γ) (hConn : IsConnected Γ)
    (hOpaque : openDisk 1 ⊆ convexHull ℝ Γ) :
    ENNReal.ofReal (Real.pi + 2) ≤ H1 Γ := by sorry

/-- **Proposition 2.1 (Outer-Disk Containment):**
every maximal distance minimizer `S ⊂ ℂ` of
`M = ∂B_R(0)` at distance `r = 1` (`R > 1`) satisfies `S ⊆ cl(B_R(0))` and
`H1 S ≤ ENNReal.ofReal (L_H(R, 1))`, with `L_H(R, 1) < 2π(R - 1)`. -/
theorem prop_2_1_outer_disk
    (R : ℝ) (hR : 1 < R) (S : Set ℂ) (hS : IsMDM R 1 S) :
    S ⊆ closedDisk R ∧
    H1 S ≤ ENNReal.ofReal (horseshoeLen R 1) ∧
    horseshoeLen R 1 < 2 * Real.pi * (R - 1) := by sorry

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
      v - X.2 - F1 X.1 + 1 - Real.pi / 2 ≤ distHalfPlaneExt v X) := by sorry

/-- **Theorem 3.1 (Exterior rigidity for all `R > 1`):**
Every compact connected set `Σ ⊆ Ω_ext(R - 1)` of finite length that covers `∂B_R(0)` at distance `1` has
length at least `L_H(R, 1)`, with equality if and only if it is a rotated copy of the horseshoe. -/
theorem thm_3_1_exterior_rigidity (R : ℝ) (hR : 1 < R) (S : Set ℂ)
    (hComp : IsCompetitor R 1 S) (hExt : S ⊆ omegaExt (R - 1)) (hFin : H1 S ≠ ⊤) :
    horseshoeLen R 1 ≤ H1Real S ∧
    (H1Real S = horseshoeLen R 1 ↔ ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) := by sorry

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
        gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ := by sorry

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
    (len false - gapSumOmit W A ma) + (len true - gapSumOmit W B mb) ≤ T.length - gapSumOmit W S m := by sorry

/-- **Theorem 4.2 (Concave-potential lower bound for circle-inscribed Steiner trees):**
For every `W` with (A1)–(A4), every `k ≥ 2` points of `S¹` and every compact connected set `T` that
contains them, `ℋ¹(T)` is larger than the sum of `W` over all half-gaps except one largest one. -/
theorem thm_4_2_master_engine
    (W : ℝ → ℝ) (hW : AdmissibleW W) {k : ℕ} (S : CircleTerminals k)
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax)
    (T : Set ℂ) (hComp : IsCompact T) (hConn : IsConnected T)
    (hSpan : ∀ i : Fin k, unitPt (S.angle i) ∈ T) :
    ENNReal.ofReal (gapSumOmit W S iMax) < H1 T := by sorry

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
    AdmissibleW Fmaster := by sorry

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
    (∀ u : ℝ, 0 ≤ u → c064 u ≤ LambdaTilde u) := by sorry

/-- **Lemma B.2 (Exact Value of `M(π/2, v)`):**
for every `v ∈ [0, π]`, `Mfunc (Real.pi / 2) v = 1 + LambdaTilde v`. -/
theorem lem_B_2_M_half_pi (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Mfunc (Real.pi / 2) v = 1 + LambdaTilde v := by sorry

/-- **Theorem B.3 (Zero-Wrapping Bound Outside the Trapezoid `ℬ(R)`):**
for every `R > 1` and `(u, v) ∈ ([0, ∞) × [0, π]) \ ℬ(R)`,
`u - halfG1 R + LambdaTilde v ≤ Lend u v R`. -/
theorem thm_B_3_outside_B
    (R u v : ℝ) (hR : 1 < R) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi)
    (hOut : ¬TrapezoidB R u v) :
    u - halfG1 R + LambdaTilde v ≤ Lend u v R := by sorry

/-- **Corollary B.4 (Half-Plane Limit of Theorem B.3):**
for every `u ≥ 0` and `v ∈ [0, π]`,
`Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v))`,
and outside `ℬ_0`, `LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1`. -/
theorem cor_B_4_halfplane_limit
    (u v : ℝ) (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    Filter.Tendsto (fun R => Lend u v R) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Mfunc u v)) ∧
    (¬TrapezoidB0 u v → LambdaTilde v ≤ Mfunc u v - u + Real.pi / 2 - 1) := by sorry

/-- **Lemma B.5 (Closed-Form Dual Lower Bound for `Λ_*(v)`):**
for every `v ∈ (0, π/2]` and `ψ ∈ [π/3, π/2]` satisfying the
lower- and upper-range admissibility conditions, `min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v`. -/
theorem lem_B_5_lambda_dual
    (v ψ : ℝ) (hv0 : 0 < v) (hv : v ≤ Real.pi / 2)
    (hψ1 : Real.pi / 3 ≤ ψ) (hψ2 : ψ ≤ Real.pi / 2)
    (hLow : Real.pi / 2 - 1 + v < ψ → ψ - v ≤ Real.pi / 2)
    (hHigh : Real.pi - ψ < min (Real.pi / 2 + v) (2 * Real.pi / 3) →
      1 - Real.sin (Real.pi - ψ - v) ≤ Real.sqrt 3 * (1 - Real.cos v)) :
    min (LambdaTilde v) (Ddual v ψ) ≤ LambdaStar v := by sorry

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
      Lend (θp + Δ) θm R - (θp + Δ) + halfG1 R ≤ (H1Ext C).toReal - Δ - θp + halfG1 R) := by sorry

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
      LambdaStar v ≤ Lend u v R - u + halfG1 R) := by sorry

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
      max 0 (c064 v - LambdaStar v) < (389 / 10000 : ℝ)) := by sorry

/-- **Theorem 5.4 (Single-Attachment Middle-Component Separation):**
for every `α, β ≥ 0`, `c064 α + c064 β ≤ Mfunc α β`. -/
theorem thm_5_4_single_attach (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    c064 α + c064 β ≤ Mfunc α β := by sorry

/-- **Corollary B.6 (Global Uncapped Separation):**
for every `α, β ≥ 0`, `muBar α + muBar β ≤ Mfunc α β`. -/
theorem cor_B_6_uncapped_sep (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    muBar α + muBar β ≤ Mfunc α β := by sorry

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
        (∃ X ∈ D, InHalfPlaneExt (-α) X) → (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → H1Ext C' ≤ H1Ext D := by sorry

/-- **Theorem 5.5 (Multi-attachment middle-component separation):**
Every compact connected `C ⊆ Ω̃_1` of finite length that contains `(1, 0)` and `(1, Δ)` with `Δ > 0` and
meets `H̃_{-α}` and `H̃_{Δ + β}`, where `α, β ∈ [0, π]`, satisfies `ℋ¹(C) - Δ ≥ c_{0.64}(α) + c_{0.64}(β)`. -/
theorem thm_5_5_multi_attach
    (Δ α β : ℝ) (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (C : Set (ℝ × ℝ)) (hComp : IsCompact C) (hConn : IsConnected C) (hIn : ∀ X ∈ C, InOtildeOne X)
    (hFin : H1Ext C ≠ ⊤) (h0 : ((1 : ℝ), (0 : ℝ)) ∈ C) (h1 : ((1 : ℝ), Δ) ∈ C)
    (hMinus : ∃ X ∈ C, InHalfPlaneExt (-α) X) (hPlus : ∃ X ∈ C, InHalfPlaneExt (Δ + β) X) :
    c064 α + c064 β ≤ (H1Ext C).toReal - Δ := by sorry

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
        etaMid θs ≤ (H1Ext C).toReal - Δ - LambdaLoose α - LambdaLoose β) := by sorry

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
      coveredArc R (closure (connectedComponentIn (C ∪ closedDisk (R - 1))ᶜ x)) ⊆ coveredArc R C := by sorry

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
      0 < etaTwoComp R ψmin ∧ horseshoeLen R 1 + (R - 1) * etaTwoComp R ψmin ≤ H1Real S := by sorry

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
          H1Real F.toSet = F.totalLen ∧ H1Real S ≤ F.totalLen ∧ F.totalLen ≤ H1Real S + ε) := by sorry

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
        ENNReal.ofReal (R - 1) * H1Ext (K j) ≤ H1 (F.extComp (c j)) := by sorry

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
            W ((if h : ℓ.val + 1 < F.k i then F.compGapLen i ⟨ℓ.val, Nat.lt_sub_of_add_lt h⟩ else F.compRootGapLen i) / 2)) := by sorry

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
        horseshoeLen R 1 + (R - 1) * etaChord ((R - 1 - ‖x₀‖) / (R - 1)) ≤ F.totalLen) := by sorry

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
    (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax := by sorry

/-- **Theorem 8.2 (No interior penetration and proof of Theorem 1.1 for `R > 1`, `r = 1`):**
(1) Every compact connected covering set has length at least `L_H(R)`;
(2) no maximal distance minimizer of `∂B_R(0)` at distance `1` meets `B_{R-1}(0)`, and every one is a rotated
    copy of the horseshoe and has length `L_H(R)`. -/
theorem thm_8_2_completion (R : ℝ) (hR : 1 < R) (S : Set ℂ) :
    (IsCompetitor R 1 S → ENNReal.ofReal (horseshoeLen R 1) ≤ H1 S) ∧
    (IsMDM R 1 S → Disjoint S (openDisk (R - 1)) ∧
      (∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) ∧ H1Real S = horseshoeLen R 1) := by sorry

end MPSHorseshoe
end
