/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Core Horseshoe Geometry, Universal Exterior Cover, and Calibration Functionals

Pure term-mode definitions for maximal distance minimizers of a circle in `ℂ ≃ ℝ²`,
the optimal horseshoe `Σ_H(R, r)`, the universal exterior cover `Ω̃_1 = [1, ∞) × ℝ` with its
exact intrinsic path metric `dExt`, global unit-norm involute calibrations `Φ_±^{(1)}, Ψ_±^{(1)}`,
the radius-dependent end-component cost `L_end(u, v; R)`, and the radius-independent
middle- and end-component functionals `M`, `Λ̃`, `Λ_*` (the radius-independent lower bound
on the adjusted end cost `L_end(u, v; R) - u + G_1(R)/2`), `Λ_loose`, `φ_{1/2}`, `M_dual`,
and `D(v, ψ)`.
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

/-- Covering constraint `M ⊆ cl(B_r(S))`: every point of `∂B_R(0)` lies within distance `r` of `S`. -/
def CoversCircle (R r : ℝ) (S : Set ℂ) : Prop :=
  ∀ Q ∈ circleSet R, ∃ p ∈ S, dist p Q ≤ r

/-- A compact connected planar competitor covering `∂B_R(0)` at distance `r`. -/
def IsCompetitor (R r : ℝ) (S : Set ℂ) : Prop :=
  IsCompact S ∧ IsConnected S ∧ CoversCircle R r S

/-- A maximal distance minimizer (MDM) for `(∂B_R(0), r)`. -/
def IsMDM (R r : ℝ) (S : Set ℂ) : Prop :=
  IsCompetitor R r S ∧ ∀ S' : Set ℂ, IsCompetitor R r S' → H1 S ≤ H1 S'

/-- Inner radius `ρ = R - r`. -/
def rhoVal (R r : ℝ) : ℝ :=
  R - r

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

/-- Radial nearest-point projection `Π_R : ℂ → cl(B_R(0))`. -/
noncomputable def projClosedDisk (R : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

/-- Radial projection onto the circle of radius `ρ`. -/
noncomputable def projCircle (ρ : ℝ) (z : ℂ) : ℂ :=
  (ρ / ‖z‖) • z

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

/-- Unrescaled involute excess `F(s) = √(s² - ρ²) - ρ arccos(ρ / s)`. -/
noncomputable def Frho (ρ s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 - ρ ^ 2) - ρ * Real.arccos (ρ / s)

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

/-- Global unit-norm involute calibrations on `Ω̃_1`. -/
noncomputable def phiPlus1 (X : ℝ × ℝ) : ℝ := F1 X.1 + X.2
noncomputable def phiMinus1 (X : ℝ × ℝ) : ℝ := F1 X.1 - X.2
noncomputable def psiMinus1 (X : ℝ × ℝ) : ℝ := X.2 - F1 X.1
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

/-- Auxiliary localization functions `ξ(s)` and `δ_*(s)` in Theorem 5.2. -/
noncomputable def xiElim (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 2 then -F1 s else Real.pi / 2 - 1 - gammaRad s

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

/-- Closed-form dual kernel `K(ψ)` and dual lower bound `𝒟(v, ψ)` (Lemma B.5). -/
noncomputable def Kdual (ψ : ℝ) : ℝ :=
  1 - Real.cos ψ - Real.sqrt (2 * Real.sin ψ - (Real.sin ψ) ^ 2) + Real.arcsin (1 - Real.sin ψ)

noncomputable def Ddual (v ψ : ℝ) : ℝ :=
  v - Real.cos (v - ψ) - Kdual ψ

/-- Four-terminal exterior Pairing-1 length `d(u_1, Y) + d(Y, H_{-α}) + d(Y, X) + d(u_d, X) + d(X, H_{Δ+β})`. -/
noncomputable def pairing1Len (Δ α β : ℝ) (Y X : ℝ × ℝ) : ℝ :=
  dExt (1, 0) Y + distHalfPlaneExt (-α) Y + dExt Y X +
  dExt (1, Δ) X + distHalfPlaneExt (Δ + β) X

/-- Four-terminal exterior Pairing-2 length `d(u_1, U) + d(u_d, U) + d(U, V) + d(V, H_{-α}) + d(V, H_{Δ+β})`. -/
noncomputable def pairing2Len (Δ α β : ℝ) (U V : ℝ × ℝ) : ℝ :=
  dExt (1, 0) U + dExt (1, Δ) U + dExt U V +
  distHalfPlaneExt (-α) V + distHalfPlaneExt (Δ + β) V

/-- Four-terminal exterior Pairing-3 (crossing) length `d(u_1, Y) + d(Y, H_{Δ+β}) + d(Y, X) + d(u_d, X) + d(X, H_{-α})`. -/
noncomputable def pairing3Len (Δ α β : ℝ) (Y X : ℝ × ℝ) : ℝ :=
  dExt (1, 0) Y + distHalfPlaneExt (Δ + β) Y + dExt Y X +
  dExt (1, Δ) X + distHalfPlaneExt (-α) X

end MPSHorseshoe
end
