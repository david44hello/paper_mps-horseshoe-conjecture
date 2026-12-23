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
# Definitions

All definitions that the 29 statements use: distance minimizers and the horseshoe, the exterior cover `[1, ∞) × ℝ` with its path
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

end MPSHorseshoe
end
