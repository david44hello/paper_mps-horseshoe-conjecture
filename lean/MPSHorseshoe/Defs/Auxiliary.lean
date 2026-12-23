/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Defs

/-!
# Definitions that only the proofs use
-/

@[expose] public section

namespace MPSHorseshoe

/-- Inner radius `ρ = R - r`. -/
def rhoVal (R r : ℝ) : ℝ :=
  R - r

/-- Radial nearest-point projection `Π_R : ℂ → cl(B_R(0))`. -/
noncomputable def projClosedDisk (R : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

/-- Radial projection onto the circle of radius `ρ`. -/
noncomputable def projCircle (ρ : ℝ) (z : ℂ) : ℂ :=
  (ρ / ‖z‖) • z

/-- Unrescaled involute excess `F(s) = √(s² - ρ²) - ρ arccos(ρ / s)`. -/
noncomputable def Frho (ρ s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 - ρ ^ 2) - ρ * Real.arccos (ρ / s)

/-- Global unit-norm involute calibrations on `Ω̃_1`. -/
noncomputable def phiPlus1 (X : ℝ × ℝ) : ℝ := F1 X.1 + X.2

noncomputable def phiMinus1 (X : ℝ × ℝ) : ℝ := F1 X.1 - X.2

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
