/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max

/-!
# Standalone Challenge: Unconditional Analytic & Circle-Steiner Core of the MPS Horseshoe Conjecture

Standalone Mathlib-only challenge file defining the dimensionless universal exterior cover
`Ω̃_1 = [1, ∞) × ℝ` with its exact intrinsic metric `dExt`, the radius-dependent end cost
`Lend` (`L_end(u, v; R)`) and radius-dependent deficit `deficitE` (`E(u, v; R)`), the
radius-independent functionals (`Mfunc`, `LambdaTilde`, `etaEnd`, and the radius-independent
lower bound `LambdaStar` on the adjusted end cost `Lend u v R - u + halfG1 R`),
the Melzak–Ptolemy concave barrier `melzakB`, admissibility `(A1)–(A4)` (`AdmissibleW`), the
least concave majorant `Fmaster`, the capped potentials `phi064`, `Phi064`, `c064`, and planar
embedded straight-line trees on `S¹` (`CircleTerminals`, `CircleSteinerTree`), together with
the five flagship 100%-unconditional core theorems of the paper:
- `thm_4_3_Fmaster_admissible` (Theorem 4.3 — Admissibility & outward breakpoints of `F_master`),
- `thm_5_2_R_elim` (Theorem 5.2 — Universal `R`-Elimination: one-sided half-plane upper bound under `φ ≤ δ_*(s)` and radius-independent lower bound `Λ_*(v) ≤ L_end(u, v; R) - u + G_1(R)/2`),
- `thm_5_3_lambda_star_props` (Theorem 5.3 — Exactness, strictness `η_end > 0`, and `< 0.03890` deficit),
- `thm_5_4_single_attach` (Theorem 5.4 — Single-attachment separation `M(α, β) ≥ c_{0.64}(α) + c_{0.64}(β)`),
- `thm_8_1_steiner_surplus` (Theorem 8.1 — Quantitative surplus `> 0.0780 > 0.07780` for embedded `120°` trivalent trees on `S¹`, including full length-minimizing Euclidean Steiner trees).
-/

@[expose] public section

namespace MPSHorseshoeRegistry

/-! ### Part 1: Universal Exterior Cover and End/Middle Functionals -/

noncomputable def unitPt (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩
noncomputable def alphaStar (R r : ℝ) : ℝ := Real.arccos ((R - r) / R)
def InOtildeOne (X : ℝ × ℝ) : Prop := 1 ≤ X.1
noncomputable def projExt (X : ℝ × ℝ) : ℂ := X.1 • unitPt X.2
noncomputable def gammaRad (s : ℝ) : ℝ := Real.arccos (1 / s)
noncomputable def F1 (s : ℝ) : ℝ := Real.sqrt (s ^ 2 - 1) - Real.arccos (1 / s)
noncomputable def R1Val (R : ℝ) : ℝ := R / (R - 1)
noncomputable def r1Val (R : ℝ) : ℝ := 1 / (R - 1)
noncomputable def halfG1 (R : ℝ) : ℝ := r1Val R - F1 (R1Val R)

noncomputable def dExt (X Y : ℝ × ℝ) : ℝ :=
  let dphi := |X.2 - Y.2|
  if dphi ≤ gammaRad X.1 + gammaRad Y.1 then
    Real.sqrt (X.1 ^ 2 + Y.1 ^ 2 - 2 * X.1 * Y.1 * Real.cos dphi)
  else
    dphi + F1 X.1 + F1 Y.1

def InDiskExt (R θ : ℝ) (X : ℝ × ℝ) : Prop :=
  1 ≤ X.1 ∧ |X.2 - θ| ≤ alphaStar R 1 ∧ dist (projExt X) (R1Val R • unitPt θ) ≤ r1Val R

def InHalfPlaneExt (θ : ℝ) (X : ℝ × ℝ) : Prop :=
  1 ≤ X.1 ∧ |X.2 - θ| < Real.pi / 2 ∧ 1 ≤ X.1 * Real.cos (X.2 - θ)

noncomputable def distExtSet (X : ℝ × ℝ) (S : Set (ℝ × ℝ)) : ℝ :=
  sInf ((fun Q => dExt X Q) '' S)

noncomputable def distDiskExt (R θ : ℝ) (X : ℝ × ℝ) : ℝ :=
  distExtSet X {Q : ℝ × ℝ | InDiskExt R θ Q}

noncomputable def distHalfPlaneExt (θ : ℝ) (X : ℝ × ℝ) : ℝ :=
  distExtSet X {Q : ℝ × ℝ | InHalfPlaneExt θ Q}

noncomputable def Mfunc (u v : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
    L = dExt (1, 0) X + distHalfPlaneExt (-u) X + distHalfPlaneExt v X}

noncomputable def Lend (u v R : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ X : ℝ × ℝ, InOtildeOne X ∧
    L = dExt (1, 0) X + distDiskExt R (-u) X + distHalfPlaneExt v X}

noncomputable def LambdaTilde (v : ℝ) : ℝ :=
  if v ≤ Real.pi / 6 then 2 * Real.sin v * (1 - Real.cos v)
  else if v ≤ Real.pi / 2 then 1 - Real.cos v
  else v + 1 - Real.pi / 2

noncomputable def LambdaStar (v : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ u : ℝ, 0 ≤ u ∧ L = Mfunc u v - u + Real.pi / 2 - 1}

def TrapezoidB (R u v : ℝ) : Prop :=
  halfG1 R < u ∧ u < alphaStar R 1 ∧ 0 < v ∧ v < alphaStar R 1 + Real.pi / 6 - u

noncomputable def xiElim (s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 2 then -F1 s else Real.pi / 2 - 1 - gammaRad s

noncomputable def deltaStar (s : ℝ) : ℝ :=
  max (Real.pi / 2 - gammaRad s) (gammaRad s)

noncomputable def etaEnd (v : ℝ) : ℝ :=
  min (LambdaTilde v - (v - Real.sin v)) ((1 / 5 : ℝ) * (1 - Real.cos v) ^ 2)

/-! ### Part 2: Master Potential `F_master` and Circle-Steiner Trees on `S¹` -/

noncomputable def rhoTri (ψ : ℝ) : ℝ :=
  Real.cos ψ + Real.sqrt 3 * Real.sin ψ

noncomputable def melzakB (ψ : ℝ) : ℝ :=
  Real.sqrt (rhoTri ψ ^ 2 - 1 / 4) - Real.sqrt 3 / 2 + ψ / 2 - Real.pi / 12 +
    (1 / 2) * Real.arcsin (1 / (2 * rhoTri ψ))

def AdmissibleW (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Set.Icc 0 (Real.pi / 2)) ∧
  W 0 = 0 ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi / 2 → y - x ≤ W y - W x) ∧
  (∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 2 → W ψ < 2 * Real.sin ψ) ∧
  (∀ ψ : ℝ, 0 < ψ → ψ ≤ Real.pi / 3 → W ψ < melzakB ψ) ∧
  (∀ ψ : ℝ, Real.pi / 3 ≤ ψ → ψ ≤ Real.pi / 2 → W ψ - ψ < melzakB (Real.pi / 3) - Real.pi / 3)

noncomputable def psi0 : ℝ := Real.arcsin ((Real.sqrt 5 - 1) / 2)
noncomputable def bSuper : ℝ := psi0 - (1 / Real.cos psi0 - 1)
noncomputable def g1Func (ψ : ℝ) : ℝ := 2 * ψ - 4 * Real.sin ψ * (1 - Real.cos ψ)
noncomputable def Phi0Func (ψ : ℝ) : ℝ :=
  if ψ ≤ psi0 then 2 * ψ - (1 / Real.cos ψ - 1) else bSuper + ψ

noncomputable def Fmaster (ψ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ a b : ℝ,
    (∀ t ∈ Set.Icc (0 : ℝ) (3 / 10 : ℝ), g1Func t ≤ a * t + b) ∧
    (∀ t : ℝ, 0 ≤ t → Phi0Func t ≤ a * t + b) ∧
    a * ψ + b = y}

noncomputable def phiMaster (u : ℝ) : ℝ := Fmaster u / 2
noncomputable def phi064 (u : ℝ) : ℝ := min (phiMaster u) (64 / 100 : ℝ)
noncomputable def Phi064 (u : ℝ) : ℝ := 2 * phi064 u
noncomputable def c064 (u : ℝ) : ℝ := u - phi064 u
noncomputable def uCap : ℝ := (128 / 100 : ℝ) - bSuper

noncomputable def deficitE (u v R : ℝ) : ℝ :=
  max 0 (v - (Lend u v R - u + halfG1 R) - phi064 v)

structure CircleTerminals (k : ℕ) where
  hk : 2 ≤ k
  angle : Fin k → ℝ
  strictMono : StrictMono angle
  span_lt : angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ <
    angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ + 2 * Real.pi

noncomputable def halfGap {k : ℕ} (S : CircleTerminals k) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then
    (S.angle ⟨i.val + 1, h⟩ - S.angle i) / 2
  else
    (S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ + 2 * Real.pi - S.angle i) / 2

def IsMaxGapIdx {k : ℕ} (S : CircleTerminals k) (iMax : Fin k) : Prop :=
  ∀ j : Fin k, halfGap S j ≤ halfGap S iMax

noncomputable def gapSumOmit {k : ℕ} (W : ℝ → ℝ) (S : CircleTerminals k) (iMax : Fin k) : ℝ :=
  ∑ i ∈ Finset.univ.erase iMax, W (halfGap S i)

structure CircleSteinerTree {k : ℕ} (S : CircleTerminals k) where
  nSteiner : ℕ
  graph : SimpleGraph (Fin (k + nSteiner))
  isTree : graph.IsTree
  pos : Fin (k + nSteiner) → ℂ
  pos_terminal : ∀ i : Fin k, pos ⟨i.val, Nat.lt_add_right nSteiner i.isLt⟩ = unitPt (S.angle i)
  pos_in_disk : ∀ v : Fin (k + nSteiner), ‖pos v‖ ≤ 1

noncomputable def CircleSteinerTree.length {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : ℝ :=
  open Classical in
  (1 / 2 : ℝ) * ∑ u : Fin (k + T.nSteiner), ∑ v : Fin (k + T.nSteiner),
    if T.graph.Adj u v then dist (T.pos u) (T.pos v) else 0

noncomputable def CircleSteinerTree.deg {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) (v : Fin (k + T.nSteiner)) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun w => T.graph.Adj v w)).card

def CircleSteinerTree.IsFull {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  open Classical in
  (∀ u v, T.graph.Adj u v → T.pos u ≠ T.pos v) ∧
  (∀ i : Fin k, T.deg ⟨i.val, Nat.lt_add_right T.nSteiner i.isLt⟩ = 1) ∧
  (∀ j : Fin T.nSteiner,
    let s : Fin (k + T.nSteiner) := ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩
    ‖T.pos s‖ < 1 ∧ T.deg s = 3 ∧
    (∑ w ∈ Finset.univ.filter (fun w => T.graph.Adj s w),
      (1 / dist (T.pos w) (T.pos s)) • (T.pos w - T.pos s)) = 0)

def CircleSteinerTree.IsPlanar {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  (∀ u v w z : Fin (k + T.nSteiner),
    T.graph.Adj u v → T.graph.Adj w z →
    ({u, v} : Set (Fin (k + T.nSteiner))) ∩ {w, z} = ∅ →
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - t₁) • T.pos u + t₁ • T.pos v ≠ (1 - t₂) • T.pos w + t₂ • T.pos z) ∧
  (∀ u v : Fin (k + T.nSteiner), T.graph.Adj u v →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖(1 - t) • T.pos u + t • T.pos v‖ < 1)

/-! ### Part 3: Five Flagship Unconditional Theorems -/

/-- **Theorem 4.3:** Admissibility `(A1)–(A4)`, least-concave-majorant property, and exact
outward breakpoints of `F_master`. -/
theorem thm_4_3_Fmaster_admissible :
    (666239 / 1000000 : ℝ) < psi0 ∧ psi0 < (666240 / 1000000 : ℝ) ∧
    (394219 / 1000000 : ℝ) < bSuper ∧ bSuper < (394220 / 1000000 : ℝ) ∧
    (885780 / 1000000 : ℝ) < uCap ∧ uCap < (885781 / 1000000 : ℝ) ∧
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) Fmaster ∧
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
      (∀ t : ℝ, ψb ≤ t → Fmaster t = Phi0Func t)) ∧
    AdmissibleW Fmaster :=
  sorry

/-- **Theorem 5.2:** Universal `R`-elimination: disk lower bound, one-sided half-plane upper bound
at `u_* = deltaStar s - φ ≥ 0` under `φ ≤ deltaStar s`, and radius-independent lower bound
`LambdaStar v ≤ Lend u v R - u + halfG1 R` on the adjusted radius-dependent end cost. -/
theorem thm_5_2_R_elim :
    (∀ (X : ℝ × ℝ) (R u : ℝ), InOtildeOne X → 1 < R → 0 ≤ u →
      X.2 + xiElim X.1 ≤ distDiskExt R (-u) X - u + halfG1 R) ∧
    (∀ (X : ℝ × ℝ), InOtildeOne X → X.2 ≤ deltaStar X.1 →
      let uStar := deltaStar X.1 - X.2
      0 ≤ uStar ∧ distHalfPlaneExt (-uStar) X - uStar + Real.pi / 2 - 1 ≤ X.2 + xiElim X.1) ∧
    (∀ (R u v : ℝ), 1 < R → 0 ≤ u → 0 ≤ v → v ≤ Real.pi →
      LambdaStar v ≤ Lend u v R - u + halfG1 R) :=
  sorry

/-- **Theorem 5.3:** Exactness of `Λ_*` on `[3π/8, π]`, strict `η_end > 0`, and `< 0.03890` deficit. -/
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
  sorry

/-- **Theorem 5.4:** Single-attachment middle-component separation `c064 α + c064 β ≤ Mfunc α β`. -/
theorem thm_5_4_single_attach (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    c064 α + c064 β ≤ Mfunc α β :=
  sorry

/-- **Theorem 8.1:** Quantitative circle-Steiner surplus `> 0.0780 > 0.07780` for every planar
embedded straight-line tree on `κ ≥ 3` degree-1 terminals of `S¹` with nonzero edges and `120°`
trivalent interior vertices (`IsFull` and `IsPlanar`), covering both full length-minimizing
Euclidean Steiner trees and stationary non-minimizing configurations satisfying the same hypotheses. -/
theorem thm_8_1_steiner_surplus
    {κ : ℕ} (hκ : 3 ≤ κ) (S : CircleTerminals κ)
    (T : CircleSteinerTree S) (hFull : T.IsFull) (hPlanar : T.IsPlanar)
    (iMax : Fin κ) (hiMax : IsMaxGapIdx S iMax) :
    (780 / 10000 : ℝ) < T.length - gapSumOmit Phi064 S iMax :=
  sorry

end MPSHorseshoeRegistry
end
