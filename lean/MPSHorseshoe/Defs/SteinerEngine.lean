/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import MPSHorseshoe.Defs.HorseshoeGeom

/-!
# Master Circle-Steiner Engine Definitions

Pure term-mode definitions for the Melzak–Ptolemy concave barrier `B(ψ)`, admissibility
conditions `(A1)–(A4)`, the least concave majorant `F_master`, capped potentials `φ_{0.64}`,
`Φ_{0.64}`, middle credit `c_{0.64}`, end-component deficit `ℰ(u, v; R)`, ordered circle
terminal sets `CircleTerminals k`, and finite Euclidean Steiner trees on `S¹`.
-/

@[expose] public section

namespace MPSHorseshoe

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

/-- Derived potentials `φ`, `φ̄`, `φ_{0.64}`, `Φ_{0.64}`, `c_{0.64}`, `μ̄`, and cap point `u_C`. -/
noncomputable def phiMaster (u : ℝ) : ℝ := Fmaster u / 2
noncomputable def phiBar (u : ℝ) : ℝ := Phi0Func u / 2
noncomputable def phi064 (u : ℝ) : ℝ := min (phiMaster u) (64 / 100 : ℝ)
noncomputable def Phi064 (u : ℝ) : ℝ := 2 * phi064 u
noncomputable def c064 (u : ℝ) : ℝ := u - phi064 u
noncomputable def muBar (u : ℝ) : ℝ := u - phiBar u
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

/-- A finite embedded Euclidean tree spanning `S : CircleTerminals k` inside `cl(B_1(0))`. -/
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

/-- Full `120°` trivalent embedded-tree condition on `k ≥ 2` terminals of `S¹`:
    every terminal has degree `1`, every Steiner vertex lies strictly in `B_1(0)` with
    degree `3` and exact `120°` unit-vector force balance `∑_{w ~ s} (w - s)/‖w - s‖ = 0`,
    and all adjacent vertices are distinct in `ℂ` (covering both full length-minimizing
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
    no two non-incident closed edges intersect, and open edges meet `S¹` only at terminals. -/
def CircleSteinerTree.IsPlanar {k : ℕ} {S : CircleTerminals k}
    (T : CircleSteinerTree S) : Prop :=
  (∀ u v w z : Fin (k + T.nSteiner),
    T.graph.Adj u v → T.graph.Adj w z →
    ({u, v} : Set (Fin (k + T.nSteiner))) ∩ {w, z} = ∅ →
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - t₁) • T.pos u + t₁ • T.pos v ≠ (1 - t₂) • T.pos w + t₂ • T.pos z) ∧
  (∀ u v : Fin (k + T.nSteiner), T.graph.Adj u v →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖(1 - t) • T.pos u + t • T.pos v‖ < 1)

/-- Minimal planar Euclidean Steiner tree predicate on `S : CircleTerminals k`:
    planar, nonzero edges, every Steiner vertex in `B_1(0)` has degree `3` with `120°` force balance,
    and every terminal has degree `1` or `2` (entering `B_1(0)` at angle `≥ 120°`). -/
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

end MPSHorseshoe
end
