/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import MPSHorseshoe.Defs.HorseshoeGeom
public import MPSHorseshoe.Defs.SteinerEngine

/-!
# Planar Forest Gap-Assignment Bijection & Finite-Forest Approximant Definitions

Pure term-mode definitions for:
1. Abstract non-crossing laminar arc forests on `S¹ \ β_{j_0}` (Theorem 6.5, 100% unconditional);
2. Finite full-component Steiner forest approximants `Σ̃_ε` (Theorems 6.3–6.4, 7.1, 8.2).
-/

@[expose] public section

namespace MPSHorseshoe

/-- Abstract non-crossing planar forest on `S¹` cut at the designated omitted open gap `β_{j_0}`
    (represented linearly inside `[0, 2π)` with `m` pairwise disjoint closed arcs
    `I_j = [arcL j, arcR j]` and `r` non-crossing terminal sets `V_i` of size `k_i ≥ 2`). -/
structure PlanarArcForest (m r : ℕ) where
  hm : 2 ≤ m
  hr : 1 ≤ r
  arcL : Fin m → ℝ
  arcR : Fin m → ℝ
  arc_nonneg : ∀ j : Fin m, 0 ≤ arcL j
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
  /-- Non-crossing condition on `[0, 2π)`: no two components interleave `a < c < b < d`. -/
  non_crossing : ∀ i₁ i₂ : Fin r, ∀ p₁ q₁ : Fin (k i₁), ∀ p₂ q₂ : Fin (k i₂),
    ¬(term i₁ p₁ < term i₂ p₂ ∧ term i₂ p₂ < term i₁ q₁ ∧ term i₁ q₁ < term i₂ q₂)
  /-- Simple bipartite incidence graph on `Fin m ⊕ Fin r` is a tree. -/
  incGraph : SimpleGraph (Fin m ⊕ Fin r)
  inc_iff : ∀ (j : Fin m) (i : Fin r),
    incGraph.Adj (Sum.inl j) (Sum.inr i) ↔ ∃ ℓ : Fin (k i), term_owner i ℓ = j
  inc_bipartite_l : ∀ j₁ j₂ : Fin m, ¬incGraph.Adj (Sum.inl j₁) (Sum.inl j₂)
  inc_bipartite_r : ∀ i₁ i₂ : Fin r, ¬incGraph.Adj (Sum.inr i₁) (Sum.inr i₂)
  inc_distinct_owners : ∀ i : Fin r, Function.Injective (term_owner i)
  inc_isTree : incGraph.IsTree
  /-- Attachment-hull hypothesis (ii): each `I_j` is the minimal closed interval containing its attachments. -/
  hull_left : ∀ j : Fin m, ∃ (i : Fin r) (ℓ : Fin (k i)), term_owner i ℓ = j ∧ term i ℓ = arcL j
  hull_right : ∀ j : Fin m, ∃ (i : Fin r) (ℓ : Fin (k i)), term_owner i ℓ = j ∧ term i ℓ = arcR j

/-- Non-omitted open inter-component gap `β_j = (arcR j, arcL (j+1))` for `j : Fin (m - 1)`. -/
def PlanarArcForest.gapLeft {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.arcR ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩

def PlanarArcForest.gapRight {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.arcL ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

def PlanarArcForest.gapLen {m r : ℕ} (F : PlanarArcForest m r) (j : Fin (m - 1)) : ℝ :=
  F.gapRight j - F.gapLeft j

/-- The designated omitted gap length `β_{m-1} = (arcL 0 + 2π) - arcR (m - 1)`. -/
noncomputable def PlanarArcForest.omittedGapLen {m r : ℕ} (F : PlanarArcForest m r) : ℝ :=
  F.arcL ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two F.hm⟩ + 2 * Real.pi -
  F.arcR ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two F.hm) Nat.zero_lt_one⟩

/-- Non-root gap `G_{i, ℓ} = (term i ℓ, term i (ℓ+1))` of `S¹ \ V_i` for `ℓ : Fin (k i - 1)`. -/
def PlanarArcForest.compGapLeft {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.term i ⟨ℓ.val, Nat.lt_of_lt_of_le ℓ.isLt (Nat.sub_le (F.k i) 1)⟩

def PlanarArcForest.compGapRight {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.term i ⟨ℓ.val + 1, Nat.add_lt_of_lt_sub ℓ.isLt⟩

def PlanarArcForest.compGapLen {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) (ℓ : Fin (F.k i - 1)) : ℝ :=
  F.compGapRight i ℓ - F.compGapLeft i ℓ

/-- The root gap length `|G_{i, k_i}|` of `S¹ \ V_i` containing the omitted gap. -/
noncomputable def PlanarArcForest.compRootGapLen {m r : ℕ} (F : PlanarArcForest m r)
    (i : Fin r) : ℝ :=
  F.term i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)⟩ + 2 * Real.pi -
  F.term i ⟨F.k i - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (F.hk i)) Nat.zero_lt_one⟩

/-- Covered subset `q(C) = cl(B_1(C)) ∩ ∂B_R(0)` of the outer circle `M`. -/
def coveredArc (R : ℝ) (C : Set ℂ) : Set ℂ :=
  {Q ∈ circleSet R | ∃ x ∈ C, dist x Q ≤ 1}

/-- Full-component finite Steiner forest approximant `Σ̃_ε` (Theorem 6.3). -/
structure FiniteForestApprox (R : ℝ) where
  m : ℕ
  hm : 3 ≤ m
  r : ℕ
  hr : 1 ≤ r
  extComp : Fin m → Set ℂ
  ext_compact : ∀ j, IsCompact (extComp j)
  ext_connected : ∀ j, IsConnected (extComp j)
  ext_in_annulus : ∀ j, extComp j ⊆ closedDisk R ∩ omegaExt (R - 1)
  ext_disjoint : Pairwise fun j₁ j₂ => Disjoint (extComp j₁) (extComp j₂)
  ext_covers : CoversCircle R 1 (⋃ j, extComp j)
  ext_essential : ∀ j, ¬CoversCircle R 1 (⋃ j' ∈ Finset.univ.erase j, extComp j')
  k : Fin r → ℕ
  hk : ∀ i, 2 ≤ k i
  terms : (i : Fin r) → CircleTerminals (k i)
  tree : (i : Fin r) → CircleSteinerTree (terms i)
  tree_full : ∀ i, (tree i).IsFull
  tree_planar : ∀ i, (tree i).IsPlanar
  /-- Total length `ℋ¹(Σ̃_ε) = ∑ ℋ¹(C_j) + (R - 1) ∑ len(T_i)`. -/
  totalLen : ℝ
  totalLen_eq : totalLen = (∑ j : Fin m, H1Real (extComp j)) +
    (R - 1) * (∑ i : Fin r, (tree i).length)
  /-- Bipartite tree incidence relation `m = 1 + ∑ (k_i - 1)`. -/
  tree_count : m = 1 + ∑ i : Fin r, (k i - 1)

/-- Dimensionless chord-only threshold `ψ_*(δ) = δ / (64 ln(16π / δ))`. -/
noncomputable def psiStarChord (δ : ℝ) : ℝ :=
  δ / (64 * Real.log (16 * Real.pi / δ))

/-- Explicit uniform chord-only excess `η_chord(δ)` (Theorem 7.1). -/
noncomputable def etaChord (δ : ℝ) : ℝ :=
  let ψs := psiStarChord δ
  min (min ((1 / 2 : ℝ) * Real.sin ψs) (min (etaMid (ψs / 2)) (etaEnd (ψs / 2))))
      (341 / 1000 : ℝ)

/-- Explicit two-component uniform excess `η_2(R, ψ_min)` (Lemma 6.2). -/
noncomputable def etaTwoComp (R ψmin : ℝ) : ℝ :=
  min (min (G1 R) (2 * Real.sin ψmin)) (min (etaEnd ψmin) (429 / 1000 : ℝ))

/-- Exact `ε_0(d_0, R)` threshold for Theorem 6.3. -/
noncomputable def epsZero (d0 R : ℝ) : ℝ :=
  min ((1 / 4 : ℝ) * d0) ((R - 1) * etaTwoComp R (Real.arcsin (d0 / (2 * (R - 1)))))

end MPSHorseshoe
end
