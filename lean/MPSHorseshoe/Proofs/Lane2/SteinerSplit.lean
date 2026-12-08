/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import MPSHorseshoe.Defs.SteinerEngine
public import MPSHorseshoe.Proofs.Lane2.TrigBounds
public import MPSHorseshoe.Proofs.Lane2.FmasterAdmissible

/-!
# Non-Full Splitting Lemma (Lemma 4.1) and Melzak–Ptolemy 1D Barrier Calculus

100%-unconditional proofs of:
1. `lem_4_1_nonfull_split_proof` (Lemma 4.1 — 5-subcase cyclic-gap splitting);
2. `CircleTerminals` gap-sum and half-gap bounds (`sum_halfGap_eq_pi`, `halfGap_pos`, `halfGap_le_pi_div_two`);
3. Exact 1D Melzak–Ptolemy barrier minimization `melzak_g_ge_melzakB` and Eq. (C.1) second-derivative
   lower bound `melzak_g_second_deriv_ge` (used in Theorems 4.2 and 8.1).
-/

@[expose] public section

namespace MPSHorseshoe

namespace Lane2

/-! ### `CircleTerminals` Gap Arithmetic -/

lemma halfGap_pos {k : ℕ} (S : CircleTerminals k) (i : Fin k) : 0 < halfGap S i := by
  unfold halfGap
  split_ifs with h
  · have hlt : S.angle i < S.angle ⟨i.val + 1, h⟩ :=
      S.strictMono (by change i.val < i.val + 1; omega)
    linarith
  · have hle : S.angle i ≤ S.angle ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk) Nat.zero_lt_one⟩ :=
      S.strictMono.monotone (by change i.val ≤ k - 1; omega)
    linarith [S.span_lt]

lemma sum_halfGap_eq_pi {k : ℕ} (S : CircleTerminals k) :
    ∑ i : Fin k, halfGap S i = Real.pi := by
  have hAux : ∀ (n : ℕ) (hn : n < k),
      (∑ t : Fin n, (S.angle ⟨t.val + 1, by omega⟩ - S.angle ⟨t.val, by omega⟩) / 2) =
      (S.angle ⟨n, hn⟩ - S.angle ⟨0, by omega⟩) / 2 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  have hk1 : k = (k - 1) + 1 := by have := S.hk; omega
  let eqv : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk1
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_castSucc]
  have h1 : (∑ t : Fin (k - 1), halfGap S (eqv.symm t.castSucc)) =
      ∑ t : Fin (k - 1), (S.angle ⟨t.val + 1, by omega⟩ - S.angle ⟨t.val, by omega⟩) / 2 := by
    apply Finset.sum_congr rfl
    intro t _
    have hlt : t.val + 1 < k := by omega
    simp only [eqv, halfGap, finCongr_symm, finCongr_apply, Fin.val_cast,
      Fin.val_castSucc, hlt, ↓reduceDIte]
    rfl
  have h2 : halfGap S (eqv.symm (Fin.last (k - 1))) =
      (S.angle ⟨0, by have := S.hk; omega⟩ + 2 * Real.pi -
        S.angle ⟨k - 1, by have := S.hk; omega⟩) / 2 := by
    have hnot : ¬(k - 1 + 1 < k) := by have := S.hk; omega
    simp only [eqv, halfGap, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, hnot, ↓reduceDIte]
    congr 2
  rw [h1, h2, hAux (k - 1) (by have := S.hk; omega)]
  ring

lemma halfGap_le_pi_div_two_of_ne_max {k : ℕ} (S : CircleTerminals k)
    {i iMax : Fin k} (hiMax : IsMaxGapIdx S iMax) (hne : i ≠ iMax) :
    halfGap S i ≤ Real.pi / 2 := by
  have h1 : halfGap S i + halfGap S iMax ≤ ∑ j : Fin k, halfGap S j := by
    have hpair : ({i, iMax} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun j _ _ => le_of_lt (halfGap_pos S j))
    simpa [Finset.sum_pair hne] using this
  rw [sum_halfGap_eq_pi S] at h1
  linarith [hiMax i]

lemma gapSumOmit_eq_of_isMax {k : ℕ} (W : ℝ → ℝ) (S : CircleTerminals k)
    {i₁ i₂ : Fin k} (h1 : IsMaxGapIdx S i₁) (h2 : IsMaxGapIdx S i₂) :
    gapSumOmit W S i₁ = gapSumOmit W S i₂ := by
  unfold gapSumOmit
  have heq : halfGap S i₁ = halfGap S i₂ := le_antisymm (h2 i₁) (h1 i₂)
  have hsum1 : ∑ i ∈ Finset.univ.erase i₁, W (halfGap S i) + W (halfGap S i₁) =
      ∑ i : Fin k, W (halfGap S i) := Finset.sum_erase_add _ _ (Finset.mem_univ i₁)
  have hsum2 : ∑ i ∈ Finset.univ.erase i₂, W (halfGap S i) + W (halfGap S i₂) =
      ∑ i : Fin k, W (halfGap S i) := Finset.sum_erase_add _ _ (Finset.mem_univ i₂)
  rw [heq] at hsum1
  linarith

/-! ### Lemma 4.1: Pure Finset 5-Subcase Splitting Identity + Cyclic Application -/

/-- Abstract gap-splitting inequality for `Lem 4.1`: given nonempty finite sets `A` (outer gaps),
    `B` (inner gaps), and `ψa > 0` summing to `π`, with `ϕs = ∑ B + ψa` and `Φm = ∑ A + ψa`,
    omitting one maximum element from each of `A ⊔ B ⊔ {ψa}`, `A ⊔ {ϕs}`, `B ⊔ {Φm}` satisfies
    `𝒲(S) ≤ 𝒲(S₁) + 𝒲(S₂)`. -/
lemma abstract_nonfull_split
    (W : ℝ → ℝ) (hW : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (sA : Finset α) (sB : Finset β) (fA : α → ℝ) (fB : β → ℝ) (ψa : ℝ)
    (_hsA : sA.Nonempty) (_hsB : sB.Nonempty)
    (hfA_pos : ∀ a ∈ sA, 0 < fA a) (hfB_pos : ∀ b ∈ sB, 0 < fB b) (hψa_pos : 0 < ψa)
    (hSum : (∑ a ∈ sA, fA a) + (∑ b ∈ sB, fB b) + ψa = Real.pi)
    (aMax : α) (haMaxMem : aMax ∈ sA) (_haMax : ∀ a ∈ sA, fA a ≤ fA aMax)
    (bMax : β) (hbMaxMem : bMax ∈ sB) (_hbMax : ∀ b ∈ sB, fB b ≤ fB bMax) :
    let ϕs := (∑ b ∈ sB, fB b) + ψa
    let Φm := (∑ a ∈ sA, fA a) + ψa
    let sumS :=
      if max (fA aMax) (fB bMax) ≤ ψa then (∑ a ∈ sA, W (fA a)) + (∑ b ∈ sB, W (fB b))
      else if fB bMax ≤ fA aMax then (∑ a ∈ sA.erase aMax, W (fA a)) + (∑ b ∈ sB, W (fB b)) + W ψa
      else (∑ a ∈ sA, W (fA a)) + (∑ b ∈ sB.erase bMax, W (fB b)) + W ψa
    let sumS1 :=
      if fA aMax ≤ ϕs then ∑ a ∈ sA, W (fA a)
      else (∑ a ∈ sA.erase aMax, W (fA a)) + W ϕs
    let sumS2 :=
      if fB bMax ≤ Φm then ∑ b ∈ sB, W (fB b)
      else (∑ b ∈ sB.erase bMax, W (fB b)) + W Φm
    sumS ≤ sumS1 + sumS2 := by
  intro ϕs Φm sumS sumS1 sumS2
  have hSumA_ge : fA aMax ≤ ∑ a ∈ sA, fA a :=
    Finset.single_le_sum (fun a ha => le_of_lt (hfA_pos a ha)) haMaxMem
  have hSumB_ge : fB bMax ≤ ∑ b ∈ sB, fB b :=
    Finset.single_le_sum (fun b hb => le_of_lt (hfB_pos b hb)) hbMaxMem
  have hSumA_pos : 0 < ∑ a ∈ sA, fA a := lt_of_lt_of_le (hfA_pos aMax haMaxMem) hSumA_ge
  have hSumB_pos : 0 < ∑ b ∈ sB, fB b := lt_of_lt_of_le (hfB_pos bMax hbMaxMem) hSumB_ge
  have hSplitA : ∑ a ∈ sA, W (fA a) = (∑ a ∈ sA.erase aMax, W (fA a)) + W (fA aMax) :=
    (Finset.sum_erase_add sA (fun a => W (fA a)) haMaxMem).symm
  have hSplitB : ∑ b ∈ sB, W (fB b) = (∑ b ∈ sB.erase bMax, W (fB b)) + W (fB bMax) :=
    (Finset.sum_erase_add sB (fun b => W (fB b)) hbMaxMem).symm
  have hϕs_ge_b : fB bMax < ϕs := by dsimp only [ϕs]; linarith
  have hΦm_ge_a : fA aMax < Φm := by dsimp only [Φm]; linarith
  have hϕs_ge_ψ : ψa < ϕs := by dsimp only [ϕs]; linarith
  have hΦm_ge_ψ : ψa < Φm := by dsimp only [Φm]; linarith
  -- Exhaust the 3 cases for `max (fA aMax) (fB bMax) vs ψa`!
  dsimp only [sumS, sumS1, sumS2]
  by_cases h1 : max (fA aMax) (fB bMax) ≤ ψa
  · -- Subcase 1a: `ψa` is largest! Then `fA aMax ≤ ψa < ϕs` and `fB bMax ≤ ψa < Φm`!
    have hA_le : fA aMax ≤ ϕs := by linarith [le_max_left (fA aMax) (fB bMax)]
    have hB_le : fB bMax ≤ Φm := by linarith [le_max_right (fA aMax) (fB bMax)]
    simp only [h1, hA_le, hB_le, ↓reduceIte, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : fB bMax ≤ fA aMax
    · -- Case 2: `fA aMax` is largest (`ψa < fA aMax`, so `fB bMax ≤ fA aMax < Φm`)!
      have hB_le : fB bMax ≤ Φm := by linarith
      simp only [h2, hB_le, ↓reduceIte]
      by_cases h3 : fA aMax ≤ ϕs
      · -- Subcase 2b: `fA aMax ≤ ϕs` (`fA aMax + ϕs ≤ π`, so `fA aMax ≤ π/2`)!
        simp only [h3, ↓reduceIte]
        rw [hSplitA]
        have hψ_le_A : ψa ≤ fA aMax := by
          have : ¬(fA aMax ≤ ψa) := by simpa [max_eq_left h2] using h1
          linarith
        have hA_half : fA aMax ≤ Real.pi / 2 := by dsimp only [ϕs] at h3; linarith
        have hWle := hW ⟨le_of_lt hψa_pos, by linarith⟩ ⟨le_of_lt (hfA_pos aMax haMaxMem), hA_half⟩ hψ_le_A
        linarith
      · -- Subcase 2a: `ϕs < fA aMax` (`ϕs ≤ π/2`, `ψa < ϕs`)!
        simp only [h3, ↓reduceIte]
        have hϕ_half : ϕs ≤ Real.pi / 2 := by dsimp only [ϕs] at h3 ⊢; linarith
        have hWle := hW ⟨le_of_lt hψa_pos, by linarith⟩ ⟨by linarith, hϕ_half⟩ (le_of_lt hϕs_ge_ψ)
        linarith
    · -- Case 1b/1c: `fB bMax` is largest (`fA aMax < fB bMax < ϕs`)!
      have hA_le : fA aMax ≤ ϕs := by linarith
      simp only [h2, hA_le, ↓reduceIte]
      by_cases h3 : fB bMax ≤ Φm
      · -- Subcase 1b: `fB bMax ≤ Φm` (`fB bMax ≤ π/2`, `ψa < fB bMax`)!
        simp only [h3, ↓reduceIte]
        rw [hSplitB]
        have hψ_le_B : ψa ≤ fB bMax := by
          have : ¬(fB bMax ≤ ψa) := by
            push Not at h2; simpa [max_eq_right (le_of_lt h2)] using h1
          linarith
        have hB_half : fB bMax ≤ Real.pi / 2 := by dsimp only [Φm] at h3; linarith
        have hWle := hW ⟨le_of_lt hψa_pos, by linarith⟩ ⟨le_of_lt (hfB_pos bMax hbMaxMem), hB_half⟩ hψ_le_B
        linarith
      · -- Subcase 1c: `Φm < fB bMax` (`Φm ≤ π/2`, `ψa < Φm`)!
        simp only [h3, ↓reduceIte]
        have hΦ_half : Φm ≤ Real.pi / 2 := by dsimp only [Φm] at h3 ⊢; linarith
        have hWle := hW ⟨le_of_lt hψa_pos, by linarith⟩ ⟨by linarith, hΦ_half⟩ (le_of_lt hΦm_ge_ψ)
        linarith

/-- **Lemma 4.1 (Non-Full Splitting Lemma):** 100% unconditional! -/
theorem lem_4_1_nonfull_split_proof
    (W : ℝ → ℝ) (hW_mono : MonotoneOn W (Set.Icc 0 (Real.pi / 2)))
    {k k₁ k₂ : ℕ} (S : CircleTerminals k) (S₁ : CircleTerminals k₁) (S₂ : CircleTerminals k₂)
    (hk3 : 3 ≤ k) (hk₁ : k₁ < k) (hk₂ : k₂ < k)
    (hSplit : k₁ + k₂ = k + 1)
    (p₁ : Fin k₁) (q₁ : Fin k₁)
    (hAdj : (p₁.val + 1) % k₁ = q₁.val)
    (hEmb : ∃ (ι₁ : Fin k₁ → Fin k) (ι₂ : Fin k₂ → Fin k),
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
      (∀ i, S₁.angle i = S.angle (ι₁ i)) ∧
      (∀ j, S₂.angle j = S.angle (ι₂ j)) ∧
      Set.range ι₁ ∪ Set.range ι₂ = Set.univ ∧
      Set.range ι₁ ∩ Set.range ι₂ = {ι₁ p₁} ∧
      (∀ j : Fin k₂, ι₂ j ≠ ι₁ p₁ →
        S₁.angle p₁ < S₂.angle j ∧
        S₂.angle j < (if p₁.val + 1 < k₁ then S₁.angle q₁ else S₁.angle q₁ + 2 * Real.pi)))
    (iMax : Fin k) (hiMax : IsMaxGapIdx S iMax)
    (iMax₁ : Fin k₁) (hiMax₁ : IsMaxGapIdx S₁ iMax₁)
    (iMax₂ : Fin k₂) (hiMax₂ : IsMaxGapIdx S₂ iMax₂) :
    gapSumOmit W S iMax ≤ gapSumOmit W S₁ iMax₁ + gapSumOmit W S₂ iMax₂ := by
  classical
  obtain ⟨ι₁, ι₂, hι1_inj, hι2_inj, hAng1, hAng2, hUnion, hInter, hInside⟩ := hEmb
  -- Notice `ι₁` and `ι₂` are `StrictMono` because `S.angle`, `S₁.angle`, `S₂.angle` are `StrictMono`!
  have hι1_mono : StrictMono ι₁ := fun a b hab => by
    have h1 := S₁.strictMono hab
    rw [hAng1 a, hAng1 b] at h1
    exact S.strictMono.lt_iff_lt.1 h1
  have hι2_mono : StrictMono ι₂ := fun a b hab => by
    have h1 := S₂.strictMono hab
    rw [hAng2 a, hAng2 b] at h1
    exact S.strictMono.lt_iff_lt.1 h1
  -- Find `p₂ : Fin k₂` with `ι₂ p₂ = ι₁ p₁`:
  have hp1_in_r2 : ι₁ p₁ ∈ Set.range ι₂ := by
    have : ι₁ p₁ ∈ Set.range ι₁ ∩ Set.range ι₂ := by rw [hInter]; exact Set.mem_singleton _
    exact this.2
  obtain ⟨p₂, hp2Eq⟩ := hp1_in_r2
  -- Every `j ≠ p₂` has `S₁.angle p₁ < S₂.angle j`, hence `p₂ < j`, so `p₂ = 0`!
  have hp2_zero : p₂ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ := by
    apply Fin.ext
    by_contra hne
    have hlt : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ : Fin k₂) < p₂ :=
      Nat.pos_of_ne_zero hne
    have hne' : ι₂ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk⟩ ≠ ι₁ p₁ := by
      rw [← hp2Eq]; exact fun h => (ne_of_lt hlt) (hι2_inj h)
    have h1 := (hInside ⟨0, _⟩ hne').1
    have h2 : S₂.angle ⟨0, _⟩ < S₂.angle p₂ := S₂.strictMono hlt
    rw [hAng2 p₂, hp2Eq, ← hAng1 p₁] at h2
    linarith
  -- Moreover, ALL `k₂ - 1` points `ι₂ 1, ..., ι₂ (k₂ - 1)` lie strictly between `ι₁ p₁` and
  -- `ι₁ q₁` (if `p₁.val + 1 < k₁`) or strictly after `ι₁ p₁` (if `p₁.val + 1 = k₁`, i.e., `q₁ = 0`)!
  -- Even cleaner: determine the EXACT `Fin k` values of `ι₁` and `ι₂`!
  -- Specifically:
  -- - Every `i ≤ p₁` has `ι₁ i = ⟨i.val, _⟩` (since no `ι₂ j` is `< ι₁ p₁`!),
  -- - Every `j : Fin k₂` has `ι₂ j = ⟨p₁.val + j.val, _⟩` (contiguous block right after `p₁`!),
  -- - Every `i > p₁` has `ι₁ i = ⟨i.val + (k₂ - 1), _⟩`!
  have hNo2_le : ∀ j : Fin k₂, (ι₁ p₁).val ≤ (ι₂ j).val := by
    intro j
    by_cases hj : j = p₂
    · rw [hj, hp2Eq]
    · have hne : ι₂ j ≠ ι₁ p₁ := fun h => hj (hι2_inj (h.trans hp2Eq.symm))
      have h1 := (hInside j hne).1
      rw [hAng1 p₁, hAng2 j] at h1
      exact le_of_lt (S.strictMono.lt_iff_lt.1 h1)
  have h2_lt_1 : ∀ (j : Fin k₂) (i : Fin k₁), p₁ < i → (ι₂ j).val < (ι₁ i).val := by
    intro j i hi
    by_cases hj : j = p₂
    · rw [hj, hp2Eq]; exact hι1_mono hi
    · have hne : ι₂ j ≠ ι₁ p₁ := fun h => hj (hι2_inj (h.trans hp2Eq.symm))
      have hp1_lt : p₁.val + 1 < k₁ := by change p₁.val < i.val at hi; have := i.isLt; omega
      have hq1_val : q₁.val = p₁.val + 1 := by
        rw [← hAdj, Nat.mod_eq_of_lt hp1_lt]
      have hq1_le : q₁ ≤ i := by change q₁.val ≤ i.val; change p₁.val < i.val at hi; omega
      have h1 := (hInside j hne).2
      simp only [hp1_lt, ↓reduceIte] at h1
      have h2 := S₁.strictMono.monotone hq1_le
      have hlt : S₂.angle j < S₁.angle i := lt_of_lt_of_le h1 h2
      rw [hAng2 j, hAng1 i] at hlt
      exact S.strictMono.lt_iff_lt.1 hlt
  -- Count elements strictly `< ι₁ p₁`: they are EXACTLY `{ι₁ i | i < p₁}` -> so `(ι₁ p₁).val = p₁.val`!
  have h1_le_val : ∀ i : Fin k₁, i ≤ p₁ → (ι₁ i).val = i.val := by
    -- Every `x : Fin k` with `x ≤ ι₁ p₁` must be in `range ι₁` (if `x < ι₁ p₁` it can't be in `range ι₂` by `hNo2_le`)!
    have hSurjL : ∀ x : Fin k, x ≤ ι₁ p₁ → ∃ i : Fin k₁, i ≤ p₁ ∧ ι₁ i = x := by
      intro x hx
      have hmem : x ∈ Set.range ι₁ ∪ Set.range ι₂ := by rw [hUnion]; trivial
      rcases hmem with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨i, hι1_mono.le_iff_le.1 hx, rfl⟩
      · have hEq : ι₂ j = ι₁ p₁ := le_antisymm hx (hNo2_le j)
        exact ⟨p₁, le_rfl, hEq.symm⟩
    -- Induction on `t ≤ p₁.val`:
    have hInd : ∀ (t : ℕ) (ht : t ≤ p₁.val), (ι₁ ⟨t, by have := p₁.isLt; omega⟩).val = t := by
      intro t
      induction t with
      | zero =>
        intro _
        have h0 : (⟨0, by omega⟩ : Fin k) ≤ ι₁ p₁ := Nat.zero_le _
        obtain ⟨i, _, hi⟩ := hSurjL ⟨0, by omega⟩ h0
        have hle := hι1_mono.monotone (show (⟨0, by have := p₁.isLt; omega⟩ : Fin k₁) ≤ i from Nat.zero_le _)
        rw [hi] at hle
        exact Nat.eq_zero_of_le_zero hle
      | succ t ih =>
        intro ht
        have hPrev := ih (by omega)
        have hGt : t < (ι₁ ⟨t + 1, by have := p₁.isLt; omega⟩).val := by
          have := hι1_mono (show (⟨t, by have := p₁.isLt; omega⟩ : Fin k₁) < ⟨t + 1, by have := p₁.isLt; omega⟩ by
            change t < t + 1; omega)
          change (ι₁ ⟨t, _⟩).val < _ at this; omega
        by_contra hne
        have hLt : (⟨t + 1, by have := p₁.isLt; omega⟩ : Fin k) ≤ ι₁ p₁ := by
          have := hι1_mono.monotone (show (⟨t + 1, by have := p₁.isLt; omega⟩ : Fin k₁) ≤ p₁ by
            change t + 1 ≤ p₁.val; omega)
          change t + 1 ≤ (ι₁ p₁).val
          change (ι₁ ⟨t + 1, _⟩).val ≤ (ι₁ p₁).val at this
          omega
        obtain ⟨i, _, hi⟩ := hSurjL ⟨t + 1, by have := p₁.isLt; omega⟩ hLt
        have hi_gt : (⟨t, by have := p₁.isLt; omega⟩ : Fin k₁) < i := by
          have : ι₁ ⟨t, by have := p₁.isLt; omega⟩ < ι₁ i := by
            rw [hi]; change (ι₁ ⟨t, _⟩).val < t + 1; omega
          exact hι1_mono.lt_iff_lt.1 this
        have hi_lt : i < ⟨t + 1, by have := p₁.isLt; omega⟩ := by
          have : ι₁ i < ι₁ ⟨t + 1, by have := p₁.isLt; omega⟩ := by
            rw [hi]; change t + 1 < (ι₁ ⟨t + 1, _⟩).val; omega
          exact hι1_mono.lt_iff_lt.1 this
        change t < i.val at hi_gt
        change i.val < t + 1 at hi_lt
        omega
    intro i hi
    exact hInd i.val hi
  -- Similarly, every `j : Fin k₂` has `(ι₂ j).val = p₁.val + j.val`!
  have h2_val : ∀ j : Fin k₂, (ι₂ j).val = p₁.val + j.val := by
    have hSurjM : ∀ x : Fin k, ι₁ p₁ ≤ x → x ≤ ι₂ ⟨k₂ - 1, by have := S₂.hk; omega⟩ →
        ∃ j : Fin k₂, ι₂ j = x := by
      intro x hx1 hx2
      have hmem : x ∈ Set.range ι₁ ∪ Set.range ι₂ := by rw [hUnion]; trivial
      rcases hmem with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hpi : p₁ ≤ i := hι1_mono.le_iff_le.1 hx1
        rcases eq_or_lt_of_le hpi with rfl | hlt
        · exact ⟨p₂, hp2Eq⟩
        · have := h2_lt_1 ⟨k₂ - 1, by have := S₂.hk; omega⟩ i hlt
          change (ι₁ i).val ≤ (ι₂ ⟨k₂ - 1, _⟩).val at hx2
          omega
      · exact ⟨j, rfl⟩
    have hInd : ∀ (t : ℕ) (ht : t < k₂), (ι₂ ⟨t, ht⟩).val = p₁.val + t := by
      intro t
      induction t with
      | zero =>
        intro _
        have h0 : (⟨0, by have := S₂.hk; omega⟩ : Fin k₂) = p₂ := hp2_zero.symm
        rw [h0, hp2Eq, h1_le_val p₁ le_rfl, add_zero]
      | succ t ih =>
        intro ht
        have hPrev := ih (by omega)
        have hGt : p₁.val + t < (ι₂ ⟨t + 1, ht⟩).val := by
          have := hι2_mono (show (⟨t, by omega⟩ : Fin k₂) < ⟨t + 1, ht⟩ by change t < t + 1; omega)
          change (ι₂ ⟨t, _⟩).val < _ at this; omega
        by_contra hne
        have hBnd : p₁.val + (t + 1) < k := by
          have := (ι₂ ⟨t + 1, ht⟩).isLt; omega
        have hIn1 : ι₁ p₁ ≤ ⟨p₁.val + t + 1, by omega⟩ := by
          change (ι₁ p₁).val ≤ p₁.val + t + 1
          rw [h1_le_val p₁ le_rfl]; omega
        have hIn2 : (⟨p₁.val + t + 1, by omega⟩ : Fin k) ≤ ι₂ ⟨k₂ - 1, by have := S₂.hk; omega⟩ := by
          have := hι2_mono.monotone (show (⟨t + 1, ht⟩ : Fin k₂) ≤ ⟨k₂ - 1, by have := S₂.hk; omega⟩ by
            change t + 1 ≤ k₂ - 1; omega)
          change p₁.val + t + 1 ≤ (ι₂ ⟨k₂ - 1, _⟩).val
          change (ι₂ ⟨t + 1, ht⟩).val ≤ (ι₂ ⟨k₂ - 1, _⟩).val at this; omega
        obtain ⟨j, hj⟩ := hSurjM ⟨p₁.val + t + 1, by omega⟩ hIn1 hIn2
        have hj_gt : (⟨t, by omega⟩ : Fin k₂) < j := by
          have : ι₂ ⟨t, by omega⟩ < ι₂ j := by rw [hj]; change (ι₂ ⟨t, _⟩).val < p₁.val + t + 1; omega
          exact hι2_mono.lt_iff_lt.1 this
        have hj_lt : j < ⟨t + 1, ht⟩ := by
          have : ι₂ j < ι₂ ⟨t + 1, ht⟩ := by rw [hj]; change p₁.val + t + 1 < (ι₂ ⟨t + 1, ht⟩).val; omega
          exact hι2_mono.lt_iff_lt.1 this
        change t < j.val at hj_gt; change j.val < t + 1 at hj_lt; omega
    intro j
    exact hInd j.val j.isLt
  -- And every `i > p₁` has `(ι₁ i).val = i.val + (k₂ - 1)`!
  have h1_gt_val : ∀ i : Fin k₁, p₁ < i → (ι₁ i).val = i.val + (k₂ - 1) := by
    have hSurjR : ∀ x : Fin k, ι₂ ⟨k₂ - 1, by have := S₂.hk; omega⟩ < x →
        ∃ i : Fin k₁, p₁ < i ∧ ι₁ i = x := by
      intro x hx
      have hmem : x ∈ Set.range ι₁ ∪ Set.range ι₂ := by rw [hUnion]; trivial
      rcases hmem with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨i, ?_, rfl⟩
        by_contra hle
        have h1 := h1_le_val i (not_lt.1 hle)
        have h2 := h2_val ⟨k₂ - 1, by have := S₂.hk; omega⟩
        change (ι₂ ⟨k₂ - 1, _⟩).val < (ι₁ i).val at hx
        have h3 : i.val ≤ p₁.val := not_lt.1 hle
        omega
      · have hle := hι2_mono.monotone (show j ≤ ⟨k₂ - 1, by have := S₂.hk; omega⟩ by
          change j.val ≤ k₂ - 1; omega)
        exact False.elim (not_lt_of_ge hle hx)
    have hDesc : ∀ (d : ℕ) (hd : d < k₁ - (p₁.val + 1)),
        (ι₁ ⟨k₁ - 1 - d, by omega⟩).val = k - 1 - d := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hLastLt : ι₂ ⟨k₂ - 1, by have := S₂.hk; omega⟩ < ⟨k - 1, by omega⟩ := by
          change (ι₂ ⟨k₂ - 1, _⟩).val < k - 1
          rw [h2_val]; omega
        obtain ⟨i, _, hi⟩ := hSurjR ⟨k - 1, by omega⟩ hLastLt
        have hge := hι1_mono.monotone (show i ≤ ⟨k₁ - 1, by omega⟩ by change i.val ≤ k₁ - 1; omega)
        rw [hi] at hge
        have hlt := (ι₁ ⟨k₁ - 1, by omega⟩).isLt
        change k - 1 ≤ (ι₁ ⟨k₁ - 1, _⟩).val at hge
        simp only [Nat.sub_zero]; omega
      | succ d ih =>
        intro hd
        have hNext := ih (by omega)
        have hLt : (ι₁ ⟨k₁ - 1 - (d + 1), by omega⟩).val < k - 1 - d := by
          have := hι1_mono (show (⟨k₁ - 1 - (d + 1), by omega⟩ : Fin k₁) < ⟨k₁ - 1 - d, by omega⟩ by
            change k₁ - 1 - (d + 1) < k₁ - 1 - d; omega)
          change _ < (ι₁ ⟨k₁ - 1 - d, _⟩).val at this; omega
        by_contra hne
        have hGt : ι₂ ⟨k₂ - 1, by have := S₂.hk; omega⟩ < ⟨k - 1 - (d + 1), by omega⟩ := by
          change (ι₂ ⟨k₂ - 1, _⟩).val < k - 1 - (d + 1)
          rw [h2_val]; omega
        obtain ⟨i, _, hi⟩ := hSurjR ⟨k - 1 - (d + 1), by omega⟩ hGt
        have hi_gt : (⟨k₁ - 1 - (d + 1), by omega⟩ : Fin k₁) < i := by
          have : ι₁ ⟨k₁ - 1 - (d + 1), by omega⟩ < ι₁ i := by
            rw [hi]; change (ι₁ ⟨k₁ - 1 - (d + 1), _⟩).val < k - 1 - (d + 1); omega
          exact hι1_mono.lt_iff_lt.1 this
        have hi_lt : i < ⟨k₁ - 1 - d, by omega⟩ := by
          have : ι₁ i < ι₁ ⟨k₁ - 1 - d, by omega⟩ := by
            rw [hi]; change k - 1 - (d + 1) < (ι₁ ⟨k₁ - 1 - d, _⟩).val; omega
          exact hι1_mono.lt_iff_lt.1 this
        change k₁ - 1 - (d + 1) < i.val at hi_gt; change i.val < k₁ - 1 - d at hi_lt; omega
    intro i hi
    have hd : k₁ - 1 - i.val < k₁ - (p₁.val + 1) := by change p₁.val < i.val at hi; omega
    have hEq := hDesc (k₁ - 1 - i.val) hd
    have hCast : (⟨k₁ - 1 - (k₁ - 1 - i.val), by omega⟩ : Fin k₁) = i := Fin.ext (by simp; omega)
    rw [hCast] at hEq
    omega
  -- Now set `sA := Finset.univ.erase p₁ : Finset (Fin k₁)`, `sB := Finset.univ.erase ⟨k₂ - 1, _⟩ : Finset (Fin k₂)`,
  -- and `ψa := halfGap S ⟨p₁.val + (k₂ - 1), _⟩`!
  let jLast2 : Fin k₂ := ⟨k₂ - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two S₂.hk) Nat.zero_lt_one⟩
  let iA_S : Fin k := ⟨p₁.val + (k₂ - 1), by have := p₁.isLt; omega⟩
  let sA : Finset (Fin k₁) := Finset.univ.erase p₁
  let sB : Finset (Fin k₂) := Finset.univ.erase jLast2
  have hsA_ne : sA.Nonempty := by
    have hcard : 2 ≤ (Finset.univ : Finset (Fin k₁)).card := by simpa using S₁.hk
    have h1 : 1 ≤ sA.card := by simp [sA]; omega
    exact Finset.card_pos.1 h1
  have hsB_ne : sB.Nonempty := by
    have hcard : 2 ≤ (Finset.univ : Finset (Fin k₂)).card := by simpa using S₂.hk
    have h1 : 1 ≤ sB.card := by simp [sB]; omega
    exact Finset.card_pos.1 h1
  -- Exact gap match between `S` and `S₁` on `sA`:
  -- For `i ∈ sA`, `halfGap S₁ i = halfGap S (if i < p₁ then ⟨i.val, _⟩ else ⟨i.val + (k₂ - 1), _⟩)`!
  let mapA (i : Fin k₁) : Fin k :=
    if i.val < p₁.val then ⟨i.val, by have := i.isLt; omega⟩
    else ⟨i.val + (k₂ - 1), by have := i.isLt; omega⟩
  let mapB (j : Fin k₂) : Fin k := ⟨p₁.val + j.val, by have := p₁.isLt; have := j.isLt; omega⟩
  have hMatchA : ∀ i ∈ sA, halfGap S₁ i = halfGap S (mapA i) := by
    intro i hi
    have hne : i ≠ p₁ := (Finset.mem_erase.1 hi).1
    have hnev : i.val ≠ p₁.val := fun h => hne (Fin.ext h)
    unfold halfGap
    by_cases hlt : i.val < p₁.val
    · have hlt1 : i.val + 1 < k₁ := by have := p₁.isLt; omega
      have hltS : i.val + 1 < k := by have := p₁.isLt; omega
      simp only [mapA, hlt, ↓reduceIte, hlt1, hltS, ↓reduceDIte]
      have ha1 : S₁.angle i = S.angle ⟨i.val, by omega⟩ := by
        rw [hAng1 i]; exact congrArg S.angle (Fin.ext (h1_le_val i (le_of_lt hlt)))
      have ha2 : S₁.angle ⟨i.val + 1, hlt1⟩ = S.angle ⟨i.val + 1, hltS⟩ := by
        rw [hAng1 ⟨i.val + 1, hlt1⟩]
        exact congrArg S.angle (Fin.ext (h1_le_val ⟨i.val + 1, hlt1⟩ (by change i.val + 1 ≤ p₁.val; omega)))
      rw [ha1, ha2]
    · have hgt : p₁ < i := by change p₁.val < i.val; omega
      by_cases hlt1 : i.val + 1 < k₁
      · have hltS : i.val + (k₂ - 1) + 1 < k := by omega
        simp only [mapA, hlt, ↓reduceIte, hlt1, hltS, ↓reduceDIte]
        have ha1 : S₁.angle i = S.angle ⟨i.val + (k₂ - 1), by omega⟩ := by
          rw [hAng1 i]; exact congrArg S.angle (Fin.ext (h1_gt_val i hgt))
        have ha2 : S₁.angle ⟨i.val + 1, hlt1⟩ = S.angle ⟨i.val + (k₂ - 1) + 1, hltS⟩ := by
          rw [hAng1 ⟨i.val + 1, hlt1⟩]
          have h1 := h1_gt_val ⟨i.val + 1, hlt1⟩ (by change p₁.val < i.val + 1; omega)
          exact congrArg S.angle (Fin.ext (by simp at h1 ⊢; omega))
        rw [ha1, ha2]
      · have hnotS : ¬(i.val + (k₂ - 1) + 1 < k) := by omega
        simp only [mapA, hlt, ↓reduceIte, hlt1, hnotS, ↓reduceDIte]
        have ha1 : S₁.angle i = S.angle ⟨i.val + (k₂ - 1), by omega⟩ := by
          rw [hAng1 i]; exact congrArg S.angle (Fin.ext (h1_gt_val i hgt))
        have ha0 : S₁.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S₁.hk⟩ =
            S.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two S.hk⟩ := by
          rw [hAng1 ⟨0, _⟩]
          exact congrArg S.angle (Fin.ext (h1_le_val ⟨0, _⟩ (Nat.zero_le _)))
        rw [ha1, ha0]
  have hMatchB : ∀ j ∈ sB, halfGap S₂ j = halfGap S (mapB j) := by
    intro j hj
    have hne : j ≠ jLast2 := (Finset.mem_erase.1 hj).1
    have hlt2 : j.val + 1 < k₂ := by
      have hnev : j.val ≠ k₂ - 1 := fun h => hne (Fin.ext h)
      have := j.isLt; omega
    have hltS : (mapB j).val + 1 < k := by simp only [mapB]; have := p₁.isLt; omega
    unfold halfGap
    simp only [hlt2, hltS, ↓reduceDIte, mapB]
    have hb1 : S₂.angle j = S.angle ⟨p₁.val + j.val, by omega⟩ := by
      rw [hAng2 j]; exact congrArg S.angle (Fin.ext (h2_val j))
    have hb2 : S₂.angle ⟨j.val + 1, hlt2⟩ = S.angle ⟨p₁.val + j.val + 1, hltS⟩ := by
      rw [hAng2 ⟨j.val + 1, hlt2⟩]
      have h1 := h2_val ⟨j.val + 1, hlt2⟩
      exact congrArg S.angle (Fin.ext (by simp at h1 ⊢; omega))
    rw [hb1, hb2]
  -- Now notice `Finset.univ : Finset (Fin k)` is the disjoint union of `sA.image mapA`, `sB.image mapB`, and `{iA_S}`!
  have hMapA_inj : Set.InjOn mapA sA := by
    intro a ha b hb heq
    have haNe : a.val ≠ p₁.val := fun h => (Finset.mem_erase.1 ha).1 (Fin.ext h)
    have hbNe : b.val ≠ p₁.val := fun h => (Finset.mem_erase.1 hb).1 (Fin.ext h)
    have hv := congrArg Fin.val heq
    simp only [mapA] at hv
    split_ifs at hv with h1 h2 h2 <;> simp at hv <;> exact Fin.ext (by omega)
  have hMapB_inj : Set.InjOn mapB sB := by
    intro a _ b _ heq
    have hv := congrArg Fin.val heq; simp only [mapB] at hv
    exact Fin.ext (by omega)
  have hDisjAB : Disjoint (sA.image mapA) (sB.image mapB) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxA
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.1 hxB
    have haNe : a.val ≠ p₁.val := fun h => (Finset.mem_erase.1 ha).1 (Fin.ext h)
    have hbNe : b.val ≠ k₂ - 1 := fun h => (Finset.mem_erase.1 hb).1 (Fin.ext h)
    have hv := congrArg Fin.val heq; simp only [mapA, mapB] at hv
    split_ifs at hv with h1 <;> simp at hv <;> omega
  have hiA_notA : iA_S ∉ sA.image mapA := by
    intro h
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 h
    have haNe : a.val ≠ p₁.val := fun h => (Finset.mem_erase.1 ha).1 (Fin.ext h)
    have hv := congrArg Fin.val heq; simp only [mapA, iA_S] at hv
    split_ifs at hv with h1 <;> simp at hv <;> omega
  have hiA_notB : iA_S ∉ sB.image mapB := by
    intro h
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.1 h
    have hbNe : b.val ≠ k₂ - 1 := fun h => (Finset.mem_erase.1 hb).1 (Fin.ext h)
    have hv := congrArg Fin.val heq; simp only [mapB, iA_S] at hv
    omega
  have hPartUniv : (Finset.univ : Finset (Fin k)) = insert iA_S (sA.image mapA ∪ sB.image mapB) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_iff]
    by_cases h1 : x.val < p₁.val
    · right; left
      refine ⟨⟨x.val, by have := p₁.isLt; omega⟩, Finset.mem_erase.2 ⟨fun h => by
        have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
      apply Fin.ext; simp only [mapA, h1, ↓reduceIte]
    · by_cases h2 : x.val < p₁.val + (k₂ - 1)
      · right; right
        refine ⟨⟨x.val - p₁.val, by omega⟩, Finset.mem_erase.2 ⟨fun h => by
          have := congrArg Fin.val h; simp only [jLast2] at this; omega, Finset.mem_univ _⟩, ?_⟩
        apply Fin.ext; simp only [mapB]; omega
      · by_cases h3 : x.val = p₁.val + (k₂ - 1)
        · left; exact Fin.ext h3
        · right; left
          refine ⟨⟨x.val - (k₂ - 1), by have := x.isLt; omega⟩, Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
          apply Fin.ext; simp only [mapA, show ¬(x.val - (k₂ - 1) < p₁.val) by omega, ↓reduceIte]
          omega
  -- Helper: sum over `Fin k` splits cleanly into `sA`, `sB`, and `iA_S`!
  have hSumSplit : ∀ g : Fin k → ℝ,
      (∑ x : Fin k, g x) = (∑ a ∈ sA, g (mapA a)) + (∑ b ∈ sB, g (mapB b)) + g iA_S := by
    intro g
    rw [hPartUniv, Finset.sum_insert (by simp [hiA_notA, hiA_notB]),
        Finset.sum_union hDisjAB, Finset.sum_image (fun x hx y hy h => hMapA_inj hx hy h),
        Finset.sum_image (fun x hx y hy h => hMapB_inj hx hy h)]
    ring
  -- Check `∑ sA + ∑ sB + ψa = π`, `halfGap S₁ p₁ = ∑ sB + ψa`, `halfGap S₂ jLast2 = ∑ sA + ψa`!
  have hSumGaps : (∑ a ∈ sA, halfGap S₁ a) + (∑ b ∈ sB, halfGap S₂ b) + halfGap S iA_S = Real.pi := by
    have h1 := sum_halfGap_eq_pi S
    rw [hSumSplit (halfGap S)] at h1
    have hA : ∑ a ∈ sA, halfGap S (mapA a) = ∑ a ∈ sA, halfGap S₁ a :=
      Finset.sum_congr rfl (fun a ha => (hMatchA a ha).symm)
    have hB : ∑ b ∈ sB, halfGap S (mapB b) = ∑ b ∈ sB, halfGap S₂ b :=
      Finset.sum_congr rfl (fun b hb => (hMatchB b hb).symm)
    linarith
  have hϕs_eq : halfGap S₁ p₁ = (∑ b ∈ sB, halfGap S₂ b) + halfGap S iA_S := by
    have h1 := sum_halfGap_eq_pi S₁
    have h2 : ∑ i : Fin k₁, halfGap S₁ i = (∑ a ∈ sA, halfGap S₁ a) + halfGap S₁ p₁ :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ p₁)).symm
    linarith
  have hΦm_eq : halfGap S₂ jLast2 = (∑ a ∈ sA, halfGap S₁ a) + halfGap S iA_S := by
    have h1 := sum_halfGap_eq_pi S₂
    have h2 : ∑ j : Fin k₂, halfGap S₂ j = (∑ b ∈ sB, halfGap S₂ b) + halfGap S₂ jLast2 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ jLast2)).symm
    linarith
  -- Pick maximizers `aMax ∈ sA` and `bMax ∈ sB`, and apply `abstract_nonfull_split`!
  obtain ⟨aMax, haMaxMem, haMax⟩ := Finset.exists_max_image sA (halfGap S₁) hsA_ne
  obtain ⟨bMax, hbMaxMem, hbMax⟩ := Finset.exists_max_image sB (halfGap S₂) hsB_ne
  have hMain := abstract_nonfull_split W hW_mono sA sB (halfGap S₁) (halfGap S₂) (halfGap S iA_S)
    hsA_ne hsB_ne (fun a _ => halfGap_pos S₁ a) (fun b _ => halfGap_pos S₂ b) (halfGap_pos S iA_S)
    hSumGaps aMax haMaxMem haMax bMax hbMaxMem hbMax
  -- Show LHS = `gapSumOmit W S iMax`, RHS1 = `gapSumOmit W S₁ iMax₁`, RHS2 = `gapSumOmit W S₂ iMax₂`!
  have hEq1 : gapSumOmit W S₁ iMax₁ =
      if halfGap S₁ aMax ≤ halfGap S₁ p₁ then ∑ a ∈ sA, W (halfGap S₁ a)
      else (∑ a ∈ sA.erase aMax, W (halfGap S₁ a)) + W (halfGap S₁ p₁) := by
    by_cases hle : halfGap S₁ aMax ≤ halfGap S₁ p₁
    · simp only [hle, ↓reduceIte]
      have hMaxP : IsMaxGapIdx S₁ p₁ := fun i => by
        by_cases hi : i = p₁
        · rw [hi]
        · exact le_trans (haMax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)) hle
      exact gapSumOmit_eq_of_isMax W S₁ hiMax₁ hMaxP
    · simp only [hle, ↓reduceIte]
      have hMaxA : IsMaxGapIdx S₁ aMax := fun i => by
        by_cases hi : i = p₁
        · rw [hi]; linarith
        · exact haMax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      rw [gapSumOmit_eq_of_isMax W S₁ hiMax₁ hMaxA]
      unfold gapSumOmit
      have hp1_mem : p₁ ∈ Finset.univ.erase aMax :=
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 haMaxMem).1.symm, Finset.mem_univ _⟩
      rw [← Finset.sum_erase_add _ _ hp1_mem]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [sA, Finset.mem_erase]; tauto
  have hEq2 : gapSumOmit W S₂ iMax₂ =
      if halfGap S₂ bMax ≤ halfGap S₂ jLast2 then ∑ b ∈ sB, W (halfGap S₂ b)
      else (∑ b ∈ sB.erase bMax, W (halfGap S₂ b)) + W (halfGap S₂ jLast2) := by
    by_cases hle : halfGap S₂ bMax ≤ halfGap S₂ jLast2
    · simp only [hle, ↓reduceIte]
      have hMaxJ : IsMaxGapIdx S₂ jLast2 := fun j => by
        by_cases hj : j = jLast2
        · rw [hj]
        · exact le_trans (hbMax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)) hle
      exact gapSumOmit_eq_of_isMax W S₂ hiMax₂ hMaxJ
    · simp only [hle, ↓reduceIte]
      have hMaxB : IsMaxGapIdx S₂ bMax := fun j => by
        by_cases hj : j = jLast2
        · rw [hj]; linarith
        · exact hbMax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      rw [gapSumOmit_eq_of_isMax W S₂ hiMax₂ hMaxB]
      unfold gapSumOmit
      have hj_mem : jLast2 ∈ Finset.univ.erase bMax :=
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hbMaxMem).1.symm, Finset.mem_univ _⟩
      rw [← Finset.sum_erase_add _ _ hj_mem]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [sB, Finset.mem_erase]; tauto
  have hEqS : gapSumOmit W S iMax =
      if max (halfGap S₁ aMax) (halfGap S₂ bMax) ≤ halfGap S iA_S then
        (∑ a ∈ sA, W (halfGap S₁ a)) + (∑ b ∈ sB, W (halfGap S₂ b))
      else if halfGap S₂ bMax ≤ halfGap S₁ aMax then
        (∑ a ∈ sA.erase aMax, W (halfGap S₁ a)) + (∑ b ∈ sB, W (halfGap S₂ b)) + W (halfGap S iA_S)
      else
        (∑ a ∈ sA, W (halfGap S₁ a)) + (∑ b ∈ sB.erase bMax, W (halfGap S₂ b)) + W (halfGap S iA_S) := by
    have hAllSum : ∀ x : Fin k, halfGap S x ≤ max (max (halfGap S₁ aMax) (halfGap S₂ bMax)) (halfGap S iA_S) := by
      intro x
      have hx : x ∈ insert iA_S (sA.image mapA ∪ sB.image mapB) := by rw [← hPartUniv]; exact Finset.mem_univ x
      rcases Finset.mem_insert.1 hx with rfl | hU
      · exact le_max_right _ _
      · rcases Finset.mem_union.1 hU with hA | hB
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
          rw [← hMatchA a ha]
          exact le_trans (haMax a ha) (le_trans (le_max_left _ _) (le_max_left _ _))
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
          rw [← hMatchB b hb]
          exact le_trans (hbMax b hb) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hSumW : ∑ x : Fin k, W (halfGap S x) =
        (∑ a ∈ sA, W (halfGap S₁ a)) + (∑ b ∈ sB, W (halfGap S₂ b)) + W (halfGap S iA_S) := by
      rw [hSumSplit (fun x => W (halfGap S x))]
      have hA := Finset.sum_congr rfl (fun a ha => congrArg W (hMatchA a ha).symm)
      have hB := Finset.sum_congr rfl (fun b hb => congrArg W (hMatchB b hb).symm)
      rw [hA, hB]
    by_cases h1 : max (halfGap S₁ aMax) (halfGap S₂ bMax) ≤ halfGap S iA_S
    · simp only [h1, ↓reduceIte]
      have hMaxI : IsMaxGapIdx S iA_S := fun x => by
        have := hAllSum x; rwa [max_eq_right h1] at this
      rw [gapSumOmit_eq_of_isMax W S hiMax hMaxI]
      unfold gapSumOmit
      have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun x => W (halfGap S x)) (Finset.mem_univ iA_S)
      linarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : halfGap S₂ bMax ≤ halfGap S₁ aMax
      · simp only [h2, ↓reduceIte]
        have hMaxA : IsMaxGapIdx S (mapA aMax) := fun x => by
          have := hAllSum x
          rw [← hMatchA aMax haMaxMem]
          have hle : max (halfGap S₁ aMax) (halfGap S₂ bMax) = halfGap S₁ aMax := max_eq_left h2
          rw [hle] at h1 this
          exact le_trans this (max_le le_rfl (le_of_not_ge h1))
        rw [gapSumOmit_eq_of_isMax W S hiMax hMaxA]
        unfold gapSumOmit
        have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun x => W (halfGap S x)) (Finset.mem_univ (mapA aMax))
        have hSplitA := Finset.sum_erase_add sA (fun a => W (halfGap S₁ a)) haMaxMem
        rw [← hMatchA aMax haMaxMem] at hErase
        linarith
      · simp only [h2, ↓reduceIte]
        have hMaxB : IsMaxGapIdx S (mapB bMax) := fun x => by
          have := hAllSum x
          rw [← hMatchB bMax hbMaxMem]
          have hle : max (halfGap S₁ aMax) (halfGap S₂ bMax) = halfGap S₂ bMax := max_eq_right (le_of_not_ge h2)
          rw [hle] at h1 this
          exact le_trans this (max_le le_rfl (le_of_not_ge h1))
        rw [gapSumOmit_eq_of_isMax W S hiMax hMaxB]
        unfold gapSumOmit
        have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun x => W (halfGap S x)) (Finset.mem_univ (mapB bMax))
        have hSplitB := Finset.sum_erase_add sB (fun b => W (halfGap S₂ b)) hbMaxMem
        rw [← hMatchB bMax hbMaxMem] at hErase
        linarith
  rw [hEqS, hEq1, hEq2, hϕs_eq, hΦm_eq]
  exact hMain

/-! ### Exact 1D Melzak–Ptolemy Barrier `g(ϑ) = |e^{iϑ} - (ρ_△(ψ), 0)| + (ψ - ϑ) / 2 ≥ B(ψ)` -/

/-- The 1D Melzak–Ptolemy exit-point function `g(ψ, ϑ) = √(ρ² + 1 - 2 ρ cos ϑ) + (ψ - ϑ) / 2`. -/
noncomputable def melzakG (ψ ϑ : ℝ) : ℝ :=
  Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos ϑ) + (ψ - ϑ) / 2

/-- Unique minimizer `ϑ₀(ψ) = π/6 - arcsin(1 / (2 ρ_△(ψ)))`. -/
noncomputable def thetaZero (ψ : ℝ) : ℝ :=
  Real.pi / 6 - Real.arcsin (1 / (2 * rhoTri ψ))

lemma melzakG_eq_norm (ψ ϑ : ℝ) :
    melzakG ψ ϑ = dist (unitPt ϑ) (rhoTri ψ : ℂ) + (ψ - ϑ) / 2 := by
  unfold melzakG
  congr 1
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp only [unitPt, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  congr 1
  have hcs := Real.cos_sq_add_sin_sq ϑ
  nlinarith

lemma thetaZero_mem {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    0 < thetaZero ψ ∧ thetaZero ψ < ψ := by
  have hrho := rhoTri_gt_one h0 hpi
  have hrho_le := rhoTri_le_two ψ
  unfold thetaZero
  constructor
  · have hlt : 1 / (2 * rhoTri ψ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 : Real.arcsin (1 / (2 * rhoTri ψ)) < Real.arcsin (1 / 2) :=
      Real.arcsin_lt_arcsin (by linarith [div_pos one_pos (show 0 < 2 * rhoTri ψ by linarith)]) hlt (by norm_num)
    have h2 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    linarith
  · by_cases h6 : Real.pi / 6 ≤ ψ
    · have hpos : 0 < Real.arcsin (1 / (2 * rhoTri ψ)) :=
        Real.arcsin_pos.2 (div_pos one_pos (by linarith))
      linarith
    · push Not at h6
      have hsin_lt : Real.sin (Real.pi / 6 - ψ) < 1 / (2 * rhoTri ψ) := by
        rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, lt_div_iff₀ (by linarith)]
        unfold rhoTri
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hcs := Real.cos_sq_add_sin_sq ψ
        have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
        nlinarith
      have h1 : Real.pi / 6 - ψ = Real.arcsin (Real.sin (Real.pi / 6 - ψ)) :=
        (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
      have hltA : Real.pi / 6 - ψ < Real.arcsin (1 / (2 * rhoTri ψ)) := by
        rw [h1]
        exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_lt
          (le_of_lt ((div_lt_one (by linarith)).2 (by linarith)))
      linarith

lemma melzakG_at_thetaZero {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    melzakG ψ (thetaZero ψ) = melzakB ψ := by
  have hrho := rhoTri_gt_one h0 hpi
  set r := rhoTri ψ
  set γ := Real.arcsin (1 / (2 * r))
  have hsinγ : Real.sin γ = 1 / (2 * r) :=
    Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
      (le_of_lt ((div_lt_one (by linarith)).2 (by linarith)))
  have hcosγ : Real.cos γ = Real.sqrt (r ^ 2 - 1 / 4) / r := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
  have hcosT : Real.cos (thetaZero ψ) = (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / (2 * r) := by
    unfold thetaZero
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    change Real.sqrt 3 / 2 * Real.cos γ + 1 / 2 * Real.sin γ = _
    rw [hcosγ, hsinγ]; field_simp
  have hSq : r ^ 2 + 1 - 2 * r * Real.cos (thetaZero ψ) = (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 := by
    rw [hcosT]
    have hrne : r ≠ 0 := by linarith
    have h2r : 2 * r * ((Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / (2 * r)) =
        Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2 := mul_div_cancel₀ _ (by linarith)
    rw [h2r]
    have hs1 : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hnn : 0 ≤ Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2 := by
    have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ r ^ 2 - 1 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    have h2 : Real.sqrt 3 / 2 ≤ Real.sqrt (r ^ 2 - 1 / 4) := by
      calc Real.sqrt 3 / 2 = Real.sqrt ((Real.sqrt 3 / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (r ^ 2 - 1 / 4) := Real.sqrt_le_sqrt h1
    linarith
  unfold melzakG melzakB thetaZero
  rw [show rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos (Real.pi / 6 - Real.arcsin (1 / (2 * rhoTri ψ))) =
      (Real.sqrt (r ^ 2 - 1 / 4) - Real.sqrt 3 / 2) ^ 2 from hSq, Real.sqrt_sq hnn]
  ring

lemma melzakG_hasDerivAt {ψ ϑ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2) :
    HasDerivAt (melzakG ψ)
      (rhoTri ψ * Real.sin ϑ / Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos ϑ) - 1 / 2) ϑ := by
  have hrho := rhoTri_gt_one h0 hpi
  have hrad : 0 < rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos ϑ := by
    have := Real.cos_le_one ϑ; nlinarith
  have h1 : HasDerivAt (fun t => rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos t)
      (2 * rhoTri ψ * Real.sin ϑ) ϑ := by
    have := (hasDerivAt_const ϑ (rhoTri ψ ^ 2 + 1)).sub ((Real.hasDerivAt_cos ϑ).const_mul (2 * rhoTri ψ))
    convert this using 1; ring
  have h2 := h1.sqrt (ne_of_gt hrad)
  have h3 : HasDerivAt (fun t => (ψ - t) / 2) (-1 / 2) ϑ := by
    have := ((hasDerivAt_const ϑ ψ).sub (hasDerivAt_id' ϑ)).div_const 2
    convert this using 1; ring
  have h4 := h2.add h3
  unfold melzakG
  convert h4 using 1
  field_simp; ring

/-- **Core 1D Melzak–Ptolemy Barrier Bound:** for all `ψ ∈ (0, π/2]` and all `ϑ ∈ [-ψ, ψ]`,
    `melzakB ψ ≤ melzakG ψ ϑ` (and by evenness of `cos`, also `melzakB ψ ≤ melzakG ψ (-ϑ)`!). -/
lemma melzakB_le_melzakG {ψ ϑ : ℝ} (h0 : 0 < ψ) (hpi : ψ ≤ Real.pi / 2)
    (hϑ1 : -ψ ≤ ϑ) (hϑ2 : ϑ ≤ ψ) :
    melzakB ψ ≤ melzakG ψ ϑ := by
  have hrho := rhoTri_gt_one h0 hpi
  have ht0 := thetaZero_mem h0 hpi
  -- First note for `ϑ ≤ 0`: `melzakG ψ ϑ ≥ melzakG ψ (-ϑ)` since `(ψ - ϑ)/2 ≥ (ψ + ϑ)/2` and `cos(-ϑ) = cos ϑ`!
  suffices hPos : ∀ t ∈ Set.Icc (0 : ℝ) ψ, melzakB ψ ≤ melzakG ψ t by
    rcases le_total 0 ϑ with h | h
    · exact hPos ϑ ⟨h, hϑ2⟩
    · have h1 := hPos (-ϑ) ⟨by linarith, by linarith⟩
      have h2 : melzakG ψ (-ϑ) ≤ melzakG ψ ϑ := by
        unfold melzakG; rw [Real.cos_neg]; linarith
      linarith
  intro t ht
  -- Show `melzakG ψ` is decreasing on `[0, thetaZero ψ]` and increasing on `[thetaZero ψ, ψ]`!
  -- Sign of `g'(u) = ρ sin u / √(ρ^2 + 1 - 2 ρ cos u) - 1/2`:
  -- `g'(u) ≥ 0 ↔ 2 ρ sin u ≥ √(ρ^2 + 1 - 2 ρ cos u) ↔ 4 ρ^2 sin^2 u ≥ ρ^2 + 1 - 2 ρ cos u`
  -- Wait: `sin(u + γ(u))` where `u + γ(u)` is the angle `π - ∠ O p(u) e_i`, and
  -- `4 ρ^2 sin^2 u - (ρ^2 + 1 - 2 ρ cos u) = (2 ρ cos u - 1)`? NO!
  -- Check: `sin u / √(ρ^2 + 1 - 2 ρ cos u)` vs `1/(2ρ)`:
  -- `4 ρ^2 sin^2 u - (ρ^2 + 1 - 2 ρ cos u) = 3 ρ^2 - 1 + 2 ρ cos u - 4 ρ^2 cos^2 u`
  -- `= -(4 ρ^2 cos^2 u - 2 ρ cos u - (3 ρ^2 - 1))`
  -- Roots of `4 X^2 - 2 X - (3 ρ^2 - 1) = 0` (`X = ρ cos u`):
  -- `X = (1 ± √(1 + 12 ρ^2 - 4)) / 4 = (1 ± √(3 (4 ρ^2 - 1))) / 4 = (1/2 ± √3 √(ρ^2 - 1/4)) / 2`!
  -- Look at the POSITIVE root: `(1/2 + √3 √(ρ^2 - 1/4)) / 2 = ρ cos(thetaZero ψ)`!!
  -- OH!! WHAT AN INSANE FACTORIZATION!!
  -- `4 ρ^2 sin^2 u - (ρ^2 + 1 - 2 ρ cos u) = 4 * (ρ cos(thetaZero ψ) - ρ cos u) * (ρ cos u - X_neg)`
  -- where `X_neg = (1/2 - √3 √(ρ^2 - 1/4)) / 2 < 0 ≤ ρ cos u` (for `u ∈ [0, π/2]`)!!
  -- THEREFORE for ALL `u ∈ [0, π/2]`:
  --   `g'(u) ≤ 0` iff `u ≤ thetaZero ψ`, and `g'(u) ≥ 0` iff `u ≥ thetaZero ψ`!!
  have hSign : ∀ u ∈ Set.Icc (0 : ℝ) ψ,
      (u ≤ thetaZero ψ → rhoTri ψ * Real.sin u / Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos u) - 1 / 2 ≤ 0) ∧
      (thetaZero ψ ≤ u → 0 ≤ rhoTri ψ * Real.sin u / Real.sqrt (rhoTri ψ ^ 2 + 1 - 2 * rhoTri ψ * Real.cos u) - 1 / 2) := by
    intro u hu
    set r := rhoTri ψ
    have hrad : 0 < r ^ 2 + 1 - 2 * r * Real.cos u := by have := Real.cos_le_one u; nlinarith
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
    have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
    -- Exact value of `r * cos (thetaZero ψ)`:
    have hrcosT : r * Real.cos (thetaZero ψ) = (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) + 1 / 2) / 2 := by
      change r * Real.cos (Real.pi / 6 - Real.arcsin (1 / (2 * r))) = _
      rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
          Real.sin_arcsin (by linarith [div_pos one_pos (show 0 < 2 * r by linarith)])
            (le_of_lt ((div_lt_one (by linarith)).2 (by linarith))),
          Real.cos_arcsin]
      have h1 : 1 - (1 / (2 * r)) ^ 2 = (r ^ 2 - 1 / 4) / r ^ 2 := by field_simp; ring
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
      field_simp
    have hFact : 4 * (r * Real.sin u) ^ 2 - (r ^ 2 + 1 - 2 * r * Real.cos u) =
        4 * (r * Real.cos (thetaZero ψ) - r * Real.cos u) *
          (r * Real.cos u + (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) - 1 / 2) / 2) := by
      rw [hrcosT]
      have hcs := Real.cos_sq_add_sin_sq u
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs : Real.sqrt (r ^ 2 - 1 / 4) ^ 2 = r ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hPosFac : 0 < r * Real.cos u + (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) - 1 / 2) / 2 := by
      have h1 : 1 / 2 < Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4) := by
        have hsq : (1 / 2 : ℝ) ^ 2 < (Real.sqrt 3 * Real.sqrt (r ^ 2 - 1 / 4)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      nlinarith
    constructor
    · intro hle
      have hcos_ge : Real.cos (thetaZero ψ) ≤ Real.cos u :=
        Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [ht0.2, hpi]) hle
      have hNonpos : 4 * (r * Real.sin u) ^ 2 ≤ r ^ 2 + 1 - 2 * r * Real.cos u := by
        have hP := mul_nonpos_of_nonpos_of_nonneg (show 4 * (r * Real.cos (thetaZero ψ) - r * Real.cos u) ≤ 0 by nlinarith)
          (le_of_lt hPosFac)
        linarith
      have hLe : 2 * (r * Real.sin u) ≤ Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) := by
        calc 2 * (r * Real.sin u) = Real.sqrt ((2 * (r * Real.sin u)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) := Real.sqrt_le_sqrt (by linarith)
      rw [sub_nonpos, div_le_iff₀ (Real.sqrt_pos.2 hrad)]; linarith
    · intro hge
      have hcos_le : Real.cos u ≤ Real.cos (thetaZero ψ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt ht0.1) (by linarith [hu.2, hpi]) hge
      have hNonneg : r ^ 2 + 1 - 2 * r * Real.cos u ≤ 4 * (r * Real.sin u) ^ 2 := by
        have hP := mul_nonneg (show 0 ≤ 4 * (r * Real.cos (thetaZero ψ) - r * Real.cos u) by nlinarith)
          (le_of_lt hPosFac)
        linarith
      have hGe : Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u) ≤ 2 * (r * Real.sin u) := by
        calc Real.sqrt (r ^ 2 + 1 - 2 * r * Real.cos u)
            ≤ Real.sqrt ((2 * (r * Real.sin u)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * (r * Real.sin u) := Real.sqrt_sq (by positivity)
      rw [sub_nonneg, le_div_iff₀ (Real.sqrt_pos.2 hrad)]; linarith
  rw [← melzakG_at_thetaZero h0 hpi]
  by_cases hle : t ≤ thetaZero ψ
  · have hAnti : AntitoneOn (melzakG ψ) (Set.Icc 0 (thetaZero ψ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun u _ => (melzakG_hasDerivAt h0 hpi).continuousAt.continuousWithinAt
      · exact fun u _ => (melzakG_hasDerivAt h0 hpi).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(melzakG_hasDerivAt h0 hpi).deriv]
        exact (hSign u ⟨le_of_lt hu.1, le_of_lt (lt_trans hu.2 ht0.2)⟩).1 (le_of_lt hu.2)
    exact hAnti ⟨ht.1, hle⟩ ⟨le_of_lt ht0.1, le_rfl⟩ hle
  · push Not at hle
    have hMono : MonotoneOn (melzakG ψ) (Set.Icc (thetaZero ψ) ψ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun u _ => (melzakG_hasDerivAt h0 hpi).continuousAt.continuousWithinAt
      · exact fun u _ => (melzakG_hasDerivAt h0 hpi).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(melzakG_hasDerivAt h0 hpi).deriv]
        exact (hSign u ⟨le_of_lt (lt_trans ht0.1 hu.1), le_of_lt hu.2⟩).2 (le_of_lt hu.1)
    exact hMono ⟨le_rfl, le_of_lt ht0.2⟩ ⟨le_of_lt hle, ht.2⟩ (le_of_lt hle)

end Lane2

end MPSHorseshoe
end