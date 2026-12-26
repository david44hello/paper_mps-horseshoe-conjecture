/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Proofs.EndDualBounds
public import MPSHorseshoe.Proofs.MiddleSingle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The dual lower bound as a maximum (Lemma B.1)
-/

@[expose] public section

namespace MPSHorseshoe.Rows

open MPSHorseshoe.Proofs

/-- The quadratic identity underlying the fourth dual regime. -/
private lemma dual_cs_identity (A B lam mu c : ℝ) :
    (lam ^ 2 + mu ^ 2 + 2 * lam * mu * c) *
        (A ^ 2 + B ^ 2 - 2 * A * B * c) -
      (lam * A + mu * B) ^ 2 * (1 - c ^ 2) =
        (lam * (B - A * c) - mu * (A - B * c)) ^ 2 := by
  ring

/-- Comparing squares needs only nonnegativity of the upper endpoint. -/
private lemma dual_le_of_sq_le_sq {x y : ℝ}
    (hy : 0 ≤ y) (hsq : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra hn
  have hlt : y < x := lt_of_not_ge hn
  have hp : 0 < (x - y) * (x + y) :=
    mul_pos (sub_pos.mpr hlt) (by linarith only [hy, hlt])
  nlinarith only [hsq, hp]

/-- For angles at least `2π/3`, both box constraints are attained. -/
private lemma dual_greatest_large {α β : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2)
    (hlarge : 2 * Real.pi / 3 ≤ α + β) :
    IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)}
      (Mdual α β) := by
  have hne : α + β ≠ 0 := by
    intro hz
    linarith [Real.pi_pos]
  have hsum0 : 0 ≤ α + β := add_nonneg hα0 hβ0
  have hsumpi : α + β ≤ Real.pi := by
    linarith
  have hcosbase : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc : Real.cos (α + β) ≤ -(1 / 2 : ℝ) := by
    have hm := Real.strictAntiOn_cos.antitoneOn
      (show 2 * Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show α + β ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hsum0, hsumpi⟩)
      hlarge
    simpa only [hcosbase] using hm
  have hM : Mdual α β = (1 - Real.cos α) + (1 - Real.cos β) := by
    simp [Mdual, hne, hlarge, min_add_max]
  have hA : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
  have hB : 0 ≤ 1 - Real.cos β := sub_nonneg.mpr (Real.cos_le_one β)
  rw [hM]
  constructor
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
    · nlinarith [hc]
    · ring
  · rintro y ⟨lam, hlam, mu, hmu, hnorm, hy⟩
    calc
      y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β) := hy
      _ ≤ 1 * (1 - Real.cos α) + 1 * (1 - Real.cos β) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hlam.2 hA)
          (mul_le_mul_of_nonneg_right hmu.2 hB)
      _ = (1 - Real.cos α) + (1 - Real.cos β) := by ring

/-- The supporting inequality at the axis point `(0,1)`. -/
private lemma dual_axis_upper {A B c lam mu : ℝ}
    (hB0 : 0 ≤ B) (hlam0 : 0 ≤ lam)
    (hc2 : c ^ 2 ≤ 1) (hdom : A ≤ B * c)
    (hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * c ≤ 1) :
    lam * A + mu * B ≤ B := by
  have hgap : 0 ≤ lam ^ 2 * (1 - c ^ 2) :=
    mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hc2)
  have hsq : (lam * c + mu) ^ 2 ≤ 1 := by
    nlinarith only [hnorm, hgap]
  have ht : lam * c + mu ≤ 1 := by
    nlinarith only [hsq, sq_nonneg (lam * c + mu - 1)]
  calc
    lam * A + mu * B ≤ lam * (B * c) + mu * B :=
      add_le_add (mul_le_mul_of_nonneg_left hdom hlam0) le_rfl
    _ = B * (lam * c + mu) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht hB0
    _ = B := mul_one B

/-- The supporting inequality at the box-edge point `(-2c,1)`. -/
private lemma dual_edge_upper {A B c lam mu : ℝ}
    (hA0 : 0 ≤ A) (hmu1 : mu ≤ 1)
    (hcneg : c < 0) (hc2 : c ^ 2 ≤ 1)
    (hcoef : B * c ≤ A * (2 * c ^ 2 - 1))
    (hnorm : lam ^ 2 + mu ^ 2 + 2 * lam * mu * c ≤ 1) :
    lam * A + mu * B ≤ B - 2 * A * c := by
  have hgap :
      0 ≤ (lam + c * mu + c) ^ 2 + (1 - c ^ 2) * (mu - 1) ^ 2 :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg _))
  have ht : -c * lam + (1 - 2 * c ^ 2) * mu ≤ 1 := by
    nlinarith only [hnorm, hgap]
  have hcoef0 : 0 ≤ -c * B - A * (1 - 2 * c ^ 2) := by
    nlinarith only [hcoef]
  have hfirst :
      0 ≤ A * (1 - (-c * lam + (1 - 2 * c ^ 2) * mu)) :=
    mul_nonneg hA0 (sub_nonneg.mpr ht)
  have hsecond :
      0 ≤ (-c * B - A * (1 - 2 * c ^ 2)) * (1 - mu) :=
    mul_nonneg hcoef0 (sub_nonneg.mpr hmu1)
  have hprod :
      0 ≤ (-c) * (B - 2 * A * c - (lam * A + mu * B)) := by
    nlinarith only [hfirst, hsecond]
  by_contra hout
  have hd : B - 2 * A * c - (lam * A + mu * B) < 0 := by
    linarith
  have hbad := mul_neg_of_pos_of_neg (neg_pos.mpr hcneg) hd
  exact (not_lt_of_ge hprod) hbad

set_option maxHeartbeats 800000 in
/-- The remaining sorted, strict fourth-regime optimization problem. -/
private lemma dual_greatest_fourth {α β : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2)
    (hsum0 : 0 < α + β) (hsumhi : α + β < 2 * Real.pi / 3)
    (hAB : 1 - Real.cos α ≤ 1 - Real.cos β)
    (hsecond : ¬(Real.pi / 2 < α + β ∧
      (1 - Real.cos β) * Real.cos (α + β) ≤
        (1 - Real.cos α) * Real.cos (2 * (α + β))))
    (hthird : ¬(α + β ≤ Real.pi / 2 ∧
      1 - Real.cos α ≤ (1 - Real.cos β) * Real.cos (α + β))) :
    IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)}
      (Mdual α β) := by
  let A : ℝ := 1 - Real.cos α
  let B : ℝ := 1 - Real.cos β
  let θ : ℝ := α + β
  have hA0 : 0 ≤ A := sub_nonneg.mpr (Real.cos_le_one α)
  have hB0 : 0 ≤ B := sub_nonneg.mpr (Real.cos_le_one β)
  have hAB' : A ≤ B := hAB
  have hθpos : 0 < θ := hsum0
  have hθpi : θ < Real.pi := by
    dsimp only [θ]
    linarith only [hsumhi, Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos hθpi
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hc2 : Real.cos θ ^ 2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hβpos : 0 < β := by
    by_contra hn
    have hβz : β = 0 := le_antisymm (le_of_not_gt hn) hβ0
    have hαpos : 0 < α := by
      linarith only [hsum0, hβz]
    have hc : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hα0, by linarith only [hα, Real.pi_pos]⟩ hαpos
    have ha : 0 < A := by
      dsimp only [A]
      linarith only [hc]
    have hb : B = 0 := by
      simp only [B, hβz, Real.cos_zero, sub_self]
    linarith only [ha, hb, hAB']
  have hBpos : 0 < B := by
    have hc : Real.cos β < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hβ0, by linarith only [hβ, Real.pi_pos]⟩ hβpos
    dsimp only [B]
    linarith only [hc]
  have hrad_eq :
      A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ =
        (A - B * Real.cos θ) ^ 2 + (B * Real.sin θ) ^ 2 := by
    linear_combination -(B ^ 2) * (Real.sin_sq_add_cos_sq θ)
  have hrad_pos : 0 < A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := by
    rw [hrad_eq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (pow_pos (mul_pos hBpos hsin_pos) 2)
  let R : ℝ := Real.sqrt (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ)
  have hRpos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hRsq : R ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ :=
    Real.sq_sqrt hrad_pos.le
  have hden_pos : 0 < Real.sin θ * R := mul_pos hsin_pos hRpos
  have hN1 : 0 ≤ A - B * Real.cos θ := by
    by_cases ht : θ ≤ Real.pi / 2
    · have hn : ¬A ≤ B * Real.cos θ := by
        intro h
        exact hthird ⟨ht, h⟩
      exact sub_nonneg.mpr (lt_of_not_ge hn).le
    · have hcneg : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge ht)
          (by linarith only [hθpi, Real.pi_pos])
      have hbc : B * Real.cos θ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB0 hcneg.le
      linarith only [hA0, hbc]
  have hN2 : 0 ≤ B - A * Real.cos θ := by
    have hac : A * Real.cos θ ≤ A := by
      calc
        A * Real.cos θ ≤ A * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hA0
        _ = A := mul_one A
    exact sub_nonneg.mpr (hac.trans hAB')
  have hpos2 : 0 ≤ B * Real.cos θ - A * Real.cos (2 * θ) := by
    by_cases ht : θ ≤ Real.pi / 2
    · have hc0 : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith only [hθpos, Real.pi_pos], ht⟩
      have hp := mul_nonneg hN2 hc0
      have hq := mul_nonneg hA0 (sub_nonneg.mpr hc2)
      rw [Real.cos_two_mul]
      nlinarith only [hp, hq]
    · have hn : ¬B * Real.cos θ ≤ A * Real.cos (2 * θ) := by
        intro h
        exact hsecond ⟨lt_of_not_ge ht, h⟩
      exact sub_nonneg.mpr (lt_of_not_ge hn).le
  let lam : ℝ := (A - B * Real.cos θ) / (Real.sin θ * R)
  let mu : ℝ := (B - A * Real.cos θ) / (Real.sin θ * R)
  have hlam0 : 0 ≤ lam := div_nonneg hN1 hden_pos.le
  have hmu0 : 0 ≤ mu := div_nonneg hN2 hden_pos.le
  have hmu1 : mu ≤ 1 := by
    have hfac :
        (Real.sin θ * R) ^ 2 - (B - A * Real.cos θ) ^ 2 =
          (A - B * Real.cos θ) *
            (B * Real.cos θ - A * Real.cos (2 * θ)) := by
      rw [mul_pow, hRsq, Real.cos_two_mul, hsin_sq]
      ring
    have hp := mul_nonneg hN1 hpos2
    have hsq :
        (B - A * Real.cos θ) ^ 2 ≤ (Real.sin θ * R) ^ 2 := by
      linarith only [hfac, hp]
    have hn : B - A * Real.cos θ ≤ Real.sin θ * R :=
      dual_le_of_sq_le_sq hden_pos.le hsq
    exact (div_le_one hden_pos).mpr hn
  have hlam1 : lam ≤ 1 := by
    have hp : 0 ≤ (B - A) * (1 + Real.cos θ) :=
      mul_nonneg (sub_nonneg.mpr hAB')
        (by linarith only [Real.neg_one_le_cos θ])
    have hn : A - B * Real.cos θ ≤ B - A * Real.cos θ := by
      nlinarith only [hp]
    have hle : lam ≤ mu :=
      div_le_div_of_nonneg_right hn hden_pos.le
    exact hle.trans hmu1
  have hnum_norm :
      (A - B * Real.cos θ) ^ 2 + (B - A * Real.cos θ) ^ 2 +
          2 * (A - B * Real.cos θ) * (B - A * Real.cos θ) * Real.cos θ =
        (Real.sin θ * R) ^ 2 := by
    rw [mul_pow, hRsq, hsin_sq]
    ring
  have hnorm :
      lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos θ = 1 := by
    calc
      lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos θ =
          ((A - B * Real.cos θ) ^ 2 + (B - A * Real.cos θ) ^ 2 +
            2 * (A - B * Real.cos θ) * (B - A * Real.cos θ) * Real.cos θ) /
              (Real.sin θ * R) ^ 2 := by
                dsimp only [lam, mu]
                ring
      _ = 1 := by
        rw [hnum_norm]
        exact div_self (pow_ne_zero 2 (ne_of_gt hden_pos))
  have hvalue : lam * A + mu * B = R / Real.sin θ := by
    calc
      lam * A + mu * B =
          (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ) /
            (Real.sin θ * R) := by
              dsimp only [lam, mu]
              ring
      _ = R / Real.sin θ := by
        rw [← hRsq]
        field_simp [ne_of_gt hsin_pos, ne_of_gt hRpos] <;> ring
  have hM : Mdual α β = R / Real.sin θ := by
    simp only [Mdual, min_eq_left hAB, max_eq_right hAB,
      ne_of_gt hsum0, not_le.mpr hsumhi, hsecond, hthird,
      ↓reduceIte, R, A, B, θ]
  rw [hM]
  constructor
  · refine ⟨lam, ⟨hlam0, hlam1⟩, mu, ⟨hmu0, hmu1⟩, hnorm.le, ?_⟩
    exact hvalue.symm
  · rintro z ⟨l, hl, m, hm, hq, hz⟩
    rw [hz]
    change l * A + m * B ≤ R / Real.sin θ
    apply (le_div_iff₀ hsin_pos).2
    apply dual_le_of_sq_le_sq hRpos.le
    have hid := dual_cs_identity A B l m (Real.cos θ)
    rw [← hsin_sq] at hid
    have hmul :
        (l ^ 2 + m ^ 2 + 2 * l * m * Real.cos θ) *
            (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ) ≤
          A ^ 2 + B ^ 2 - 2 * A * B * Real.cos θ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hq hrad_pos.le
    have hsq : (l * A + m * B) ^ 2 * Real.sin θ ^ 2 ≤ R ^ 2 := by
      nlinarith only [hid, hmul, hRsq,
        sq_nonneg (l * (B - A * Real.cos θ) - m * (A - B * Real.cos θ))]
    calc
      ((l * A + m * B) * Real.sin θ) ^ 2 =
          (l * A + m * B) ^ 2 * Real.sin θ ^ 2 := by ring
      _ ≤ R ^ 2 := hsq

/-- Solve the two boundary regimes before passing to the strict fourth regime. -/
private lemma dual_greatest_small_ordered {α β : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2)
    (hsum0 : 0 < α + β) (hsumhi : α + β < 2 * Real.pi / 3)
    (hAB : 1 - Real.cos α ≤ 1 - Real.cos β) :
    IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)}
      (Mdual α β) := by
  have hne : α + β ≠ 0 := ne_of_gt hsum0
  have hlarge : ¬2 * Real.pi / 3 ≤ α + β := not_le.mpr hsumhi
  have hsumpi : α + β < Real.pi := by
    linarith [Real.pi_pos]
  have hA0 : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
  have hB0 : 0 ≤ 1 - Real.cos β := sub_nonneg.mpr (Real.cos_le_one β)
  have hc2 : Real.cos (α + β) ^ 2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq (α + β),
      sq_nonneg (Real.sin (α + β))]
  by_cases hsecond : Real.pi / 2 < α + β ∧
      (1 - Real.cos β) * Real.cos (α + β) ≤
        (1 - Real.cos α) * Real.cos (2 * (α + β))
  · have hcneg : Real.cos (α + β) < 0 := by
      have hm := Real.strictAntiOn_cos
        (show Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (show α + β ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨hsum0.le, hsumpi.le⟩)
        hsecond.1
      simpa only [Real.cos_pi_div_two] using hm
    have hcosbase : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hclower : -(1 / 2 : ℝ) ≤ Real.cos (α + β) := by
      have hm := Real.strictAntiOn_cos.antitoneOn
        (show α + β ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨hsum0.le, hsumpi.le⟩)
        (show 2 * Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        hsumhi.le
      simpa only [hcosbase] using hm
    have hcoef :
        (1 - Real.cos β) * Real.cos (α + β) ≤
          (1 - Real.cos α) * (2 * Real.cos (α + β) ^ 2 - 1) := by
      simpa only [Real.cos_two_mul] using hsecond.2
    have hM : Mdual α β =
        (1 - Real.cos β) - 2 * (1 - Real.cos α) * Real.cos (α + β) := by
      simp [Mdual, min_eq_left hAB, max_eq_right hAB, hne, hlarge, hsecond]
    rw [hM]
    constructor
    · refine ⟨-2 * Real.cos (α + β), ⟨by linarith, by linarith⟩,
        1, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
      · calc
          (-2 * Real.cos (α + β)) ^ 2 + 1 ^ 2 +
              2 * (-2 * Real.cos (α + β)) * 1 * Real.cos (α + β) = 1 := by
                ring
          _ ≤ 1 := le_rfl
      · ring
    · rintro y ⟨lam, hlam, mu, hmu, hnorm, hy⟩
      rw [hy]
      exact dual_edge_upper hA0 hmu.2 hcneg hc2 hcoef hnorm
  · by_cases hthird : α + β ≤ Real.pi / 2 ∧
        1 - Real.cos α ≤ (1 - Real.cos β) * Real.cos (α + β)
    · have hM : Mdual α β = 1 - Real.cos β := by
        simp [Mdual, min_eq_left hAB, max_eq_right hAB,
          hne, hlarge, hsecond, hthird]
      rw [hM]
      constructor
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩,
          1, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
        · norm_num
        · ring
      · rintro y ⟨lam, hlam, mu, hmu, hnorm, hy⟩
        rw [hy]
        exact dual_axis_upper hB0 hlam.1 hc2 hthird.2 hnorm
    · exact dual_greatest_fourth hα0 hα hβ0 hβ hsum0 hsumhi hAB hsecond hthird

/-- Remaining optimization problem: the three regimes below `2π/3`. -/
private lemma dual_greatest_small {α β : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2)
    (hsum0 : 0 < α + β) (hsumhi : α + β < 2 * Real.pi / 3) :
    IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)}
      (Mdual α β) := by
  by_cases hAB : 1 - Real.cos α ≤ 1 - Real.cos β
  · exact dual_greatest_small_ordered hα0 hα hβ0 hβ hsum0 hsumhi hAB
  · have hBA : 1 - Real.cos β ≤ 1 - Real.cos α :=
      (lt_of_not_ge hAB).le
    have hswap := dual_greatest_small_ordered hβ0 hβ hα0 hα
      (show 0 < β + α by linarith)
      (show β + α < 2 * Real.pi / 3 by linarith) hBA
    rw [Mdual_symm α β]
    constructor
    · obtain ⟨lam, hlam, mu, hmu, hnorm, hy⟩ := hswap.1
      refine ⟨mu, hmu, lam, hlam, ?_, ?_⟩
      · calc
          mu ^ 2 + lam ^ 2 + 2 * mu * lam * Real.cos (α + β) =
              lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (β + α) := by
                rw [add_comm β α]
                ring
          _ ≤ 1 := hnorm
      · rw [hy]
        ring
    · rintro y ⟨lam, hlam, mu, hmu, hnorm, hy⟩
      apply hswap.2
      refine ⟨mu, hmu, lam, hlam, ?_, ?_⟩
      · calc
          mu ^ 2 + lam ^ 2 + 2 * mu * lam * Real.cos (β + α) =
              lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) := by
                rw [add_comm β α]
                ring
          _ ≤ 1 := hnorm
      · rw [hy]
        ring

/-- Separate the zero-angle case and the regime in which `(1,1)` is optimal. -/
private lemma dual_greatest {α β : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2) :
    IsGreatest {y : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ mu ∈ Set.Icc (0 : ℝ) 1,
        lam ^ 2 + mu ^ 2 + 2 * lam * mu * Real.cos (α + β) ≤ 1 ∧
        y = lam * (1 - Real.cos α) + mu * (1 - Real.cos β)}
      (Mdual α β) := by
  by_cases hz : α + β = 0
  · have hαz : α = 0 := by linarith
    have hβz : β = 0 := by linarith
    subst α
    subst β
    have hM : Mdual 0 0 = 0 := by simp [Mdual]
    rw [hM]
    constructor
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · norm_num
      · simp
    · rintro y ⟨lam, hlam, mu, hmu, hnorm, hy⟩
      simpa using hy.le
  · by_cases hlarge : 2 * Real.pi / 3 ≤ α + β
    · exact dual_greatest_large hα0 hα hβ0 hβ hlarge
    · have hsum0 : 0 < α + β := by
        apply lt_of_not_ge
        intro hle
        exact hz (le_antisymm hle (add_nonneg hα0 hβ0))
      exact dual_greatest_small hα0 hα hβ0 hβ hsum0 (lt_of_not_ge hlarge)

/-- Distance to the intersection of the two supporting lines. -/
private lemma intersection_norm {α β : ℝ} (P : ℂ)
    (hsum0 : 0 < α + β) (hsumpi : α + β < Real.pi)
    (hPα : P.re * Real.cos α - P.im * Real.sin α = 1)
    (hPβ : P.re * Real.cos β + P.im * Real.sin β = 1) :
    ‖P - 1‖ = Real.sqrt ((1 - Real.cos α) ^ 2 + (1 - Real.cos β) ^ 2 -
      2 * (1 - Real.cos α) * (1 - Real.cos β) * Real.cos (α + β)) /
        Real.sin (α + β) := by
  let x : ℝ := P.re - 1
  let y : ℝ := P.im
  let A : ℝ := 1 - Real.cos α
  let B : ℝ := 1 - Real.cos β
  have hpa : x * Real.cos α - y * Real.sin α = A := by
    dsimp [x, y, A]
    nlinarith [hPα]
  have hpb : x * Real.cos β + y * Real.sin β = B := by
    dsimp [x, y, B]
    nlinarith [hPβ]
  have hx : x * Real.sin (α + β) = A * Real.sin β + B * Real.sin α := by
    rw [Real.sin_add]
    linear_combination Real.sin β * hpa + Real.sin α * hpb
  have hy : y * Real.sin (α + β) = B * Real.cos α - A * Real.cos β := by
    rw [Real.sin_add]
    linear_combination Real.cos α * hpb - Real.cos β * hpa
  have halgebra :
      (A * Real.sin β + B * Real.sin α) ^ 2 +
          (B * Real.cos α - A * Real.cos β) ^ 2 =
        A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β) := by
    rw [Real.cos_add]
    linear_combination
      A ^ 2 * (Real.sin_sq_add_cos_sq β) +
        B ^ 2 * (Real.sin_sq_add_cos_sq α)
  have hsq :
      (x ^ 2 + y ^ 2) * Real.sin (α + β) ^ 2 =
        A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β) := by
    calc
      (x ^ 2 + y ^ 2) * Real.sin (α + β) ^ 2 =
          (x * Real.sin (α + β)) ^ 2 + (y * Real.sin (α + β)) ^ 2 := by
            ring
      _ = (A * Real.sin β + B * Real.sin α) ^ 2 +
          (B * Real.cos α - A * Real.cos β) ^ 2 := by rw [hx, hy]
      _ = A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β) := halgebra
  have hs : 0 < Real.sin (α + β) :=
    Real.sin_pos_of_pos_of_lt_pi hsum0 hsumpi
  have hnorm : ‖P - 1‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    simp [Complex.norm_def, Complex.normSq_apply, x, y, pow_two]
  change ‖P - 1‖ =
    Real.sqrt (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β)) /
      Real.sin (α + β)
  calc
    ‖P - 1‖ = Real.sqrt (x ^ 2 + y ^ 2) := hnorm
    _ = Real.sqrt ((x ^ 2 + y ^ 2) * Real.sin (α + β) ^ 2) /
        Real.sin (α + β) := by
      rw [Real.sqrt_mul (add_nonneg (sq_nonneg x) (sq_nonneg y)),
        Real.sqrt_sq_eq_abs, abs_of_pos hs]
      exact (mul_div_cancel_right₀ _ (ne_of_gt hs)).symm
    _ = Real.sqrt (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos (α + β)) /
        Real.sin (α + β) := by rw [hsq]

/-- The symmetric feasible dual point gives both midpoint bounds. -/
private lemma midpoint_bounds {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hw : (α + β) / 2 ≤ Real.pi / 3) :
    ((1 - Real.cos α) + (1 - Real.cos β)) /
        (2 * Real.cos ((α + β) / 2)) ≤ Mfunc α β ∧
      1 / Real.cos ((α + β) / 2) - 1 ≤
        ((1 - Real.cos α) + (1 - Real.cos β)) /
          (2 * Real.cos ((α + β) / 2)) := by
  let w : ℝ := (α + β) / 2
  let c : ℝ := Real.cos w
  have hw0 : 0 ≤ w := by
    dsimp [w]
    linarith
  have hw3 : w ≤ Real.pi / 3 := hw
  have hc : (1 / 2 : ℝ) ≤ c := by
    have hm := Real.strictAntiOn_cos.antitoneOn
      (show w ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨hw0, by linarith [Real.pi_pos]⟩)
      (show Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      hw3
    simpa only [c, Real.cos_pi_div_three] using hm
  have hcpos : 0 < c := by linarith
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hden : 0 < 2 * c := by linarith
  have hq0 : 0 ≤ 1 / (2 * c) :=
    div_nonneg zero_le_one (le_of_lt hden)
  have hq1 : 1 / (2 * c) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hdouble : Real.cos (α + β) = 2 * c ^ 2 - 1 := by
    calc
      Real.cos (α + β) = Real.cos (2 * w) := by
        congr 1
        dsimp [w]
        ring
      _ = 2 * c ^ 2 - 1 := by
        simpa only [c] using Real.cos_two_mul w
  have hnorm :
      (1 / (2 * c)) ^ 2 + (1 / (2 * c)) ^ 2 +
        2 * (1 / (2 * c)) * (1 / (2 * c)) * Real.cos (α + β) = 1 := by
    rw [hdouble]
    field_simp [hcne] <;> ring
  have hdual := Mfunc_ge_dual (α := α) (β := β)
    hq0 hq1 hq0 hq1 hnorm.le
  have hsum :
      Real.cos α + Real.cos β = 2 * c * Real.cos ((α - β) / 2) := by
    have hwa : w + (α - β) / 2 = α := by dsimp [w]; ring
    have hwb : w - (α - β) / 2 = β := by dsimp [w]; ring
    calc
      Real.cos α + Real.cos β =
          Real.cos (w + (α - β) / 2) + Real.cos (w - (α - β) / 2) := by
            rw [hwa, hwb]
      _ = 2 * c * Real.cos ((α - β) / 2) := by
        rw [Real.cos_add, Real.cos_sub]
        dsimp only [c]
        ring
  have hcos : Real.cos α + Real.cos β ≤ 2 * c := by
    calc
      Real.cos α + Real.cos β = 2 * c * Real.cos ((α - β) / 2) := hsum
      _ ≤ 2 * c * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (le_of_lt hden)
      _ = 2 * c := by ring
  change
    ((1 - Real.cos α) + (1 - Real.cos β)) / (2 * c) ≤ Mfunc α β ∧
      1 / c - 1 ≤ ((1 - Real.cos α) + (1 - Real.cos β)) / (2 * c)
  constructor
  · calc
      ((1 - Real.cos α) + (1 - Real.cos β)) / (2 * c) =
          (1 / (2 * c)) * (1 - Real.cos α) +
            (1 / (2 * c)) * (1 - Real.cos β) := by ring
      _ ≤ Mfunc α β := hdual
  · apply (le_div_iff₀ hden).2
    have hleft : (1 / c - 1) * (2 * c) = 2 - 2 * c := by
      field_simp [hcne] <;> ring
    rw [hleft]
    linarith [hcos]

/-- `M(0, 0) = 0`: the point `(1, 0)` lies on both lines. -/
private theorem Mfunc_zero_zero : Mfunc 0 0 = 0 := by
  have hX : InOtildeOne ((1 : ℝ), (0 : ℝ)) := le_refl (1 : ℝ)
  have hmem : InHalfPlaneExt 0 ((1 : ℝ), (0 : ℝ)) := by
    refine ⟨le_refl (1 : ℝ), ?_, ?_⟩
    · change |(0 : ℝ) - 0| < Real.pi / 2
      rw [sub_zero, abs_zero]
      exact Real.pi_div_two_pos
    · change (1 : ℝ) ≤ 1 * Real.cos (0 - 0)
      rw [sub_zero, Real.cos_zero, mul_one]
  have h0 : distHalfPlaneExt 0 ((1 : ℝ), (0 : ℝ)) ≤ 0 := by
    have h := MPSHorseshoe.Proofs.distHalfPlaneExt_le_of_mem hX hmem
    rwa [MPSHorseshoe.Proofs.dExt_self] at h
  have h1 := MPSHorseshoe.Proofs.Mfunc_le_of_witness (u := 0) (v := 0) hX
  rw [neg_zero, MPSHorseshoe.Proofs.dExt_self] at h1
  exact le_antisymm (by linarith) (MPSHorseshoe.Proofs.Mfunc_nonneg 0 0)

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
    (∀ u : ℝ, 0 ≤ u → c064 u ≤ LambdaTilde u) := by
  refine ⟨?_, Mfunc_zero_zero, ?_⟩
  · intro α β hα0 hα hβ0 hβ
    refine ⟨dual_greatest hα0 hα hβ0 hβ,
      (MPSHorseshoe.Proofs.lem_B_1_part1 hα0 hα hβ0 hβ).1, ?_, ?_⟩
    · intro P hsum0 hsumpi hPα hPβ
      exact intersection_norm P hsum0 hsumpi hPα hPβ
    · intro hw
      exact midpoint_bounds hα0 hβ0 hw
  · intro u hu
    exact MPSHorseshoe.Proofs.lem_B_1_part2 hu

end MPSHorseshoe.Rows
end
