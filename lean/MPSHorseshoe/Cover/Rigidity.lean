/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Lift
public import MPSHorseshoe.Proofs.Lane2.OuterDiskAndPockets

/-!
# The core of Theorem 3.1: a covering set outside the inner disk that misses a ray
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs

/-- An interval containing a translate of every real number has at least one period of width. -/
private lemma rigidity_interval_width {a b T : ℝ} (hT : 0 < T)
    (hcov : ∀ θ : ℝ, ∃ k : ℤ, θ + T * (k : ℝ) ∈ Set.Icc a b) :
    T ≤ b - a := by
  by_contra hlen
  have hshort : b - a < T := lt_of_not_ge hlen
  obtain ⟨k, hklo, hkhi⟩ := hcov ((a + b - T) / 2)
  by_cases hk0 : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have hTk : T * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hT.le hkR
    linarith
  · have hk1 : (1 : ℤ) ≤ k := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hTk : T ≤ T * (k : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR hT.le
    linarith

/-- Translating both angular coordinates preserves membership in a lifted covering disk. -/
private lemma rigidity_inDiskExt_translate {R θ : ℝ} {X : ℝ × ℝ}
    (hX : InDiskExt R θ X) (c : ℝ) :
    InDiskExt R (θ + c) (X.1, X.2 + c) := by
  refine ⟨hX.1, ?_, ?_⟩
  · simpa only [Prod.snd, add_sub_add_right_eq_sub] using hX.2.1
  · have hd :
        dist (projExt (X.1, X.2 + c)) (projExt (R1Val R, θ + c)) =
          dist (projExt X) (projExt (R1Val R, θ)) := by
      simp only [dist_projExt, add_sub_add_right_eq_sub]
    change dist (projExt (X.1, X.2 + c)) (projExt (R1Val R, θ + c)) ≤ r1Val R
    rw [hd]
    exact hX.2.2

/-- The small-cover length of a connected set bounds the distance between any two of its points. -/
private lemma rigidity_dExt_le_of_smallCovers {K : Set (ℝ × ℝ)} {L : ℝ}
    (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K)
    (hsmall : HasSmallCovers dExt K L) {A B : ℝ × ℝ}
    (hA : A ∈ K) (hB : B ∈ K) :
    dExt A B ≤ L := by
  by_contra h
  have hε : 0 < (dExt A B - L) / 2 := by linarith
  obtain ⟨X, hX, hbound⟩ :=
    exists_tripod_ext hIn hconn hsmall hA hB hB hε
  have htri := dExt_triangle (hIn A hA) (hIn X hX) (hIn B hB)
  have hnonneg := dExt_nonneg (hIn X hX) (hIn B hB)
  linarith

/-- If the small-cover length equals an endpoint distance, every point lies between the endpoints. -/
private lemma rigidity_geodesic_of_smallCovers {K : Set (ℝ × ℝ)}
    (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K)
    {A B : ℝ × ℝ} (hsmall : HasSmallCovers dExt K (dExt A B))
    (hA : A ∈ K) (hB : B ∈ K) :
    ∀ w ∈ K, dExt A w + dExt w B = dExt A B := by
  intro w hw
  apply le_antisymm
  · by_contra h
    have hε : 0 < (dExt A w + dExt w B - dExt A B) / 4 := by
      linarith
    obtain ⟨X, hX, hbound⟩ :=
      exists_tripod_ext hIn hconn hsmall hA hB hw hε
    have htriAB := dExt_triangle (hIn A hA) (hIn X hX) (hIn B hB)
    have htriAw := dExt_triangle (hIn A hA) (hIn X hX) (hIn w hw)
    have htriwB := dExt_triangle (hIn w hw) (hIn X hX) (hIn B hB)
    have hsym := dExt_symm w X
    linarith
  · exact dExt_triangle (hIn A hA) (hIn w hw) (hIn B hB)

/-- The two extremal contact points have the normalized horseshoe distance. -/
private lemma rigidity_contact_distance {R : ℝ} (hR : 1 < R) :
    dExt (qStarMinus R 0) (qStarPlus R (2 * Real.pi)) =
      2 * Real.pi - G1 R := by
  have ht : 0 ≤ t1Star R := (t1Star_pos hR).le
  have hα := alphaStar_lt_half_pi hR
  have hγ0 : 0 ≤ Real.arctan (t1Star R) := by
    calc
      0 ≤ gammaRad (Real.sqrt (1 + (t1Star R) ^ 2)) :=
        gammaRad_nonneg _
      _ = Real.arctan (t1Star R) := gammaRad_sqrt_one_add_sq ht
  have hangle :
      |(qStarMinus R 0).2 - (qStarPlus R (2 * Real.pi)).2| =
        2 * Real.pi - 2 * alphaStar R 1 + 2 * Real.arctan (t1Star R) := by
    have hnonpos :
        (qStarMinus R 0).2 - (qStarPlus R (2 * Real.pi)).2 ≤ 0 := by
      dsimp only [qStarMinus, qStarPlus, Prod.snd]
      linarith [Real.pi_pos]
    rw [abs_of_nonpos hnonpos]
    dsimp only [qStarMinus, qStarPlus, Prod.snd]
    ring
  have hwrap :
      gammaRad (qStarMinus R 0).1 + gammaRad (qStarPlus R (2 * Real.pi)).1 <
        |(qStarMinus R 0).2 - (qStarPlus R (2 * Real.pi)).2| := by
    rw [hangle]
    simp only [qStarMinus, qStarPlus, gammaRad_sqrt_one_add_sq ht]
    linarith [Real.pi_pos]
  rw [dExt_eq_wrap hwrap, hangle]
  simp only [qStarMinus, qStarPlus, F1_sqrt_one_add_sq ht]
  have htval := t1Star_eq_alphaStar_sub_halfG1 hR
  unfold G1
  linarith

/-- Physical and normalized lengths of a tangent segment agree after rescaling. -/
private lemma rigidity_tangent_scale {R : ℝ} (hR : 1 < R) :
    (R - 1) * t1Star R = tStar R 1 := by
  rw [t1Star_eq_alphaStar_sub_halfG1 hR]
  have hs := Lane2.horseshoeLen_add_G1 hR
  unfold horseshoeLen G1 at hs
  nlinarith

/-- The normalized horseshoe length splits into its two segments and its arc. -/
private lemma rigidity_length_decomposition {R : ℝ} (hR : 1 < R) :
    2 * Real.pi - G1 R =
      2 * t1Star R + (2 * Real.pi - 2 * alphaStar R 1) := by
  have ht := t1Star_eq_alphaStar_sub_halfG1 hR
  unfold G1
  linarith

/-- The physical horseshoe, parametrized by normalized length from its upper endpoint. -/
private noncomputable def rigidity_horseshoe_path (R l : ℝ) : ℂ :=
  if l ≤ t1Star R then
    (R - 1) • unitPt (alphaStar R 1) +
      ((R - 1) * (t1Star R - l)) • unitPt (alphaStar R 1 - Real.pi / 2)
  else if l ≤ t1Star R + (2 * Real.pi - 2 * alphaStar R 1) then
    (R - 1) • unitPt (alphaStar R 1 + (l - t1Star R))
  else
    (R - 1) • unitPt (-alphaStar R 1) +
      ((R - 1) * (l - (t1Star R + (2 * Real.pi - 2 * alphaStar R 1)))) •
        unitPt (-alphaStar R 1 + Real.pi / 2)

/-- Formula on the first segment of the length parametrization. -/
private lemma rigidity_path_left {R l : ℝ} (hl : l ≤ t1Star R) :
    rigidity_horseshoe_path R l =
      (R - 1) • unitPt (alphaStar R 1) +
        ((R - 1) * (t1Star R - l)) • unitPt (alphaStar R 1 - Real.pi / 2) := by
  simp [rigidity_horseshoe_path, hl]

/-- Formula on the circular part, including its junctions with the segments. -/
private lemma rigidity_path_middle {R l : ℝ}
    (hlo : t1Star R ≤ l)
    (hhi : l ≤ t1Star R + (2 * Real.pi - 2 * alphaStar R 1)) :
    rigidity_horseshoe_path R l =
      (R - 1) • unitPt (alphaStar R 1 + (l - t1Star R)) := by
  by_cases hl : l ≤ t1Star R
  · have heq : l = t1Star R := le_antisymm hl hlo
    subst l
    simp [rigidity_horseshoe_path]
  · simp [rigidity_horseshoe_path, hl, hhi]

/-- Formula on the last segment, including its junction with the arc. -/
private lemma rigidity_path_right {R l : ℝ} (hR : 1 < R)
    (hlo : t1Star R + (2 * Real.pi - 2 * alphaStar R 1) ≤ l) :
    rigidity_horseshoe_path R l =
      (R - 1) • unitPt (-alphaStar R 1) +
        ((R - 1) * (l - (t1Star R + (2 * Real.pi - 2 * alphaStar R 1)))) •
          unitPt (-alphaStar R 1 + Real.pi / 2) := by
  have harc : 0 < 2 * Real.pi - 2 * alphaStar R 1 := by
    linarith [alphaStar_lt_half_pi hR, Real.pi_pos]
  have hfirst : ¬l ≤ t1Star R := by linarith
  by_cases hsecond : l ≤ t1Star R + (2 * Real.pi - 2 * alphaStar R 1)
  · rw [rigidity_path_middle (by linarith) hsecond]
    have hangle :
        alphaStar R 1 + (l - t1Star R) = 2 * Real.pi - alphaStar R 1 := by
      linarith
    have hzero :
        l - (t1Star R + (2 * Real.pi - 2 * alphaStar R 1)) = 0 := by
      linarith
    rw [hangle, Lane2.unitPt_two_pi_sub, hzero]
    simp
  · simp [rigidity_horseshoe_path, hfirst, hsecond]

/-- The length parametrization has exactly the horseshoe as its image. -/
private lemma rigidity_path_image {R : ℝ} (hR : 1 < R) :
    rigidity_horseshoe_path R '' Set.Icc 0 (2 * Real.pi - G1 R) =
      horseshoeSet R 1 := by
  have hρ : 0 < R - 1 := by linarith
  have hτ : 0 ≤ t1Star R := (t1Star_pos hR).le
  have harc : 0 < 2 * Real.pi - 2 * alphaStar R 1 := by
    linarith [alphaStar_lt_half_pi hR, Real.pi_pos]
  have hscale := rigidity_tangent_scale hR
  have hlen := rigidity_length_decomposition hR
  apply Set.ext
  intro z
  constructor
  · rintro ⟨l, hl, rfl⟩
    unfold rigidity_horseshoe_path
    split_ifs with hleft hmiddle
    · refine Or.inl (Or.inr ⟨(R - 1) * (t1Star R - l), ⟨?_, ?_⟩, rfl⟩)
      · exact mul_nonneg hρ.le (sub_nonneg.mpr hleft)
      · rw [← hscale]
        apply mul_le_mul_of_nonneg_left _ hρ.le
        linarith [hl.1]
    · refine Or.inl (Or.inl
        ⟨alphaStar R 1 + (l - t1Star R), ⟨?_, ?_⟩, rfl⟩)
      · linarith
      · linarith
    · refine Or.inr
        ⟨(R - 1) * (l - (t1Star R + (2 * Real.pi - 2 * alphaStar R 1))),
          ⟨?_, ?_⟩, rfl⟩
      · apply mul_nonneg hρ.le
        linarith
      · rw [← hscale]
        apply mul_le_mul_of_nonneg_left _ hρ.le
        linarith [hl.2]
  · intro hz
    rcases hz with (⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · refine ⟨t1Star R + (θ - alphaStar R 1), ⟨?_, ?_⟩, ?_⟩
      · linarith [hθ.1]
      · linarith [hθ.2]
      · rw [rigidity_path_middle (by linarith [hθ.1]) (by linarith [hθ.2])]
        have hangle :
            alphaStar R 1 +
                ((t1Star R + (θ - alphaStar R 1)) - t1Star R) = θ := by
          ring
        rw [hangle]
    · have hq0 : 0 ≤ t / (R - 1) := div_nonneg ht.1 hρ.le
      have hq1 : t / (R - 1) ≤ t1Star R := by
        apply (div_le_iff₀ hρ).mpr
        nlinarith only [ht.2, hscale]
      refine ⟨t1Star R - t / (R - 1), ⟨?_, ?_⟩, ?_⟩
      · linarith
      · linarith
      · rw [rigidity_path_left (by linarith)]
        have hcoeff :
            (R - 1) * (t1Star R - (t1Star R - t / (R - 1))) = t := by
          field_simp [ne_of_gt hρ]
          ring
        rw [hcoeff]
    · have hq0 : 0 ≤ t / (R - 1) := div_nonneg ht.1 hρ.le
      have hq1 : t / (R - 1) ≤ t1Star R := by
        apply (div_le_iff₀ hρ).mpr
        nlinarith only [ht.2, hscale]
      refine
        ⟨t1Star R + (2 * Real.pi - 2 * alphaStar R 1) + t / (R - 1),
          ⟨?_, ?_⟩, ?_⟩
      · linarith
      · linarith
      · rw [rigidity_path_right hR (by linarith)]
        have hcoeff :
            (R - 1) *
                ((t1Star R + (2 * Real.pi - 2 * alphaStar R 1) + t / (R - 1)) -
                  (t1Star R + (2 * Real.pi - 2 * alphaStar R 1))) = t := by
          field_simp [ne_of_gt hρ]
          ring
        rw [hcoeff]

/-- The strict one-variable inequality behind the tangent-line case. -/
private lemma rigidity_trig_strict {y t u : ℝ} (hy : 0 < y) (hypi : y < Real.pi)
    (ht : Real.tan (y / 2) ≤ t) (hu : 0 ≤ u) :
    y ^ 2 + 2 * (u - t) * (y - Real.sin y) < 2 * (1 + t * u) * (1 - Real.cos y) := by
  have hC : 0 < Real.cos (y / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hT : y / 2 < Real.tan (y / 2) := Real.lt_tan (by linarith) (by linarith)
  have hTC : Real.tan (y / 2) * Real.cos (y / 2) = Real.sin (y / 2) :=
    Real.tan_mul_cos hC.ne'
  have hsin : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hcos : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h := Real.cos_two_mul (y / 2)
    have h2 := Real.sin_sq_add_cos_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h
    linarith
  have hsy : 0 ≤ y - Real.sin y := by linarith [Real.sin_le hy.le]
  have hSC := Real.sin_sq_add_cos_sq (y / 2)
  rw [hcos]
  rw [hsin] at hsy ⊢
  generalize Real.tan (y / 2) = T at *
  generalize Real.sin (y / 2) = S at *
  generalize Real.cos (y / 2) = C at *
  have h1 : 0 ≤ (t - T) * (y - 2 * S * C) := mul_nonneg (by linarith) hsy
  have h2 : 0 ≤ (t - T) * S ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : T * (S * C) = S ^ 2 := by rw [← hTC]; ring
  have h4 : T * S ^ 2 + S * C = T := by
    calc T * S ^ 2 + S * C = T * S ^ 2 + (T * C) * C := by rw [hTC]
      _ = T * (S ^ 2 + C ^ 2) := by ring
      _ = T := by rw [hSC, mul_one]
  have h5 : 0 < y * (2 * T - y) := mul_pos hy (by linarith)
  have h6 : 0 ≤ u * (4 * S ^ 2 * t - 2 * (y - 2 * S * C)) := by
    apply mul_nonneg hu
    nlinarith only [h2, h4, hT]
  nlinarith only [h1, h3, h5, h6]

/-- A chord that is not longer than the calibration allows lies on the tangent line. -/
private lemma rigidity_chord_tangent {t u δ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hδ : |δ| ≤ Real.arctan u + Real.arctan t)
    (hle : √(√(1 + u ^ 2) ^ 2 + √(1 + t ^ 2) ^ 2 -
        2 * √(1 + u ^ 2) * √(1 + t ^ 2) * Real.cos δ) ≤
      δ + (u - Real.arctan u) - (t - Real.arctan t)) :
    δ = Real.arctan u - Real.arctan t ∧
      √(√(1 + u ^ 2) ^ 2 + √(1 + t ^ 2) ^ 2 -
        2 * √(1 + u ^ 2) * √(1 + t ^ 2) * Real.cos δ) = u - t := by
  obtain ⟨x, hx⟩ : ∃ x, x = δ - (Real.arctan u - Real.arctan t) := ⟨_, rfl⟩
  have hδx : δ = (Real.arctan u - Real.arctan t) + x := by linarith
  have hsu : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hst : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsu2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hst2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hcu : √(1 + u ^ 2) * Real.cos (Real.arctan u) = 1 := by
    rw [Real.cos_arctan]; field_simp
  have hct : √(1 + t ^ 2) * Real.cos (Real.arctan t) = 1 := by
    rw [Real.cos_arctan]; field_simp
  have hau : √(1 + u ^ 2) * Real.sin (Real.arctan u) = u := by
    rw [Real.sin_arctan]; field_simp
  have hat : √(1 + t ^ 2) * Real.sin (Real.arctan t) = t := by
    rw [Real.sin_arctan]; field_simp
  have hprod : √(1 + u ^ 2) * √(1 + t ^ 2) * Real.cos δ =
      (1 + t * u) * Real.cos x - (u - t) * Real.sin x := by
    rw [hδx, Real.cos_add, Real.cos_sub, Real.sin_sub]
    calc _ = ((√(1 + u ^ 2) * Real.cos (Real.arctan u)) *
              (√(1 + t ^ 2) * Real.cos (Real.arctan t)) +
            (√(1 + u ^ 2) * Real.sin (Real.arctan u)) *
              (√(1 + t ^ 2) * Real.sin (Real.arctan t))) * Real.cos x -
          ((√(1 + u ^ 2) * Real.sin (Real.arctan u)) *
              (√(1 + t ^ 2) * Real.cos (Real.arctan t)) -
            (√(1 + u ^ 2) * Real.cos (Real.arctan u)) *
              (√(1 + t ^ 2) * Real.sin (Real.arctan t))) * Real.sin x := by ring
      _ = _ := by rw [hcu, hct, hau, hat]; ring
  have hrad : √(1 + u ^ 2) ^ 2 + √(1 + t ^ 2) ^ 2 -
        2 * √(1 + u ^ 2) * √(1 + t ^ 2) * Real.cos δ =
      2 + u ^ 2 + t ^ 2 - 2 * ((1 + t * u) * Real.cos x - (u - t) * Real.sin x) := by
    rw [← hprod, hsu2, hst2]; ring
  rw [hrad] at hle ⊢
  have hle' : √(2 + u ^ 2 + t ^ 2 - 2 * ((1 + t * u) * Real.cos x - (u - t) * Real.sin x)) ≤
      x + (u - t) := by linarith
  have hnn : 0 ≤ x + (u - t) := le_trans (Real.sqrt_nonneg _) hle'
  have hsq := (Real.sqrt_le_left hnn).mp hle'
  have hdelta := abs_le.mp hδ
  have hau2 := Real.arctan_lt_pi_div_two u
  have hat2 := Real.arctan_lt_pi_div_two t
  have hx0 : x = 0 := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · exfalso
      have htan : Real.tan (-x / 2) ≤ u := by
        rw [← Real.tan_arctan u]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [hdelta.1]⟩
          ⟨Real.neg_pi_div_two_lt_arctan u, hau2⟩ (by linarith [hdelta.1])
      have hstrict := rigidity_trig_strict (y := -x) (by linarith)
        (by linarith [hdelta.1]) htan ht
      rw [Real.sin_neg, Real.cos_neg] at hstrict
      nlinarith only [hsq, hstrict]
    · exact hzero
    · exfalso
      have htan : Real.tan (x / 2) ≤ t := by
        rw [← Real.tan_arctan t]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [hdelta.2]⟩
          ⟨Real.neg_pi_div_two_lt_arctan t, hat2⟩ (by linarith [hdelta.2])
      have hstrict := rigidity_trig_strict hpos (by linarith [hdelta.2]) htan hu
      nlinarith only [hsq, hstrict]
  subst hx0
  refine ⟨by linarith, ?_⟩
  rw [Real.cos_zero, Real.sin_zero]
  rw [show 2 + u ^ 2 + t ^ 2 - 2 * ((1 + t * u) * 1 - (u - t) * 0) = (u - t) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

/-- A point of the cover on the lower tangent line, in plane coordinates. -/
private lemma rigidity_proj_minus {t : ℝ} (θ : ℝ) :
    √(1 + t ^ 2) • unitPt (θ - Real.arctan t) =
      unitPt θ + t • unitPt (θ - Real.pi / 2) := by
  have hst : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hct : √(1 + t ^ 2) * Real.cos (Real.arctan t) = 1 := by
    rw [Real.cos_arctan]; field_simp
  have hat : √(1 + t ^ 2) * Real.sin (Real.arctan t) = t := by
    rw [Real.sin_arctan]; field_simp
  apply Complex.ext
  · simp only [unitPt, Complex.smul_re, Complex.add_re, smul_eq_mul, Real.cos_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.cos θ * hct + Real.sin θ * hat
  · simp only [unitPt, Complex.smul_im, Complex.add_im, smul_eq_mul, Real.sin_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.sin θ * hct - Real.cos θ * hat

/-- A point of the cover on the upper tangent line, in plane coordinates. -/
private lemma rigidity_proj_plus {t : ℝ} (θ : ℝ) :
    √(1 + t ^ 2) • unitPt (θ + Real.arctan t) =
      unitPt θ + t • unitPt (θ + Real.pi / 2) := by
  have hst : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hct : √(1 + t ^ 2) * Real.cos (Real.arctan t) = 1 := by
    rw [Real.cos_arctan]; field_simp
  have hat : √(1 + t ^ 2) * Real.sin (Real.arctan t) = t := by
    rw [Real.sin_arctan]; field_simp
  apply Complex.ext
  · simp only [unitPt, Complex.smul_re, Complex.add_re, smul_eq_mul, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.cos θ * hct - Real.sin θ * hat
  · simp only [unitPt, Complex.smul_im, Complex.add_im, smul_eq_mul, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.sin θ * hct + Real.cos θ * hat

/-- Pointwise rigidity when at least one endpoint distance is a chord. -/
private lemma rigidity_chord_geodesic_projection {R : ℝ} (hR : 1 < R)
    {X : ℝ × ℝ} (hX : InOtildeOne X)
    (hgeo :
      dExt (qStarMinus R 0) X + dExt X (qStarPlus R (2 * Real.pi)) =
        2 * Real.pi - G1 R)
    (hchord :
      |(qStarMinus R 0).2 - X.2| ≤
          gammaRad (qStarMinus R 0).1 + gammaRad X.1 ∨
        |X.2 - (qStarPlus R (2 * Real.pi)).2| ≤
          gammaRad X.1 + gammaRad (qStarPlus R (2 * Real.pi)).1) :
    (R - 1) • projExt X =
      rigidity_horseshoe_path R (dExt (qStarMinus R 0) X) := by
  obtain ⟨s, φ⟩ := X
  have hs1 : 1 ≤ s := hX
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ s = √(1 + t ^ 2) := by
    refine ⟨√(s ^ 2 - 1), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (by nlinarith), show 1 + (s ^ 2 - 1) = s ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hu : 0 ≤ t1Star R := (t1Star_pos hR).le
  have hα := alphaStar_lt_half_pi hR
  have htpi := Real.arctan_lt_pi_div_two t
  have hlen := rigidity_length_decomposition hR
  have hgt : gammaRad (√(1 + t ^ 2)) = Real.arctan t := gammaRad_sqrt_one_add_sq ht
  have hgu : gammaRad (√(1 + t1Star R ^ 2)) = Real.arctan (t1Star R) :=
    gammaRad_sqrt_one_add_sq hu
  have hFt : F1 (√(1 + t ^ 2)) = t - Real.arctan t := F1_sqrt_one_add_sq ht
  have hFu : F1 (√(1 + t1Star R ^ 2)) = t1Star R - Real.arctan (t1Star R) :=
    F1_sqrt_one_add_sq hu
  by_cases hleft : |(qStarMinus R 0).2 - φ| ≤
      gammaRad (qStarMinus R 0).1 + gammaRad (√(1 + t ^ 2))
  · have hright : gammaRad (√(1 + t ^ 2)) + gammaRad (qStarPlus R (2 * Real.pi)).1 <
        |φ - (qStarPlus R (2 * Real.pi)).2| := by
      by_contra hcon
      have h1 := neg_le_of_abs_le hleft
      have h2 := neg_le_of_abs_le (not_lt.mp hcon)
      simp only [qStarMinus, qStarPlus, hgt, hgu] at h1 h2
      linarith
    have hwrap := dExt_eq_wrap (X := (√(1 + t ^ 2), φ)) hright
    have hch := dExt_eq_chord (Y := (√(1 + t ^ 2), φ)) hleft
    have habs := neg_le_abs (φ - (qStarPlus R (2 * Real.pi)).2)
    rw [hwrap] at hgeo
    rw [Real.cos_abs] at hch
    simp only [qStarMinus, qStarPlus, hgt, hgu, hFt, hFu] at hch hgeo habs hleft
    obtain ⟨hδ, hd⟩ := rigidity_chord_tangent (δ := φ - (-0 + alphaStar R 1 -
        Real.arctan (t1Star R))) ht hu (by rw [abs_sub_comm]; exact hleft) (by
      rw [← Real.cos_neg, neg_sub, ← hch]
      linarith)
    rw [← Real.cos_neg, neg_sub, ← hch] at hd
    have hφ : φ = alphaStar R 1 - Real.arctan t := by linarith
    have hd' : dExt (qStarMinus R 0) (√(1 + t ^ 2), φ) = t1Star R - t := hd
    rw [hd', rigidity_path_left (by linarith)]
    change (R - 1) • (√(1 + t ^ 2) • unitPt φ) = _
    rw [hφ, rigidity_proj_minus, smul_add, smul_smul, sub_sub_cancel]
  · have hright := hchord.resolve_left hleft
    have hwrap := dExt_eq_wrap (Y := (√(1 + t ^ 2), φ)) (lt_of_not_ge hleft)
    have hch := dExt_eq_chord (X := (√(1 + t ^ 2), φ)) hright
    have habs := neg_le_abs ((qStarMinus R 0).2 - φ)
    have hgeo' := hgeo
    rw [hwrap] at hgeo
    rw [Real.cos_abs] at hch
    simp only [qStarMinus, qStarPlus, hgt, hgu, hFt, hFu] at hch hgeo habs hright
    have hswap : √(√(1 + t ^ 2) ^ 2 + √(1 + t1Star R ^ 2) ^ 2 -
          2 * √(1 + t ^ 2) * √(1 + t1Star R ^ 2) *
            Real.cos (φ - (2 * Real.pi - alphaStar R 1 + Real.arctan (t1Star R)))) =
        √(√(1 + t1Star R ^ 2) ^ 2 + √(1 + t ^ 2) ^ 2 -
          2 * √(1 + t1Star R ^ 2) * √(1 + t ^ 2) *
            Real.cos ((2 * Real.pi - alphaStar R 1 + Real.arctan (t1Star R)) - φ)) := by
      rw [← Real.cos_neg (φ - _), neg_sub]
      congr 1
      ring
    rw [hswap] at hch
    obtain ⟨hδ, hd⟩ := rigidity_chord_tangent (δ := (2 * Real.pi - alphaStar R 1 +
        Real.arctan (t1Star R)) - φ) ht hu
        (by rw [abs_sub_comm]; linarith only [hright]) (by
      rw [← hch]
      linarith)
    rw [← hch] at hd
    have hφ : φ = 2 * Real.pi - alphaStar R 1 + Real.arctan t := by linarith
    have hd' : dExt (√(1 + t ^ 2), φ) (qStarPlus R (2 * Real.pi)) = t1Star R - t := hd
    have hdA : dExt (qStarMinus R 0) (√(1 + t ^ 2), φ) =
        t1Star R + (2 * Real.pi - 2 * alphaStar R 1) + t := by
      rw [hd'] at hgeo'
      linarith
    rw [hdA, rigidity_path_right hR (by linarith)]
    change (R - 1) • (√(1 + t ^ 2) • unitPt φ) = _
    have hun : unitPt φ = unitPt (-alphaStar R 1 + Real.arctan t) := by
      rw [show φ = 2 * Real.pi - (alphaStar R 1 - Real.arctan t) by linarith,
        Lane2.unitPt_two_pi_sub]
      congr 1
      ring
    rw [hun, rigidity_proj_plus, smul_add, smul_smul, add_sub_cancel_left]

/-- A point between the contact points is determined in projection by its endpoint distance. -/
private lemma rigidity_geodesic_projection {R : ℝ} (hR : 1 < R)
    {X : ℝ × ℝ} (hX : InOtildeOne X)
    (hgeo :
      dExt (qStarMinus R 0) X + dExt X (qStarPlus R (2 * Real.pi)) =
        2 * Real.pi - G1 R) :
    (R - 1) • projExt X =
      rigidity_horseshoe_path R (dExt (qStarMinus R 0) X) := by
  let A := qStarMinus R 0
  let B := qStarPlus R (2 * Real.pi)
  change dExt A X + dExt X B = 2 * Real.pi - G1 R at hgeo
  change (R - 1) • projExt X = rigidity_horseshoe_path R (dExt A X)
  by_cases hchord :
      |A.2 - X.2| ≤ gammaRad A.1 + gammaRad X.1 ∨
        |X.2 - B.2| ≤ gammaRad X.1 + gammaRad B.1
  · exact rigidity_chord_geodesic_projection hR hX hgeo hchord
  have hwrapAX :
      gammaRad A.1 + gammaRad X.1 < |A.2 - X.2| :=
    lt_of_not_ge (fun h => hchord (Or.inl h))
  have hwrapXB :
      gammaRad X.1 + gammaRad B.1 < |X.2 - B.2| :=
    lt_of_not_ge (fun h => hchord (Or.inr h))
  have ht : 0 ≤ t1Star R := (t1Star_pos hR).le
  have hFA : F1 A.1 = t1Star R - Real.arctan (t1Star R) := by
    exact F1_sqrt_one_add_sq ht
  have hFB : F1 B.1 = t1Star R - Real.arctan (t1Star R) := by
    exact F1_sqrt_one_add_sq ht
  have hγA : gammaRad A.1 = Real.arctan (t1Star R) := by
    exact gammaRad_sqrt_one_add_sq ht
  have hγB : gammaRad B.1 = Real.arctan (t1Star R) := by
    exact gammaRad_sqrt_one_add_sq ht
  have hbase :
      2 * Real.pi - G1 R = B.2 - A.2 + F1 A.1 + F1 B.1 := by
    rw [hFA, hFB]
    dsimp only [A, B, qStarMinus, qStarPlus, Prod.snd]
    have htval := t1Star_eq_alphaStar_sub_halfG1 hR
    unfold G1
    linarith
  rw [dExt_eq_wrap hwrapAX, dExt_eq_wrap hwrapXB] at hgeo
  have hangleineq :
      B.2 - A.2 ≤ |A.2 - X.2| + |X.2 - B.2| := by
    have h1 := neg_le_abs (A.2 - B.2)
    have h2 := abs_sub_le A.2 X.2 B.2
    linarith
  have hFzero : F1 X.1 = 0 := by
    have hFn := F1_nonneg hX
    linarith only [hgeo, hbase, hangleineq, hFn]
  have hs : X.1 = 1 := by
    apply le_antisymm
    · by_contra h
      have hp := F1_pos (lt_of_not_ge h)
      linarith only [hp, hFzero]
    · exact hX
  have hsum : |A.2 - X.2| + |X.2 - B.2| = B.2 - A.2 := by
    linarith only [hgeo, hbase, hFzero]
  have hAXle : A.2 ≤ X.2 := by
    have h1 := le_abs_self (A.2 - X.2)
    have h2 := neg_le_abs (X.2 - B.2)
    linarith only [hsum, h1, h2]
  have hXBle : X.2 ≤ B.2 := by
    have h1 := neg_le_abs (A.2 - X.2)
    have h2 := le_abs_self (X.2 - B.2)
    linarith only [hsum, h1, h2]
  have habsAX : |A.2 - X.2| = X.2 - A.2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hAXle)]
    ring
  have habsXB : |X.2 - B.2| = B.2 - X.2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hXBle)]
    ring
  have hφlo : alphaStar R 1 ≤ X.2 := by
    have hw := hwrapAX
    rw [habsAX, hs, gammaRad_one, hγA] at hw
    dsimp only [A, qStarMinus, Prod.snd] at hw
    linarith
  have hφhi : X.2 ≤ 2 * Real.pi - alphaStar R 1 := by
    have hw := hwrapXB
    rw [habsXB, hs, gammaRad_one, hγB] at hw
    dsimp only [B, qStarPlus, Prod.snd] at hw
    linarith
  have hdAX :
      dExt A X = t1Star R + (X.2 - alphaStar R 1) := by
    rw [dExt_eq_wrap hwrapAX, habsAX, hFA, hs, F1_one]
    dsimp only [A, qStarMinus, Prod.snd]
    ring
  have hlo : t1Star R ≤ dExt A X := by
    rw [hdAX]
    linarith
  have hhi :
      dExt A X ≤ t1Star R + (2 * Real.pi - 2 * alphaStar R 1) := by
    rw [hdAX]
    linarith
  have hproj : projExt X = unitPt X.2 := by
    change X.1 • unitPt X.2 = unitPt X.2
    rw [hs, one_smul]
  have hangle :
      alphaStar R 1 +
          ((t1Star R + (X.2 - alphaStar R 1)) - t1Star R) = X.2 := by
    ring
  rw [rigidity_path_middle hlo hhi, hdAX, hangle, hproj]

/-- An angular shift of the lift corresponds to a planar rotation. -/
private lemma rigidity_projection_rotate (R a : ℝ) (X : ℝ × ℝ) :
    (R - 1) • projExt X =
      unitPt a * ((R - 1) • projExt (X.1, X.2 - a)) := by
  have hu : unitPt X.2 = unitPt a * unitPt (X.2 - a) := by
    rw [← Lane2.unitPt_add]
    congr 1
    ring
  change (R - 1) • (X.1 • unitPt X.2) =
    unitPt a * ((R - 1) • (X.1 • unitPt (X.2 - a)))
  rw [hu]
  simp only [mul_smul_comm]

/-- Geometric rigidity of the lifted geodesic joining the extremal contact points. -/
private lemma rigidity_horseshoe_of_geodesic {R : ℝ} (hR : 1 < R)
    {K : Set (ℝ × ℝ)} (hconn : IsConnected K)
    (hIn : ∀ X ∈ K, InOtildeOne X) {a : ℝ} {A B : ℝ × ℝ}
    (hA : A ∈ K) (hB : B ∈ K)
    (hAstar : (A.1, A.2 - a) = qStarMinus R 0)
    (hBstar : (B.1, B.2 - a) = qStarPlus R (2 * Real.pi))
    (hgeo : ∀ w ∈ K, dExt A w + dExt w B = dExt A B) :
    (fun X => (R - 1) • projExt X) '' K =
      rotSet a (horseshoeSet R 1) := by
  have hdshift :
      dExt (A.1, A.2 - a) (B.1, B.2 - a) = dExt A B := by
    simpa only [sub_eq_add_neg] using dExt_shift A B (-a)
  have hABexact : dExt A B = 2 * Real.pi - G1 R := by
    calc
      dExt A B = dExt (A.1, A.2 - a) (B.1, B.2 - a) := hdshift.symm
      _ = dExt (qStarMinus R 0) (qStarPlus R (2 * Real.pi)) := by
        rw [hAstar, hBstar]
      _ = 2 * Real.pi - G1 R := rigidity_contact_distance hR
  have hbounds :
      ∀ X ∈ K, dExt A X ∈ Set.Icc 0 (2 * Real.pi - G1 R) := by
    intro X hX
    refine ⟨dExt_nonneg (hIn A hA) (hIn X hX), ?_⟩
    have hlast := dExt_nonneg (hIn X hX) (hIn B hB)
    have hg := hgeo X hX
    linarith
  have hpoint :
      ∀ X ∈ K, (R - 1) • projExt X =
        unitPt a * rigidity_horseshoe_path R (dExt A X) := by
    intro X hX
    have hdAX :
        dExt (qStarMinus R 0) (X.1, X.2 - a) = dExt A X := by
      rw [← hAstar]
      simpa only [sub_eq_add_neg] using dExt_shift A X (-a)
    have hdXB :
        dExt (X.1, X.2 - a) (qStarPlus R (2 * Real.pi)) = dExt X B := by
      rw [← hBstar]
      simpa only [sub_eq_add_neg] using dExt_shift X B (-a)
    have hgshift :
        dExt (qStarMinus R 0) (X.1, X.2 - a) +
            dExt (X.1, X.2 - a) (qStarPlus R (2 * Real.pi)) =
          2 * Real.pi - G1 R := by
      rw [hdAX, hdXB]
      exact (hgeo X hX).trans hABexact
    have hform :=
      rigidity_geodesic_projection hR
        (show InOtildeOne (X.1, X.2 - a) from hIn X hX) hgshift
    rw [hdAX] at hform
    exact (rigidity_projection_rotate R a X).trans
      (congrArg (fun z : ℂ => unitPt a * z) hform)
  have hf : ContinuousOn (fun X : ℝ × ℝ => dExt A X) K :=
    (continuousOn_dExt_snd A (hIn A hA)).mono hIn
  have hfconn : IsConnected ((fun X : ℝ × ℝ => dExt A X) '' K) :=
    hconn.image _ hf
  have hfull :
      Set.Icc 0 (2 * Real.pi - G1 R) ⊆
        (fun X : ℝ × ℝ => dExt A X) '' K := by
    intro l hl
    have h0 : 0 ∈ (fun X : ℝ × ℝ => dExt A X) '' K :=
      ⟨A, hA, dExt_self⟩
    have hD : 2 * Real.pi - G1 R ∈
        (fun X : ℝ × ℝ => dExt A X) '' K :=
      ⟨B, hB, hABexact⟩
    exact hfconn.isPreconnected.ordConnected.out h0 hD hl
  calc
    (fun X => (R - 1) • projExt X) '' K =
        rotSet a
          (rigidity_horseshoe_path R '' Set.Icc 0 (2 * Real.pi - G1 R)) := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨X, hX, rfl⟩
        refine
          ⟨rigidity_horseshoe_path R (dExt A X),
            ⟨dExt A X, hbounds X hX, rfl⟩, ?_⟩
        exact (hpoint X hX).symm
      · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
        obtain ⟨X, hX, hfX⟩ := hfull hl
        refine ⟨X, hX, ?_⟩
        change (R - 1) • projExt X = unitPt a * rigidity_horseshoe_path R l
        change dExt A X = l at hfX
        rw [hpoint X hX, hfX]
    _ = rotSet a (horseshoeSet R 1) := by
      rw [rigidity_path_image hR]

/-- A compact connected covering set outside the inner disk that misses a ray contains, in its lift, two points in covering
    disks at angle distance at least `2π`, and it is at least as long as their distance. If its length is `L_H(R)` and the
    two points are the extremal contact points, then it is the rotated horseshoe. -/
theorem exterior_lift_bound {R : ℝ} (hR : 1 < R) (S : Set ℂ) (hS : IsCompact S) (hSc : IsConnected S)
    (hsub : S ⊆ closedDisk R ∩ omegaExt (R - 1)) (hcov : CoversCircle R 1 S) (hfin : H1 S ≠ ⊤)
    (hmiss : ∃ φ₀ : ℝ, ∀ z ∈ S, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀) :
    ∃ (b' : ℝ) (Pplus Pminus : ℝ × ℝ),
      2 * Real.pi ≤ b' ∧ InDiskExt R 0 Pplus ∧ InDiskExt R b' Pminus ∧
      (R - 1) * dExt Pplus Pminus ≤ H1Real S ∧
      (H1Real S = horseshoeLen R 1 → b' = 2 * Real.pi → Pplus = qStarMinus R 0 →
        Pminus = qStarPlus R (2 * Real.pi) → ∃ φ : ℝ, S = rotSet φ (horseshoeSet R 1)) := by
  have hρ : 0 < R - 1 := by linarith
  rcases hmiss with ⟨φ₀, hφ₀⟩
  obtain ⟨K, hK, hKc, hIn, himage, hsmall⟩ :=
    exists_lift hR hS hSc hsub hfin hφ₀
  have hIn' : ∀ X ∈ K, InOtildeOne X :=
    fun X hX => (hIn X hX).1
  obtain ⟨a, b, hab, _hangles, hinterval⟩ :=
    exists_covered_interval hR hK hKc
      (fun X hX => ⟨(hIn X hX).1, (hIn X hX).2.1⟩)
  have htranslates :
      ∀ θ : ℝ, ∃ k : ℤ, θ + (2 * Real.pi) * (k : ℝ) ∈ Set.Icc a b := by
    intro θ
    have hRpos : 0 < R := lt_trans (by norm_num) hR
    have hQ : R • unitPt θ ∈ circleSet R := by
      change dist (R • unitPt θ) (0 : ℂ) = R
      simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, norm_unitPt,
        mul_one, abs_of_pos hRpos]
    obtain ⟨p, hp, hdist⟩ := hcov (R • unitPt θ) hQ
    have hp' : p ∈ (fun X => (R - 1) • projExt X) '' K := by
      rw [himage]
      exact hp
    rcases hp' with ⟨X, hX, rfl⟩
    obtain ⟨k, hk⟩ :=
      (dist_le_one_iff hR (hIn X hX).1 (hIn X hX).2.1 θ).mp hdist
    refine ⟨k, (hinterval _).mpr ?_⟩
    exact ⟨X, hX, hk⟩
  have hwidth : 2 * Real.pi ≤ b - a :=
    rigidity_interval_width (mul_pos (by norm_num) Real.pi_pos) htranslates
  obtain ⟨A, hA, hAa⟩ := (hinterval a).mp ⟨le_rfl, hab⟩
  obtain ⟨B, hB, hBb⟩ := (hinterval b).mp ⟨hab, le_rfl⟩
  have hAdisk : InDiskExt R a A :=
    inDiskExt_of_abs_le hR (hIn A hA).1 (hIn A hA).2.1 hAa
  have hBdisk : InDiskExt R b B :=
    inDiskExt_of_abs_le hR (hIn B hB).1 (hIn B hB).2.1 hBb
  have hA0 : InDiskExt R 0 (A.1, A.2 - a) := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      rigidity_inDiskExt_translate hAdisk (-a)
  have hBshift : InDiskExt R (b - a) (B.1, B.2 - a) := by
    simpa only [sub_eq_add_neg] using
      rigidity_inDiskExt_translate hBdisk (-a)
  have hdshift :
      dExt (A.1, A.2 - a) (B.1, B.2 - a) = dExt A B := by
    simpa only [sub_eq_add_neg] using dExt_shift A B (-a)
  have hdAB : dExt A B ≤ H1Real S / (R - 1) :=
    rigidity_dExt_le_of_smallCovers hIn' hKc hsmall hA hB
  have hlen :
      (R - 1) * dExt (A.1, A.2 - a) (B.1, B.2 - a) ≤ H1Real S := by
    rw [hdshift]
    have hmul := (le_div_iff₀ hρ).mp hdAB
    nlinarith
  refine ⟨b - a, (A.1, A.2 - a), (B.1, B.2 - a),
    hwidth, hA0, hBshift, hlen, ?_⟩
  intro hEq _hspan hAstar hBstar
  have hABexact : dExt A B = 2 * Real.pi - G1 R := by
    calc
      dExt A B = dExt (A.1, A.2 - a) (B.1, B.2 - a) := hdshift.symm
      _ = dExt (qStarMinus R 0) (qStarPlus R (2 * Real.pi)) := by
        rw [hAstar, hBstar]
      _ = 2 * Real.pi - G1 R := rigidity_contact_distance hR
  have hL : H1Real S / (R - 1) = dExt A B := by
    rw [hEq, hABexact]
    apply (div_eq_iff (ne_of_gt hρ)).mpr
    have hsave := Lane2.horseshoeLen_add_G1 hR
    nlinarith
  have hsmallEq : HasSmallCovers dExt K (dExt A B) := by
    rw [← hL]
    exact hsmall
  have hgeo : ∀ w ∈ K, dExt A w + dExt w B = dExt A B :=
    rigidity_geodesic_of_smallCovers hIn' hKc hsmallEq hA hB
  have hrig :
      (fun X => (R - 1) • projExt X) '' K =
        rotSet a (horseshoeSet R 1) :=
    rigidity_horseshoe_of_geodesic hR hKc hIn' hA hB hAstar hBstar hgeo
  exact ⟨a, himage.symm.trans hrig⟩

end MPSHorseshoe.Cover
end
