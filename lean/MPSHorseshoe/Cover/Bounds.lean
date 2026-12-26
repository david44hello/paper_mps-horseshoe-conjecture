/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Pairing
public import MPSHorseshoe.Cover.Lift
public import MPSHorseshoe.Proofs.MiddleMulti

/-!
# Length bounds for end and middle components (Theorems 5.1, 5.5, Lemma 5.6 for sets)
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs

/-- A set with small covers is compact. -/
theorem isCompact_of_hasSmallCovers {α : Type*} [TopologicalSpace α] {d : α → α → ℝ} {K : Set α} {L : ℝ}
    (h : HasSmallCovers d K L) : IsCompact K := by
  obtain ⟨n, U, w, hU, -, hK, -⟩ := h 1 one_pos
  rw [← hK]
  exact isCompact_iUnion hU

/-- Small covers go along with maps that keep all distances. -/
theorem hasSmallCovers_image_isometry {α : Type*} [TopologicalSpace α] {d : α → α → ℝ} {K : Set α} {L : ℝ}
    {f : α → α} (hf : Continuous f) (hd : ∀ x y, d (f x) (f y) = d x y) (h : HasSmallCovers d K L) :
    HasSmallCovers d (f '' K) L := by
  intro ε hε
  obtain ⟨n, U, w, h1, h2, h3, h4, h5, h6, h7⟩ := h ε hε
  refine ⟨n, fun i => f '' U i, w, fun i => (h1 i).image hf, fun i => (h2 i).image f, ?_, h4, h5, ?_, h7⟩
  · rw [← h3, Set.image_iUnion]
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hd]
    exact h6 i x hx y hy

/-- The angle shift of the cover. -/
def shiftExt (c : ℝ) (X : ℝ × ℝ) : ℝ × ℝ := (X.1, X.2 + c)

/-- The mirror image of the cover. -/
def negExt (X : ℝ × ℝ) : ℝ × ℝ := (X.1, -X.2)

theorem continuous_shiftExt (c : ℝ) : Continuous (shiftExt c) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem continuous_negExt : Continuous negExt := continuous_fst.prodMk continuous_snd.neg

theorem inHalfPlaneExt_shift {θ c : ℝ} {X : ℝ × ℝ} (hX : InHalfPlaneExt θ X) :
    InHalfPlaneExt (θ + c) (shiftExt c X) := by
  have h : X.2 + c - (θ + c) = X.2 - θ := by ring
  refine ⟨hX.1, ?_, ?_⟩
  · simp only [shiftExt, h]
    exact hX.2.1
  · simp only [shiftExt, h]
    exact hX.2.2

theorem inHalfPlaneExt_neg {θ : ℝ} {X : ℝ × ℝ} (hX : InHalfPlaneExt θ X) : InHalfPlaneExt (-θ) (negExt X) := by
  have h : -X.2 - -θ = -(X.2 - θ) := by ring
  refine ⟨hX.1, ?_, ?_⟩
  · simp only [negExt, h, abs_neg]
    exact hX.2.1
  · simp only [negExt, h, Real.cos_neg]
    exact hX.2.2

theorem inDiskExt_neg {R θ : ℝ} {X : ℝ × ℝ} (hX : InDiskExt R θ X) : InDiskExt R (-θ) (negExt X) := by
  have h : -X.2 - -θ = -(X.2 - θ) := by ring
  refine ⟨hX.1, ?_, ?_⟩
  · simp only [negExt, h, abs_neg]
    exact hX.2.1
  · have h1 := hX.2.2
    have e1 : dist (projExt X) (R1Val R • unitPt θ) = dist (projExt X) (projExt (R1Val R, θ)) := rfl
    have e2 : dist (projExt (negExt X)) (R1Val R • unitPt (-θ)) =
        dist (projExt (negExt X)) (projExt (R1Val R, -θ)) := rfl
    rw [e1, dist_projExt] at h1
    rw [e2, dist_projExt]
    simp only [negExt, h, abs_neg]
    exact h1

/-- End component: right attachment `(1, p)`, contact with the covering disk at angle `a ≤ p` on the left and with the
    half-plane at angle `b ≥ p` on the right. -/
theorem end_bound {R a p b L : ℝ} (hR : 1 < R) {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L) (hp : ((1 : ℝ), p) ∈ K)
    (ha : ∃ X ∈ K, InDiskExt R a X) (hb : ∃ X ∈ K, InHalfPlaneExt b X) :
    Lend (p - a) (b - p) R ≤ L := by
  obtain ⟨Pm, hPm, hPmD⟩ := ha
  obtain ⟨Pp, hPp, hPpH⟩ := hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨X, hX, hlen⟩ := exists_tripod_ext hIn hconn hcov hp hPm hPp hε
  have hXO := hIn X hX
  have h1 : dExt (1, 0) (X.1, X.2 + -p) = dExt (1, p) X := by
    have h := dExt_shift (1, p) X (-p)
    simpa using h
  have h2 : distDiskExt R (-(p - a)) (X.1, X.2 + -p) = distDiskExt R a X := by
    have h := distDiskExt_shift R a (-p) X
    rwa [show a + -p = -(p - a) by ring] at h
  have h3 : distHalfPlaneExt (b - p) (X.1, X.2 + -p) = distHalfPlaneExt b X := by
    have h := distHalfPlaneExt_shift b (-p) X
    rwa [show b + -p = b - p by ring] at h
  have h4 : Lend (p - a) (b - p) R ≤
      dExt (1, 0) (X.1, X.2 + -p) + distDiskExt R (-(p - a)) (X.1, X.2 + -p) +
        distHalfPlaneExt (b - p) (X.1, X.2 + -p) :=
    csInf_le (Lend_bddBelow hR _ _) ⟨(X.1, X.2 + -p), hXO, rfl⟩
  rw [h1, h2, h3] at h4
  have h5 := distDiskExt_le_of_mem hR hXO hPmD
  have h6 := distHalfPlaneExt_le_of_mem hXO hPpH
  linarith

/-- The mirror image of `end_bound`: contact with the covering disk on the right. -/
theorem end_bound_mirror {R a p b L : ℝ} (hR : 1 < R) {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L) (hp : ((1 : ℝ), p) ∈ K)
    (ha : ∃ X ∈ K, InHalfPlaneExt a X) (hb : ∃ X ∈ K, InDiskExt R b X) :
    Lend (b - p) (p - a) R ≤ L := by
  obtain ⟨Pm, hPm, hPmH⟩ := ha
  obtain ⟨Pp, hPp, hPpD⟩ := hb
  have h := end_bound (a := -b) (p := -p) (b := -a) (L := L) hR (K := negExt '' K)
    (by rintro _ ⟨X, hX, rfl⟩; exact hIn X hX) (hconn.image _ continuous_negExt.continuousOn)
    (hasSmallCovers_image_isometry continuous_negExt (fun X Y => dExt_neg X Y) hcov) ⟨(1, p), hp, rfl⟩
    ⟨negExt Pp, ⟨Pp, hPp, rfl⟩, inDiskExt_neg hPpD⟩ ⟨negExt Pm, ⟨Pm, hPm, rfl⟩, inHalfPlaneExt_neg hPmH⟩
  rwa [show -p - -b = b - p by ring, show -a - -p = p - a by ring] at h

/-- One attachment: the tripod bound. -/
theorem single_bound {p α β L : ℝ} {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L) (hp : ((1 : ℝ), p) ∈ K)
    (hminus : ∃ X ∈ K, InHalfPlaneExt (p - α) X) (hplus : ∃ X ∈ K, InHalfPlaneExt (p + β) X) :
    Mfunc α β ≤ L := by
  obtain ⟨Pm, hPm, hPmH⟩ := hminus
  obtain ⟨Pp, hPp, hPpH⟩ := hplus
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨X, hX, hlen⟩ := exists_tripod_ext hIn hconn hcov hp hPm hPp hε
  have hXO := hIn X hX
  have h1 : dExt (1, 0) (X.1, X.2 + -p) = dExt (1, p) X := by
    have h := dExt_shift (1, p) X (-p)
    simpa using h
  have h2 : distHalfPlaneExt (-α) (X.1, X.2 + -p) = distHalfPlaneExt (p - α) X := by
    have h := distHalfPlaneExt_shift (p - α) (-p) X
    rwa [show p - α + -p = -α by ring] at h
  have h3 : distHalfPlaneExt β (X.1, X.2 + -p) = distHalfPlaneExt (p + β) X := by
    have h := distHalfPlaneExt_shift (p + β) (-p) X
    rwa [show p + β + -p = β by ring] at h
  have h4 := Mfunc_le_of_witness (u := α) (v := β) (X := (X.1, X.2 + -p)) hXO
  rw [h1, h2, h3] at h4
  have h5 := distHalfPlaneExt_le_of_mem hXO hPmH
  have h6 := distHalfPlaneExt_le_of_mem hXO hPpH
  linarith

/-- Two attachments: one of the pairings 1 and 2 is almost not longer than the set. -/
theorem pairing_bound {p q α β L ε : ℝ} (hpq : p < q) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)}
    (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (hp : ((1 : ℝ), p) ∈ K) (hq : ((1 : ℝ), q) ∈ K)
    (hminus : ∃ X ∈ K, InHalfPlaneExt (p - α) X) (hplus : ∃ X ∈ K, InHalfPlaneExt (q + β) X) (hε : 0 < ε) :
    (∃ Y X, InOtildeOne Y ∧ InOtildeOne X ∧ pairing1Len (q - p) α β Y X ≤ L + ε) ∨
    (∃ U V, InOtildeOne U ∧ InOtildeOne V ∧ pairing2Len (q - p) α β U V ≤ L + ε) := by
  obtain ⟨Pm, hPm, hPmH⟩ := hminus
  obtain ⟨Pp, hPp, hPpH⟩ := hplus
  have hInS : ∀ X ∈ shiftExt (-p) '' K, InOtildeOne X := by
    rintro _ ⟨X, hX, rfl⟩
    exact hIn X hX
  have hcov' : HasSmallCovers dExt (shiftExt (-p) '' K) L :=
    hasSmallCovers_image_isometry (continuous_shiftExt _) (fun X Y => dExt_shift X Y (-p)) hcov
  have h1 := inHalfPlaneExt_shift (c := -p) hPmH
  have h2 := inHalfPlaneExt_shift (c := -p) hPpH
  rw [show p - α + -p = -α by ring] at h1
  rw [show q + β + -p = q - p + β by ring] at h2
  obtain ⟨Y, hY, X, hX, h⟩ := exists_pairing12 (sub_pos.mpr hpq) hα0 hβ0 (isCompact_of_hasSmallCovers hcov') hInS
    (hconn.image _ (continuous_shiftExt _).continuousOn) hcov' ⟨(1, p), hp, by simp [shiftExt]⟩
    ⟨(1, q), hq, by simp [shiftExt, sub_eq_add_neg]⟩ ⟨_, ⟨Pm, hPm, rfl⟩, h1⟩ ⟨_, ⟨Pp, hPp, rfl⟩, h2⟩ hε
  exact h.imp (fun h => ⟨Y, X, hInS Y hY, hInS X hX, h⟩) (fun h => ⟨Y, X, hInS Y hY, hInS X hX, h⟩)

/-- Middle component with attachments `(1, p)` and `(1, q)`, `p ≤ q`, and contacts with the half-planes at the angles
    `p - α` and `q + β`. -/
theorem middle_bound_c064 {p q α β L : ℝ} (hpq : p ≤ q) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (hp : ((1 : ℝ), p) ∈ K) (hq : ((1 : ℝ), q) ∈ K)
    (hminus : ∃ X ∈ K, InHalfPlaneExt (p - α) X) (hplus : ∃ X ∈ K, InHalfPlaneExt (q + β) X) :
    c064 α + c064 β ≤ L - (q - p) := by
  rcases hpq.eq_or_lt with rfl | hlt
  · have h1 := single_bound hIn hconn hcov hp hminus hplus
    have h2 := thm_5_4_single_attach α β hα0 hβ0
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := (thm_5_5_multi_attach (q - p) α β (sub_pos.mpr hlt) hα0 hαpi hβ0 hβpi).2.2 (L + ε)
      (pairing_bound hlt hα0 hβ0 hIn hconn hcov hp hq hminus hplus hε)
    linarith

theorem middle_bound_loose {p q α β L : ℝ} (hpq : p ≤ q) (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi)
    (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X)
    (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (hp : ((1 : ℝ), p) ∈ K) (hq : ((1 : ℝ), q) ∈ K)
    (hminus : ∃ X ∈ K, InHalfPlaneExt (p - α) X) (hplus : ∃ X ∈ K, InHalfPlaneExt (q + β) X) :
    LambdaLoose α + LambdaLoose β ≤ L - (q - p) ∧
    ∀ θs : ℝ, 0 < θs → θs ≤ Real.pi / 2 → θs ≤ max α β → max α β ≤ (22 / 10 : ℝ) →
      etaMid θs ≤ L - (q - p) - LambdaLoose α - LambdaLoose β := by
  obtain ⟨hs1, -, -, hs2, hm⟩ := lem_5_6_lambda_loose α β hα0 hαpi hβ0 hβpi
  rcases hpq.eq_or_lt with rfl | hlt
  · have h1 := single_bound hIn hconn hcov hp hminus hplus
    refine ⟨by linarith, fun θs h0 hpi2 hle1 hle2 => ?_⟩
    have h2 := ((hs2 θs h0 hpi2).2 hle1 hle2).1
    linarith
  · have hall : ∀ ε : ℝ, 0 < ε → _ := fun ε hε => hm (q - p) (L + ε) (sub_pos.mpr hlt)
      (pairing_bound hlt hα0 hβ0 hIn hconn hcov hp hq hminus hplus hε)
    refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, fun θs h0 hpi2 hle1 hle2 => ?_⟩
    · have h1 := (hall ε hε).1
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := (hall ε hε).2 θs h0 hpi2 hle1 hle2
      linarith

end MPSHorseshoe.Cover
end
