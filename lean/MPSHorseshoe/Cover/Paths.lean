/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Pairing
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# The tree of Lemma B.7 as a subset of the given set

`exists_pairing_near_of` holds for every distance function that is at most the path metric at small scale. Here it is used
for the distance "smallest sum of steps of length at most `r` inside `K`". Each of the five distances is then the length of
a chain in `K`. For `r → 0` the chains converge, along an ultrafilter, to five paths in `K`. A shortest such tree has
exactly the length of its five paths together, because the same argument applies to the tree itself.
-/

@[expose] public section

namespace MPSHorseshoe.Cover

open MPSHorseshoe.Planar MPSHorseshoe.Proofs Filter Topology

/-! ## Lengths -/

/-- The length of a set is at most the length of a larger set. -/
theorem H1Ext_mono {A B : Set (ℝ × ℝ)} (h : A ⊆ B) : H1Ext A ≤ H1Ext B := by
  unfold H1Ext
  exact iSup₂_mono fun δ _ => le_iInf fun U => le_iInf fun hU => iInf_le_of_le U (iInf_le_of_le (h.trans hU) le_rfl)

/-- Points of the cover at distance zero are equal. -/
theorem eq_of_dExt_nonpos {X Y : ℝ × ℝ} (hX : InOtildeOne X) (hY : InOtildeOne Y) (h : dExt X Y ≤ 0) : X = Y := by
  have h1 := abs_nonpos_iff.mp ((abs_rad_sub_le_dExt hX hY).trans h)
  have h2 := abs_nonpos_iff.mp ((abs_angle_sub_le_dExt hX hY).trans h)
  exact Prod.ext (by linarith) (by linarith)

/-- Two sets with small covers: the lengths add up. -/
theorem hasSmallCovers_union {α : Type*} [TopologicalSpace α] {d : α → α → ℝ} {A B : Set α} {L₁ L₂ : ℝ}
    (hA : HasSmallCovers d A L₁) (hB : HasSmallCovers d B L₂) : HasSmallCovers d (A ∪ B) (L₁ + L₂) := by
  intro ε hε
  obtain ⟨n, U, w, h1, h2, h3, h4, h5, h6, h7⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨m, V, v, k1, k2, k3, k4, k5, k6, k7⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨n + m, Fin.append U V, Fin.append w v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact k1 i
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact k2 i
  · rw [← h3, ← k3]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact fun hi => Or.inl ⟨i, hi⟩
      · rw [Fin.append_right]; exact fun hi => Or.inr ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd m i, by rw [Fin.append_left]; exact hi⟩
      · exact ⟨Fin.natAdd n i, by rw [Fin.append_right]; exact hi⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h4 i
    · rw [Fin.append_right]; exact k4 i
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact (h5 i).trans (by linarith)
    · rw [Fin.append_right]; exact (k5 i).trans (by linarith)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact h6 i
    · rw [Fin.append_right, Fin.append_right]; exact k6 i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith

/-- A number between `0` and `N h` lies in one of the `N` steps of length `h`. -/
theorem exists_step {h : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∀ N : ℕ, 0 < N → t ≤ N * h → ∃ i : Fin N, (i : ℝ) * h ≤ t ∧ t ≤ ((i : ℝ) + 1) * h := by
  intro N
  induction N with
  | zero => intro h0; exact absurd h0 (lt_irrefl 0)
  | succ N ih =>
      intro _ htN
      by_cases hN : 0 < N ∧ t ≤ N * h
      · obtain ⟨i, hi⟩ := ih hN.1 hN.2
        exact ⟨i.castSucc, by simpa using hi⟩
      · refine ⟨Fin.last N, ?_, by simpa using htN⟩
        rw [Fin.val_last]
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0]; simpa using ht
        · exact (not_le.mp fun hle => hN ⟨h0, hle⟩).le

/-! ## Paths -/

/-- A path in the cover is the image of a map without jumps. -/
theorem _root_.MPSHorseshoe.IsPathExt.exists_continuousOn {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ)
    (hIn : ∀ X ∈ A, InOtildeOne X) : ∃ g : ℝ → ℝ × ℝ, g 0 = P ∧ g ℓ = Q ∧ g '' Set.Icc 0 ℓ = A ∧
      ContinuousOn g (Set.Icc 0 ℓ) ∧ ∀ s ∈ Set.Icc 0 ℓ, ∀ t ∈ Set.Icc 0 ℓ, dExt (g s) (g t) ≤ |s - t| := by
  obtain ⟨-, g, h0, h1, hA, hg⟩ := h
  refine ⟨g, h0, h1, hA, ?_, hg⟩
  have hin : ∀ s ∈ Set.Icc 0 ℓ, InOtildeOne (g s) := fun s hs => hIn _ (hA ▸ ⟨s, hs, rfl⟩)
  have hlip : LipschitzOnWith 1 g (Set.Icc 0 ℓ) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (max_le (abs_rad_sub_le_dExt (hin s hs) (hin t ht)) ?_).trans (hg s hs t ht)
    rw [abs_sub_comm]
    exact abs_angle_sub_le_dExt (hin s hs) (hin t ht)
  exact hlip.continuousOn

theorem _root_.MPSHorseshoe.IsPathExt.isCompact {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ)
    (hIn : ∀ X ∈ A, InOtildeOne X) : IsCompact A := by
  obtain ⟨g, -, -, hA, hc, -⟩ := h.exists_continuousOn hIn
  exact hA ▸ isCompact_Icc.image_of_continuousOn hc

theorem _root_.MPSHorseshoe.IsPathExt.isConnected {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ)
    (hIn : ∀ X ∈ A, InOtildeOne X) : IsConnected A := by
  obtain ⟨g, -, -, hA, hc, -⟩ := h.exists_continuousOn hIn
  exact hA ▸ (isConnected_Icc h.1).image g hc

theorem _root_.MPSHorseshoe.IsPathExt.left_mem {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ) : P ∈ A := by
  obtain ⟨h0, g, hg0, -, hA, -⟩ := h
  exact hA ▸ ⟨0, ⟨le_rfl, h0⟩, hg0⟩

theorem _root_.MPSHorseshoe.IsPathExt.right_mem {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ) : Q ∈ A := by
  obtain ⟨h0, g, -, hg1, hA, -⟩ := h
  exact hA ▸ ⟨ℓ, ⟨h0, le_rfl⟩, hg1⟩

/-- A path of length at most `ℓ` has small covers for `ℓ`. -/
theorem _root_.MPSHorseshoe.IsPathExt.hasSmallCovers {A : Set (ℝ × ℝ)} {P Q : ℝ × ℝ} {ℓ : ℝ} (h : IsPathExt A P Q ℓ)
    (hIn : ∀ X ∈ A, InOtildeOne X) : HasSmallCovers dExt A ℓ := by
  have hℓ := h.1
  obtain ⟨g, -, -, hA, hc, hg⟩ := h.exists_continuousOn hIn
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ℓ / ε)
  have hN0' : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hℓ hε.le) hN
  have hN0 : 0 < N := by exact_mod_cast hN0'
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ℓ / N := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := hη ▸ div_nonneg hℓ hN0'.le
  have hNη : N * η = ℓ := by rw [hη]; field_simp
  have hηε : η ≤ ε := by
    rw [hη, div_le_iff₀ hN0']
    rw [div_lt_iff₀ hε] at hN
    linarith
  have hsub : ∀ i : Fin N, Set.Icc ((i : ℝ) * η) (((i : ℝ) + 1) * η) ⊆ Set.Icc 0 ℓ := by
    intro i t ht
    have h1 : ((i : ℝ) + 1) ≤ N := by exact_mod_cast i.isLt
    have h2 := mul_le_mul_of_nonneg_right h1 hη0
    have h3 : 0 ≤ (i : ℝ) * η := by positivity
    exact ⟨h3.trans ht.1, ht.2.trans (h2.trans hNη.le)⟩
  refine ⟨N, fun i => g '' Set.Icc ((i : ℝ) * η) (((i : ℝ) + 1) * η), fun _ => η, ?_, ?_, ?_, fun _ => hη0, fun _ => hηε,
    ?_, ?_⟩
  · exact fun i => isCompact_Icc.image_of_continuousOn (hc.mono (hsub i))
  · exact fun i => (Set.nonempty_Icc.mpr (by nlinarith)).image g
  · rw [← hA, ← Set.image_iUnion]
    congr 1
    ext t
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => hsub i hi, fun ht => ?_⟩
    exact exists_step ht.1 N hN0 (by rw [hNη]; exact ht.2)
  · rintro i _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    refine (hg s (hsub i hs) t (hsub i ht)).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [hs.1, ht.2]
    · linarith [hs.2, ht.1]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNη]
    linarith

/-! ## Chains with small steps -/

/-- `f` runs in `K` from `x` to `y` in time `S`, with speed at most one up to jumps of size `r`. -/
structure NearPath (K : Set (ℝ × ℝ)) (r : ℝ) (x y : ℝ × ℝ) (S : ℝ) (f : ℝ → ℝ × ℝ) : Prop where
  nonneg : 0 ≤ S
  left_mem : x ∈ K
  mem : ∀ t, f t ∈ K
  start : ∀ u, 0 ≤ u → dExt x (f u) ≤ u
  step : ∀ s t, 0 ≤ s → s ≤ t → dExt (f s) (f t) ≤ t - s + r
  stop : ∀ t, S ≤ t → f t = y

theorem NearPath.right_mem {K : Set (ℝ × ℝ)} {r S : ℝ} {x y : ℝ × ℝ} {f : ℝ → ℝ × ℝ} (h : NearPath K r x y S f) :
    y ∈ K := h.stop S le_rfl ▸ h.mem S

/-- The constant chain. -/
theorem nearPath_const {K : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 ≤ r) {y : ℝ × ℝ} (hy : y ∈ K) :
    NearPath K r y y 0 fun _ => y where
  nonneg := le_rfl
  left_mem := hy
  mem := fun _ => hy
  start := fun u hu => by rw [dExt_self]; exact hu
  step := fun s t _ hst => by rw [dExt_self]; linarith
  stop := fun _ _ => rfl

/-- One more step at the beginning of a chain. -/
theorem NearPath.cons {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r c S : ℝ} {x z y : ℝ × ℝ} {f : ℝ → ℝ × ℝ}
    (h : NearPath K r z y S f) (hx : x ∈ K) (hc : 0 ≤ c) (hcr : c ≤ r) (hxz : dExt x z ≤ c) :
    NearPath K r x y (c + S) fun t => if t < c then x else f (t - c) := by
  have hstart : ∀ u, 0 ≤ u → dExt x (if u < c then x else f (u - c)) ≤ u := by
    intro u hu
    split_ifs with huc
    · rw [dExt_self]; exact hu
    · have h1 := h.start (u - c) (by linarith)
      have h2 := dExt_triangle (hIn x hx) (hIn z h.left_mem) (hIn _ (h.mem (u - c)))
      linarith
  refine ⟨add_nonneg hc h.nonneg, hx, fun t => ?_, hstart, fun s t hs hst => ?_, fun t ht => ?_⟩
  · split_ifs
    · exact hx
    · exact h.mem _
  · by_cases hsc : s < c
    · have h1 := hstart t (hs.trans hst)
      simp only [hsc, ite_true]
      linarith
    · have htc : ¬ t < c := by linarith
      simp only [hsc, htc, ite_false]
      have h1 := h.step (s - c) (t - c) (by linarith) (by linarith)
      linarith
  · have htc : ¬ t < c := by linarith [h.nonneg]
    simp only [htc, ite_false]
    exact h.stop _ (by linarith)

open Classical in
/-- The cost of a step: its length for a step in `K` of length at most `r`, and `B` for every other step. -/
noncomputable def stepCost (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) : NNReal :=
  if x = y then 0 else if x ∈ K ∧ y ∈ K ∧ dExt x y ≤ r then (dExt x y).toNNReal else B.toNNReal

theorem stepCost_self (K : Set (ℝ × ℝ)) (r B : ℝ) (x : ℝ × ℝ) : stepCost K r B x x = 0 := by simp [stepCost]

theorem stepCost_symm (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) : stepCost K r B x y = stepCost K r B y x := by
  by_cases hxy : x = y
  · rw [hxy]
  · unfold stepCost
    rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), dExt_symm x y]
    by_cases h : x ∈ K ∧ y ∈ K ∧ dExt y x ≤ r
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2⟩]

/-- The smallest cost of a chain. -/
noncomputable def chainDist (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (PseudoMetricSpace.ofPreNNDist (stepCost K r B) (stepCost_self K r B) (stepCost_symm K r B)).dist x y

theorem chainDist_self (K : Set (ℝ × ℝ)) (r B : ℝ) (x : ℝ × ℝ) : chainDist K r B x x = 0 :=
  (PseudoMetricSpace.ofPreNNDist (stepCost K r B) (stepCost_self K r B) (stepCost_symm K r B)).dist_self x

theorem chainDist_symm (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) : chainDist K r B x y = chainDist K r B y x :=
  (PseudoMetricSpace.ofPreNNDist (stepCost K r B) (stepCost_self K r B) (stepCost_symm K r B)).dist_comm x y

theorem chainDist_triangle (K : Set (ℝ × ℝ)) (r B : ℝ) (x y z : ℝ × ℝ) :
    chainDist K r B x z ≤ chainDist K r B x y + chainDist K r B y z :=
  (PseudoMetricSpace.ofPreNNDist (stepCost K r B) (stepCost_self K r B) (stepCost_symm K r B)).dist_triangle x y z

theorem chainDist_eq (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) :
    chainDist K r B x y = ((⨅ l : List (ℝ × ℝ), ((x :: l).zipWith (stepCost K r B) (l ++ [y])).sum : NNReal) : ℝ) := rfl

theorem chainDist_nonneg (K : Set (ℝ × ℝ)) (r B : ℝ) (x y : ℝ × ℝ) : 0 ≤ chainDist K r B x y := by
  rw [chainDist_eq]
  exact NNReal.coe_nonneg _

/-- At scale `r` the chain distance is at most the path metric. -/
theorem chainDist_le {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r B : ℝ} {x y : ℝ × ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (h : dExt x y ≤ r) : chainDist K r B x y ≤ dExt x y := by
  have h0 := dExt_nonneg (hIn x hx) (hIn y hy)
  have h1 : chainDist K r B x y ≤ (stepCost K r B x y : ℝ) :=
    PseudoMetricSpace.dist_ofPreNNDist_le (stepCost K r B) (stepCost_self K r B) (stepCost_symm K r B) x y
  refine h1.trans ?_
  unfold stepCost
  split_ifs with h2 h3
  · simpa using h0
  · rw [Real.coe_toNNReal _ h0]
  · exact absurd ⟨hx, hy, h⟩ h3

/-- A step that costs less than `B` stays in `K` and has length at most `r`. -/
theorem stepCost_spec {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r B : ℝ} (hr : 0 ≤ r) {x y : ℝ × ℝ} (hx : x ∈ K)
    (h : (stepCost K r B x y : ℝ) < B) :
    y ∈ K ∧ dExt x y ≤ stepCost K r B x y ∧ (stepCost K r B x y : ℝ) ≤ r := by
  unfold stepCost at h ⊢
  split_ifs at h ⊢ with h2 h3
  · subst h2
    exact ⟨hx, by rw [dExt_self]; simp, by simpa using hr⟩
  · rw [Real.coe_toNNReal _ (dExt_nonneg (hIn x hx) (hIn y h3.2.1))]
    exact ⟨h3.2.1, le_rfl, h3.2.2⟩
  · exact absurd (Real.le_coe_toNNReal B) (not_le.mpr h)

/-- A chain that costs less than `B` is a path in `K` up to jumps of size `r`. -/
theorem exists_nearPath_of_chain {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r B : ℝ} (hr : 0 ≤ r) {y : ℝ × ℝ} :
    ∀ (l : List (ℝ × ℝ)) (x : ℝ × ℝ), x ∈ K →
      ((((x :: l).zipWith (stepCost K r B) (l ++ [y])).sum : NNReal) : ℝ) < B →
      ∃ f, NearPath K r x y (((x :: l).zipWith (stepCost K r B) (l ++ [y])).sum : NNReal) f := by
  intro l
  induction l with
  | nil =>
      intro x hx h
      have hs : ((x :: []).zipWith (stepCost K r B) ([] ++ [y])).sum = stepCost K r B x y := by simp
      rw [hs] at h ⊢
      obtain ⟨hy, h1, h2⟩ := stepCost_spec hIn hr hx h
      have h3 := (nearPath_const hr hy).cons hIn hx (NNReal.coe_nonneg _) h2 h1
      rw [add_zero] at h3
      exact ⟨_, h3⟩
  | cons z l ih =>
      intro x hx h
      have hs : ((x :: z :: l).zipWith (stepCost K r B) ((z :: l) ++ [y])).sum =
          stepCost K r B x z + ((z :: l).zipWith (stepCost K r B) (l ++ [y])).sum := by simp
      rw [hs, NNReal.coe_add] at h ⊢
      obtain ⟨hz, h1, h2⟩ := stepCost_spec hIn hr hx
        (lt_of_le_of_lt (le_add_of_nonneg_right (NNReal.coe_nonneg _)) h)
      obtain ⟨f, hf⟩ := ih z hz (lt_of_le_of_lt (le_add_of_nonneg_left (NNReal.coe_nonneg _)) h)
      exact ⟨_, hf.cons hIn hx (NNReal.coe_nonneg _) h2 h1⟩

/-- The chain distance is reached up to a small error by a path in `K` with small jumps. -/
theorem exists_nearPath_of_chainDist {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r B T : ℝ} (hr : 0 ≤ r)
    {x y : ℝ × ℝ} (hx : x ∈ K) (h : chainDist K r B x y < T) (hT : T ≤ B) :
    ∃ S f, NearPath K r x y S f ∧ S < T := by
  have hT0 : 0 ≤ T := (chainDist_nonneg K r B x y).trans h.le
  rw [chainDist_eq] at h
  have h1 : (⨅ l : List (ℝ × ℝ), ((x :: l).zipWith (stepCost K r B) (l ++ [y])).sum : NNReal) < ⟨T, hT0⟩ :=
    NNReal.coe_lt_coe.mp h
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt h1
  have hl' : (((x :: l).zipWith (stepCost K r B) (l ++ [y])).sum : ℝ) < T := NNReal.coe_lt_coe.mpr hl
  obtain ⟨f, hf⟩ := exists_nearPath_of_chain hIn hr l x hx (hl'.trans_le hT)
  exact ⟨_, f, hf, hl'⟩

/-! ## Limits along an ultrafilter -/

/-- A sequence in a compact set converges along every ultrafilter. -/
theorem exists_tendsto_ultrafilter {X : Type*} [TopologicalSpace X] (F : Ultrafilter ℕ) {K : Set X} (hK : IsCompact K)
    {u : ℕ → X} (h : ∀ᶠ n in (F : Filter ℕ), u n ∈ K) : ∃ x ∈ K, Tendsto u F (𝓝 x) :=
  hK.ultrafilter_le_nhds (F.map u) (le_principal_iff.mpr h)

theorem tendsto_dExt {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {F : Filter ℕ} {u v : ℕ → ℝ × ℝ} {u₀ v₀ : ℝ × ℝ}
    (hu : Tendsto u F (𝓝 u₀)) (hv : Tendsto v F (𝓝 v₀)) (huK : ∀ᶠ n in F, u n ∈ K) (hvK : ∀ᶠ n in F, v n ∈ K)
    (hu₀ : u₀ ∈ K) (hv₀ : v₀ ∈ K) : Tendsto (fun n => dExt (u n) (v n)) F (𝓝 (dExt u₀ v₀)) := by
  have h := continuousOn_dExt (u₀, v₀) ⟨hIn _ hu₀, hIn _ hv₀⟩
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu.prodMk_nhds hv, huK.mp (hvK.mono fun n h1 h2 => ⟨hIn _ h2, hIn _ h1⟩)⟩)

/-- Paths with jumps of size `r → 0` converge to a path without jumps. -/
theorem NearPath.limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (F : Ultrafilter ℕ)
    {r S : ℕ → ℝ} {x y : ℕ → ℝ × ℝ} {f : ℕ → ℝ → ℝ × ℝ} {S₀ : ℝ} {x₀ y₀ : ℝ × ℝ}
    (h : ∀ᶠ n in (F : Filter ℕ), NearPath K (r n) (x n) (y n) (S n) (f n)) (hr : Tendsto r F (𝓝 0))
    (hS : Tendsto S F (𝓝 S₀)) (hx : Tendsto x F (𝓝 x₀)) (hy : Tendsto y F (𝓝 y₀)) (hx₀ : x₀ ∈ K) (hy₀ : y₀ ∈ K) :
    ∃ g, NearPath K 0 x₀ y₀ S₀ g := by
  have hlim : ∀ t, ∃ z ∈ K, Tendsto (fun n => f n t) F (𝓝 z) := fun t =>
    exists_tendsto_ultrafilter F hK (h.mono fun n hn => hn.mem t)
  choose g hgK hg using hlim
  have hfK : ∀ t, ∀ᶠ n in (F : Filter ℕ), f n t ∈ K := fun t => h.mono fun n hn => hn.mem t
  have hS₀ : 0 ≤ S₀ := ge_of_tendsto hS (h.mono fun n hn => hn.nonneg)
  refine ⟨g, hS₀, hx₀, hgK, fun u hu => ?_, fun s t hs hst => ?_, fun t ht => ?_⟩
  · exact le_of_tendsto (tendsto_dExt hIn hx (hg u) (h.mono fun n hn => hn.left_mem) (hfK u) hx₀ (hgK u))
      (h.mono fun n hn => hn.start u hu)
  · exact le_of_tendsto_of_tendsto (tendsto_dExt hIn (hg s) (hg t) (hfK s) (hfK t) (hgK s) (hgK t))
      (tendsto_const_nhds.add hr) (h.mono fun n hn => hn.step s t hs hst)
  · refine eq_of_dExt_nonpos (hIn _ (hgK t)) (hIn _ hy₀) ?_
    have h1 : Tendsto (fun n => max t (S n) - t + r n) F (𝓝 (max t S₀ - t + 0)) :=
      ((tendsto_const_nhds.max hS).sub tendsto_const_nhds).add hr
    rw [max_eq_left ht, sub_self, add_zero] at h1
    refine le_of_tendsto_of_tendsto (tendsto_dExt hIn (hg t) hy (hfK t) (h.mono fun n hn => hn.right_mem) (hgK t) hy₀) h1
      (h.mono fun n hn => ?_)
    have h2 := hn.step t (max t (S n)) (hS₀.trans ht) (le_max_left _ _)
    rwa [hn.stop _ (le_max_right _ _)] at h2

/-- Five paths in `K` with jumps of size `r`, from `a` and `b` to a point `Y`, from `Y` to a point `X`, and from `c` and `d` to
    `X`, together not longer than `T`. -/
def Legs (K : Set (ℝ × ℝ)) (r : ℝ) (a b c d : ℝ × ℝ) (T : ℝ) : Prop :=
  ∃ (Y X : ℝ × ℝ) (S : Fin 5 → ℝ) (f : Fin 5 → ℝ → ℝ × ℝ),
    NearPath K r a Y (S 0) (f 0) ∧ NearPath K r b Y (S 1) (f 1) ∧ NearPath K r Y X (S 2) (f 2) ∧
    NearPath K r c X (S 3) (f 3) ∧ NearPath K r d X (S 4) (f 4) ∧ S 0 + S 1 + S 2 + S 3 + S 4 ≤ T

theorem Legs.nonneg {K : Set (ℝ × ℝ)} {r : ℝ} {a b c d : ℝ × ℝ} {T : ℝ} (h : Legs K r a b c d T) : 0 ≤ T := by
  obtain ⟨Y, X, S, f, h0, h1, h2, h3, h4, hT⟩ := h
  linarith [h0.nonneg, h1.nonneg, h2.nonneg, h3.nonneg, h4.nonneg]

theorem Legs.mono {K K' : Set (ℝ × ℝ)} (hK : K ⊆ K') {r : ℝ} {a b c d : ℝ × ℝ} {T : ℝ} (h : Legs K r a b c d T) :
    Legs K' r a b c d T := by
  have hn : ∀ {x y : ℝ × ℝ} {S : ℝ} {f : ℝ → ℝ × ℝ}, NearPath K r x y S f → NearPath K' r x y S f := fun h =>
    ⟨h.nonneg, hK h.left_mem, fun t => hK (h.mem t), h.start, h.step, h.stop⟩
  obtain ⟨Y, X, S, f, h0, h1, h2, h3, h4, hT⟩ := h
  exact ⟨Y, X, S, f, hn h0, hn h1, hn h2, hn h3, hn h4, hT⟩

theorem Legs.limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (F : Ultrafilter ℕ)
    {r T : ℕ → ℝ} {a b c d : ℕ → ℝ × ℝ} {T₀ : ℝ} {a₀ b₀ c₀ d₀ : ℝ × ℝ}
    (h : ∀ᶠ n in (F : Filter ℕ), Legs K (r n) (a n) (b n) (c n) (d n) (T n)) (hr : Tendsto r F (𝓝 0))
    (hT : Tendsto T F (𝓝 T₀)) (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀)) (hc : Tendsto c F (𝓝 c₀))
    (hd : Tendsto d F (𝓝 d₀)) (ha₀ : a₀ ∈ K) (hb₀ : b₀ ∈ K) (hc₀ : c₀ ∈ K) (hd₀ : d₀ ∈ K) :
    Legs K 0 a₀ b₀ c₀ d₀ T₀ := by
  have hex : ∀ n, ∃ (Y X : ℝ × ℝ) (S : Fin 5 → ℝ) (f : Fin 5 → ℝ → ℝ × ℝ), Legs K (r n) (a n) (b n) (c n) (d n) (T n) →
      NearPath K (r n) (a n) Y (S 0) (f 0) ∧ NearPath K (r n) (b n) Y (S 1) (f 1) ∧ NearPath K (r n) Y X (S 2) (f 2) ∧
      NearPath K (r n) (c n) X (S 3) (f 3) ∧ NearPath K (r n) (d n) X (S 4) (f 4) ∧
      S 0 + S 1 + S 2 + S 3 + S 4 ≤ T n := by
    intro n
    by_cases hn : Legs K (r n) (a n) (b n) (c n) (d n) (T n)
    · obtain ⟨Y, X, S, f, hf⟩ := hn
      exact ⟨Y, X, S, f, fun _ => hf⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hn⟩
  choose Y X S f hf using hex
  have h' := h.mono fun n hn => hf n hn
  have hSb : ∀ i, ∀ᶠ n in (F : Filter ℕ), S n i ∈ Set.Icc 0 (T₀ + 1) := by
    intro i
    filter_upwards [h', hT.eventually_le_const (lt_add_one T₀)] with n hn hTn
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hn
    have k0 := h0.nonneg
    have k1 := h1.nonneg
    have k2 := h2.nonneg
    have k3 := h3.nonneg
    have k4 := h4.nonneg
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  choose S₀ hS₀ hS using fun i => exists_tendsto_ultrafilter F isCompact_Icc (hSb i)
  obtain ⟨Y₀, hY₀, hY⟩ := exists_tendsto_ultrafilter F hK (h'.mono fun n hn => hn.1.right_mem)
  obtain ⟨X₀, hX₀, hX⟩ := exists_tendsto_ultrafilter F hK (h'.mono fun n hn => hn.2.2.1.right_mem)
  obtain ⟨g0, hg0⟩ := NearPath.limit hK hIn F (h'.mono fun n hn => hn.1) hr (hS 0) ha hY ha₀ hY₀
  obtain ⟨g1, hg1⟩ := NearPath.limit hK hIn F (h'.mono fun n hn => hn.2.1) hr (hS 1) hb hY hb₀ hY₀
  obtain ⟨g2, hg2⟩ := NearPath.limit hK hIn F (h'.mono fun n hn => hn.2.2.1) hr (hS 2) hY hX hY₀ hX₀
  obtain ⟨g3, hg3⟩ := NearPath.limit hK hIn F (h'.mono fun n hn => hn.2.2.2.1) hr (hS 3) hc hX hc₀ hX₀
  obtain ⟨g4, hg4⟩ := NearPath.limit hK hIn F (h'.mono fun n hn => hn.2.2.2.2.1) hr (hS 4) hd hX hd₀ hX₀
  exact ⟨Y₀, X₀, S₀, ![g0, g1, g2, g3, g4], hg0, hg1, hg2, hg3, hg4,
    le_of_tendsto_of_tendsto ((((hS 0).add (hS 1)).add (hS 2)).add (hS 3) |>.add (hS 4)) hT
      (h'.mono fun n hn => hn.2.2.2.2.2)⟩

/-- Trees with contacts closer and closer to the two half-planes converge to a tree with contacts in the half-planes. -/
theorem exists_legs_limit {Δ α β : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) {r T : ℕ → ℝ} {T₀ : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 T₀))
    (h : ∀ n, ∃ Pm ∈ K, ∃ Pp ∈ K, distHalfPlaneExt (-α) Pm ≤ r n ∧ distHalfPlaneExt (Δ + β) Pp ≤ r n ∧
      (Legs K (r n) (1, 0) Pm (1, Δ) Pp (T n) ∨ Legs K (r n) (1, 0) (1, Δ) Pm Pp (T n))) :
    ∃ Pm ∈ K, ∃ Pp ∈ K, InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
      (Legs K 0 (1, 0) Pm (1, Δ) Pp T₀ ∨ Legs K 0 (1, 0) (1, Δ) Pm Pp T₀) := by
  choose Pm hPm Pp hPp hm hp hL using h
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Qm, hQm, hQmt⟩ := exists_tendsto_ultrafilter F hK (Eventually.of_forall hPm)
  obtain ⟨Qp, hQp, hQpt⟩ := exists_tendsto_ultrafilter F hK (Eventually.of_forall hPp)
  have hcontact : ∀ {θ : ℝ} {P : ℕ → ℝ × ℝ} {Q : ℝ × ℝ}, (∀ n, P n ∈ K) → Q ∈ K → Tendsto P F (𝓝 Q) →
      (∀ n, distHalfPlaneExt θ (P n) ≤ r n) → InHalfPlaneExt θ Q := by
    intro θ P Q hP hQ hPQ hle
    refine inHalfPlaneExt_of_dist_le_zero (hIn Q hQ) ?_
    have h2 : Tendsto (fun n => distHalfPlaneExt θ (P n)) F (𝓝 (distHalfPlaneExt θ Q)) :=
      (continuousOn_distHalfPlaneExt θ Q (hIn Q hQ)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hPQ, Eventually.of_forall fun n => hIn _ (hP n)⟩)
    exact le_of_tendsto_of_tendsto h2 (hr.mono_left hF) (Eventually.of_forall hle)
  refine ⟨Qm, hQm, Qp, hQp, hcontact hPm hQm hQmt hm, hcontact hPp hQp hQpt hp, ?_⟩
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (F : Filter ℕ)) hL) with h | h
  · exact Or.inl (Legs.limit hK hIn F h (hr.mono_left hF) (hT.mono_left hF) tendsto_const_nhds hQmt tendsto_const_nhds
      hQpt h1 hQm hd hQp)
  · exact Or.inr (Legs.limit hK hIn F h (hr.mono_left hF) (hT.mono_left hF) tendsto_const_nhds tendsto_const_nhds hQmt
      hQpt h1 hd hQm hQp)

/-! ## The tree -/

/-- Five chain distances give five paths with small jumps. -/
theorem legs_of_chainDist {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {r B M : ℝ} (hr : 0 < r)
    {a b c d Y X : ℝ × ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) (hY : Y ∈ K) (hB : M + r ≤ B)
    (h : chainDist K r B a Y + chainDist K r B b Y + chainDist K r B Y X + chainDist K r B c X + chainDist K r B d X ≤ M) :
    Legs K r a b c d (M + 5 * r) := by
  have k0 := chainDist_nonneg K r B a Y
  have k1 := chainDist_nonneg K r B b Y
  have k2 := chainDist_nonneg K r B Y X
  have k3 := chainDist_nonneg K r B c X
  have k4 := chainDist_nonneg K r B d X
  obtain ⟨S0, f0, h0, l0⟩ := exists_nearPath_of_chainDist (B := B) (y := Y) hIn hr.le ha (lt_add_of_pos_right _ hr) (by linarith)
  obtain ⟨S1, f1, h1, l1⟩ := exists_nearPath_of_chainDist (B := B) (y := Y) hIn hr.le hb (lt_add_of_pos_right _ hr) (by linarith)
  obtain ⟨S2, f2, h2, l2⟩ := exists_nearPath_of_chainDist (B := B) (y := X) hIn hr.le hY (lt_add_of_pos_right _ hr) (by linarith)
  obtain ⟨S3, f3, h3, l3⟩ := exists_nearPath_of_chainDist (B := B) (y := X) hIn hr.le hc (lt_add_of_pos_right _ hr) (by linarith)
  obtain ⟨S4, f4, h4, l4⟩ := exists_nearPath_of_chainDist (B := B) (y := X) hIn hr.le hd (lt_add_of_pos_right _ hr) (by linarith)
  refine ⟨Y, X, ![S0, S1, S2, S3, S4], ![f0, f1, f2, f3, f4], h0, h1, h2, h3, h4, ?_⟩
  change S0 + S1 + S2 + S3 + S4 ≤ M + 5 * r
  linarith

/-- Five paths in `K` of type Pairing 1 or Pairing 2 with contacts in the half-planes, together not longer than `K`. -/
theorem exists_legs {Δ α β L : ℝ} (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hcov : HasSmallCovers dExt K L)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) (hminus : ∃ P ∈ K, InHalfPlaneExt (-α) P)
    (hplus : ∃ P ∈ K, InHalfPlaneExt (Δ + β) P) :
    ∃ Pm ∈ K, ∃ Pp ∈ K, InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
      (Legs K 0 (1, 0) Pm (1, Δ) Pp L ∨ Legs K 0 (1, 0) (1, Δ) Pm Pp L) := by
  have hr0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hT : Tendsto (fun n : ℕ => L + 6 * (1 / ((n : ℝ) + 1))) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add (hr0.const_mul 6)
  refine exists_legs_limit hK hIn h1 hd hr0 hT fun n => ?_
  obtain ⟨r, hrn⟩ : ∃ r : ℝ, r = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrn]; positivity
  rw [← hrn]
  let d := chainDist K r (L + 2 * r)
  have hsymm : ∀ X Y, d X Y = d Y X := chainDist_symm K r (L + 2 * r)
  obtain ⟨Pm, hPm, Pp, hPp, Y, hY, X, hX, hm, hp, h⟩ :=
    exists_pairing_near_of (d := d) hΔ hα0 hβ0 hK hIn hconn hcov h1 hd hminus hplus hr (chainDist_self K r _) hsymm
      (fun x _ y _ z _ => chainDist_triangle K r _ x y z) hr fun x hx y hy hxy => chainDist_le hIn hx hy hxy
  refine ⟨Pm, hPm, Pp, hPp, hm, hp, ?_⟩
  rw [show L + 6 * r = L + r + 5 * r by ring]
  rcases h with h | h
  · left
    refine legs_of_chainDist hIn (B := L + 2 * r) (Y := Y) (X := X) hr h1 hPm hd hPp hY (by linarith) ?_
    rw [hsymm Y Pm, hsymm X Pp] at h
    exact h
  · right
    refine legs_of_chainDist hIn (B := L + 2 * r) (Y := Y) (X := X) hr h1 hd hPm hPp hY (by linarith) ?_
    rw [hsymm X Pm, hsymm X Pp] at h
    exact h

/-- A path without jumps. -/
theorem NearPath.isPathExt {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {x y : ℝ × ℝ} {S : ℝ} {f : ℝ → ℝ × ℝ}
    (h : NearPath K 0 x y S f) : IsPathExt (f '' Set.Icc 0 S) x y S := by
  refine ⟨h.nonneg, f, ?_, h.stop S le_rfl, rfl, fun s hs t ht => ?_⟩
  · exact (eq_of_dExt_nonpos (hIn _ h.left_mem) (hIn _ (h.mem 0)) (h.start 0 le_rfl)).symm
  · rcases le_total s t with hst | hst
    · have h1 := h.step s t hs.1 hst
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have h1 := h.step t s ht.1 hst
      rw [dExt_symm, abs_of_nonneg (by linarith)]
      linarith

/-- Small covers bound the length in the path metric. -/
theorem H1Ext_le_of_hasSmallCovers {K : Set (ℝ × ℝ)} {L : ℝ} (h : HasSmallCovers dExt K L) :
    H1Ext K ≤ ENNReal.ofReal L := by
  unfold H1Ext
  refine iSup₂_le fun δ hδ => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨η, hη0, hηδ, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ δ ∧ η ≤ ε := by
    by_cases hδt : δ = ⊤
    · exact ⟨ε, by exact_mod_cast hε, by rw [hδt]; exact le_top, le_rfl⟩
    · refine ⟨min δ.toReal ε, lt_min (ENNReal.toReal_pos hδ.ne' hδt) (by exact_mod_cast hε), ?_, min_le_right _ _⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ENNReal.ofReal_toReal hδt).le
  obtain ⟨n, U, w, -, -, hU, hw, hwη, hdiam, hsum⟩ := h η hη0
  let V : ℕ → Set (ℝ × ℝ) := fun i => if hi : i < n then U ⟨i, hi⟩ else ∅
  have hVd : ∀ i, diamExt (V i) ≤ if hi : i < n then ENNReal.ofReal (w ⟨i, hi⟩) else 0 := by
    intro i
    by_cases hi : i < n
    · simp only [V, hi, dite_true]
      exact iSup₂_le fun X hX => iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal (hdiam _ X hX Y hY)
    · simp [V, hi, diamExt]
  have hcov : K ⊆ ⋃ i, V i := by
    rw [← hU]
    refine Set.iUnion_subset fun i X hX => Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [V, i.isLt, dite_true]
    exact hX
  have hsmall : ∀ i, diamExt (V i) ≤ δ := by
    intro i
    refine (hVd i).trans ?_
    split_ifs with hi
    · exact (ENNReal.ofReal_le_ofReal (hwη _)).trans hηδ
    · exact zero_le
  have hinf : (⨅ (U : ℕ → Set (ℝ × ℝ)) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, diamExt (U n) ≤ δ), ∑' n, diamExt (U n)) ≤
      ∑' i, diamExt (V i) := iInf_le_of_le V (iInf_le_of_le hcov (iInf_le_of_le hsmall le_rfl))
  refine hinf.trans ?_
  calc ∑' i, diamExt (V i) ≤ ∑' i, (if hi : i < n then ENNReal.ofReal (w ⟨i, hi⟩) else 0) := ENNReal.tsum_le_tsum hVd
    _ = ∑ i ∈ Finset.range n, (if hi : i < n then ENNReal.ofReal (w ⟨i, hi⟩) else 0) :=
        tsum_eq_sum fun i hi => by simp [Finset.mem_range.not.mp hi]
    _ = ∑ i : Fin n, ENNReal.ofReal (w i) := by
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp
    _ = ENNReal.ofReal (∑ i, w i) := (ENNReal.ofReal_sum_of_nonneg fun i _ => hw i).symm
    _ ≤ ENNReal.ofReal (L + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal L + ε := by
        refine ENNReal.ofReal_add_le.trans ?_
        rw [ENNReal.ofReal_coe_nnreal]

/-- The union of five paths, with its length at most the sum of the five lengths. -/
theorem Legs.exists_union {K : Set (ℝ × ℝ)} (hIn : ∀ X ∈ K, InOtildeOne X) {a b c d : ℝ × ℝ} {T : ℝ}
    (h : Legs K 0 a b c d T) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ H1Ext S ≤ ENNReal.ofReal T ∧
      (ENNReal.ofReal T ≤ H1Ext S → IsTwoBranchTree S a b c d) := by
  obtain ⟨Y, X, S, f, h0, h1, h2, h3, h4, hT⟩ := h
  have hsub : ∀ {x y : ℝ × ℝ} {s : ℝ} {g : ℝ → ℝ × ℝ}, NearPath K 0 x y s g → g '' Set.Icc 0 s ⊆ K := by
    rintro x y s g hg _ ⟨t, -, rfl⟩
    exact hg.mem t
  have p0 := h0.isPathExt hIn
  have p1 := h1.isPathExt hIn
  have p2 := h2.isPathExt hIn
  have p3 := h3.isPathExt hIn
  have p4 := h4.isPathExt hIn
  have i0 := fun Z hZ => hIn Z (hsub h0 hZ)
  have i1 := fun Z hZ => hIn Z (hsub h1 hZ)
  have i2 := fun Z hZ => hIn Z (hsub h2 hZ)
  have i3 := fun Z hZ => hIn Z (hsub h3 hZ)
  have i4 := fun Z hZ => hIn Z (hsub h4 hZ)
  have hcov := hasSmallCovers_union (hasSmallCovers_union (hasSmallCovers_union (hasSmallCovers_union
    (p0.hasSmallCovers i0) (p1.hasSmallCovers i1)) (p2.hasSmallCovers i2)) (p3.hasSmallCovers i3)) (p4.hasSmallCovers i4)
  have hlen := H1Ext_le_of_hasSmallCovers hcov
  refine ⟨_, ?_, ((((p0.isCompact i0).union (p1.isCompact i1)).union (p2.isCompact i2)).union (p3.isCompact i3)).union
    (p4.isCompact i4), ?_, ?_, ?_, ?_, ?_, hlen.trans (ENNReal.ofReal_le_ofReal hT), fun hle => ?_⟩
  · exact Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset (hsub h0) (hsub h1)) (hsub h2)) (hsub h3))
      (hsub h4)
  · refine IsConnected.union ⟨X, Or.inl (Or.inr p2.right_mem), p4.right_mem⟩ ?_ (p4.isConnected i4)
    refine IsConnected.union ⟨X, Or.inr p2.right_mem, p3.right_mem⟩ ?_ (p3.isConnected i3)
    refine IsConnected.union ⟨Y, Or.inl p0.right_mem, p2.left_mem⟩ ?_ (p2.isConnected i2)
    exact IsConnected.union ⟨Y, p0.right_mem, p1.right_mem⟩ (p0.isConnected i0) (p1.isConnected i1)
  · exact Or.inl (Or.inl (Or.inl (Or.inl p0.left_mem)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr p1.left_mem)))
  · exact Or.inl (Or.inr p3.left_mem)
  · exact Or.inr p4.left_mem
  · exact ⟨Y, X, _, _, _, _, _, S 0, S 1, S 2, S 3, S 4, p0, p1, p2, p3, p4, rfl,
      le_antisymm hlen ((ENNReal.ofReal_le_ofReal hT).trans hle)⟩

/-- If the compact set `D` misses a point `p` of the connected set `K` by `δ`, then it is shorter than `K` by `δ`. -/
theorem hasSmallCovers_of_missing {K D : Set (ℝ × ℝ)} {L δ : ℝ} (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K)
    (hcov : HasSmallCovers dExt K L) (hDK : D ⊆ K) (hD : IsCompact D) (hDne : D.Nonempty) {p : ℝ × ℝ} (hp : p ∈ K)
    (hδ : ∀ X ∈ D, δ ≤ dExt p X) : HasSmallCovers dExt D (L - δ) := by
  classical
  intro ε hε
  obtain ⟨n, U, w, hUc, hUne, hUK', hw, hwε, hdiam, hsum⟩ := hcov (ε / 2) (half_pos hε)
  have hUK : ∀ i, U i ⊆ K := fun i => hUK' ▸ Set.subset_iUnion U i
  have hG : (nerveGraph U).Connected :=
    nerveGraph_connected (fun i => (hUc i).isClosed) hUne (hUK'.symm ▸ hconn)
  have hget : ∀ X ∈ K, ∃ i, X ∈ U i := fun X hX => Set.mem_iUnion.mp (hUK'.symm ▸ hX)
  let J : Finset (Fin n) := Finset.univ.filter fun i => (U i ∩ D).Nonempty
  have hJ : ∀ i, i ∈ J ↔ (U i ∩ D).Nonempty := fun i => by simp [J]
  -- the pieces that miss `D` have total width at least `δ - ε / 2`
  have hmiss : δ - ε / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), w i := by
    obtain ⟨X₁, hX₁⟩ := hDne
    obtain ⟨ip, hip⟩ := hget p hp
    obtain ⟨iq, hiq⟩ := hget X₁ (hDK hX₁)
    obtain ⟨q⟩ := hG.preconnected ip iq
    let C : (nerveGraph U).Walk ip iq := (q.toPath : (nerveGraph U).Walk ip iq)
    have hC : C.support.Nodup := (SimpleGraph.Walk.isPath_def C).mp q.toPath.property
    obtain ⟨x, hx, S, hS, -, hfirst⟩ := walk_first_hit (S := {v | v ∈ J}) C hC ((hJ iq).mpr ⟨X₁, hiq, hX₁⟩)
    obtain ⟨X, hXU, hXD⟩ := (hJ x).mp hx
    have htri : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dExt x z ≤ dExt x y + dExt y z :=
      fun x hx y hy z hz => dExt_triangle (hIn x hx) (hIn y hy) (hIn z hz)
    have h1 : dExt p X ≤ (S.support.map w).sum := nerveGraph_walk_distance_le_sum htri hUK hdiam S p hip X hXU
    have h2 := hδ X hXD
    have h3 : (S.support.map w).sum = ∑ i ∈ S.support.toFinset, w i := (List.sum_toFinset w hS).symm
    have h4 : ∑ i ∈ S.support.toFinset, w i ≤ w x + ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), w i := by
      have hsub : S.support.toFinset ⊆ insert x (Finset.univ.filter fun i => i ∉ J) := by
        intro i hi
        by_cases hix : i = x
        · exact Finset.mem_insert.mpr (Or.inl hix)
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiJ => hix ?_⟩)
          exact hfirst i (List.mem_toFinset.mp hi) hiJ
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i).trans ?_
      rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hx)]
    linarith [hwε x]
  have hsplit : ∑ i ∈ J, w i + ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), w i = ∑ i, w i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ J)]
    congr 1
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  let e : Fin J.card ≃ J := J.equivFin.symm
  refine ⟨J.card, fun k => U (e k) ∩ D, fun k => w (e k), fun k => (hUc _).inter hD, fun k => (hJ _).mp (e k).2, ?_,
    fun k => hw _, fun k => (hwε _).trans (by linarith), fun k x hx y hy => hdiam _ x hx.1 y hy.1, ?_⟩
  · ext X
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, _, hX⟩ => hX, fun hX => ?_⟩
    obtain ⟨i, hi⟩ := hget X (hDK hX)
    exact ⟨e.symm ⟨i, (hJ i).mpr ⟨X, hi, hX⟩⟩, by simpa using hi, hX⟩
  · have h1 : ∑ k, w (e k) = ∑ i ∈ J, w i := by
      rw [← Finset.sum_coe_sort J w]
      exact Equiv.sum_comp e fun i : J => w i
    rw [h1]
    linarith

/-- A compact part of `K` that is not shorter than `K` is all of `K`. -/
theorem eq_of_H1Ext_le {K D : Set (ℝ × ℝ)} (hK : IsCompact K) (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K)
    (hfin : H1Ext K ≠ ⊤) (hDK : D ⊆ K) (hD : IsCompact D) (hDne : D.Nonempty) (hle : H1Ext K ≤ H1Ext D) : D = K := by
  refine Set.Subset.antisymm hDK fun p hp => ?_
  by_contra hpD
  have hcont : ContinuousOn (fun X => dExt p X) D := (continuousOn_dExt_snd p (hIn p hp)).mono fun X hX => hIn X (hDK hX)
  obtain ⟨X₀, hX₀, hmin⟩ := hD.exists_isMinOn hDne hcont
  have hpos : 0 < dExt p X₀ := by
    by_contra h
    exact hpD (eq_of_dExt_nonpos (hIn p hp) (hIn X₀ (hDK hX₀)) (not_lt.mp h) ▸ hX₀)
  have hcov : HasSmallCovers dExt D ((H1Ext K).toReal - dExt p X₀) :=
    hasSmallCovers_of_missing hIn hconn (hasSmallCovers_of_H1Ext hK hIn hfin) hDK hD hDne hp fun X hX => hmin hX
  have h1 := (ENNReal.ofReal_toReal hfin).le.trans (hle.trans (H1Ext_le_of_hasSmallCovers hcov))
  have h2 : 0 < (H1Ext K).toReal := by
    by_contra h
    obtain ⟨n, U, w, -, -, -, hw, -, -, hsum⟩ := hcov (dExt p X₀ / 2) (half_pos hpos)
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hw i
    linarith
  exact absurd h1 (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff h2).mpr (by linarith)))

/-- **Lemma B.7.** A shortest compact connected part of `K` that contains `(1, 0)` and `(1, Δ)` and meets the two half-planes
    exists. It is a tree of type Pairing 1 or Pairing 2, and no compact connected proper subset
    contains its four ends. -/
theorem exists_shortest_tree {Δ α β : ℝ} (hΔ : 0 < Δ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hIn : ∀ X ∈ K, InOtildeOne X) (hconn : IsConnected K) (hfin : H1Ext K ≠ ⊤)
    (h1 : ((1 : ℝ), (0 : ℝ)) ∈ K) (hd : ((1 : ℝ), Δ) ∈ K) (hminus : ∃ P ∈ K, InHalfPlaneExt (-α) P)
    (hplus : ∃ P ∈ K, InHalfPlaneExt (Δ + β) P) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧
      (∃ Pm ∈ S, ∃ Pp ∈ S, InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
        (IsTwoBranchTree S (1, 0) Pm (1, Δ) Pp ∨ IsTwoBranchTree S (1, 0) (1, Δ) Pm Pp) ∧
        ∀ D ⊆ S, IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D → Pm ∈ D → Pp ∈ D → D = S) ∧
      ∀ D ⊆ K, IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D →
        (∃ X ∈ D, InHalfPlaneExt (-α) X) → (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → H1Ext S ≤ H1Ext D := by
  let V : Set ℝ := {T | ∃ Pm ∈ K, ∃ Pp ∈ K, InHalfPlaneExt (-α) Pm ∧ InHalfPlaneExt (Δ + β) Pp ∧
    (Legs K 0 (1, 0) Pm (1, Δ) Pp T ∨ Legs K 0 (1, 0) (1, Δ) Pm Pp T)}
  have hVD : ∀ D ⊆ K, IsCompact D → IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D →
      (∃ X ∈ D, InHalfPlaneExt (-α) X) → (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → (H1Ext D).toReal ∈ V := by
    intro D hDK hDc hDconn hD0 hD1 hDm hDp
    have hDIn := fun X hX => hIn X (hDK hX)
    have hDfin : H1Ext D ≠ ⊤ := ne_top_of_le_ne_top hfin (H1Ext_mono hDK)
    obtain ⟨Pm, hPm, Pp, hPp, hm, hp, h⟩ := exists_legs hΔ hα0 hβ0 hDc hDIn hDconn (hasSmallCovers_of_H1Ext hDc hDIn hDfin)
      hD0 hD1 hDm hDp
    exact ⟨Pm, hDK hPm, Pp, hDK hPp, hm, hp, h.imp (Legs.mono hDK) (Legs.mono hDK)⟩
  have hne : V.Nonempty := ⟨_, hVD K subset_rfl hK hconn h1 hd hminus hplus⟩
  have hbdd : BddBelow V := ⟨0, by
    rintro T ⟨Pm, -, Pp, -, -, -, h⟩
    exact h.elim Legs.nonneg Legs.nonneg⟩
  obtain ⟨T, -, hT, hTV⟩ := exists_seq_tendsto_sInf hne hbdd
  obtain ⟨Pm, -, Pp, -, hm, hp, h⟩ := exists_legs_limit (Δ := Δ) (α := α) (β := β) (r := fun _ => 0) hK hIn h1 hd
    tendsto_const_nhds hT fun n => by
      obtain ⟨Pm, hPm, Pp, hPp, hm, hp, h⟩ := hTV n
      exact ⟨Pm, hPm, Pp, hPp, (distHalfPlaneExt_eq_zero hm).le, (distHalfPlaneExt_eq_zero hp).le, h⟩
  have hshort : ∀ S : Set (ℝ × ℝ), H1Ext S ≤ ENNReal.ofReal (sInf V) → ∀ D ⊆ K, IsCompact D → IsConnected D →
      ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D → (∃ X ∈ D, InHalfPlaneExt (-α) X) →
      (∃ X ∈ D, InHalfPlaneExt (Δ + β) X) → H1Ext S ≤ H1Ext D := by
    intro S hS D hDK hDc hDconn hD0 hD1 hDm hDp
    refine hS.trans ((ENNReal.ofReal_le_ofReal (csInf_le hbdd (hVD D hDK hDc hDconn hD0 hD1 hDm hDp))).trans ?_)
    exact ENNReal.ofReal_toReal_le
  have hself : ∀ S ⊆ K, IsCompact S → IsConnected S → ((1 : ℝ), (0 : ℝ)) ∈ S → ((1 : ℝ), Δ) ∈ S → Pm ∈ S → Pp ∈ S →
      ENNReal.ofReal (sInf V) ≤ H1Ext S := by
    intro S hSK hSc hSconn hS0 hS1 hSm hSp
    refine (ENNReal.ofReal_le_ofReal (csInf_le hbdd (hVD S hSK hSc hSconn hS0 hS1 ⟨Pm, hSm, hm⟩ ⟨Pp, hSp, hp⟩))).trans ?_
    exact ENNReal.ofReal_toReal_le
  have hmin : ∀ S ⊆ K, IsCompact S → IsConnected S → H1Ext S ≤ ENNReal.ofReal (sInf V) → ∀ D ⊆ S, IsCompact D →
      IsConnected D → ((1 : ℝ), (0 : ℝ)) ∈ D → ((1 : ℝ), Δ) ∈ D → Pm ∈ D → Pp ∈ D → D = S := by
    intro S hSK hSc hSconn hlen D hDS hDc hDconn hD0 hD1 hDm hDp
    exact eq_of_H1Ext_le hSc (fun X hX => hIn X (hSK hX)) hSconn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen) hDS hDc
      hDconn.nonempty (hlen.trans (hself D (hDS.trans hSK) hDc hDconn hD0 hD1 hDm hDp))
  rcases h with h | h
  · obtain ⟨S, hSK, hSc, hSconn, ha, hb, hc, he, hlen, htree⟩ := h.exists_union hIn
    exact ⟨S, hSK, hSc, hSconn, ⟨Pm, hb, Pp, he, hm, hp, Or.inl (htree (hself S hSK hSc hSconn ha hc hb he)),
      hmin S hSK hSc hSconn hlen⟩, hshort S hlen⟩
  · obtain ⟨S, hSK, hSc, hSconn, ha, hb, hc, he, hlen, htree⟩ := h.exists_union hIn
    exact ⟨S, hSK, hSc, hSconn, ⟨Pm, hc, Pp, he, hm, hp, Or.inr (htree (hself S hSK hSc hSconn ha hb hc he)),
      hmin S hSK hSc hSconn hlen⟩, hshort S hlen⟩

end MPSHorseshoe.Cover
end
