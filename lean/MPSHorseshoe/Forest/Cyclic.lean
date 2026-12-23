/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import MPSHorseshoe.Cover.Bounds
public import MPSHorseshoe.Forest.Gaps
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The cyclic order of the outer parts (Theorem 6.4)
-/

@[expose] public section

namespace MPSHorseshoe.Forest

open MPSHorseshoe.Planar MPSHorseshoe.Proofs MPSHorseshoe.Cover

/-- Numbers that are different modulo `2π` can be numbered by the integers in increasing order, with all their translates. -/
theorem exists_cyclic_numbering {m : ℕ} (hm : 2 ≤ m) (E : Fin m → ℝ)
    (hE : ∀ j j', j ≠ j' → ∀ k : ℤ, E j + 2 * Real.pi * k ≠ E j') :
    ∃ (c : ℤ → Fin m) (z : ℤ → ℤ), StrictMono (fun i => E (c i) + 2 * Real.pi * z i) ∧
      (∀ i, c (i + m) = c i) ∧ (∀ i, z (i + m) = z i + 1) ∧
      (∀ x y, c x = c y → ∃ d : ℤ, x = y + m * d) ∧ (∀ j (k : ℤ), ∃ i, c i = j ∧ z i = k) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  let n : Fin m → ℤ := fun j => ⌊E j / (2 * Real.pi)⌋
  let r : Fin m → ℝ := fun j => E j - 2 * Real.pi * n j
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    have h := Int.floor_le (E j / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h
    simp only [r, n]
    linarith
  have hr1 : ∀ j, r j < 2 * Real.pi := by
    intro j
    have h := Int.lt_floor_add_one (E j / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at h
    simp only [r, n]
    linarith
  have hrinj : Function.Injective r := by
    intro j j' h
    by_contra hne
    refine hE j j' hne (n j' - n j) ?_
    simp only [r] at h
    push_cast
    linarith
  let σ : Equiv.Perm (Fin m) := Tuple.sort r
  have hσ : StrictMono (r ∘ σ) := (Tuple.monotone_sort r).strictMono_of_injective (hrinj.comp σ.injective)
  have hu : ∀ i : ℤ, (i % m).toNat < m := by
    intro i
    have h1 := Int.emod_nonneg i hm0.ne'
    have h2 := Int.emod_lt_of_pos i hm0
    omega
  let c : ℤ → Fin m := fun i => σ ⟨(i % m).toNat, hu i⟩
  let z : ℤ → ℤ := fun i => i / m - n (c i)
  have he : ∀ i, E (c i) + 2 * Real.pi * z i = r (c i) + 2 * Real.pi * (i / m : ℤ) := by
    intro i
    simp only [z, r]
    push_cast
    ring
  have hcper : ∀ i, c (i + m) = c i := by
    intro i
    simp only [c]
    congr 2
    rw [Int.add_emod_right]
  have hdivper : ∀ i : ℤ, (i + m) / m = i / m + 1 := fun i => by
    have h := Int.add_mul_ediv_left i 1 hm0.ne'
    rwa [mul_one] at h
  refine ⟨c, z, ?_, hcper, ?_, ?_, ?_⟩
  · refine strictMono_int_of_lt_succ fun i => ?_
    rw [he, he]
    have h1 := Int.emod_nonneg i hm0.ne'
    have h2 := Int.emod_lt_of_pos i hm0
    have h3 := Int.emod_add_mul_ediv i m
    by_cases hlast : i % m + 1 < m
    · -- same period
      have hq : (i + 1) / m = i / m := by
        rw [Int.ediv_eq_iff_of_pos hm0]
        constructor <;> nlinarith
      have hmod : (i + 1) % m = i % m + 1 := by
        have h4 := Int.emod_add_mul_ediv (i + 1) m
        rw [hq] at h4
        linarith
      have hlt : r (c i) < r (c (i + 1)) := by
        refine hσ (show (⟨(i % m).toNat, hu i⟩ : Fin m) < ⟨((i + 1) % m).toNat, hu (i + 1)⟩ from ?_)
        rw [Fin.lt_def]
        simp only [hmod]
        omega
      rw [hq]
      linarith
    · -- next period
      have hq : (i + 1) / m = i / m + 1 := by
        rw [Int.ediv_eq_iff_of_pos hm0]
        constructor <;> nlinarith
      rw [hq]
      push_cast
      have h5 := hr0 (c (i + 1))
      have h6 := hr1 (c i)
      nlinarith
  · intro i
    simp only [z]
    rw [hcper, hdivper]
    ring
  · intro x y hxy
    have h1 : (⟨(x % m).toNat, hu x⟩ : Fin m) = ⟨(y % m).toNat, hu y⟩ := σ.injective hxy
    have h2 : (x % m).toNat = (y % m).toNat := congrArg Fin.val h1
    have h3 := Int.emod_nonneg x hm0.ne'
    have h4 := Int.emod_nonneg y hm0.ne'
    have h5 : x % m = y % m := by omega
    refine ⟨x / m - y / m, ?_⟩
    have h6 := Int.emod_add_mul_ediv x m
    have h7 := Int.emod_add_mul_ediv y m
    linear_combination h5 - h6 + h7
  · intro j k
    obtain ⟨u, hu'⟩ := σ.surjective j
    have hu1 : ((u : ℕ) : ℤ) < m := by exact_mod_cast u.isLt
    have hu0 : (0 : ℤ) ≤ ((u : ℕ) : ℤ) := by positivity
    have hq : (((u : ℕ) : ℤ) + m * (k + n j)) / m = k + n j := by
      rw [Int.add_mul_ediv_left _ _ hm0.ne', Int.ediv_eq_zero_of_lt hu0 hu1, zero_add]
    have hmod : (((u : ℕ) : ℤ) + m * (k + n j)) % m = u := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hu0 hu1]
    have hc : c (((u : ℕ) : ℤ) + m * (k + n j)) = j := by
      have h1 : (⟨((((u : ℕ) : ℤ) + m * (k + n j)) % m).toNat, hu _⟩ : Fin m) = u :=
        Fin.ext (by simp only [hmod, Int.toNat_natCast])
      simp only [c]
      rw [h1, hu']
    refine ⟨((u : ℕ) : ℤ) + m * (k + n j), hc, ?_⟩
    simp only [z]
    rw [hc, hq]
    ring

/-- The way from a point `P` of the cover to the outer circle at the angle `e`: first turn, then go outwards. -/
def outPath (R₁ e : ℝ) (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  ({P.1} ×ˢ Set.uIcc P.2 e) ∪ (Set.Icc P.1 R₁ ×ˢ {e})

theorem isCompact_outPath (R₁ e : ℝ) (P : ℝ × ℝ) : IsCompact (outPath R₁ e P) :=
  (isCompact_singleton.prod isCompact_uIcc).union (isCompact_Icc.prod isCompact_singleton)

theorem isConnected_outPath {R₁ : ℝ} (e : ℝ) {P : ℝ × ℝ} (hP : P.1 ≤ R₁) : IsConnected (outPath R₁ e P) := by
  refine IsConnected.union ⟨(P.1, e), ⟨rfl, Set.right_mem_uIcc⟩, ⟨⟨le_rfl, hP⟩, rfl⟩⟩ ?_ ?_
  · exact isConnected_singleton.prod ⟨⟨P.2, Set.left_mem_uIcc⟩, isPreconnected_uIcc⟩
  · exact (isConnected_Icc hP).prod isConnected_singleton

theorem start_mem_outPath (R₁ e : ℝ) (P : ℝ × ℝ) : P ∈ outPath R₁ e P := Or.inl ⟨rfl, Set.left_mem_uIcc⟩

theorem end_mem_outPath {R₁ : ℝ} (e : ℝ) {P : ℝ × ℝ} (hP : P.1 ≤ R₁) : (R₁, e) ∈ outPath R₁ e P :=
  Or.inr ⟨⟨hP, le_rfl⟩, rfl⟩

/-- Neighbouring outer parts do not cross: the attachments of `K` lie before those of `K'`. Here `K` covers the angle `e` and
    not `e'`, and `K'` covers `e'` and not `e`. -/
theorem attachment_lt {R : ℝ} (hR : 1 < R) {K K' : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : IsConnected K)
    (hK' : IsCompact K') (hKc' : IsConnected K') (hIn : ∀ X ∈ K, 1 ≤ X.1 ∧ X.1 ≤ R1Val R)
    (hIn' : ∀ X ∈ K', 1 ≤ X.1 ∧ X.1 ≤ R1Val R) (hdisj : Disjoint K K') {e e' : ℝ} (hee : e < e')
    (he : ∃ X ∈ K, |X.2 - e| ≤ coverWidth R X.1) (hne : ∀ X ∈ K, ¬|X.2 - e'| ≤ coverWidth R X.1)
    (he' : ∃ X ∈ K', |X.2 - e'| ≤ coverWidth R X.1) (hne' : ∀ X ∈ K', ¬|X.2 - e| ≤ coverWidth R X.1)
    {p p' : ℝ} (hp : ((1 : ℝ), p) ∈ K) (hp' : ((1 : ℝ), p') ∈ K') : p < p' := by
  have hcw : ∀ s, 0 ≤ coverWidth R s := fun s => Real.arccos_nonneg _
  obtain ⟨P, hP, hPe⟩ := he
  obtain ⟨P', hP', hPe'⟩ := he'
  have hPne := hne P hP
  have hPne' := hne' P' hP'
  have hP1 := hIn P hP
  have hP1' := hIn' P' hP'
  rw [abs_le] at hPe hPe'
  have hcwP := hcw P.1
  have hcwP' := hcw P'.1
  have h1 : P.2 < e' - coverWidth R P.1 := by
    by_contra hcon
    push Not at hcon
    exact hPne (abs_le.mpr ⟨by linarith, by linarith [hPe.2]⟩)
  have h2 : e + coverWidth R P'.1 < P'.2 := by
    by_contra hcon
    push Not at hcon
    exact hPne' (abs_le.mpr ⟨by linarith [hPe'.1], by linarith⟩)
  -- all points of the two ways cover `e` and `e'`
  have hway : ∀ (Q : ℝ × ℝ) (x : ℝ), -(coverWidth R Q.1) ≤ Q.2 - x → Q.2 - x ≤ coverWidth R Q.1 →
      ∀ W ∈ outPath (R1Val R) x Q, |W.2 - x| ≤ coverWidth R W.1 := by
    rintro Q x hQ1 hQ2 W (⟨hW1, hW2⟩ | ⟨-, hW2⟩)
    · rw [Set.mem_singleton_iff] at hW1
      rw [hW1, abs_le]
      have hc := hcw Q.1
      rcases Set.mem_uIcc.mp hW2 with h | h <;> constructor <;> linarith [h.1, h.2]
    · rw [Set.mem_singleton_iff] at hW2
      rw [hW2, sub_self, abs_zero]
      exact hcw _
  have hempty : (K ∪ outPath (R1Val R) e P) ∩ (K' ∪ outPath (R1Val R) e' P') = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro W ⟨hW | hW, hW' | hW'⟩
    · exact Set.disjoint_left.mp hdisj hW hW'
    · exact hne W hW (hway P' e' hPe'.1 hPe'.2 W hW')
    · exact hne' W hW' (hway P e hPe.1 hPe.2 W hW)
    · rcases hW with ⟨hW1, hW2⟩ | ⟨hW1, hW2⟩ <;> rcases hW' with ⟨hW1', hW2'⟩ | ⟨hW1', hW2'⟩
      · rw [Set.mem_singleton_iff] at hW1 hW1'
        have hs : coverWidth R P.1 = coverWidth R P'.1 := by rw [← hW1, ← hW1']
        rcases Set.mem_uIcc.mp hW2 with h | h <;> rcases Set.mem_uIcc.mp hW2' with h' | h' <;>
          linarith [h.1, h.2, h'.1, h'.2, hPe.2, hPe'.1]
      · rw [Set.mem_singleton_iff] at hW2'
        rcases Set.mem_uIcc.mp hW2 with h | h <;> linarith [h.1, h.2]
      · rw [Set.mem_singleton_iff] at hW2
        rcases Set.mem_uIcc.mp hW2' with h | h <;> linarith [h.1, h.2]
      · rw [Set.mem_singleton_iff] at hW2 hW2'
        linarith
  have hstrip : ∀ (Q : ℝ × ℝ) (x : ℝ), 1 ≤ Q.1 → Q.1 ≤ R1Val R → ∀ W ∈ outPath (R1Val R) x Q,
      1 ≤ W.1 ∧ W.1 ≤ R1Val R := by
    rintro Q x hQ1 hQ2 W (⟨hW1, -⟩ | ⟨hW1, -⟩)
    · rw [Set.mem_singleton_iff] at hW1
      rw [hW1]
      exact ⟨hQ1, hQ2⟩
    · exact ⟨hQ1.trans hW1.1, hW1.2⟩
  have hle : p ≤ p' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨W, hW, hW'⟩ := crossing (a := 1) (b := R1Val R) (p := p) (e := e) (p' := p') (e' := e')
      (hK.union (isCompact_outPath _ e P))
      (IsConnected.union ⟨P, hP, start_mem_outPath _ _ _⟩ hKc (isConnected_outPath e hP1.2))
      (hK'.union (isCompact_outPath _ e' P'))
      (IsConnected.union ⟨P', hP', start_mem_outPath _ _ _⟩ hKc' (isConnected_outPath e' hP1'.2))
      (fun X hX => hX.elim (hIn X) (hstrip P e hP1.1 hP1.2 X))
      (fun X hX => hX.elim (hIn' X) (hstrip P' e' hP1'.1 hP1'.2 X))
      (Or.inl hp) (Or.inr (end_mem_outPath e hP1.2)) (Or.inl hp') (Or.inr (end_mem_outPath e' hP1'.2)) hcon hee
    have : W ∈ (∅ : Set (ℝ × ℝ)) := hempty ▸ ⟨hW, hW'⟩
    exact this
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [← heq] at hp'
  exact Set.disjoint_left.mp hdisj hp hp'

/-- Full turns do not change the point of the plane. -/
theorem unitPt_add_int_mul (θ : ℝ) (k : ℤ) : unitPt (θ + 2 * Real.pi * k) = unitPt θ := by
  have h : θ + 2 * Real.pi * k = θ + k * (2 * Real.pi) := by ring
  rw [h]
  unfold unitPt
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Every point of the outer circle has an angle. -/
theorem exists_angle {R : ℝ} (hR : 0 < R) {Q : ℂ} (hQ : Q ∈ circleSet R) : ∃ θ : ℝ, Q = R • unitPt θ := by
  have hQn : ‖Q‖ = R := by simpa [circleSet] using hQ
  refine ⟨Complex.arg Q, ?_⟩
  apply Complex.ext
  · have h := Complex.norm_mul_cos_arg Q
    rw [hQn] at h
    simp [unitPt, h]
  · have h := Complex.norm_mul_sin_arg Q
    rw [hQn] at h
    simp [unitPt, h]

/-- **Order of the outer parts.** Let `D j`, `j < m`, `m ≥ 2`, be disjoint compact connected sets of finite length in the
    closed ring, none of which goes around, that cover the outer circle and of which none can be left out. Then there is a
    numbering `c : ℤ → Fin m` with period `m`, lifts `K i` of `D (c i)` with `K (i + m) = K i + 2π`, and transition angles
    `ψ i` such that every attachment (point with radius one) of `K i` lies in `[ψ (i-1), ψ i]`, and `K i` contains points in
    the covering disks at the angles `ψ (i-1)` and `ψ i`. The angle `ψ i` can be taken as close to the attachments of `K i`
    as they allow: attachments of `K i` are smaller than those of `K (i+1)`. -/
theorem exists_cyclic_order {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 2 ≤ m) {D : Fin m → Set ℂ}
    (hD : ∀ j, IsCompact (D j)) (hDc : ∀ j, IsConnected (D j))
    (hsub : ∀ j, D j ⊆ closedDisk R ∩ omegaExt (R - 1)) (hfin : ∀ j, H1 (D j) ≠ ⊤)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j)) (hcov : CoversCircle R 1 (⋃ j, D j))
    (hess : ∀ j, ¬CoversCircle R 1 (⋃ j' ∈ Finset.univ.erase j, D j'))
    (hmiss : ∀ j, ∃ φ₀ : ℝ, ∀ z ∈ D j, projCircle (R - 1) z ≠ (R - 1) • unitPt φ₀)
    (hatt : ∀ j, ∃ z ∈ D j, ‖z‖ = R - 1) :
    ∃ (c : ℤ → Fin m) (K : ℤ → Set (ℝ × ℝ)) (ψ : ℤ → ℝ),
      (∀ i, c (i + m) = c i) ∧ (∀ i₀ : ℤ, Function.Bijective fun j : Fin m => c (i₀ + j)) ∧
      (∀ i, K (i + m) = (fun X : ℝ × ℝ => (X.1, X.2 + 2 * Real.pi)) '' K i) ∧
      (∀ i, ψ (i + m) = ψ i + 2 * Real.pi) ∧
      (∀ i, IsCompact (K i) ∧ IsConnected (K i) ∧ (∀ X ∈ K i, InOtildeOne X ∧ X.1 ≤ R1Val R) ∧
        (fun X => (R - 1) • projExt X) '' K i = D (c i) ∧
        HasSmallCovers dExt (K i) (H1Real (D (c i)) / (R - 1)) ∧
        (∀ X ∈ K i, ∀ Y ∈ K i, |X.2 - Y.2| < 2 * Real.pi)) ∧
      (∀ i, ∀ p : ℝ, ((1 : ℝ), p) ∈ K i → ψ (i - 1) ≤ p ∧ p ≤ ψ i) ∧
      (∀ i, ∀ p p' : ℝ, ((1 : ℝ), p) ∈ K i → ((1 : ℝ), p') ∈ K (i + 1) → p < p') ∧
      (∀ i, (∃ X ∈ K i, InDiskExt R (ψ i) X) ∧ (∃ X ∈ K i, InDiskExt R (ψ (i - 1)) X)) ∧
      (∀ i, ∀ p q : ℝ, ((1 : ℝ), p) ∈ K i → ((1 : ℝ), q) ∈ K i → ∀ θ ∈ Set.Icc p q,
        R • unitPt θ ∈ coveredArc R (D (c i))) := by
  classical
  have hpi := Real.pi_pos
  have hρ0 : 0 < R - 1 := by linarith
  have hR0 : 0 < R := by linarith
  -- lifts and covered intervals of the parts
  choose φ₀ hφ₀ using hmiss
  choose K' hK'c hK'conn hK'in hK'proj hK'cov using
    fun j => exists_lift hR (hD j) (hDc j) (hsub j) (hfin j) (hφ₀ j)
  have hK'strip : ∀ j, ∀ X ∈ K' j, 1 ≤ X.1 ∧ X.1 ≤ R1Val R := fun j X hX => ⟨(hK'in j X hX).1, (hK'in j X hX).2.1⟩
  choose a' b' hab' hK'ab hcov' using fun j => exists_covered_interval hR (hK'c j) (hK'conn j) (hK'strip j)
  -- the angles covered by one part
  have hC1 : ∀ j θ, (∃ x ∈ D j, dist x (R • unitPt θ) ≤ 1) ↔ ∃ k : ℤ, θ + 2 * Real.pi * k ∈ Set.Icc (a' j) (b' j) := by
    intro j θ
    constructor
    · rintro ⟨x, hx, hxd⟩
      rw [← hK'proj j] at hx
      obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨k, hk⟩ := (dist_le_one_iff hR (hK'strip j X hX).1 (hK'strip j X hX).2 θ).mp hxd
      exact ⟨k, (hcov' j _).mpr ⟨X, hX, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨X, hX, hXk⟩ := (hcov' j _).mp hk
      refine ⟨(R - 1) • projExt X, ?_, (dist_le_one_iff hR (hK'strip j X hX).1 (hK'strip j X hX).2 θ).mpr ⟨k, hXk⟩⟩
      rw [← hK'proj j]
      exact ⟨X, hX, rfl⟩
  have hcirc : ∀ θ, R • unitPt θ ∈ circleSet R := by
    intro θ
    rw [circleSet, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR0.le, Proofs.norm_unitPt, mul_one]
  -- exclusive angles
  have hexcl : ∀ j, ∃ E : ℝ, E ∈ Set.Icc (a' j) (b' j) ∧ ∀ j', j' ≠ j → ∀ k : ℤ,
      E + 2 * Real.pi * k ∉ Set.Icc (a' j') (b' j') := by
    intro j
    have h := hess j
    unfold CoversCircle at h
    push Not at h
    obtain ⟨Q, hQ, hQfar⟩ := h
    obtain ⟨θ, rfl⟩ := exists_angle hR0 hQ
    have hfar : ∀ j', j' ≠ j → ∀ k : ℤ, θ + 2 * Real.pi * k ∉ Set.Icc (a' j') (b' j') := by
      intro j' hj' k hk
      obtain ⟨x, hx, hxd⟩ := (hC1 j' θ).mpr ⟨k, hk⟩
      refine absurd hxd (not_le.mpr (hQfar x ?_))
      exact Set.mem_iUnion₂.mpr ⟨j', Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩, hx⟩
    obtain ⟨x, hx, hxd⟩ := hcov _ hQ
    obtain ⟨j'', hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := (hC1 j'' θ).mp ⟨x, hx, hxd⟩
    have hj'' : j'' = j := by
      by_contra hne
      exact hfar j'' hne k hk
    subst hj''
    refine ⟨θ + 2 * Real.pi * k, hk, fun j' hj' k' hk' => hfar j' hj' (k + k') ?_⟩
    push_cast
    rwa [mul_add, ← add_assoc]
  choose E hEmem hEfar using hexcl
  obtain ⟨c, z, hmono, hcper, hzper, hcinj, hcsurj⟩ := exists_cyclic_numbering hm E (by
    intro j j' hne k h
    refine hEfar j j' hne.symm k ?_
    rw [h]
    exact hEmem j')
  let s : ℤ → ℝ := fun i => 2 * Real.pi * z i
  let e : ℤ → ℝ := fun i => E (c i) + s i
  have hem : StrictMono e := hmono
  let a : ℤ → ℝ := fun i => a' (c i) + s i
  let b : ℤ → ℝ := fun i => b' (c i) + s i
  let K : ℤ → Set (ℝ × ℝ) := fun i => shiftExt (s i) '' K' (c i)
  have hsper : ∀ i, s (i + m) = s i + 2 * Real.pi := by
    intro i
    simp only [s]
    rw [hzper]
    push_cast
    ring
  have heper : ∀ i, e (i + m) = e i + 2 * Real.pi := by
    intro i
    simp only [e]
    rw [hcper, hsper]
    ring
  have hKper : ∀ i, K (i + m) = (fun X : ℝ × ℝ => (X.1, X.2 + 2 * Real.pi)) '' K i := by
    intro i
    simp only [K]
    rw [hcper, hsper, Set.image_image]
    refine Set.image_congr fun X _ => ?_
    simp only [shiftExt, add_assoc]
  have hKstrip : ∀ i, ∀ X ∈ K i, 1 ≤ X.1 ∧ X.1 ≤ R1Val R := by
    rintro i _ ⟨X, hX, rfl⟩
    exact hK'strip _ X hX
  have hKcompact : ∀ i, IsCompact (K i) := fun i => (hK'c _).image (continuous_shiftExt _)
  have hKconn : ∀ i, IsConnected (K i) := fun i => (hK'conn _).image _ (continuous_shiftExt _).continuousOn
  have hKcovers : ∀ i θ, θ ∈ Set.Icc (a i) (b i) ↔ ∃ X ∈ K i, |X.2 - θ| ≤ coverWidth R X.1 := by
    intro i θ
    have h := hcov' (c i) (θ - s i)
    have h1 : θ ∈ Set.Icc (a i) (b i) ↔ θ - s i ∈ Set.Icc (a' (c i)) (b' (c i)) := by
      simp only [a, b, Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h1, h]
    constructor
    · rintro ⟨X, hX, hXθ⟩
      refine ⟨shiftExt (s i) X, ⟨X, hX, rfl⟩, ?_⟩
      simp only [shiftExt]
      rwa [show X.2 + s i - θ = X.2 - (θ - s i) by ring]
    · rintro ⟨_, ⟨X, hX, rfl⟩, hXθ⟩
      simp only [shiftExt] at hXθ
      exact ⟨X, hX, by rwa [show X.2 - (θ - s i) = X.2 + s i - θ by ring]⟩
  have hKab : ∀ i, ∀ X ∈ K i, a i ≤ X.2 ∧ X.2 ≤ b i := by
    rintro i _ ⟨X, hX, rfl⟩
    have h := hK'ab (c i) X hX
    simp only [a, b, shiftExt]
    constructor <;> linarith [h.1, h.2]
  have hproj : ∀ i, (fun X => (R - 1) • projExt X) '' K i = D (c i) := by
    intro i
    simp only [K]
    rw [Set.image_image, ← hK'proj (c i)]
    refine Set.image_congr fun X _ => ?_
    simp only [shiftExt, s, projExt]
    rw [unitPt_add_int_mul]
  have heab : ∀ i, e i ∈ Set.Icc (a i) (b i) := by
    intro i
    have h := hEmem (c i)
    simp only [a, b, e, Set.mem_Icc]
    constructor <;> linarith [h.1, h.2]
  -- each interval contains only its own exclusive angle
  have hother : ∀ i j, c j ≠ c i → e j ∉ Set.Icc (a i) (b i) := by
    intro i j hne h
    refine hEfar (c j) (c i) (Ne.symm hne) (z j - z i) ?_
    simp only [a, b, e, s, Set.mem_Icc] at h ⊢
    push_cast
    constructor <;> linarith [h.1, h.2]
  have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hcsucc : ∀ i, c (i + 1) ≠ c i := by
    intro i h
    obtain ⟨d, hd⟩ := hcinj _ _ h
    have h1 : (m : ℤ) * d = 1 := by linarith
    rcases lt_trichotomy d 0 with h2 | h2 | h2
    · nlinarith
    · rw [h2] at h1
      simp at h1
    · nlinarith
  have hemul : ∀ i (d : ℤ), e (i + m * d) = e i + 2 * Real.pi * d := by
    intro i d
    induction d using Int.induction_on with
    | zero => simp
    | succ d ih =>
        rw [show i + (m : ℤ) * ((d : ℤ) + 1) = (i + m * d) + m by ring, heper, ih]
        push_cast
        ring
    | pred d ih =>
        have h := heper (i + m * (-(d : ℤ) - 1))
        rw [show i + (m : ℤ) * (-(d : ℤ) - 1) + m = i + m * (-(d : ℤ)) by ring, ih] at h
        push_cast at h ⊢
        linarith
  have hown : ∀ i j, e j ∈ Set.Icc (a i) (b i) → j = i := by
    intro i j h
    by_contra hne
    have hc : c j = c i := by
      by_contra hc
      exact hother i j hc h
    have hei := heab i
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `j < i`, so `j ≤ i - 1`
      refine hother i (i - 1) ?_ ⟨h.1.trans (hem.monotone (by omega)), (hem (by omega : i - 1 < i)).le.trans hei.2⟩
      have := hcsucc (i - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    · exact hother i (i + 1) (hcsucc i) ⟨hei.1.trans (hem (by omega : i < i + 1)).le,
        (hem.monotone (by omega : i + 1 ≤ j)).trans h.2⟩
  have hbe : ∀ i, b i < e (i + 1) := by
    intro i
    by_contra hcon
    push Not at hcon
    have := hown i (i + 1) ⟨(heab i).1.trans (hem (by omega : i < i + 1)).le, hcon⟩
    omega
  have hea : ∀ i, e i < a (i + 1) := by
    intro i
    by_contra hcon
    push Not at hcon
    have := hown (i + 1) i ⟨hcon, (hem (by omega : i < i + 1)).le.trans (heab (i + 1)).2⟩
    omega
  -- every angle is covered
  have hall : ∀ θ : ℝ, ∃ i, θ ∈ Set.Icc (a i) (b i) := by
    intro θ
    obtain ⟨x, hx, hxd⟩ := hcov _ (hcirc θ)
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := (hC1 j θ).mp ⟨x, hx, hxd⟩
    obtain ⟨i, hi, hzi⟩ := hcsurj j (-k)
    refine ⟨i, ?_⟩
    simp only [a, b, s, hi, hzi, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hk.1, hk.2]
  have hoverlap : ∀ i, a (i + 1) ≤ b i := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hall ((b i + a (i + 1)) / 2)
    have h1 := (heab i).2
    have h2 := (heab (i + 1)).1
    rcases lt_trichotomy j i with hlt | heq | hgt
    · have h3 := hem hlt
      have := hown j i ⟨(heab j).1.trans h3.le, by linarith [hj.2]⟩
      omega
    · rw [heq] at hj
      linarith [hj.2]
    · rcases (by omega : j = i + 1 ∨ i + 1 < j) with heq | hgt'
      · rw [heq] at hj
        linarith [hj.1]
      · have h3 := hem hgt'
        have := hown j (i + 1) ⟨by linarith [hj.1], h3.le.trans (heab j).2⟩
        omega
  have hKdisj : ∀ i, Disjoint (K i) (K (i + 1)) := by
    intro i
    rw [Set.disjoint_left]
    intro X hX hX'
    have h1 : (R - 1) • projExt X ∈ D (c i) := hproj i ▸ ⟨X, hX, rfl⟩
    have h2 : (R - 1) • projExt X ∈ D (c (i + 1)) := hproj (i + 1) ▸ ⟨X, hX', rfl⟩
    exact Set.disjoint_left.mp (hdisj (hcsucc i)) h2 h1
  have hattlt : ∀ i, ∀ p p' : ℝ, ((1 : ℝ), p) ∈ K i → ((1 : ℝ), p') ∈ K (i + 1) → p < p' := by
    intro i p p' hp hp'
    refine attachment_lt hR (hKcompact i) (hKconn i) (hKcompact (i + 1)) (hKconn (i + 1)) (hKstrip i) (hKstrip (i + 1))
      (hKdisj i) (hem (by omega : i < i + 1)) ((hKcovers i _).mp (heab i)) ?_ ((hKcovers (i + 1) _).mp (heab (i + 1)))
      ?_ hp hp'
    · intro X hX h
      have := hown i (i + 1) ((hKcovers i _).mpr ⟨X, hX, h⟩)
      omega
    · intro X hX h
      have := hown (i + 1) i ((hKcovers (i + 1) _).mpr ⟨X, hX, h⟩)
      omega
  -- the last attachment of each part
  have hlastatt : ∀ i, ∃ B : ℝ, ((1 : ℝ), B) ∈ K i ∧ ∀ p : ℝ, ((1 : ℝ), p) ∈ K i → p ≤ B := by
    intro i
    have hcomp : IsCompact (K i ∩ {X | X.1 = 1}) := (hKcompact i).inter_right (isClosed_eq continuous_fst continuous_const)
    have hne : (K i ∩ {X | X.1 = 1}).Nonempty := by
      obtain ⟨w, hw, hwn⟩ := hatt (c i)
      rw [← hproj i] at hw
      obtain ⟨X, hX, rfl⟩ := hw
      refine ⟨X, hX, ?_⟩
      have hX1 := (hKstrip i X hX).1
      simp only at hwn
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, projExt, norm_smul, Proofs.norm_unitPt, mul_one,
        Real.norm_of_nonneg (by linarith)] at hwn
      exact mul_left_cancel₀ hρ0.ne' (by linarith)
    obtain ⟨X, ⟨hX, hX1⟩, hmax⟩ := hcomp.exists_isMaxOn hne (f := fun X => X.2) continuous_snd.continuousOn
    have hX1' : X.1 = 1 := hX1
    refine ⟨X.2, ?_, fun p hp => hmax (show ((1 : ℝ), p) ∈ K i ∩ {X | X.1 = 1} from ⟨hp, rfl⟩)⟩
    rw [← hX1']
    exact hX
  choose B hBK hBmax using hlastatt
  have hBper : ∀ i, B (i + m) = B i + 2 * Real.pi := by
    intro i
    apply le_antisymm
    · have h := hBK (i + m)
      rw [hKper] at h
      obtain ⟨X, hX, hXB⟩ := h
      have h1 : X.1 = 1 := congrArg Prod.fst hXB
      have h2 : X.2 + 2 * Real.pi = B (i + m) := congrArg Prod.snd hXB
      have h3 := hBmax i X.2 (by rw [← h1]; exact hX)
      linarith
    · refine hBmax (i + m) _ ?_
      rw [hKper]
      exact ⟨(1, B i), hBK i, rfl⟩
  have haper : ∀ i, a (i + m) = a i + 2 * Real.pi := by
    intro i
    simp only [a]
    rw [hcper, hsper]
    ring
  let ψ : ℤ → ℝ := fun i => max (a (i + 1)) (B i)
  have hψ1 : ∀ i, ψ i ∈ Set.Icc (a i) (b i) := by
    intro i
    have h1 := hKab i _ (hBK i)
    refine ⟨h1.1.trans (le_max_right _ _), max_le (hoverlap i) h1.2⟩
  have hψ2 : ∀ i, ψ i ∈ Set.Icc (a (i + 1)) (b (i + 1)) := by
    intro i
    have h1 := (hKab i _ (hBK i)).2
    have h2 := hbe i
    have h3 := heab (i + 1)
    exact ⟨le_max_left _ _, max_le (h3.1.trans h3.2) (h1.trans (h2.le.trans h3.2))⟩
  have hdisk : ∀ i θ, θ ∈ Set.Icc (a i) (b i) → ∃ X ∈ K i, InDiskExt R θ X := by
    intro i θ hθ
    obtain ⟨X, hX, hXθ⟩ := (hKcovers i θ).mp hθ
    exact ⟨X, hX, inDiskExt_of_abs_le hR (hKstrip i X hX).1 (hKstrip i X hX).2 hXθ⟩
  refine ⟨c, K, ψ, hcper, ?_, hKper, ?_, ?_, ?_, hattlt, ?_, ?_⟩
  · intro i₀
    refine (Finite.injective_iff_bijective).mp fun j j' h => ?_
    obtain ⟨d, hd⟩ := hcinj _ _ h
    have hj : ((j : ℕ) : ℤ) < m := by exact_mod_cast j.isLt
    have hj' : ((j' : ℕ) : ℤ) < m := by exact_mod_cast j'.isLt
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    have hj0' : (0 : ℤ) ≤ ((j' : ℕ) : ℤ) := by positivity
    have h1 : ((j : ℕ) : ℤ) = ((j' : ℕ) : ℤ) + m * d := by linarith
    have hd0 : d = 0 := by
      rcases lt_trichotomy d 0 with h2 | h2 | h2
      · nlinarith
      · exact h2
      · nlinarith
    rw [hd0, mul_zero, add_zero] at h1
    exact Fin.ext (by exact_mod_cast h1)
  · intro i
    simp only [ψ]
    rw [hBper, show i + (m : ℤ) + 1 = (i + 1) + m by ring, haper, max_add_add_right]
  · intro i
    refine ⟨hKcompact i, hKconn i, fun X hX => hKstrip i X hX, hproj i,
      hasSmallCovers_image_isometry (continuous_shiftExt _) (fun X Y => dExt_shift X Y (s i)) (hK'cov (c i)), ?_⟩
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    have h1 := (hK'in (c i) X hX).2.2
    have h2 := (hK'in (c i) Y hY).2.2
    simp only [shiftExt]
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro i p hp
    refine ⟨max_le ?_ ?_, (hBmax i p hp).trans (le_max_right _ _)⟩
    · rw [sub_add_cancel]
      exact (hKab i _ hp).1
    · have h := hattlt (i - 1) (B (i - 1)) p (hBK (i - 1)) (by rwa [sub_add_cancel])
      exact h.le
  · intro i
    refine ⟨hdisk i _ (hψ1 i), hdisk i _ ?_⟩
    have h := hψ2 (i - 1)
    rwa [sub_add_cancel] at h
  · intro i p q hp hq θ hθ
    have hθ' : θ ∈ Set.Icc (a i) (b i) := ⟨(hKab i _ hp).1.trans hθ.1, hθ.2.trans (hKab i _ hq).2⟩
    obtain ⟨X, hX, hXθ⟩ := (hKcovers i θ).mp hθ'
    refine ⟨hcirc θ, (R - 1) • projExt X, hproj i ▸ ⟨X, hX, rfl⟩, ?_⟩
    exact (dist_le_one_iff hR (hKstrip i X hX).1 (hKstrip i X hX).2 θ).mpr ⟨0, by simpa using hXθ⟩

end MPSHorseshoe.Forest
end
