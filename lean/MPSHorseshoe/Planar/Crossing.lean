/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The crossing lemma in a strip

Two compact connected sets in the strip `[a, b] × ℝ` that join the two sides in opposite orders meet. This takes the
place of the Jordan curve theorem.
-/

@[expose] public section

namespace MPSHorseshoe.Planar

/-- A continuous real function cannot cross a level that it avoids. -/
private theorem interval_endpoint_gt {u : ℝ → ℝ} {c : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 1))
    (h0 : c < u 0)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ c) :
    c < u 1 := by
  by_contra h
  have hm : c ∈ Set.Icc (u 1) (u 0) :=
    ⟨le_of_not_gt h, le_of_lt h0⟩
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hu hm
  exact hne t ht he

/-- The corresponding upper-barrier version of `interval_endpoint_gt`. -/
private theorem interval_endpoint_lt {u : ℝ → ℝ} {c : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 1))
    (h0 : u 0 < c)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ c) :
    u 1 < c := by
  have hneg : -c < -u 1 :=
    interval_endpoint_gt (u := fun t => -u t) (c := -c) hu.neg
      (by linarith)
      (by
        intro t ht he
        apply hne t ht
        linarith)
  linarith

/-- A logarithm of a point in the closed left half-plane cannot have imaginary part zero. -/
private theorem exp_im_ne_zero_of_re_nonpos {w z : ℂ}
    (he : Complex.exp w = z) (hz : z.re ≤ 0) :
    w.im ≠ 0 := by
  intro hw
  have hr := congrArg Complex.re he
  rw [Complex.exp_re, hw, Real.cos_zero, mul_one] at hr
  linarith [Real.exp_pos w.re]

/-- A logarithm of a point in the closed right half-plane cannot have imaginary part `π`. -/
private theorem exp_im_ne_pi_of_re_nonneg {w z : ℂ}
    (he : Complex.exp w = z) (hz : 0 ≤ z.re) :
    w.im ≠ Real.pi := by
  intro hw
  have hr := congrArg Complex.re he
  rw [Complex.exp_re, hw, Real.cos_pi, mul_neg_one] at hr
  linarith [Real.exp_pos w.re]

/-- The exponential covering has a lift on the square with a prescribed initial value. -/
private theorem square_exp_lift {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hnz : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, H z ≠ 0)
    {z0 : ℂ} (hz0 : Complex.exp z0 = H (0, 0)) :
    ∃ θ : ℝ × ℝ → ℂ,
      ContinuousOn θ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Complex.exp (θ z) = H z) ∧
      θ (0, 0) = z0 := by
  -- Extend through a retraction onto the square, so the lifting domain is the plane.
  let c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hc : Continuous c :=
    continuous_const.max (continuous_id.min continuous_const)
  have hcmem (t : ℝ) : c t ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : c t = t := by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  let F : ℝ × ℝ → ℂ := fun z => H (c z.1, c z.2)
  have hF : Continuous F := by
    have hF' : ContinuousOn F Set.univ :=
      hH.comp
        ((hc.comp continuous_fst).prodMk
          (hc.comp continuous_snd)).continuousOn
        (fun z _ => ⟨hcmem z.1, hcmem z.2⟩)
    exact continuousOn_univ.mp hF'
  have hFnz (z : ℝ × ℝ) : F z ≠ 0 :=
    hnz _ ⟨hcmem z.1, hcmem z.2⟩
  have hF0 : Complex.exp z0 = F (0, 0) := by
    simpa [F, c] using hz0
  obtain ⟨θ, ⟨hθ0, hθ⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨F, hF⟩ : ContinuousMap (ℝ × ℝ) ℂ)
      (a₀ := (0, 0)) (e₀ := z0) hF0
      (by
        intro z
        change F z ≠ 0
        exact hFnz z)
  refine ⟨θ, θ.continuous.continuousOn, ?_, hθ0⟩
  intro z hz
  have he := congrFun hθ z
  change Complex.exp (θ z) = F z at he
  simpa only [F, hc_eq hz.1, hc_eq hz.2] using he

/-- Normalize a logarithm on the square at a point on the positive imaginary axis. -/
private theorem square_logarithm {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hnz : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, H z ≠ 0)
    (hbase_re : (H (0, 0)).re = 0)
    (hbase_im : 0 < (H (0, 0)).im) :
    ∃ θ : ℝ × ℝ → ℂ,
      ContinuousOn θ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Complex.exp (θ z) = H z) ∧
      (θ (0, 0)).im = Real.pi / 2 := by
  let z0 : ℂ :=
    ((Real.log (H (0, 0)).im : ℝ) : ℂ) +
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hz0re : z0.re = Real.log (H (0, 0)).im := by
    simp [z0]
  have hz0im : z0.im = Real.pi / 2 := by
    simp [z0]
  have hz0 : Complex.exp z0 = H (0, 0) := by
    apply Complex.ext
    · rw [Complex.exp_re, hz0re, hz0im, Real.cos_pi_div_two, mul_zero]
      exact hbase_re.symm
    · rw [Complex.exp_im, hz0re, hz0im, Real.sin_pi_div_two, mul_one,
        Real.exp_log hbase_im]
  obtain ⟨θ, hθc, hθ, hθ0⟩ := square_exp_lift hH hnz hz0
  refine ⟨θ, hθc, hθ, ?_⟩
  rw [hθ0, hz0im]

/-- The remaining path-crossing problem for a strip of positive width. -/
private theorem crossing_paths_strict {a b : ℝ} {f g : ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hfs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (f t).1 ∧ (f t).1 ≤ b)
    (hgs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (g t).1 ∧ (g t).1 ≤ b)
    (hf0 : (f 0).1 = a) (hf1 : (f 1).1 = b) (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b)
    (hstart : (g 0).2 < (f 0).2) (hend : (f 1).2 < (g 1).2)
    (hab : a < b) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, f s = g t := by
  classical
  by_contra hmeet
  have hdis :
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, f s ≠ g t := by
    intro s hs t ht he
    exact hmeet ⟨s, hs, t, ht, he⟩
  let J : Set ℝ := Set.Icc 0 1
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  let H : ℝ × ℝ → ℂ := fun z =>
    (((f z.1).1 - (g z.2).1 : ℝ) : ℂ) +
      (((f z.1).2 - (g z.2).2 : ℝ) : ℂ) * Complex.I
  have Hre (z : ℝ × ℝ) :
      (H z).re = (f z.1).1 - (g z.2).1 := by
    simp [H]
  have Him (z : ℝ × ℝ) :
      (H z).im = (f z.1).2 - (g z.2).2 := by
    simp [H]
  have hfc : ContinuousOn (fun z : ℝ × ℝ => f z.1) (J ×ˢ J) :=
    hf.comp continuous_fst.continuousOn (fun z hz => hz.1)
  have hgc : ContinuousOn (fun z : ℝ × ℝ => g z.2) (J ×ˢ J) :=
    hg.comp continuous_snd.continuousOn (fun z hz => hz.2)
  have hH : ContinuousOn H (J ×ˢ J) := by
    dsimp [H]
    exact
      (Complex.continuous_ofReal.comp_continuousOn (hfc.fst.sub hgc.fst)).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (hfc.snd.sub hgc.snd)).mul continuousOn_const)
  have hnz : ∀ z ∈ J ×ˢ J, H z ≠ 0 := by
    intro z hz he
    apply hdis z.1 hz.1 z.2 hz.2
    apply Prod.ext
    · have hr : (f z.1).1 - (g z.2).1 = 0 := by
        simpa [H] using congrArg Complex.re he
      exact sub_eq_zero.mp hr
    · have hi : (f z.1).2 - (g z.2).2 = 0 := by
        simpa [H] using congrArg Complex.im he
      exact sub_eq_zero.mp hi
  have hbase_re : (H (0, 0)).re = 0 := by
    simp [H, hf0, hg0]
  have hbase_im : 0 < (H (0, 0)).im := by
    rw [Him]
    exact sub_pos.mpr hstart
  obtain ⟨θ, hθc, hθ, hθ0⟩ := square_logarithm hH hnz hbase_re hbase_im
  let u : ℝ × ℝ → ℝ := fun z => (θ z).im
  have huc : ContinuousOn u (J ×ˢ J) :=
    Complex.continuous_im.comp_continuousOn hθc
  have hu0 : u (0, 0) = Real.pi / 2 := hθ0

  -- Along the left and top edges the real part is nonpositive.
  have hleft_ne (t : ℝ) (ht : t ∈ J) : u (0, t) ≠ 0 := by
    apply exp_im_ne_zero_of_re_nonpos (hθ (0, t) ⟨h0, ht⟩)
    rw [Hre]
    change (f 0).1 - (g t).1 ≤ 0
    rw [hf0]
    exact sub_nonpos.mpr (hgs t ht).1
  have htop_ne (s : ℝ) (hs : s ∈ J) : u (s, 1) ≠ 0 := by
    apply exp_im_ne_zero_of_re_nonpos (hθ (s, 1) ⟨hs, h1⟩)
    rw [Hre]
    change (f s).1 - (g 1).1 ≤ 0
    rw [hg1]
    exact sub_nonpos.mpr (hfs s hs).2

  -- Along the bottom and right edges the real part is nonnegative.
  have hbottom_ne (s : ℝ) (hs : s ∈ J) : u (s, 0) ≠ Real.pi := by
    apply exp_im_ne_pi_of_re_nonneg (hθ (s, 0) ⟨hs, h0⟩)
    rw [Hre]
    change 0 ≤ (f s).1 - (g 0).1
    rw [hg0]
    exact sub_nonneg.mpr (hfs s hs).1
  have hright_ne (t : ℝ) (ht : t ∈ J) : u (1, t) ≠ Real.pi := by
    apply exp_im_ne_pi_of_re_nonneg (hθ (1, t) ⟨h1, ht⟩)
    rw [Hre]
    change 0 ≤ (f 1).1 - (g t).1
    rw [hf1]
    exact sub_nonneg.mpr (hgs t ht).2

  have hleft_cont : ContinuousOn (fun t : ℝ => u (0, t)) J :=
    huc.comp
      (show ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) J from
        (continuous_const.prodMk continuous_id).continuousOn)
      (fun t ht => ⟨h0, ht⟩)
  have htop_cont : ContinuousOn (fun s : ℝ => u (s, 1)) J :=
    huc.comp
      (show ContinuousOn (fun s : ℝ => (s, (1 : ℝ))) J from
        (continuous_id.prodMk continuous_const).continuousOn)
      (fun s hs => ⟨hs, h1⟩)
  have hbottom_cont : ContinuousOn (fun s : ℝ => u (s, 0)) J :=
    huc.comp
      (show ContinuousOn (fun s : ℝ => (s, (0 : ℝ))) J from
        (continuous_id.prodMk continuous_const).continuousOn)
      (fun s hs => ⟨hs, h0⟩)
  have hright_cont : ContinuousOn (fun t : ℝ => u (1, t)) J :=
    huc.comp
      (show ContinuousOn (fun t : ℝ => ((1 : ℝ), t)) J from
        (continuous_const.prodMk continuous_id).continuousOn)
      (fun t ht => ⟨h1, ht⟩)

  -- The left/top route forces the terminal angle to be positive.
  have hleft_pos : 0 < u (0, 1) := by
    apply interval_endpoint_gt hleft_cont ?_ hleft_ne
    rw [hu0]
    linarith [Real.pi_pos]
  have hend_pos : 0 < u (1, 1) :=
    interval_endpoint_gt htop_cont hleft_pos htop_ne

  -- The bottom/right route forces the same angle to be less than π.
  have hbottom_lt : u (1, 0) < Real.pi := by
    apply interval_endpoint_lt hbottom_cont ?_ hbottom_ne
    rw [hu0]
    linarith [Real.pi_pos]
  have hend_lt : u (1, 1) < Real.pi :=
    interval_endpoint_lt hright_cont hbottom_lt hright_ne

  have hsin : 0 < Real.sin (u (1, 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hend_pos hend_lt
  have hpos : 0 < (H (1, 1)).im := by
    rw [← hθ (1, 1) ⟨h1, h1⟩, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) hsin
  have hneg : (H (1, 1)).im < 0 := by
    rw [Him]
    exact sub_neg.mpr hend
  linarith

/-- Two paths in the strip `a ≤ x ≤ b` that start on the left side and end on the right side in opposite orders
    have a common point. -/
theorem crossing_paths {a b : ℝ} {f g : ℝ → ℝ × ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hfs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (f t).1 ∧ (f t).1 ≤ b)
    (hgs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (g t).1 ∧ (g t).1 ≤ b)
    (hf0 : (f 0).1 = a) (hf1 : (f 1).1 = b) (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b)
    (hstart : (g 0).2 < (f 0).2) (hend : (f 1).2 < (g 1).2) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, f s = g t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hab : a ≤ b := (hfs 0 h0).1.trans (hfs 0 h0).2
  rcases lt_or_eq_of_le hab with hab | hab
  · exact crossing_paths_strict hf hg hfs hgs hf0 hf1 hg0 hg1 hstart hend hab
  · have hd :
        ContinuousOn (fun t : ℝ => (f t).2 - (g t).2) (Set.Icc 0 1) :=
      hf.snd.sub hg.snd
    have hz :
        (0 : ℝ) ∈ Set.Icc ((f 1).2 - (g 1).2) ((f 0).2 - (g 0).2) := by
      constructor <;> linarith
    obtain ⟨t, ht, hzero⟩ :=
      intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hd hz
    refine ⟨t, ht, t, ht, ?_⟩
    apply Prod.ext
    · have hft := hfs t ht
      have hgt := hgs t ht
      linarith [hft.1, hft.2, hgt.1, hgt.2]
    · linarith

/-- A positive thickening of a connected plane set contains paths between its points. -/
private theorem connected_thickening_real_path {S : Set (ℝ × ℝ)}
    (hS : IsConnected S) {ε : ℝ} (hε : 0 < ε)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ f : ℝ → ℝ × ℝ,
      ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = x ∧ f 1 = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Metric.thickening ε S := by
  have hball : IsConnected (Metric.ball (0 : ℝ × ℝ) ε) := by
    first
    | exact (convex_ball (0 : ℝ × ℝ) ε).isConnected
        ⟨0, by simpa only [Metric.mem_ball, dist_self] using hε⟩
    | exact ((convex_ball (0 : ℝ × ℝ) ε).isPathConnected
        ⟨0, by simpa only [Metric.mem_ball, dist_self] using hε⟩).isConnected
  have hprod : IsConnected (S ×ˢ Metric.ball (0 : ℝ × ℝ) ε) := by
    first
    | exact hS.prod hball
    | exact hS.prodMk hball
  have hsum :
      IsConnected
        ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) ''
          (S ×ˢ Metric.ball (0 : ℝ × ℝ) ε)) := by
    first
    | exact hprod.image _ (continuous_fst.add continuous_snd).continuousOn
    | exact hprod.image (continuous_fst.add continuous_snd).continuousOn
  have heq :
      ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) ''
          (S ×ˢ Metric.ball (0 : ℝ × ℝ) ε)) =
        Metric.thickening ε S := by
    ext z
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      apply Metric.mem_thickening_iff.mpr
      refine ⟨u, hu, ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    · intro hz
      obtain ⟨u, hu, hzu⟩ := Metric.mem_thickening_iff.mp hz
      refine ⟨(u, z - u), ⟨hu, ?_⟩, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using hzu
      · change u + (z - u) = z
        rw [add_comm u (z - u), sub_add_cancel]
  have hconn : IsConnected (Metric.thickening ε S) := by
    rw [← heq]
    exact hsum
  have hpc : IsPathConnected (Metric.thickening ε S) := by
    first
    | exact Metric.isOpen_thickening.isPathConnected hconn
    | exact Metric.isOpen_thickening.isConnected_iff_isPathConnected.mp hconn
  have hin (z : ℝ × ℝ) (hz : z ∈ S) :
      z ∈ Metric.thickening ε S := by
    exact Metric.mem_thickening_iff.mpr
      ⟨z, hz, by simpa only [dist_self] using hε⟩
  have hj : JoinedIn (Metric.thickening ε S) x y := by
    first
    | exact hpc.joinedIn (hin x hx) (hin y hy)
    | exact hpc.joinedIn x (hin x hx) y (hin y hy)
  obtain ⟨γ, hγ⟩ := hj
  let τ : ℝ → unitInterval := fun t =>
    ⟨max 0 (min t 1),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  have hτ : Continuous τ := by
    have hc : Continuous (fun t : ℝ => max (0 : ℝ) (min t 1)) :=
      continuous_const.max (continuous_id.min continuous_const)
    exact hc.subtype_mk _
  have hτ0 : τ 0 = 0 := by
    apply Subtype.ext
    norm_num [τ]
  have hτ1 : τ 1 = 1 := by
    apply Subtype.ext
    norm_num [τ]
  refine ⟨fun t => γ (τ t), (γ.continuous.comp hτ).continuousOn, ?_, ?_, ?_⟩
  · change γ (τ 0) = x
    rw [hτ0]
    exact γ.source
  · change γ (τ 1) = y
    rw [hτ1]
    exact γ.target
  · intro t ht
    exact hγ (τ t)

/-- Retraction of the plane onto a vertical strip. -/
private def clampStrip (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (max a (min z.1 b), z.2)

/-- The strip retraction is continuous. -/
private theorem clampStrip_continuous (a b : ℝ) :
    Continuous (clampStrip a b) := by
  exact
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd

/-- The first coordinate of the retraction lies in the strip. -/
private theorem clampStrip_bounds {a b : ℝ} (hab : a ≤ b) (z : ℝ × ℝ) :
    a ≤ (clampStrip a b z).1 ∧ (clampStrip a b z).1 ≤ b := by
  exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- The strip retraction fixes points already in the strip. -/
private theorem clampStrip_eq {a b : ℝ} {z : ℝ × ℝ}
    (hz : a ≤ z.1 ∧ z.1 ≤ b) :
    clampStrip a b z = z := by
  apply Prod.ext
  · change max a (min z.1 b) = z.1
    rw [min_eq_left hz.2, max_eq_right hz.1]
  · rfl

/-- Clamping preserves a positive thickening of a set contained in the strip. -/
private theorem clampStrip_mem_thickening {a b ε : ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ z ∈ S, a ≤ z.1 ∧ z.1 ≤ b)
    (hε : 0 < ε) {x : ℝ × ℝ}
    (hx : x ∈ Metric.thickening ε S) :
    clampStrip a b x ∈ Metric.thickening ε S := by
  obtain ⟨y, hy, hdist⟩ := Metric.mem_thickening_iff.mp hx
  apply Metric.mem_thickening_iff.mpr
  refine ⟨y, hy, ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist ⊢
  constructor
  · change dist (max a (min x.1 b)) y.1 < ε
    rw [Real.dist_eq, abs_lt]
    have habs : -ε < x.1 - y.1 ∧ x.1 - y.1 < ε := by
      apply abs_lt.mp
      simpa only [Real.dist_eq] using hdist.1
    have hlo : y.1 - ε < min x.1 b := by
      apply lt_min
      · linarith [habs.1]
      · linarith [(hS y hy).2]
    have hlow : y.1 - ε < max a (min x.1 b) :=
      hlo.trans_le (le_max_right _ _)
    have hhigh : max a (min x.1 b) < y.1 + ε := by
      apply max_lt
      · linarith [(hS y hy).1]
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [habs.2])
    constructor <;> linarith
  · exact hdist.2

/-- The crossing lemma for compact connected sets. -/
theorem crossing {K L : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : IsConnected K) (hL : IsCompact L)
    (hLc : IsConnected L) {a b p e p' e' : ℝ}
    (hKs : ∀ X ∈ K, a ≤ X.1 ∧ X.1 ≤ b) (hLs : ∀ X ∈ L, a ≤ X.1 ∧ X.1 ≤ b)
    (hK0 : (a, p) ∈ K) (hK1 : (b, e) ∈ K) (hL0 : (a, p') ∈ L) (hL1 : (b, e') ∈ L)
    (hstart : p' < p) (hend : e < e') : (K ∩ L).Nonempty := by
  classical
  by_contra hmeet
  have hab : a ≤ b := (hKs (a, p) hK0).2
  have hprodne : (K ×ˢ L).Nonempty :=
    ⟨((a, p), (a, p')), hK0, hL0⟩
  obtain ⟨z, hz, hzmin⟩ :=
    (hK.prod hL).exists_isMinOn hprodne
      (show ContinuousOn
          (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dist w.1 w.2) (K ×ˢ L) from
        (continuous_fst.dist continuous_snd).continuousOn)
  have hdpos : 0 < dist z.1 z.2 := by
    apply dist_pos.mpr
    intro he
    exact hmeet ⟨z.1, hz.1, he.symm ▸ hz.2⟩
  let ε : ℝ := dist z.1 z.2 / 3
  have hε : 0 < ε := div_pos hdpos (by norm_num)
  have hsep (x : ℝ × ℝ) (hx : x ∈ K) (y : ℝ × ℝ) (hy : y ∈ L) :
      3 * ε ≤ dist x y := by
    have hm : dist z.1 z.2 ≤ dist x y := by
      exact hzmin (show (x, y) ∈ K ×ˢ L from ⟨hx, hy⟩)
    dsimp [ε]
    linarith
  obtain ⟨f, hf, hf0, hf1, hfmem⟩ :=
    connected_thickening_real_path hKc hε hK0 hK1
  obtain ⟨g, hg, hg0, hg1, hgmem⟩ :=
    connected_thickening_real_path hLc hε hL0 hL1
  let F : ℝ → ℝ × ℝ := fun t => clampStrip a b (f t)
  let G : ℝ → ℝ × ℝ := fun t => clampStrip a b (g t)
  have hFc : ContinuousOn F (Set.Icc 0 1) :=
    (clampStrip_continuous a b).comp_continuousOn hf
  have hGc : ContinuousOn G (Set.Icc 0 1) :=
    (clampStrip_continuous a b).comp_continuousOn hg
  have hFs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (F t).1 ∧ (F t).1 ≤ b := by
    intro t ht
    exact clampStrip_bounds hab (f t)
  have hGs : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ (G t).1 ∧ (G t).1 ≤ b := by
    intro t ht
    exact clampStrip_bounds hab (g t)
  have hF0 : F 0 = (a, p) := by
    change clampStrip a b (f 0) = (a, p)
    rw [hf0]
    exact clampStrip_eq ⟨le_rfl, hab⟩
  have hF1 : F 1 = (b, e) := by
    change clampStrip a b (f 1) = (b, e)
    rw [hf1]
    exact clampStrip_eq ⟨hab, le_rfl⟩
  have hG0 : G 0 = (a, p') := by
    change clampStrip a b (g 0) = (a, p')
    rw [hg0]
    exact clampStrip_eq ⟨le_rfl, hab⟩
  have hG1 : G 1 = (b, e') := by
    change clampStrip a b (g 1) = (b, e')
    rw [hg1]
    exact clampStrip_eq ⟨hab, le_rfl⟩
  obtain ⟨s, hs, t, ht, hfg⟩ :=
    crossing_paths hFc hGc hFs hGs
      (by simp only [hF0])
      (by simp only [hF1])
      (by simp only [hG0])
      (by simp only [hG1])
      (by simpa only [hG0, hF0] using hstart)
      (by simpa only [hF1, hG1] using hend)
  have hFm : F s ∈ Metric.thickening ε K :=
    clampStrip_mem_thickening hKs hε (hfmem s hs)
  have hGm : G t ∈ Metric.thickening ε L :=
    clampStrip_mem_thickening hLs hε (hgmem t ht)
  obtain ⟨x, hx, hFx⟩ := Metric.mem_thickening_iff.mp hFm
  obtain ⟨y, hy, hGy⟩ := Metric.mem_thickening_iff.mp hGm
  have hxy : dist x y ≤ dist (F s) x + dist (G t) y := by
    calc
      dist x y ≤ dist x (F s) + dist (F s) y := dist_triangle _ _ _
      _ = dist (F s) x + dist (G t) y := by
        rw [dist_comm x (F s), hfg]
  have hsep' := hsep x hx y hy
  linarith only [hε, hsep', hxy, hFx, hGy]

end MPSHorseshoe.Planar
end
