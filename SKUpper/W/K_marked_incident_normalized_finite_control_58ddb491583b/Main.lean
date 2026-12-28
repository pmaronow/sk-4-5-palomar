module
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3
import FourPapersCommon.ClosedSecondOrderUniformLimit
import FourPapersCommon.FiniteCascadeTreeFeatureHeatGrowth
import FourPapersCommon.GaussianSignedAmplitudeSmooth
import QuantitativePaper.ScalarFloorContinuity
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical BigOperators ContDiff

namespace SKUpper.W.K_marked_incident_normalized_finite_control_58ddb491583b
open SKUpper.Marked QuantitativePaper FourPapersCommon FiniteTerminalGenealogy

private theorem measurable_parameterDerivative {Ω : Type*} [MeasurableSpace Ω]
    (f f' : ℝ → Ω → ℝ) (hm : ∀ x, Measurable (f x)) (x : ℝ)
    (hd : ∀ z, HasDerivAt (fun u => f u z) (f' x z) x) : Measurable (f' x) := by
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun t z => t⁻¹ * (f (x + t) z - f x z))
  · exact fun t => ((hm (x + t)).sub (hm x)).const_mul _
  · exact tendsto_pi_nhds.mpr fun z => by
      simpa only [smul_eq_mul] using (hd z).tendsto_slope_zero

private theorem integral_signed_derivatives {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f f' f'' : ℝ → Ω → ℝ) (w : Ω → ℝ)
    (hw : Integrable w μ) (hm : ∀ x, Measurable (f x))
    (hd : ∀ x z, HasDerivAt (fun u => f u z) (f' x z) x)
    (hdd : ∀ x z, HasDerivAt (fun u => f' u z) (f'' x z) x)
    (hb : ∀ x ∈ Ioo (-2 : ℝ) 2, ∀ z, ‖f x z‖ ≤ w z ∧ ‖f' x z‖ ≤ w z ∧ ‖f'' x z‖ ≤ w z) :
    ∀ x ∈ Ioo (-2 : ℝ) 2,
      HasDerivAt (fun u => ∫ z, f u z ∂μ) (∫ z, f' x z ∂μ) x ∧
      HasDerivAt (fun u => ∫ z, f' u z ∂μ) (∫ z, f'' x z ∂μ) x ∧
      ‖∫ z, f x z ∂μ‖ ≤ ∫ z, w z ∂μ ∧ ‖∫ z, f'' x z ∂μ‖ ≤ ∫ z, w z ∂μ ∧
      Integrable (f x) μ := by
  intro x hx
  have hm' y := measurable_parameterDerivative f f' hm y (hd y)
  have hm'' y := measurable_parameterDerivative f' f'' hm' y (hdd y)
  have hInt := hw.mono' (hm x).aestronglyMeasurable (.of_forall fun z => (hb x hx z).1)
  have hInt' := hw.mono' (hm' x).aestronglyMeasurable (.of_forall fun z => (hb x hx z).2.1)
  have hDiff (g dg : ℝ → Ω → ℝ) (hg : ∀ y, Measurable (g y)) (hdg : Measurable (dg x))
      (hi : Integrable (g x) μ) (h : ∀ y ∈ Ioo (-2 : ℝ) 2, ∀ z, ‖dg y z‖ ≤ w z)
      (hDer : ∀ y z, HasDerivAt (fun u => g u z) (dg y z) y) :
      HasDerivAt (fun u => ∫ z, g u z ∂μ) (∫ z, dg x z ∂μ) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hx)
      (.of_forall fun y => (hg y).aestronglyMeasurable) hi hdg.aestronglyMeasurable
      (.of_forall fun z y hy => h y hy z) hw (.of_forall fun z y _ => hDer y z)).2
  exact ⟨hDiff f f' hm (hm' x) hInt (fun y hy z => (hb y hy z).2.1) hd,
    hDiff f' f'' hm' (hm'' x) hInt' (fun y hy z => (hb y hy z).2.2) hdd,
    norm_integral_le_of_norm_le hw (.of_forall fun z => (hb x hx z).1),
    norm_integral_le_of_norm_le hw (.of_forall fun z => (hb x hx z).2.2), hInt⟩

private theorem even_sqrt_score (A A' A'' : ℝ → ℝ) (hEven : ∀ u, A (-u) = A u)
    (hd : ∀ u ∈ Ioo (-2 : ℝ) 2, HasDerivAt A (A' u) u)
    (hdd : ∀ u ∈ Ioo (-2 : ℝ) 2, HasDerivAt A' (A'' u) u)
    (M : ℝ) (hM : ∀ u ∈ Icc (0 : ℝ) 1, ‖A'' u‖ ≤ M) :
    ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => A (Real.sqrt u)) (slope x) (Icc 0 1) x ∧
        ‖slope x‖ ≤ M / 2 := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-2) 2 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Real.sqrt x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hx.2⟩
  have hA0 : A' 0 = 0 := by
    have hn : HasDerivAt (fun u : ℝ => -u) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have he : HasDerivAt (fun x => A (-x)) (A' 0 * (-1)) 0 :=
      (hd 0 (hsub h0)).comp_of_eq 0 hn neg_zero.symm
    have hh := he.congr_of_eventuallyEq (Eventually.of_forall fun x => (hEven x).symm)
    have h := hh.deriv.symm.trans (hd 0 (hsub h0)).deriv
    linarith
  let slope := fun x : ℝ => if x = 0 then A'' 0 / 2 else A' (Real.sqrt x) / (2 * Real.sqrt x)
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hp : 0 < x) :
      HasDerivAt (fun u => A (Real.sqrt u)) (slope x) x := by
    change HasDerivAt (A ∘ Real.sqrt) (slope x) x
    simpa only [slope, ite_eq_right hp.ne', div_eq_mul_inv, one_div, one_mul] using
      (hd _ (hsub (hs x hx))).comp x (Real.hasDerivAt_sqrt hp.ne')
  have hc : ContinuousOn slope (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | hp
    · subst x
      have ht : Tendsto Real.sqrt (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        have ht₀ := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
        rw [Real.sqrt_zero] at ht₀
        refine ⟨ht₀.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (Real.sqrt_pos.mpr (lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))).ne'
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
      have hlim := (((hdd 0 (hsub h0)).tendsto_slope_zero.comp ht).div_const 2)
      dsimp only [Function.comp_apply] at hlim
      rw [show slope 0 = A'' 0 / 2 by simp [slope]]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy₀ : y ≠ 0 := hy.2
      simp only [slope, ite_eq_right hy₀, zero_add, hA0, sub_zero, smul_eq_mul]
      ring
    · refine ((?_) : ContinuousAt slope x).continuousWithinAt
      refine (((hdd _ (hsub (hs x hx))).continuousAt.comp Real.continuous_sqrt.continuousAt).div
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
        (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hp).ne')).congr ?_
      filter_upwards [Ioi_mem_nhds hp] with y hy
      exact (ite_eq_right (show 0 < y from hy).ne').symm
  have hA : ContinuousOn A (Icc 0 1) :=
    fun y hy => (hd y (hsub hy)).continuousAt.continuousWithinAt
  have hval : ContinuousOn (fun u => A (Real.sqrt u)) (Icc 0 1) :=
    hA.comp Real.continuous_sqrt.continuousOn hs
  refine ⟨slope, hc, fun x hx => ⟨hasDerivWithinAt_Icc_of_continuous_derivative _ _ hval hc
    (fun y hy => hpos y (Ioo_subset_Icc_self hy) hy.1) x hx, ?_⟩⟩
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    simpa only [slope, ite_eq_left rfl, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
      (div_le_div_of_nonneg_right (hM 0 h0) (by norm_num : (0:ℝ) ≤ 2))
  · have hr := Real.sqrt_pos.mpr hp
    have hinterval : Icc 0 (Real.sqrt x) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc le_rfl (hs x hx).2
    have hc' : ContinuousOn A' (Icc 0 (Real.sqrt x)) :=
      fun y hy => (hdd y (hsub (hinterval hy))).continuousAt.continuousWithinAt
    obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope A' A'' hr hc'
      (fun y hy => hdd y (hsub (hinterval (Ioo_subset_Icc_self hy))))
    rw [sub_zero, hA0, sub_zero] at heq
    rw [show slope x = A'' y / 2 by
      dsimp only [slope]
      rw [ite_eq_right hp.ne', heq]
      ring]
    simpa only [norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
      div_le_div_of_nonneg_right (hM y (hinterval (Ioo_subset_Icc_self hy))) (by norm_num : (0:ℝ) ≤ 2)

section Cascade

variable {S I : Type} [Fintype S] [Fintype I] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

private def scaledSpinMoment (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ) (H : FiniteStateField S) : ℝ :=
  let U := finiteStateGaussianTerminalCascade V a L d
  Real.exp (s * (U H - U 0)) * ∫ σ, P σ ∂finiteCascadeGenealogyKernel V a L T.asGenealogy H

omit [MeasurableSingletonClass S] in
private theorem measurable_scaledSpinMoment (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ) (hP : Measurable P) :
    Measurable (scaledSpinMoment V a L s T P) := by
  have hm := (finiteStateGaussianTerminalCascade_lipschitz V a ha L d).continuous.measurable
  exact (((hm.sub_const _).const_mul s).exp).mul hP.stronglyMeasurable.integral_kernel.measurable

private theorem scaledSpinMoment_line (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hanti : Antitone a) (h0 : a 0 ≤ 1)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (hs : s ≤ finiteCascadeTreeRootCoefficient a T)
    (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hPb : ∀ z, |P z| ≤ C) (H K : FiniteStateField S) :
    let f := fun u : ℝ => scaledSpinMoment V a L s T P (H + u • K)
    let n := (FiniteCascadeGenealogy.leafCount T.asGenealogy : ℝ)
    let b := |2 * n - s| * ‖K‖
    let c := |n - s| * ‖K‖ ^ 2
    ContDiff ℝ 2 f ∧ ∀ u,
      let w := Real.exp (|s| * ‖H‖ + b * |u|)
      ‖f u‖ ≤ C * w ∧ ‖deriv f u‖ ≤ C * b * w ∧ ‖deriv (deriv f) u‖ ≤ C * (b ^ 2 + c) * w := by
  intro f n b c
  let B : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S := 0
  let Q := fun z : FiniteStateField S × Records (FiniteStateField S) S T => P (spins T z.2)
  have hQ : Measurable Q := hP.comp ((measurable_spins T).comp measurable_snd)
  have hQb : ∀ z, |Q z| ≤ C := fun z => hPb _
  have hK (σ : S) : |K σ| ≤ ‖K‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le K σ
  let U := finiteStateGaussianTerminalCascade V a L d
  let Z := Real.exp (s * U 0)
  have hZ : 0 < Z := Real.exp_pos _
  have hDirac : finiteStateGaussianRawKernel B H = Measure.dirac H := by
    rw [finiteStateGaussianRawKernel_apply]
    simp [B]
  let N := finiteCascadeTreeFeatureNumerator V K a L s T B H Q
  let N₁ := finiteCascadeTreeFeatureNumeratorFirst V K a L s T B H Q
  let N₂ := finiteCascadeTreeFeatureNumeratorSecond V K a L s T B H Q
  have heq : f = fun u => N u / Z := by
    funext u
    rw [show N u = _ from finiteCascadeTreeFeatureNumerator_spins
      V K a ha L s u T B H P hP C hC hPb, hDirac, integral_dirac]
    simp only [f, scaledSpinMoment, Z, U, mul_sub, Real.exp_sub, div_mul_eq_mul_div]
  refine ⟨heq ▸ ?_, ?_⟩
  · exact (contDiff_two_finiteCascadeTreeFeatureNumerator V K a ha hanti h0 L s T hs B H
      ‖K‖ (norm_nonneg _) hK Q hQ C hC hQb).div_const Z
  have hD : deriv N = N₁ := funext fun u =>
    (hasDerivAt_integral_finiteCascadeTreeFeatureNumerator V K a ha hanti h0 L s u T hs B H
      ‖K‖ (norm_nonneg _) hK Q hQ C hC hQb).deriv
  have hD₂ : deriv N₁ = N₂ := funext fun u =>
    (hasDerivAt_integral_finiteCascadeTreeFeatureNumerator_derivative V K a ha hanti h0 L s u T hs B H
      ‖K‖ (norm_nonneg _) hK Q hQ C hC hQb).deriv
  have hZle : finiteCascadeTreeGaussianNormalizer V a L s d B H / Z ≤
      Real.exp (|s| * ‖H‖) := by
    rw [finiteCascadeTreeGaussianNormalizer, hDirac, integral_dirac, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [← mul_sub]
    have hl := (finiteStateGaussianTerminalCascade_lipschitz V a ha L d).norm_sub_le H 0
    simp only [NNReal.coe_one, one_mul, sub_zero, Real.norm_eq_abs] at hl
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  intro u w
  have hscl (r A : ℝ) (hA : 0 ≤ A)
      (h : |r| ≤ C * A * finiteCascadeTreeGaussianNormalizer V a L s d B H * Real.exp (b * |u|)) :
      ‖r / Z‖ ≤ C * A * w := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hZ.le]
    calc
      |r| / Z ≤ _ := div_le_div_of_nonneg_right h hZ.le
      _ = C * A * (finiteCascadeTreeGaussianNormalizer V a L s d B H / Z) * Real.exp (b * |u|) := by ring
      _ ≤ C * A * (Real.exp (|s| * ‖H‖)) * Real.exp (b * |u|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZle (mul_nonneg hC hA)) (Real.exp_pos _).le
      _ = C * A * w := by dsimp only [w]; rw [Real.exp_add]; ring
  have hf' : deriv f = fun u => N₁ u / Z := by
    rw [heq]
    ext u
    rw [deriv_div_const, hD]
  rw [hf', heq, deriv_div_const, hD₂]
  have hgrowth (F : FiniteStateField S × Records (FiniteStateField S) S T → ℝ)
      (A : ℝ) (hA : 0 ≤ A) (hFb : ∀ z, |F z| ≤ A) :=
    finiteCascadeTreeFeature_factor_integral_growth V K a ha hanti h0 L s u T hs B H
      ‖K‖ (norm_nonneg _) hK Q F C A hC hA hQb hFb
  let score := fun z : FiniteStateField S × Records (FiniteStateField S) S T =>
    finiteCascadeTreeFeatureScore V a L s T z.1 K z.2 u
  let charge := fun z : FiniteStateField S × Records (FiniteStateField S) S T =>
    finiteCascadeTreeFeatureSecondCharge V a L s T z.1 K z.2 u
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ c := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hscore z : |score z| ≤ b :=
    (finiteCascadeTreeFeatureScore_abs_le_of_pointwise V a ha hanti h0 L s T hs z.1 K
      ‖K‖ (norm_nonneg _) hK z.2 u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hcharge z : |charge z| ≤ c :=
    (finiteCascadeTreeFeatureSecondCharge_abs_le_of_pointwise V a ha hanti h0 L s T hs z.1 K
      ‖K‖ (norm_nonneg _) hK z.2 u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine ⟨?_, hscl _ b hb ?_, hscl _ (b^2 + c) (by positivity) ?_⟩
  · simpa only [mul_one] using (hscl (N u) 1 zero_le_one (by
      simpa only [N, finiteCascadeTreeFeatureNumerator, mul_one, abs_mul, abs_norm, b] using
        hgrowth (fun _ => 1) 1 zero_le_one (fun _ => by simp)))
  · simpa only [N₁, finiteCascadeTreeFeatureNumeratorFirst, score, b, abs_mul, abs_norm] using
      hgrowth score b hb hscore
  · have hterm z : |(score z)^2 - charge z| ≤ b^2 + c := by
      apply (abs_sub _ _).trans
      rw [abs_pow]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hscore z) _) (hcharge z)
    simpa only [N₂, finiteCascadeTreeFeatureNumeratorSecond, score, charge, b, abs_mul, abs_norm] using
      hgrowth (fun z => (score z)^2 - charge z) (b^2 + c) (by positivity) hterm

variable {J : Type} [Fintype J] [DecidableEq J]

private def signedScale (p : J → Bool) (u : ℝ) :
    FiniteStateGaussianInput J →L[ℝ] FiniteStateGaussianInput J :=
  gaussianSignedAmplitudeScale p (fun _ => false) 0 0 u

private theorem signedScale_coordinate (p : J → Bool) (u : ℝ)
    (g : FiniteStateGaussianInput J) (i : J) :
    signedScale p u g i = (if p i then u else 1) * g i := by
  simp [signedScale, gaussianSignedAmplitudeScale_coordinate]

private theorem selectedScale_coordinate (p : J → Bool) (u : ℝ)
    (g : FiniteStateGaussianInput J) (i : J) :
    gaussianSelectedScale p u g i = (if p i then Real.sqrt u else 1) * g i := by
  rw [gaussianSelectedScale_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : J => ℝ) i)
    (∑ j, ((if p j then Real.sqrt u else 1) * g j) • EuclideanSpace.basisFun J ℝ j) = _
  simp only [map_sum, PiLp.proj_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem signedScale_sqrt (p : J → Bool) (x : ℝ) (g : FiniteStateGaussianInput J) :
    signedScale p (Real.sqrt x) g = gaussianSelectedScale p x g := by
  ext i
  rw [signedScale_coordinate, selectedScale_coordinate]

private theorem signedScale_add (p : J → Bool) (u : ℝ) (g : FiniteStateGaussianInput J) :
    signedScale p u g = signedScale p 0 g + u • (g - signedScale p 0 g) := by
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, signedScale_coordinate]
  cases p i <;> simp

private theorem scaledSpinMoment_heat_control
    (s : ℝ) (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (p : J → Bool) (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧
      ∀ (V : S → ℝ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) → Antitone a → a 0 ≤ 1 →
      ∀ (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
      (d : ℕ) (T : FiniteTerminalGenealogy d), T.asGenealogy.leafCount = n →
      s ≤ finiteCascadeTreeRootCoefficient a T →
      ∀ (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ), Measurable P →
      (∀ z, |P z| ≤ C) →
      let N := fun x => ∫ g, scaledSpinMoment V a L s T P (B (gaussianSelectedScale p x g))
        ∂stdGaussian (FiniteStateGaussianInput J)
      ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt N (slope x) (Icc 0 1) x ∧ ‖slope x‖ ≤ M ∧ ‖N x‖ ≤ M ∧
        ((∀ z, P z = 1) → δ ≤ N x) := by
  let μ := stdGaussian (FiniteStateGaussianInput J)
  let B₀ := B.comp (signedScale p 0)
  let B₁ := B - B₀
  let K := 1 + ‖B₀‖ + ‖B₁‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h₀ g : ‖B₀ g‖ ≤ K * ‖g‖ :=
    (B₀.le_opNorm g).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [norm_nonneg B₁]) (norm_nonneg _))
  have h₁ g : ‖B₁ g‖ ≤ K * ‖g‖ :=
    (B₁.le_opNorm g).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [norm_nonneg B₀]) (norm_nonneg _))
  let b := |2 * (n : ℝ) - s| * K
  let c := |(n : ℝ) - s| * K ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let w := fun g : FiniteStateGaussianInput J =>
    (C * (1 + b + b^2 + c)) * Real.exp ((|s| * K + 2 * b + 2) * ‖g‖)
  have hw : Integrable w μ := (integrable_exp_mul_norm_gaussian μ _).const_mul _
  have hw₀ g : 0 ≤ w g := by dsimp [w]; positivity
  let M := ∫ g, w g ∂μ
  have hM : 0 ≤ M := integral_nonneg hw₀
  let lower := fun g : FiniteStateGaussianInput J => Real.exp (-(2 * |s| * K) * ‖g‖)
  have hLower : Integrable lower μ := integrable_exp_mul_norm_gaussian μ _
  let δ := ∫ g, lower g ∂μ
  refine ⟨M, δ, hM, integral_exp_pos hLower, ?_⟩
  intro V a ha hanti h0 L d T hT hs P hP hPb N
  let f := fun (u : ℝ) g => scaledSpinMoment V a L s T P (B₀ g + u • B₁ g)
  let f' := fun u g => deriv (fun v => f v g) u
  let f'' := fun u g => deriv (fun v => f' v g) u
  have hf u : Measurable (f u) := (measurable_scaledSpinMoment V a ha L s T P hP).comp
    (B₀.continuous.add (B₁.continuous.const_smul u)).measurable
  have hLine g := scaledSpinMoment_line V a ha hanti h0 L s T hs P hP C hC hPb (B₀ g) (B₁ g)
  have hd u g : HasDerivAt (fun v => f v g) (f' u g) u :=
    ((hLine g).1.differentiable (by norm_num) u).hasDerivAt
  have hdd u g : HasDerivAt (fun v => f' v g) (f'' u g) u :=
    ((hLine g).1.differentiable_deriv_two u).hasDerivAt
  have hbound (u : ℝ) (hu : u ∈ Ioo (-2 : ℝ) 2) (g : FiniteStateGaussianInput J) :
      ‖f u g‖ ≤ w g ∧ ‖f' u g‖ ≤ w g ∧ ‖f'' u g‖ ≤ w g := by
    have r₀ := norm_nonneg g
    let b' := |2 * (n : ℝ) - s| * ‖B₁ g‖
    let c' := |(n : ℝ) - s| * ‖B₁ g‖ ^ 2
    have hb' : 0 ≤ b' := by dsimp [b']; positivity
    have hc' : 0 ≤ c' := by dsimp [c']; positivity
    have hb'g : b' ≤ b * ‖g‖ := by
      dsimp only [b', b]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₁ g) (abs_nonneg _)
    have hc'g : c' ≤ c * ‖g‖ ^ 2 := by
      dsimp only [c', c]
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₁ g) 2) (abs_nonneg _)
    have hExp : Real.exp (|s| * ‖B₀ g‖ + b' * |u|) ≤
        Real.exp ((|s| * K + 2 * b) * ‖g‖) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul hb'g (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) (abs_nonneg u) (mul_nonneg hb r₀)
      linarith [mul_le_mul_of_nonneg_left (h₀ g) (abs_nonneg s)]
    have hr : ‖g‖ ≤ Real.exp (2 * ‖g‖) :=
      (by linarith [Real.add_one_le_exp ‖g‖] : ‖g‖ ≤ Real.exp ‖g‖).trans (Real.exp_le_exp.mpr (by linarith))
    have hr₂ : ‖g‖ ^ 2 ≤ Real.exp (2 * ‖g‖) := by
      rw [two_mul, Real.exp_add, ← pow_two]
      exact pow_le_pow_left₀ r₀ (by linarith [Real.add_one_le_exp ‖g‖]) 2
    have hCommon (v A : ℝ) (hv : v ≤ C * A * Real.exp (|s| * ‖B₀ g‖ + b' * |u|))
        (hA : 0 ≤ A) (hAb : A ≤ (1 + b + b^2 + c) * Real.exp (2 * ‖g‖)) : v ≤ w g := by
      apply hv.trans
      calc
        _ ≤ (C * ((1 + b + b^2 + c) * Real.exp (2 * ‖g‖))) *
              Real.exp ((|s| * K + 2 * b) * ‖g‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAb hC) hExp (Real.exp_pos _).le (by positivity)
        _ = w g := by
          dsimp only [w]
          rw [show (|s| * K + 2 * b + 2) * ‖g‖ = 2 * ‖g‖ + (|s| * K + 2 * b) * ‖g‖ by ring,
            Real.exp_add]
          ring
    obtain ⟨hf₀, hf₁, hf₂⟩ := (hLine g).2 u
    rw [hT] at hf₀ hf₁ hf₂
    refine ⟨hCommon _ 1 (by simpa only [mul_one] using hf₀) zero_le_one ?_,
      hCommon _ b' hf₁ hb' ?_, hCommon _ (b'^2 + c') hf₂ (by positivity) ?_⟩
    · have hOne : 1 ≤ Real.exp (2 * ‖g‖) := Real.one_le_exp (by positivity)
      exact hOne.trans (by nlinarith [sq_nonneg b, Real.exp_pos (2 * ‖g‖)])
    · apply hb'g.trans
      calc
        _ ≤ b * Real.exp (2 * ‖g‖) := mul_le_mul_of_nonneg_left hr hb
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg b]) (Real.exp_pos _).le
    · have hsq := pow_le_pow_left₀ hb' hb'g 2
      rw [mul_pow] at hsq
      calc
        _ ≤ (b^2 + c) * ‖g‖ ^ 2 := by linarith
        _ ≤ (b^2 + c) * Real.exp (2 * ‖g‖) := mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  let A := fun u => ∫ g, f u g ∂μ
  let A' := fun u => ∫ g, f' u g ∂μ
  let A'' := fun u => ∫ g, f'' u g ∂μ
  have hA := integral_signed_derivatives μ f f' f'' w hw hf hd hdd hbound
  have hfs u g : f u g = scaledSpinMoment V a L s T P (B (signedScale p u g)) := by
    rw [signedScale_add, map_add, map_smul, map_sub]
    rfl
  have hEven u : A (-u) = A u := by
    simpa only [A, hfs, μ, signedScale, gaussianSignedAmplitudeIntegral] using
      gaussianSignedAmplitudeIntegral_even p (fun _ => false) 0 0
        (fun z => scaledSpinMoment V a L s T P (B z.2)) u
        ((measurable_scaledSpinMoment V a ha L s T P hP).comp B.measurable)
  have hsmall : Icc (0 : ℝ) 1 ⊆ Ioo (-2) 2 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨slope, hSlope, hDer⟩ := even_sqrt_score A A' A'' hEven
    (fun u hu => (hA u hu).1) (fun u hu => (hA u hu).2.1) M (fun u hu => (hA u (hsmall hu)).2.2.2.1)
  have heq (x : ℝ) : N x = A (Real.sqrt x) := by simp only [N, A, hfs, signedScale_sqrt, μ]
  refine ⟨slope, hSlope, fun x hx => ?_⟩
  have hx' : Real.sqrt x ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hx.2⟩
  have hAx := hA _ (hsmall hx')
  refine ⟨(hDer x hx).1.congr (fun y _ => heq y) (heq x),
    (hDer x hx).2.trans (by linarith), heq x ▸ ?_, ?_⟩
  · exact hAx.2.2.1
  · intro hP1
    rw [heq]
    apply integral_mono hLower hAx.2.2.2.2
    intro g
    let U := finiteStateGaussianTerminalCascade V a L d
    let H := B₀ g + Real.sqrt x • B₁ g
    have hH : ‖H‖ ≤ 2 * K * ‖g‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg hx'.1]
      have hm := mul_le_mul hx'.2 (h₁ g) (norm_nonneg _) zero_le_one
      linarith [h₀ g]
    have hLip := (finiteStateGaussianTerminalCascade_lipschitz V a ha L d).norm_sub_le H 0
    simp only [NNReal.coe_one, one_mul, sub_zero, Real.norm_eq_abs] at hLip
    have hExpo : -(2 * |s| * K) * ‖g‖ ≤ s * (U H - U 0) := by
      have hAbs : |s * (U H - U 0)| ≤ 2 * |s| * K * ‖g‖ := by
        rw [abs_mul]
        calc
          _ ≤ |s| * (2 * K * ‖g‖) := mul_le_mul_of_nonneg_left (hLip.trans hH) (abs_nonneg _)
          _ = _ := by ring
      linarith [neg_abs_le (s * (U H - U 0))]
    let := isMarkovKernel_finiteCascadeGenealogyKernel V a ha L T.asGenealogy
    have hconst : (∫ σ, P σ ∂finiteCascadeGenealogyKernel V a L T.asGenealogy H) = 1 := by
      simp only [hP1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change lower g ≤ Real.exp (s * (U H - U 0)) *
      ∫ σ, P σ ∂finiteCascadeGenealogyKernel V a L T.asGenealogy H
    rw [hconst, mul_one]
    exact Real.exp_le_exp.mpr hExpo

end Cascade

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private def incidentMask (D : Trial) (color : Fin 2) (e : Edge ((D.N - 1) + 2)) : Bool :=
  decide (e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color)

private theorem incident_bond_variance (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (e : Edge ((D.N - 1) + 2)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (incidentOnlyRow D ζ color x).bondVar e =
      (incidentOnlyRow D ζ color 1).bondVar e * (if incidentMask D color e then x else 1) := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  by_cases h : e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color
  · have hsite : e.val.2.val = D.N - 1 + color.val := congrArg Fin.val h.2
    have hprobe : ¬ e.val.2.val < D.N - 1 := by omega
    have hfirst : e.val.2.val = D.N - 1 ↔ color = 0 := by
      rw [hsite, Nat.add_eq_left]
      exact Fin.val_eq_zero_iff
    have hval (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        (incidentOnlyRow D ζ color u).bondVar e = u * incidentVariance D / (D.N - 1 : ℕ) := by
      simp only [incidentOnlyRow, twoProbeRow, ite_eq_right hprobe, ite_eq_left h.1, hfirst]
      rcases (show color = 0 ∨ color = 1 by omega) with rfl | rfl
      · simp [sourceAxis, sourceParameter, projIcc_of_mem _ hu]
      · simp [sourceAxis, sourceParameter, projIcc_of_mem _ hu]
    rw [hval x hx, hval 1 h1]
    simp only [incidentMask, decide_eq_true_eq, ite_eq_left h, one_mul]
    ring
  · have hx' := NumeratorCovariance.axis_bondVar_sub D ζ color hx e
    have h1' := NumeratorCovariance.axis_bondVar_sub D ζ color h1 e
    simp only [ite_eq_right h] at hx' h1'
    change (incidentOnlyRow D ζ color x).bondVar e - _ = 0 at hx'
    change (incidentOnlyRow D ζ color 1).bondVar e - _ = 0 at h1'
    simp only [incidentMask, decide_eq_true_eq, ite_eq_right h, mul_one]
    linarith

private theorem incident_bond_input (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    rowBondGaussianInput (incidentOnlyRow D ζ color x) =
      (rowBondGaussianInput (incidentOnlyRow D ζ color 1)).comp
        (gaussianSelectedScale (incidentMask D color) x) := by
  ext g σ
  simp only [rowBondGaussianInput_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [incident_bond_variance D ζ color e hx, selectedScale_coordinate]
  cases incidentMask D color e
  · simp
  · simp only [ite_true, Real.sqrt_mul' _ hx.1, mul_assoc]

private def leafFinEquiv : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    SpinAddress T ≃ Fin T.asGenealogy.leafCount
  | _, .leaf => finOneEquiv.symm
  | _, .advance T => leafFinEquiv T
  | _, .fork T U => (Equiv.sumCongr (leafFinEquiv T) (leafFinEquiv U)).trans finSumFinEquiv

private theorem leafCount_original {k : ℕ} (G : OriginalTree k) : G.tree.asGenealogy.leafCount = k := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (G.labels.trans (leafFinEquiv G.tree))).symm

private theorem rowTestValue_sameMeets (D : Trial) (R : CascadeRow ((D.N - 1) + 2))
    (hR : AdmissibleRow R) {k : ℕ} (G H : OriginalTree k) (P : SourceTest D k)
    (hMeet : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel H.level (H.labels i) (H.labels j)) :
    rowTestValue D R G P = rowTestValue D R H P := by
  have hp : Measurable P := Measurable.of_discrete
  have hread (T : OriginalTree k) : Measurable (fun w : RawSample ((D.N - 1) + 2) T.tree => fun i =>
      spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (T.labels i) w.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin _ _).comp measurable_snd
  unfold rowTestValue
  rw [← integral_map (hread G).aemeasurable hp.aestronglyMeasurable,
    ← integral_map (hread H).aemeasurable hp.aestronglyMeasurable,
    rawSpinLaw_eq_of_sameMeetsV3 R hR G H hMeet]

private theorem scaledSpinMoment_integral {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ) :
    (∫ g, scaledSpinMoment V a L s T P (B g) ∂stdGaussian (FiniteStateGaussianInput J)) =
      finiteGaussianSpinNumeratorV4 V a L s T B P / Real.exp (s * finiteStateGaussianTerminalCascade V a L d 0) := by
  rw [finiteGaussianSpinNumeratorV4, ← integral_div]
  apply integral_congr_ae
  exact .of_forall fun g => by
    simp only [scaledSpinMoment, mul_sub, Real.exp_sub, div_mul_eq_mul_div]

public theorem main : SKUpper.Marked.IncidentNormalizedFiniteScoreControlV4 := by
  intro D K tag domain ζ color X _ F
  let m := (D.N - 1) + 2
  let p := incidentMask D color
  let B := rowBondGaussianInput (incidentOnlyRow D ζ color 1)
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range fun z => |X.test z|).bddAbove
  let C := max 1 C₀
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hP z : |X.test z| ≤ C := (hC₀ ⟨z, rfl⟩).trans (le_max_right _ _)
  obtain ⟨M, δ, hM, hδ, hHeat⟩ :=
    scaledSpinMoment_heat_control (I := Fin m) D.s B p X.arity C hC
  let bound := (M * M + M * M) / δ^2
  have hFinite (j : ℕ) :
      ∃ score : ℝ → ℝ, ContinuousOn score (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (F j) (score x) (Icc 0 1) x ∧ ‖score x‖ ≤ bound := by
    let mesh := sourceMesh X.history.original
    let R := fun x => mesh.row (incidentOnlyRow D ζ color x) j
    have hr (x : ℝ) : AdmissibleRow (R x) := admissible_rounded _
      (PartialVarianceDirection.incident.admissible D K tag domain ζ color x) mesh j
    obtain ⟨G, hMeet, hSupport⟩ := retainedProfile_supportingTreeV3 mesh X.history.original j
    let V := rowEnergy (R 1) 0 0
    let a := fun i => Paper.parisiCDF (R 1).μ (G.level (i + 1))
    let L := fun i => rowGaussianInput (R 1) (G.level (i + 1)) (G.level i)
    have ha i : 0 ≤ a i := Paper.parisiCDF_nonneg _ _
    have hanti : Antitone a := fun i j hij =>
      Paper.parisiCDF_monotone _ (G.schedule.1 (Nat.succ_le_succ hij))
    have h0 : a 0 ≤ 1 := Paper.parisiCDF_le_one _ _
    have hs : D.s ≤ finiteCascadeTreeRootCoefficient a G.tree :=
      (scalarFloor_cdf_lower (hr 1).2.1 (G.level (G.depth + 1)).property.1).trans
        (finiteCascadeTreeRootCoefficient_ge a ha hanti h0 G.tree)
    let Q := finiteProfileLabeledTestV4 D G X.test
    have hQ : Measurable Q := (show Measurable X.test from Measurable.of_discrete).comp
      (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval _ (genealogySpinAddress G.tree (G.labels i)))
    let N := fun x => ∫ g, scaledSpinMoment V a L D.s G.tree Q (B (gaussianSelectedScale p x g))
      ∂stdGaussian (FiniteStateGaussianInput (Edge m))
    let Z := fun x => ∫ g, scaledSpinMoment V a L D.s G.tree (fun _ => 1) (B (gaussianSelectedScale p x g))
      ∂stdGaussian (FiniteStateGaussianInput (Edge m))
    obtain ⟨dN, hcN, hdN⟩ := hHeat V a ha hanti h0 L G.depth G.tree (leafCount_original G) hs Q hQ
      (fun z => hP (fun i => FiniteCascadeGenealogy.eval _ (genealogySpinAddress G.tree (G.labels i)) z))
    obtain ⟨dZ, hcZ, hdZ⟩ := hHeat V a ha hanti h0 L G.depth G.tree (leafCount_original G) hs
      (fun _ => 1) measurable_const (fun _ => by
        rw [abs_one]
        exact le_max_left (1 : ℝ) C₀)
    have hZ x (hx : x ∈ Icc (0 : ℝ) 1) : δ ≤ Z x := (hdZ x hx).2.2.2 (fun _ => rfl)
    have hZpos x (hx : x ∈ Icc (0 : ℝ) 1) : 0 < Z x := hδ.trans_le (hZ x hx)
    have hEq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : F j x = N x / Z x := by
      let W := Real.exp (D.s * finiteStateGaussianTerminalCascade V a L G.depth 0)
      have hV : rowEnergy (R x) 0 0 = V := by
        funext σ
        simp [rowEnergy, V, R, RetainedMesh.row, incidentOnlyRow, twoProbeRow]
      have hB : rowBondGaussianInput (R x) = B.comp (gaussianSelectedScale p x) :=
        incident_bond_input D ζ color hx
      have hmass i (hi : i < G.depth) : ((R x).μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
        roundedProfile_zero_openCellV3 mesh _ j _ _ (hSupport i hi)
      have hEqP (P : SourceTest D X.arity) :
          rootNormalizer (R x) * rowTestValue D (R x) G P / W =
            ∫ g, scaledSpinMoment V a L D.s G.tree (finiteProfileLabeledTestV4 D G P) (B (gaussianSelectedScale p x g))
              ∂stdGaussian (FiniteStateGaussianInput (Edge m)) := by
        change _ = ∫ g, scaledSpinMoment V a L D.s G.tree (finiteProfileLabeledTestV4 D G P)
          ((B.comp (gaussianSelectedScale p x)) g) ∂stdGaussian (FiniteStateGaussianInput (Edge m))
        rw [scaledSpinMoment_integral V a L D.s G.tree (B.comp (gaussianSelectedScale p x)),
          rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D (R x) (hr x) G P hmass, hV, hB]
        rfl
      have hN : rootNormalizer (R x) * F j x / W = N x := by
        change rootNormalizer (R x) * rowTestValue D (R x) (mesh.tree X.history.original j) X.test / W = _
        rw [← rowTestValue_sameMeets D (R x) (hr x) G _ X.test hMeet]
        exact hEqP X.test
      have hOne : rowTestValue D (R x) G (fun _ => 1) = 1 := by
        let := (normalizedRowLawsV3.1 m (R x) (hr x)).2.2.2.2.2.2.2
          G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
        simp [rowTestValue]
      have hZn : rootNormalizer (R x) / W = Z x := by
        have h := hEqP (fun _ => 1)
        change rootNormalizer (R x) * rowTestValue D (R x) G (fun _ => 1) / W = Z x at h
        simpa only [hOne, mul_one] using h
      apply (eq_div_iff (hZpos x hx).ne').mpr
      rw [← hN, ← hZn]
      ring
    let score := fun x => (dN x * Z x - N x * dZ x) / (Z x)^2
    have cN : ContinuousOn N (Icc 0 1) := fun x hx => (hdN x hx).1.continuousWithinAt
    have cZ : ContinuousOn Z (Icc 0 1) := fun x hx => (hdZ x hx).1.continuousWithinAt
    refine ⟨score, ((hcN.mul cZ).sub (cN.mul hcZ)).div (cZ.pow 2)
      (fun x hx => pow_ne_zero 2 (hZpos x hx).ne'), fun x hx => ?_⟩
    refine ⟨(((hdN x hx).1.div (hdZ x hx).1 (hZpos x hx).ne').congr
      (fun y hy => hEq y hy) (hEq x hx)), ?_⟩
    have hnum : ‖dN x * Z x - N x * dZ x‖ ≤ M*M + M*M := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul (hdN x hx).2.1 (hdZ x hx).2.2.1 (norm_nonneg _) hM)
        (mul_le_mul (hdN x hx).2.2.1 (hdZ x hx).2.1 (norm_nonneg _) hM)
    change ‖(dN x * Z x - N x * dZ x) / (Z x)^2‖ ≤ _
    rw [norm_div, norm_pow, Real.norm_of_nonneg (hZpos x hx).le]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hδ.le (hZ x hx) _))
  refine ⟨fun j => ?_, ⟨bound, fun j x hx => ?_⟩⟩
  · obtain ⟨score, hc, hd⟩ := hFinite j
    refine ⟨fun x hx => (hd x hx).1.differentiableWithinAt, hc.congr (fun x hx => ?_)⟩
    exact (hd x hx).1.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  · obtain ⟨score, hc, hd⟩ := hFinite j
    change ‖derivWithin (F j) (Icc 0 1) x‖ ≤ bound
    rw [(hd x hx).1.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    exact (hd x hx).2

end SKUpper.W.K_marked_incident_normalized_finite_control_58ddb491583b
