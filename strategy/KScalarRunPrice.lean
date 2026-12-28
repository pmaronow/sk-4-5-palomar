module
public import KEarlierReassembly
public import KScalarNativeWeights

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarRootValue_branchAt_mean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (z : Paper.Overlap) (x : X) (T : CompactTree X) :
    scalarRootValue β μ (CompactTree.branchAt z x T) =
      ∫ ω, scalarMagnetization β μ z (optimalStateReal β μ ω z)*
        scalarTreeValue β μ z T (optimalStateReal β μ ω z) ∂canonicalBrownianMeasure := by
  let cs : CompactForest X := .cons T (.cons (.twig x) .nil)
  have h := scalarForestValue_control β μ cs z
  change compactTransition β μ 0 z (scalarForestValue β μ (max 0 z) cs) 0 = _
  rw [max_eq_right (show (0:Paper.Overlap) ≤ z from z.property.1),
    scalarTransition_root_expectation β hβ μ z h.1.measurable h.2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [cs,scalarForestValue,scalarTreeValue_twig,mul_one]
  exact mul_comm _ _

theorem scalarRootValue_choose_branchAt (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (z : Paper.Overlap) (x y : X) (T : CompactTree X) :
    CompactTree.choose (nativeScalarWeights μ s) x z T (fun U => scalarRootValue β μ (CompactTree.branchAt z y U)) =
      ∫ ω, scalarMagnetization β μ z (optimalStateReal β μ ω z)*
        CompactTree.choose (nativeScalarWeights μ s) x z T
          (fun U => scalarTreeValue β μ z U (optimalStateReal β μ ω z)) ∂canonicalBrownianMeasure := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω z
  let M₀ (ω : Paper.BrownianSample) := scalarMagnetization β μ z (V ω)
  let F (ω : Paper.BrownianSample) (U : CompactTree X) := M₀ ω*scalarTreeValue β μ z U (V ω)
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  have hV : Measurable V := measurable_optimalStateReal_time β hβ μ z.property
  have hM : Measurable M₀ := by
    have hh : Continuous (fun y : ℝ => (z,y)) := continuous_const.prodMk continuous_id
    exact ((continuous_scalarMagnetization β μ).comp hh).measurable.comp hV
  have hF : TreeTestMeasurable F := by
    intro U
    let _ : BorelSpace (clocks U) := clockBorel U
    let _ : SecondCountableTopology (clocks U) := clockSecondCountable U
    have hc : Continuous (fun p : clocks U×ℝ => ((μ,z,p.2),p.1) : _ → ScalarTreeParameters×clocks U) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
    have h : Measurable (fun p : Paper.BrownianSample×clocks U => (p.2,V p.1)) :=
      measurable_snd.prodMk (hV.comp measurable_fst)
    exact (hM.comp measurable_fst).mul (((continuous_scalarTreeValue_of_shape β U).comp hc).measurable.comp h)
  have hB (ω : Paper.BrownianSample) (U : CompactTree X) : ‖F ω U‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_mul (scalarMagnetization_bound β μ z (V ω)) ((scalarTreeValue_control β μ U z).2 (V ω))
      (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  simp_rw [scalarRootValue_branchAt_mean β hβ μ z y]
  change CompactTree.choose w x z T (fun U => ∫ ω, F ω U ∂canonicalBrownianMeasure) = _
  rw [CompactTree.choose_integral canonicalBrownianMeasure w (nativeScalarWeights_bounded μ s hs)
    zero_le_one (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
    x z T F hF hB]
  simp only [F,CompactTree.choose_mulConst,M₀,V,w]

private theorem setIntegral_Iio_root (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (z : Paper.Overlap) (hz : (0:Paper.Overlap) < z) (F : Paper.Overlap → ℝ) (hF : Integrable F ν) :
    (∫ r in Iio z, F r ∂ν) =
      ν.real {(0:Paper.Overlap)}*F 0+(∫ r in Ioo 0 z, F r ∂ν) := by
  have hset : ({(0:Paper.Overlap)} : Set Paper.Overlap) ∪ Ioo 0 z = Iio z := by
    ext r
    change r = 0 ∨ (0 < r ∧ r < z) ↔ r < z
    have hr : (0:Paper.Overlap) ≤ r := r.property.1
    exact ⟨fun hh => hh.elim (fun h => h ▸ hz) And.right,
      fun h => (eq_or_lt_of_le hr).elim (fun hh => Or.inl hh.symm) (fun hh => Or.inr ⟨hh,h⟩)⟩
  have hd : Disjoint ({(0:Paper.Overlap)} : Set Paper.Overlap) (Ioo 0 z) := by
    apply disjoint_left.mpr
    intro r h hr
    have hr' : r = 0 := h
    exact (ne_of_gt hr.1) hr'
  rw [←hset,setIntegral_union hd measurableSet_Ioo hF.integrableOn hF.integrableOn,integral_singleton,smul_eq_mul]

private theorem pairCommonBirth_integrable (β : ℝ) (μ : Paper.ParisiMeasure)
    (ν : Measure Paper.Overlap) [IsFiniteMeasure ν] (z q : Paper.Overlap) (o p x y : X) :
    Integrable (fun r => scalarRootValue β μ (scalarPairCommonBirth r z q o p x y)) ν := by
  let B₀ : CompactShape X := .fork (.cons (.leaf (o ::ₘ 0)) (.cons (.leaf (p ::ₘ 0)) .nil))
  let B₁ : CompactShape X := .fork (.cons (.leaf (x ::ₘ 0)) (.cons (.leaf (y ::ₘ 0)) .nil))
  let S : CompactShape X := .fork (.cons B₀ (.cons B₁ .nil))
  let c (r : Paper.Overlap) : clocks S := (r,((q,((),((),()))),((z,((),((),()))),())))
  have hc : Continuous c := continuous_id.prodMk continuous_const
  let _ : BorelSpace (clocks S) := clockBorel S
  refine (integrable_const (1:ℝ)).mono'
    (((continuous_scalarRootValue_of_shape β μ S).comp hc).measurable.aestronglyMeasurable) ?_
  exact .of_forall fun r => scalarRootValue_bound β μ (scalarPairCommonBirth r z q o p x y)

theorem earlierBinaryDensity_scalarRoot (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (z q : Paper.Overlap) (hz : (0:Paper.Overlap) < z) (o p x y : X) :
    earlierBinaryDensity (nativeScalarWeights μ s) 0 z q o p x y (scalarRootValue β μ) =
      earlierBinaryScalarChoice β μ s z q o p x y-
        (parisiFreeMeasure μ s).real {(0:Paper.Overlap)}*(Gamma β μ z*Gamma β μ q) := by
  let η := parisiFreeMeasure μ s
  let F (r : Paper.Overlap) := scalarRootValue β μ (scalarPairCommonBirth r z q o p x y)
  have hI := setIntegral_Iio_root η z hz F (pairCommonBirth_integrable β μ η z q o p x y)
  have hRoot : F 0 = Gamma β μ z*Gamma β μ q := by
    unfold F
    rw [scalarRootValue_pairCommonBirth β hβ μ 0 z q (show (0:Paper.Overlap) ≤ z from z.property.1)
      (show (0:Paper.Overlap) ≤ q from q.property.1),show ((0:Paper.Overlap):ℝ)=0 from rfl,
      conditionalSquareProduct_at_root β hβ μ]
  simp only [earlierBinaryDensity,earlierBinaryScalarChoice,
    scalarRootValue_choose_branchAt β hβ μ s hs]
  change _+(∫ r in Ioo 0 z, F r ∂η) = (_+(∫ r in Iio z, F r ∂η))-
    η.real {(0:Paper.Overlap)}*(Gamma β μ z*Gamma β μ q)
  rw [hI,hRoot]
  ring

theorem earlierBinaryDensity_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (z q : Paper.Overlap) (hz : (0:Paper.Overlap) < z) (hzq : z < q) (o p x y : X) :
    earlierBinaryDensity (nativeScalarWeights μ s) 0 z q o p x y (fun _ => 1) =
      earlierBinaryChoiceMass μ s z-(parisiFreeMeasure μ s).real {(0:Paper.Overlap)} := by
  let η := parisiFreeMeasure μ s
  have hI := setIntegral_Iio_root η z hz (fun _ => (1:ℝ)) (integrable_const _)
  have he : η.real (Iio z) = η.real {(0:Paper.Overlap)} + (∫ _ in Ioo 0 z, (1:ℝ) ∂η) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hI
  simp only [earlierBinaryDensity,earlierBinaryChoiceMass,scalarPair_oneMark_const μ s hs hμ z q hzq,mul_one]
  change _+(∫ _ in Ioo 0 z, (1:ℝ) ∂η) = _+η.real (Iio z)-η.real {(0:Paper.Overlap)}
  rw [he]
  ring

private theorem measurable_scalarGamma_on_level (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Measurable (fun q : Paper.Overlap => Gamma β μ q) :=
  (continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)).measurable

private theorem scalarGamma_bound (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    ‖Gamma β μ q‖ ≤ 1 := by
  unfold Gamma
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := canonicalBrownianMeasure) (C := 1) (.of_forall fun ω => by
      simp only [M,jetProcess,parisiSpatialJet_one,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _))

set_option maxHeartbeats 1000000 in

theorem scalarRun_earlier_covariance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap)
    (hCDF : ∀ t ∈ Ioo (0:ℝ) (q:ℝ), ContinuousAt (parisiCDF μ) t)
    (hAtom : ∀ z ∈ Ioo (0:Paper.Overlap) q, (μ:Measure Paper.Overlap) {z} = 0)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B) :
    CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
        (earlierSplitTest q x y W (scalarRootValue β μ))-
      CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
        (earlierSplitTest q x y (fun z => W z*(Gamma β μ z*Gamma β μ q)) (fun _ => 1)) =
      ∫ z in Ioo (0:Paper.Overlap) q, W z*(-(2/β^2)*covarianceKernel β μ (z,q)) ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let Z (z : Paper.Overlap) := W z*(Gamma β μ z*Gamma β μ q)
  have hZm : Measurable Z := hW.mul ((measurable_scalarGamma_on_level β hβ μ).mul_const _)
  have hZb (z : Paper.Overlap) : ‖Z z‖ ≤ B := by
    unfold Z
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hWb z)
    exact (mul_le_of_le_one_right (norm_nonneg _) (scalarGamma_bound β μ q)).trans (scalarGamma_bound β μ z)
  have hw := nativeScalarWeights_bounded μ s hs
  have hL := nativeScalarWeights_left_measurable μ s
  have hR := nativeScalarWeights_right_measurable μ s
  have hC : CompactPayoffMeasurable (fun _ : CompactTree X => (1:ℝ)) := fun _ => measurable_const
  have h₁ := run_earlier_binary_reassembled w hw hL hR 0 q o p x y hxy hxo hxp hyo hyp
    W hW hB hWb (scalarRootValue β μ) (scalarRootValue_testMeasurable β μ) zero_le_one (scalarRootValue_bound β μ)
  have h₂ := run_earlier_binary_reassembled w hw hL hR 0 q o p x y hxy hxo hxp hyo hyp
    Z hZm hB hZb (fun _ => 1) hC zero_le_one (fun _ => by simp)
  rw [h₁.1,h₂.1,←integral_sub h₁.2 h₂.2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hz0 := hAtom z hz
  have hz' := nativeFree_noAtom_of_noAtom μ s hs hμ z hz0
  change W z*earlierBinaryDensity w 0 z q o p x y (scalarRootValue β μ)-
    Z z*earlierBinaryDensity w 0 z q o p x y (fun _ => 1) = _
  rw [earlierBinaryDensity_scalarRoot β hβ μ s hs z q hz.1,
    earlierBinaryDensity_const μ s hs hμ z q hz.1 hz.2]
  have he := earlierBinaryScalarChoice_covariance β hβ μ s hs hμ z q hz.2 hCDF hz0 hq hz' o p x y
  unfold Z
  linear_combination W z*he

end
end SKSharp.Scalar
