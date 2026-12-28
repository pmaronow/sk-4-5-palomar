module
public import KLaterTwigMoments
public import KCompactTwigIntegrate
public import KScalarRunPrice

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def wrapScalarTwig (left : Bool) (q : Paper.Overlap) (other : X) (T : CompactTree X) : CompactTree X :=
  if left then fork₂ q T (.twig other) else fork₂ q (.twig other) T

theorem scalarRootValue_wrapScalarTwig (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (left : Bool) (q : Paper.Overlap) (o : X) (T : CompactTree X) :
    scalarRootValue β μ (wrapScalarTwig left q o T) =
      ∫ ω, scalarMagnetization β μ q (optimalStateReal β μ ω q)*
        scalarTreeValue β μ q T (optimalStateReal β μ ω q) ∂canonicalBrownianMeasure := by
  cases left
  · rw [←scalarRootValue_branchAt_mean β hβ μ q o T]
    simp only [wrapScalarTwig,Bool.false_eq_true,ite_false,scalarRootValue,fork₂,CompactTree.branchAt,
      scalarTreeValue,scalarForestValue,mul_one]
    congr 1
    funext b
    exact mul_comm _ _
  · exact scalarRootValue_branchAt_mean β hβ μ q o T

theorem laterSplit_wrap_level (left : Bool) (q : Paper.Overlap) (other x y : X)
    (hx : x ≠ other) (hy : y ≠ other) (T : CompactTree X) (hTx : x ∈ T.labels) (hTy : y ∈ T.labels) :
    (wrapScalarTwig left q other T).sharedLevel x y = T.sharedLevel x y := by
  cases left <;>
    simp [wrapScalarTwig,fork₂,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
      CompactTree.labels,CompactTree.twig,hx,hy,hTx,hTy]

theorem laterSplit_wrap_leaf (left : Bool) (q : Paper.Overlap) (other x y : X)
    (hx : x ≠ other) (T : CompactTree X) :
    (wrapScalarTwig left q other T).shareLeaf x y ↔ T.shareLeaf x y := by
  cases left <;>
    simp [wrapScalarTwig,fork₂,CompactTree.shareLeaf,CompactTree.shareLeafForest,
      CompactTree.twig,hx]

def laterRootTwigDensity (β : ℝ) (μ : Paper.ParisiMeasure) (q z : Paper.Overlap) : ℝ :=
  (-kernelSampleMagnetization β μ gradientSquare q z-
    parisiCDF μ q*conditionalSquareProduct β μ q z q)

private theorem laterRootTwigDensity_eq_mean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q z : Paper.Overlap) (hqz : q ≤ z) :
    laterRootTwigDensity β μ q z =
      ∫ ω, scalarMagnetization β μ q (optimalStateReal β μ ω q)*
        (-(conditionalDerivative β μ gradientSquare q z (optimalStateReal β μ ω q)+
          parisiCDF μ q*scalarMagnetization β μ q (optimalStateReal β μ ω q)*
            conditionalMoment β μ gradientSquare q z (optimalStateReal β μ ω q))) ∂canonicalBrownianMeasure := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω q
  let M₀ (ω : Paper.BrownianSample) := scalarMagnetization β μ q (V ω)
  let U (ω : Paper.BrownianSample) := conditionalDerivative β μ gradientSquare q z (V ω)
  let L (ω : Paper.BrownianSample) := conditionalMoment β μ gradientSquare q z (V ω)
  let A := parisiCDF μ q
  have hV : Measurable V := measurable_optimalStateReal_time β hβ μ q.property
  have hX : Continuous (fun y : ℝ => (q,y)) := by fun_prop
  have hY : Continuous (fun y : ℝ => (q,z,y)) := by fun_prop
  have hM : Measurable M₀ := ((continuous_scalarMagnetization β μ).comp hX).measurable.comp hV
  have hUm : Measurable U := ((continuous_conditionalDerivative β hβ μ gradientSquare).comp hY).measurable.comp hV
  have hLm : Measurable L := ((continuous_conditionalMoment β μ gradientSquare).comp hY).measurable.comp hV
  have hM₀ (ω : Paper.BrownianSample) : ‖M₀ ω‖ ≤ 1 := scalarMagnetization_bound β μ q (V ω)
  have hUi : Integrable (fun ω => M₀ ω*U ω) canonicalBrownianMeasure :=
    (integrable_const (kernelBound β gradientSquare)).mono' (hM.mul hUm).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hM₀ ω)).trans
          (conditionalDerivative_bound β μ gradientSquare q z (V ω)))
  have hLi : Integrable (fun ω => (M₀ ω)^2*L ω) canonicalBrownianMeasure :=
    (integrable_const (uniformPolynomialMomentBound β gradientSquare)).mono'
      ((hM.pow_const 2).mul hLm).aestronglyMeasurable (.of_forall fun ω => by
        rw [norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hM₀ ω))).trans
          (conditionalMoment_bound β μ gradientSquare q z (V ω)))
  have hEU : (∫ ω, M₀ ω*U ω ∂canonicalBrownianMeasure) = kernelSampleMagnetization β μ gradientSquare q z := by
    have hq : kernelLevel (q:ℝ) = q := projIcc_of_mem zero_le_one q.property
    have hz : kernelLevel (z:ℝ) = z := projIcc_of_mem zero_le_one z.property
    simp only [kernelSampleMagnetization,productExpectation,kernelSample,hq,hz,max_eq_right hqz,
      M,jetProcess,parisiSpatialJet_one,M₀,U,V,scalarMagnetization]
  have hEL : (∫ ω, (M₀ ω)^2*L ω ∂canonicalBrownianMeasure) = conditionalSquareProduct β μ q z q := by
    simp only [conditionalSquareProduct,show kernelLevel (q:ℝ) = q from projIcc_of_mem zero_le_one q.property,
      max_self,max_eq_right hqz,conditionalMoment_gradientSquare_self β hβ μ,M₀,L,V]
  have he (ω : Paper.BrownianSample) :
      M₀ ω* (-(U ω+A*M₀ ω*L ω)) = -(M₀ ω*U ω)-A*((M₀ ω)^2*L ω) := by ring
  change laterRootTwigDensity β μ q z = ∫ ω, M₀ ω*(-(U ω+A*M₀ ω*L ω)) ∂canonicalBrownianMeasure
  simp_rw [he]
  rw [integral_sub (f := fun ω => -(M₀ ω*U ω)) (g := fun ω => A*((M₀ ω)^2*L ω))
    hUi.neg (hLi.const_mul _),integral_const_mul]
  have hn : (∫ ω, -(M₀ ω*U ω) ∂canonicalBrownianMeasure) =
      -(∫ ω, M₀ ω*U ω ∂canonicalBrownianMeasure) := integral_neg _
  rw [hn,hEU,hEL,laterRootTwigDensity]

set_option maxHeartbeats 850000 in

theorem scalarRun_later_rootTwig (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (left : Bool)
    (o other x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o) (hxother : x ≠ other) (hyother : y ≠ other)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (hCDF : ∀ z ∈ Ioc q 1, W z ≠ 0 → ∀ t ∈ Ioo (q:ℝ) (z:ℝ), ContinuousAt (parisiCDF μ) t)
    (hAtom : ∀ z ∈ Ioc q 1, W z ≠ 0 → (μ:Measure Paper.Overlap) {z} = 0) :
    CompactTree.run (nativeScalarWeights μ s) q [x,y] (.twig o)
        (fun T => laterSplitTest q x y W (scalarRootValue β μ) (wrapScalarTwig left q other T)) =
      ∫ z in Ioc q 1, W z*laterRootTwigDensity β μ q z ∂parisiFreeMeasure μ s := by
  let η := parisiFreeMeasure μ s
  let ν := η.restrict (Ioc q 1)
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω q
  let M₀ (ω : Paper.BrownianSample) := scalarMagnetization β μ q (V ω)
  let g (T : CompactTree X) := laterSplitTest q x y W (fun _ => 1) T
  let f (ω : Paper.BrownianSample) (T : CompactTree X) := M₀ ω*(g T*scalarTreeValue β μ q T (V ω))
  have hgate : CompactPayoffMeasurable g := laterSplitTest_measurable (fun _ => measurable_const) q x y W hW
  have hgateb (T : CompactTree X) : ‖g T‖ ≤ B := by
    simpa only [one_mul,mul_one] using laterSplitTest_bound q x y W (fun _ => 1)
      hB zero_le_one hWb (fun _ => by simp) T
  have hV : Measurable V := measurable_optimalStateReal_time β hβ μ q.property
  have hM : Measurable M₀ := ((continuous_scalarMagnetization β μ).comp
    (show Continuous (fun y : ℝ => (q,y)) from continuous_const.prodMk continuous_id)).measurable.comp hV
  have hM₀ (ω : Paper.BrownianSample) : ‖M₀ ω‖ ≤ 1 := scalarMagnetization_bound β μ q (V ω)
  have hf : TreeTestMeasurable f := by
    intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
    have hc : Continuous (fun p : clocks S×ℝ => ((μ,q,p.2),p.1) : _ → ScalarTreeParameters×clocks S) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
    have h : Measurable (fun p : Paper.BrownianSample×clocks S => (p.2,V p.1)) :=
      measurable_snd.prodMk (hV.comp measurable_fst)
    let hG (p : Paper.BrownianSample×clocks S) := ((),p.2)
    have hGm : Measurable hG := measurable_const.prodMk measurable_snd
    exact (hM.comp measurable_fst).mul (((hgate S).comp hGm).mul
      (((continuous_scalarTreeValue_of_shape β S).comp hc).measurable.comp h))
  have hfb (ω : Paper.BrownianSample) (T : CompactTree X) : ‖f ω T‖ ≤ B := by
    unfold f
    rw [norm_mul,norm_mul]
    exact ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hM₀ ω)).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((scalarTreeValue_control β μ T q).2 (V ω)))).trans (hgateb T)
  have hcongr (T : CompactTree X) (hT : T.labels = y ::ₘ x ::ₘ o ::ₘ 0) :
      laterSplitTest q x y W (scalarRootValue β μ) (wrapScalarTwig left q other T) =
        ∫ ω, f ω T ∂canonicalBrownianMeasure := by
    have hTx : x ∈ T.labels := by rw [hT]; simp
    have hTy : y ∈ T.labels := by rw [hT]; simp
    have hlev := laterSplit_wrap_level left q other x y hxother hyother T hTx hTy
    have hleaf := laterSplit_wrap_leaf left q other x y hxother T
    unfold laterSplitTest f g
    rw [hlev,hleaf,scalarRootValue_wrapScalarTwig β hβ μ left q other T]
    split_ifs with h
    · simp [laterSplitTest,h.1,h.2]
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun ω => by dsimp only [M₀,V]; ring
    · simp [laterSplitTest,h]
  rw [CompactTree.runTwoTwig_congr_on_labels w q o x y _ _ hcongr,
    CompactTree.runTwoTwig_integral canonicalBrownianMeasure w (nativeScalarWeights_bounded μ s hs)
      hB (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
      q o x y f hf hfb]
  let F (ω : Paper.BrownianSample) (z : Paper.Overlap) :=
    W z*(M₀ ω*(-(conditionalDerivative β μ gradientSquare q z (V ω)+
      parisiCDF μ q*M₀ ω*conditionalMoment β μ gradientSquare q z (V ω))))
  have hPoint (ω : Paper.BrownianSample) : CompactTree.run w q [x,y] (.twig o) (f ω) =
      ∫ z, F ω z ∂ν := by
    have he (T : CompactTree X) : f ω T =
        M₀ ω*laterSplitTest q x y W (fun U => scalarTreeValue β μ q U (V ω)) T := by
      unfold f g laterSplitTest
      split_ifs <;> simp
    simp only [CompactTree.run]
    simp_rw [he,CompactTree.choose_mulConst]
    change M₀ ω*CompactTree.run w q [x,y] (.twig o)
      (laterSplitTest q x y W (fun U => scalarTreeValue β μ q U (V ω))) = _
    rw [scalarRun_later_twig β hβ μ s hs hμ q o x y hxy hxo hyo (V ω) W hW hB hWb hCDF hAtom,
      ←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by unfold F; ring
  have hFu : Measurable (Function.uncurry F) := by
    have harg : Measurable (fun p : Paper.BrownianSample×Paper.Overlap => (q,p.2,V p.1)) :=
      measurable_const.prodMk (measurable_snd.prodMk (hV.comp measurable_fst))
    have hU := (continuous_conditionalDerivative β hβ μ gradientSquare).measurable.comp harg
    have hL := (continuous_conditionalMoment β μ gradientSquare).measurable.comp harg
    have hm : Measurable (fun p : Paper.BrownianSample×Paper.Overlap => M₀ p.1) :=
      hM.comp measurable_fst
    exact (hW.comp measurable_snd).mul (hm.mul ((hU.add ((measurable_const.mul hm).mul hL)).neg))
  have hFi : Integrable (Function.uncurry F) (canonicalBrownianMeasure.prod ν) := by
    refine (integrable_const (B*(kernelBound β gradientSquare+uniformPolynomialMomentBound β gradientSquare))).mono'
      hFu.aestronglyMeasurable (.of_forall fun z => ?_)
    unfold Function.uncurry F
    rw [norm_mul,norm_mul,norm_neg]
    refine mul_le_mul (hWb _) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
    refine (mul_le_of_le_one_left (norm_nonneg _) (hM₀ _)).trans ?_
    refine (norm_add_le _ _).trans (add_le_add (conditionalDerivative_bound β μ gradientSquare q z.2 _) ?_)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ q)]
    have ha : parisiCDF μ q*‖M₀ z.1‖ ≤ 1 :=
      (mul_le_of_le_one_right (parisiCDF_nonneg μ q) (hM₀ _)).trans (parisiCDF_le_one μ q)
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (conditionalMoment_bound β μ gradientSquare q z.2 (V z.1))
  simp_rw [hPoint]
  rw [integral_integral_swap hFi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only [F]
  rw [integral_const_mul,←laterRootTwigDensity_eq_mean β hβ μ q z hz.1.le]

end
end SKSharp.Scalar
