module
public import KLaterRootTwig

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem conditionalSquareProduct_symm (β : ℝ) (μ : Paper.ParisiMeasure)
    (q z : Paper.Overlap) (r : ℝ) :
    conditionalSquareProduct β μ q z r = conditionalSquareProduct β μ z q r := by
  unfold conditionalSquareProduct
  simp only [mul_comm]

theorem conditionalSquareProduct_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (q z : Paper.Overlap) (r : ℝ) :
    ‖conditionalSquareProduct β μ q z r‖ ≤ (uniformPolynomialMomentBound β gradientSquare)^2 := by
  simpa only [conditionalSquareProduct,productExpectation,pow_two] using
    (productExpectation_bound (uniformPolynomialMomentBound_nonneg β gradientSquare)
      (fun ω => conditionalMoment_bound β μ gradientSquare (kernelLevel r)
        (max (kernelLevel r) q) (optimalStateReal β μ ω (kernelLevel r)))
      (fun ω => conditionalMoment_bound β μ gradientSquare (kernelLevel r)
        (max (kernelLevel r) z) (optimalStateReal β μ ω (kernelLevel r))))

private theorem scalarTreeValue_pair_clipped (β : ℝ) (μ : Paper.ParisiMeasure)
    (r q : Paper.Overlap) (v : ℝ) :
    scalarTreeValue β μ r (scalarPairTree () () q) v =
      conditionalMoment β μ gradientSquare r (max r q) v := by
  have he : scalarTreeValue β μ r (scalarPairTree () () q) v =
      scalarTreeValue β μ r (scalarPairTree () () (max r q)) v := by
    change compactTransition β μ r q (scalarForestValue β μ (max r q) _) v =
      compactTransition β μ r (max r q) (scalarForestValue β μ (max r (max r q)) _) v
    simp only [compactTransition,max_eq_right (le_max_left r q)]
  rw [he,scalarTreeValue_pair β μ r (max r q) (le_max_left r q)]

private theorem scalarRootValue_pairCommonBirth_clipped (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (r q z : Paper.Overlap) :
    scalarRootValue β μ (scalarPairCommonBirth r z q () () () ()) = conditionalSquareProduct β μ q z r := by
  let F (b : ℝ) := scalarForestValue β μ r (.cons (scalarPairTree () () q) (.cons (scalarPairTree () () z) .nil)) b
  have hF := scalarForestValue_control β μ (.cons (scalarPairTree () () q) (.cons (scalarPairTree () () z) .nil)) r
  have he : scalarRootValue β μ (scalarPairCommonBirth r z q () () () ()) = compactTransition β μ 0 r F 0 := by
    simp only [scalarRootValue,scalarPairCommonBirth,fork₂,scalarTreeValue,
      max_eq_right (show (0:Paper.Overlap) ≤ r from r.property.1),F]
  rw [he,scalarTransition_root_expectation β hβ μ r hF.1.measurable hF.2]
  unfold conditionalSquareProduct
  simp only [kernelLevel,projIcc_of_mem zero_le_one r.property]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    simp only [scalarForestValue,mul_one,scalarTreeValue_pair_clipped]

set_option maxHeartbeats 600000 in
theorem continuous_conditionalSquareProduct_joint (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (fun v : Paper.Overlap×Paper.Overlap×ℝ => conditionalSquareProduct β μ v.1 v.2.1 v.2.2) := by
  let l : CompactShape Unit := .leaf (() ::ₘ 0)
  let tree : CompactShape Unit := .fork (.cons l (.cons l .nil))
  let S : CompactShape Unit := .fork (.cons tree (.cons tree .nil))
  let c (v : Paper.Overlap×Paper.Overlap×ℝ) : clocks S :=
    (kernelLevel v.2.2,((v.1,((),((),()))),((v.2.1,((),((),()))),())))
  have hc : Continuous c := by
    exact ((continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).comp
      (continuous_snd.comp continuous_snd)).prodMk
      ((continuous_fst.prodMk continuous_const).prodMk
        (((continuous_fst.comp continuous_snd).prodMk continuous_const).prodMk continuous_const))
  have hEq (v : Paper.Overlap×Paper.Overlap×ℝ) :
      scalarRootValue β μ (realize S (c v)) = conditionalSquareProduct β μ v.1 v.2.1 v.2.2 := by
    change scalarRootValue β μ (scalarPairCommonBirth (kernelLevel v.2.2) v.2.1 v.1 () () () ()) = _
    rw [scalarRootValue_pairCommonBirth_clipped β hβ μ]
    have hπ : kernelLevel (kernelLevel v.2.2 : ℝ) = kernelLevel v.2.2 :=
      projIcc_of_mem zero_le_one (kernelLevel v.2.2).property
    simp only [conditionalSquareProduct,hπ]
  simpa only [Function.comp_def,hEq] using (continuous_scalarRootValue_of_shape β μ S).comp hc

theorem scalarRootValue_pairLaterAtFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q z : Paper.Overlap) (hqz : q ≤ z) (o p x y : X) :
    scalarRootValue β μ (scalarPairLaterAtFork q z o p x y) = conditionalSquareProduct β μ q z q := by
  let F (b : ℝ) := scalarForestValue β μ q (.cons (scalarPairTree x y z) (.cons (.twig o) (.cons (.twig p) .nil))) b
  have hF := scalarForestValue_control β μ (.cons (scalarPairTree x y z) (.cons (.twig o) (.cons (.twig p) .nil))) q
  have he : scalarRootValue β μ (scalarPairLaterAtFork q z o p x y) = compactTransition β μ 0 q F 0 := by
    simp only [scalarRootValue,scalarPairLaterAtFork,fork₃,scalarTreeValue,
      max_eq_right (show (0:Paper.Overlap) ≤ q from q.property.1),F]
  rw [he,scalarTransition_root_expectation β hβ μ q hF.1.measurable hF.2]
  unfold conditionalSquareProduct
  simp only [kernelLevel,projIcc_of_mem zero_le_one q.property,max_self,max_eq_right hqz]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    simp only [scalarForestValue,scalarTreeValue_twig,mul_one,scalarTreeValue_pair β μ q z hqz,
      conditionalMoment_gradientSquare_self β hβ μ]
    ring

def laterBinaryScalarDensity (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ) (q z : Paper.Overlap) : ℝ :=
  (-2*kernelSampleMagnetization β μ gradientSquare q z-
    parisiCDF μ q*conditionalSquareProduct β μ q z q+
    ∫ r in Ioo (0:Paper.Overlap) q, conditionalSquareProduct β μ q z r ∂parisiFreeMeasure μ s)

private theorem scalarIntegrable_laterTerms (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (q : Paper.Overlap) (W : Paper.Overlap → ℝ) (hW : Measurable W)
    {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B) :
    (IntegrableOn (fun z => W z*kernelSampleMagnetization β μ gradientSquare q z)
        (Ioc q 1) (parisiFreeMeasure μ s)) ∧
    (IntegrableOn (fun z => W z*conditionalSquareProduct β μ q z q) (Ioc q 1) (parisiFreeMeasure μ s)) ∧
    (Integrable (Function.uncurry (fun (r z : Paper.Overlap) => W z*conditionalSquareProduct β μ q z r))
      (((parisiFreeMeasure μ s).restrict (Ioo 0 q)).prod ((parisiFreeMeasure μ s).restrict (Ioc q 1)))) := by
  let A := kernelBound β gradientSquare
  let C := (uniformPolynomialMomentBound β gradientSquare)^2
  have hM : Measurable (fun z : Paper.Overlap => kernelSampleMagnetization β μ gradientSquare q z) :=
    ((continuous_kernelSampleMagnetization β hβ μ gradientSquare).comp
      (continuous_const.prodMk continuous_subtype_val)).measurable
  have hMb (z : Paper.Overlap) : ‖kernelSampleMagnetization β μ gradientSquare q z‖ ≤ A := by
    have Hb (ω : Paper.BrownianSample) : ‖M β μ (kernelLevel (q:ℝ)) ω‖ ≤ 1 := by
      simp only [M,jetProcess,parisiSpatialJet_one]
      exact norm_parisiGradient_le_one β μ _
    simpa only [kernelSampleMagnetization,kernelBound,one_mul,A] using
      (productExpectation_bound zero_le_one Hb (kernelSample_bound β μ gradientSquare q z))
  have hL : Measurable (fun z : Paper.Overlap => conditionalSquareProduct β μ q z q) :=
    ((continuous_conditionalSquareProduct_joint β hβ μ).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).measurable
  have hQ : Measurable (fun v : Paper.Overlap×Paper.Overlap => conditionalSquareProduct β μ q v.2 v.1) :=
    ((continuous_conditionalSquareProduct_joint β hβ μ).comp
      (continuous_const.prodMk (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))).measurable
  refine ⟨?_,?_,?_⟩
  · exact (integrable_const (B*A)).mono' (hW.mul hM).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hWb _) (hMb _) (norm_nonneg _) hB)
  · exact (integrable_const (B*C)).mono' (hW.mul hL).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hWb _) (conditionalSquareProduct_bound β μ q z q) (norm_nonneg _) hB)
  · exact (integrable_const (B*C)).mono' ((hW.comp measurable_snd).mul hQ).aestronglyMeasurable
      (.of_forall fun v => by
        change ‖W v.2*conditionalSquareProduct β μ q v.2 v.1‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hWb _) (conditionalSquareProduct_bound β μ q v.2 v.1) (norm_nonneg _) hB)

theorem integrableOn_laterBinaryScalarDensity (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (q : Paper.Overlap) (W : Paper.Overlap → ℝ) (hW : Measurable W)
    {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B) :
    IntegrableOn (fun z => W z*laterBinaryScalarDensity β μ s q z) (Ioc q 1) (parisiFreeMeasure μ s) := by
  obtain ⟨hM,hP,hC⟩ := scalarIntegrable_laterTerms β hβ μ s q W hW hB hWb
  have hQ := ((hM.const_mul (-2)).sub (hP.const_mul (parisiCDF μ q))).add hC.integral_prod_right
  refine hQ.congr (.of_forall fun z => ?_)
  change (-2*(W z*kernelSampleMagnetization β μ gradientSquare q z)-
    parisiCDF μ q*(W z*conditionalSquareProduct β μ q z q))+
    (∫ r in Ioo (0:Paper.Overlap) q, W z*conditionalSquareProduct β μ q z r ∂parisiFreeMeasure μ s) = _
  rw [integral_const_mul]
  unfold laterBinaryScalarDensity
  ring

set_option maxHeartbeats 900000 in

theorem scalarRun_later_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (hCDF : ∀ z ∈ Ioc q 1, W z ≠ 0 → ∀ t ∈ Ioo (q:ℝ) (z:ℝ), ContinuousAt (parisiCDF μ) t)
    (hAtom : ∀ z ∈ Ioc q 1, W z ≠ 0 → (μ:Measure Paper.Overlap) {z} = 0) :
    CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
      (laterSplitTest q x y W (scalarRootValue β μ)) =
      ∫ z in Ioc q 1, W z*laterBinaryScalarDensity β μ s q z ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let η := parisiFreeMeasure μ s
  let F := scalarRootValue (X:=X) β μ
  let M (z : Paper.Overlap) := W z*kernelSampleMagnetization β μ gradientSquare q z
  let P (z : Paper.Overlap) := W z*conditionalSquareProduct β μ q z q
  let C (r z : Paper.Overlap) := W z*conditionalSquareProduct β μ q z r
  obtain ⟨hMi,hPi,hCi⟩ := scalarIntegrable_laterTerms β hβ μ s q W hW hB hWb
  have hP : (∫ z in Ioc q 1, W z*F (scalarPairLaterAtFork q z o p x y) ∂η) = ∫ z in Ioc q 1, P z ∂η := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    dsimp only [P,F]
    rw [scalarRootValue_pairLaterAtFork β hβ μ q z hz.1.le]
  have hC : (∫ r in Ioo 0 q, ∫ z in Ioc q 1, W z*F (scalarPairCommonBirth r z q o p x y) ∂η ∂η) =
      ∫ z in Ioc q 1, ∫ r in Ioo 0 q, C r z ∂η ∂η := by
    calc
      _ = ∫ r in Ioo (0:Paper.Overlap) q, ∫ z in Ioc q 1, C r z ∂η ∂η := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        dsimp only [C,F]
        rw [scalarRootValue_pairCommonBirth β hβ μ r z q (hr.2.trans hz.1).le hr.2.le,conditionalSquareProduct_symm]
      _ = _ := integral_integral_swap hCi
  rw [run_later_binary_raw w 0 q o p x y hxy hxo hxp hyo hyp W F]
  change CompactTree.run w q [x,y] (.twig o)
      (fun U => laterSplitTest q x y W F (wrapScalarTwig true q p U))+
    CompactTree.run w q [x,y] (.twig p)
      (fun U => laterSplitTest q x y W F (wrapScalarTwig false q o U))-
    (w.left q-2*w.right q)*(∫ z in Ioc q 1, W z*F (scalarPairLaterAtFork q z o p x y) ∂η)+
    (∫ r in Ioo 0 q, ∫ z in Ioc q 1, W z*F (scalarPairCommonBirth r z q o p x y) ∂η ∂η) = _
  rw [scalarRun_later_rootTwig β hβ μ s hs hμ q true o p x y hxy hxo hyo hxp hyp W hW hB hWb hCDF hAtom,
    scalarRun_later_rootTwig β hβ μ s hs hμ q false p o x y hxy hxp hyp hxo hyo W hW hB hWb hCDF hAtom,
    hP,hC,nativeScalarWeights_left_eq_right μ s q hq]
  change (∫ z in Ioc q 1, W z*laterRootTwigDensity β μ q z ∂η)+
    (∫ z in Ioc q 1, W z*laterRootTwigDensity β μ q z ∂η)-
    (parisiCDF μ q-2*parisiCDF μ q)*(∫ z in Ioc q 1, P z ∂η)+
    (∫ z in Ioc q 1, ∫ r in Ioo 0 q, C r z ∂η ∂η) = _
  have he (z : Paper.Overlap) : W z*laterRootTwigDensity β μ q z = -M z-parisiCDF μ q*P z := by
    unfold laterRootTwigDensity M P
    ring
  simp_rw [he]
  have hN : (∫ z in Ioc q 1, -M z ∂η) = -(∫ z in Ioc q 1, M z ∂η) := integral_neg _
  rw [integral_sub (f := fun z => -M z) (g := fun z => parisiCDF μ q*P z)
    hMi.neg (hPi.const_mul _),integral_const_mul,hN]
  have hTotal : (∫ z in Ioc q 1, (-2*M z-parisiCDF μ q*P z)+
      (∫ r in Ioo 0 q,C r z ∂η) ∂η) =
      (-2)*(∫ z in Ioc q 1,M z ∂η)-parisiCDF μ q*(∫ z in Ioc q 1,P z ∂η)+
        (∫ z in Ioc q 1, ∫ r in Ioo 0 q,C r z ∂η ∂η) := by
    have hA : IntegrableOn (fun z => -2*M z-parisiCDF μ q*P z) (Ioc q 1) η :=
      (hMi.const_mul (-2)).sub (hPi.const_mul _)
    have hB' : IntegrableOn (fun z => ∫ r in Ioo 0 q,C r z ∂η) (Ioc q 1) η := hCi.integral_prod_right
    rw [integral_add hA hB',integral_sub (f := fun z => -2*M z) (g := fun z => parisiCDF μ q*P z)
      (hMi.const_mul _) (hPi.const_mul _),integral_const_mul,integral_const_mul]
  calc
    _ = ∫ z in Ioc q 1, (-2*M z-parisiCDF μ q*P z)+(∫ r in Ioo 0 q,C r z ∂η) ∂η := by
      rw [hTotal]
      ring
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z _
      dsimp only [M,P,C,laterBinaryScalarDensity]
      rw [integral_const_mul]
      ring

end
end SKSharp.Scalar
