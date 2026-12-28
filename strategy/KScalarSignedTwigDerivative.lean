module
public import KScalarPairMarkAtom

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarEvenLeaf_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (o x z : X) (v : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z q (.leaf (x ::ₘ o ::ₘ 0)) (fun T => scalarTreeValue β μ q T v) =
      parisiCDF μ q*scalarMagnetization β μ q v := by
  let w := nativeScalarWeights μ s
  let M := scalarMagnetization β μ q v
  have hLeaf : scalarTreeValue β μ q (.leaf (z ::ₘ x ::ₘ o ::ₘ 0)) v = M := by
    simp [scalarTreeValue,M]
  have hBranch (r : ClockLevel) (hr : r ∈ Ioc q 1) :
      scalarTreeValue β μ q (CompactTree.branchAt r z (.leaf (x ::ₘ o ::ₘ 0))) v = M := by
    change compactTransition β μ q r (scalarForestValue β μ (max q r)
      (.cons (.leaf (x ::ₘ o ::ₘ 0)) (.cons (.twig z) .nil))) v = _
    simp only [max_eq_right hr.1.le,scalarForestValue,scalarTreeValue_twoMarks,scalarTreeValue_twig,
      one_mul,mul_one,compactTransition_magnetization β hβ μ q r hr.1.le,M]
  change CompactTree.choose w z q (.leaf (x ::ₘ o ::ₘ 0)) (fun T => scalarTreeValue β μ q T v) = _
  rw [CompactTree.choose,hLeaf,setIntegral_congr_fun measurableSet_Ioc hBranch,setIntegral_const,smul_eq_mul]
  have hMass := scalarTwig_oneMark_const μ s hs hμ q o z
  change CompactTree.choose w z q (.leaf (o ::ₘ 0)) (fun _ => 1) = _ at hMass
  rw [CompactTree.choose,setIntegral_const,smul_eq_mul,mul_one] at hMass
  rw [←hMass]
  ring

set_option maxHeartbeats 850000 in
private theorem scalarTwigDerivative_integral (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel) (v : ℝ) :
    -(∫ r in Ioc q 1, conditionalDerivative β μ gradientSquare q r v ∂parisiFreeMeasure μ s) =
      parisiSpatialJet β μ 3 q v+2*parisiCDF μ q*scalarMagnetization β μ q v*parisiHessian β μ (q,v) := by
  let η := parisiFreeMeasure μ s
  let ν := η.restrict (Ioc q 1)
  let A := parisiCDF μ q
  let H (b : ℝ) := parisiHessian β μ (q,b)
  let M (b : ℝ) := scalarMagnetization β μ q b
  let L (b : ℝ) (r : Paper.Overlap) := conditionalMoment β μ gradientSquare q r b
  let U (b : ℝ) (r : Paper.Overlap) := conditionalDerivative β μ gradientSquare q r b
  have hL (b : ℝ) : Measurable (L b) := by
    have hc : Continuous (fun r : Paper.Overlap => (q,r,b)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact ((continuous_conditionalMoment β μ gradientSquare).comp hc).measurable
  have hU (b : ℝ) : Measurable (U b) := by
    have hc : Continuous (fun r : Paper.Overlap => (q,r,b)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact ((continuous_conditionalDerivative β hβ μ gradientSquare).comp hc).measurable
  have hi : Integrable (L v) ν :=
    (integrable_const (uniformPolynomialMomentBound β gradientSquare)).mono' (hL v).aestronglyMeasurable
      (.of_forall fun r => conditionalMoment_bound β μ gradientSquare q r v)
  have hdiff : ∀ᵐ r ∂ν, ∀ b ∈ univ, HasDerivAt (fun b => L b r) (U b r) b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr b _
    exact hasDerivAt_conditionalMoment β hβ μ gradientSquare q r hr.1.le b
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := L) (F' := U)
    (bound := fun _ => kernelBound β gradientSquare) (s := univ) (univ_mem : univ ∈ nhds v)
    (.of_forall fun b => (hL b).aestronglyMeasurable) hi (hU v).aestronglyMeasurable
    (.of_forall fun r b _ => conditionalDerivative_bound β μ gradientSquare q r b) (integrable_const _) hdiff).2
  have hH : HasDerivAt H (parisiSpatialJet β μ 3 q v) v := by
    have h := hasDerivAt_parisiSpatialJet_succ β μ 1 q v
    simpa [H,parisiSpatialJet_two] using h
  have hM : HasDerivAt M (H v) v := by
    have h := hasDerivAt_parisiSpatialJet_succ β μ 0 q v
    simpa [H,M,scalarMagnetization,parisiSpatialJet_one,parisiSpatialJet_two] using h
  have he : (fun b => H b+A*M b^2) = fun b => 1-(∫ r, L b r ∂ν) := by
    funext b
    have h := scalar_hessian_future_identity β hβ μ q b
    have hs' : Ioc q (1:Paper.Overlap) = Ioi q := Set.ext fun r => ⟨And.left,fun hr => ⟨hr,r.property.2⟩⟩
    have hRest : ν = (μ:Measure Paper.Overlap).restrict (Ioi q) := by
      unfold ν
      rw [hs',nativeFree_restrict_eq μ s hs hμ measurableSet_Ioi (show zeroOverlap ∉ Ioi q from not_lt_of_ge q.property.1)]
    rw [hRest]
    change H b = 1-A*M b^2-(∫ r in Ioi q,L b r ∂(μ:Measure Paper.Overlap)) at h
    linear_combination h
  have hv := hH.add ((hM.pow 2).const_mul A)
  change HasDerivAt (fun b => H b+A*M b^2) _ v at hv
  rw [he] at hv
  have hv' := (hasDerivAt_const v (1:ℝ)).sub hd
  have h := hv'.unique hv
  change 0-(∫ r,U v r ∂ν) = parisiSpatialJet β μ 3 q v+A*(2*M v^(2-1)*H v) at h
  rw [zero_sub] at h
  change -(∫ r,U v r ∂ν) = parisiSpatialJet β μ 3 q v+2*A*M v*H v
  linear_combination h

theorem scalarTwig_oneMark_derivative (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (hCDF : ∀ t ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) t) (o x z : X) (v : ℝ) :
    let w := nativeScalarWeights μ s
    let f : CompactTree X → ℝ := fun T => scalarTreeValue β μ q T v
    CompactTree.choose w x q (.twig o) (fun T => CompactTree.choose w z q T f-
      parisiCDF μ q*scalarMagnetization β μ q v*f T) =
      parisiSpatialJet β μ 3 q v+2*parisiCDF μ q*scalarMagnetization β μ q v*parisiHessian β μ (q,v) := by
  intro w f
  let A := parisiCDF μ q
  let M := scalarMagnetization β μ q v
  let g (T : CompactTree X) := CompactTree.choose w z q T f-A*M*f T
  have hLeaf : g (.leaf (x ::ₘ o ::ₘ 0)) = 0 := by
    change CompactTree.choose w z q (.leaf (x ::ₘ o ::ₘ 0)) f-A*M*scalarTreeValue β μ q (.leaf (x ::ₘ o ::ₘ 0)) v = _
    rw [scalarEvenLeaf_oneMark β hβ μ s hs hμ q o x z v,scalarTreeValue_twoMarks]
    change A*M-A*M*1 = _
    ring
  have hBranch (r : ClockLevel) (hr : r ∈ Ioc q 1) :
      g (CompactTree.branchAt r x (.twig o)) = conditionalDerivative β μ gradientSquare q r v := by
    have hcont : ∀ t ∈ Ioo (q:ℝ) (r:ℝ), ContinuousAt (parisiCDF μ) t :=
      fun t ht => hCDF t ⟨ht.1,ht.2.trans_le r.property.2⟩
    change CompactTree.choose w z q (scalarPairTree o x r) f-A*M*scalarTreeValue β μ q (scalarPairTree o x r) v = _
    rw [scalarPair_oneMark_atom β hβ μ s hs hμ q r hr.1 hcont o x z v,
      scalarTreeValue_pair β μ q r hr.1.le]
    change _+A*M*conditionalMoment β μ gradientSquare q r v-A*M*conditionalMoment β μ gradientSquare q r v = _
    ring
  change CompactTree.choose w x q (.leaf (o ::ₘ 0)) g = _
  rw [CompactTree.choose,hLeaf,zero_sub]
  change -(∫ r in Ioc q 1,g (CompactTree.branchAt r x (.twig o)) ∂w.free) = _
  rw [setIntegral_congr_fun measurableSet_Ioc hBranch]
  exact scalarTwigDerivative_integral β hβ μ s hs hμ q v

end
end SKSharp.Scalar
