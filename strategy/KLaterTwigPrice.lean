module
public import KScalarNativeWeights
public import KScalarNodeBalance

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

private theorem compactTransition_linear_three (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (F G H : ℝ → ℝ) (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    {A B C : ℝ} (hFb : ∀ y, ‖F y‖ ≤ A) (hGb : ∀ y, ‖G y‖ ≤ B) (hHb : ∀ y, ‖H y‖ ≤ C)
    (r s t x : ℝ) :
    compactTransition β μ a b (fun y => r*F y+s*G y+t*H y) x =
      r*compactTransition β μ a b F x+s*compactTransition β μ a b G x+t*compactTransition β μ a b H x := by
  let Y (W : C(Paper.Overlap,ℝ)) := FourPapersCommon.parisiPhysicalRestartEndpoint β μ a (max a b)
    (le_max_left _ _) (x,W)
  have hfi : Integrable (fun W => r*F (Y W)) canonicalWienerMeasure :=
    (compactTransition_integrable β μ a b hF hFb x).const_mul r
  have hgi : Integrable (fun W => s*G (Y W)) canonicalWienerMeasure :=
    (compactTransition_integrable β μ a b hG hGb x).const_mul s
  have hhi : Integrable (fun W => t*H (Y W)) canonicalWienerMeasure :=
    (compactTransition_integrable β μ a b hH hHb x).const_mul t
  have hfg : Integrable (fun W => r*F (Y W)+s*G (Y W)) canonicalWienerMeasure := hfi.add hgi
  unfold compactTransition scalarTransitionExpectation
  change (∫ W, r*F (Y W)+s*G (Y W)+t*H (Y W) ∂canonicalWienerMeasure) = _
  rw [integral_add hfg hhi,integral_add hfi hgi,integral_const_mul,integral_const_mul,integral_const_mul]

def laterTwigScalarDensity (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ)
    (q z : Paper.Overlap) (x : ℝ) : ℝ :=
  let w := nativeScalarWeights μ s
  let M := scalarMagnetization β μ z
  (-2*compactTransition β μ q z M x-
    (w.left z-2*w.right z)*compactTransition β μ q z (fun y => M y^3) x+
    2*(∫ u in Ioi z, compactTransition β μ q z (fun y =>
      M y*conditionalMoment β μ gradientSquare z u y) x ∂w.free)+
    ∫ u in Ioo q z, pairMarkMoment β μ q z u x ∂w.free)

private theorem Ioo_eq_Ioc_ae_of_atomless (ν : Measure Paper.Overlap) (q z : Paper.Overlap)
    (hz : ν {z} = 0) : Ioo q z =ᵐ[ν] Ioc q z := by
  have hne : ∀ᵐ u : Paper.Overlap ∂ν, u ≠ z := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using hz
  filter_upwards [hne] with u hu
  exact propext (and_congr_right fun _ => ⟨le_of_lt,fun h => lt_of_le_of_ne h hu⟩)

theorem laterTwigScalarDensity_eq (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q z : Paper.Overlap) (hqz : q ≤ z)
    (hCDF : ∀ t ∈ Ioo (q:ℝ) (z:ℝ), ContinuousAt (parisiCDF μ) t) (hz : (μ:Measure Paper.Overlap) {z} = 0)
    (x : ℝ) :
    laterTwigScalarDensity β μ s q z x =
      -(conditionalDerivative β μ gradientSquare q z x+
        parisiCDF μ q*scalarMagnetization β μ q x*conditionalMoment β μ gradientSquare q z x) := by
  let η := parisiFreeMeasure μ s
  let ν := (μ:Measure Paper.Overlap).restrict (Ioi z)
  let M := scalarMagnetization β μ z
  let H (y : ℝ) := parisiHessian β μ (z,y)
  let L (u : Paper.Overlap) (y : ℝ) := conditionalMoment β μ gradientSquare z u y
  let T (y : ℝ) := ∫ u, M y*L u y ∂ν
  let B := uniformPolynomialMomentBound β gradientSquare
  have hM : Continuous M := (continuous_scalarMagnetization β μ).comp
    (show Continuous (fun x : ℝ => (z,x)) from continuous_const.prodMk continuous_id)
  have hH : Continuous H := (continuous_parisiHessian_all β μ).comp
    (show Continuous (fun x : ℝ => ((z:ℝ),x)) from continuous_const.prodMk continuous_id)
  have hM₃ : Continuous (fun y => M y^3) := hM.pow 3
  have hMb (y : ℝ) : ‖M y‖ ≤ 1 := scalarMagnetization_bound β μ z y
  have hM₃b (y : ℝ) : ‖M y^3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hMb y)
  have hL : Continuous (fun v : Paper.Overlap×ℝ => L v.1 v.2) := by
    have harg : Continuous (fun v : Paper.Overlap×ℝ => (z,v.1,v.2)) := by fun_prop
    simpa only [L,Function.comp_def] using (continuous_conditionalMoment β μ gradientSquare).comp harg
  have hML : Measurable (Function.uncurry (fun u y => M y*L u y)) :=
    ((hM.comp continuous_snd).mul hL).measurable
  have hMLb (u : Paper.Overlap) (y : ℝ) : ‖M y*L u y‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hMb y)).trans
      (conditionalMoment_bound β μ gradientSquare z u y)
  have hTm : Measurable T := by
    have hm : Measurable (fun v : ℝ×Paper.Overlap => M v.1*L v.2 v.1) := by
      simpa only [Function.comp_def,Function.uncurry_def,Prod.swap] using
        hML.comp (measurable_swap : Measurable (Prod.swap : ℝ×Paper.Overlap → Paper.Overlap×ℝ))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hTb (y : ℝ) : ‖T y‖ ≤ B*ν.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun u => hMLb u y)
  have ht₁ : (∫ u in Ioi z, compactTransition β μ q z (fun y => M y*L u y) x ∂η) =
      compactTransition β μ q z T x := by
    have h0 : zeroOverlap ∉ Ioi z := not_lt_of_ge z.property.1
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioi h0]
    exact (compactTransition_integral ν β μ q z (fun u y => M y*L u y) hML hMLb x).symm
  have hpoint (y : ℝ) : -2*M y+parisiCDF μ z*M y^3+2*T y =
      -(2*M y*H y+parisiCDF μ z*M y^3) := by
    have h := SKSharp.Thermal.scalar_hessian_future_identity β hβ μ z y
    change H y = 1-parisiCDF μ z*M y^2-(∫ u, L u y ∂ν) at h
    unfold T
    rw [integral_const_mul]
    linear_combination 2*M y*h
  have ht₂ : (∫ u in Ioo q z, pairMarkMoment β μ q z u x ∂η) =
      ∫ u in Ioc q z, pairMarkMoment β μ q z u x ∂(μ:Measure Paper.Overlap) := by
    have h0 : zeroOverlap ∉ Ioo q z := fun h => (not_lt_of_ge q.property.1) h.1
    rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioo h0,
      Measure.restrict_congr_set (Ioo_eq_Ioc_ae_of_atomless (μ:Measure Paper.Overlap) q z hz)]
  have hleft := nativeScalarWeights_left_eq_right μ s z hz
  have hright : (nativeScalarWeights μ s).right z = parisiCDF μ z := rfl
  have hM₂H : Continuous (fun y => 2*M y*H y) := (hM.const_mul (2:ℝ)).mul hH
  have hM₂Hb (y : ℝ) : ‖2*M y*H y‖ ≤ 2 := by
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num]
    exact ((mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg _))
      (norm_parisiHessian_le_one_all β μ _)).trans
      ((mul_le_mul_of_nonneg_left (hMb y) (by norm_num)).trans_eq (mul_one _)))
  have hA₃b (y : ℝ) : ‖parisiCDF μ z*M y^3‖ ≤ parisiCDF μ z := by
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ z)]
    exact mul_le_of_le_one_right (parisiCDF_nonneg μ z) (hM₃b y)
  have he : -2*compactTransition β μ q z M x+parisiCDF μ z*compactTransition β μ q z (fun y => M y^3) x+
      2*compactTransition β μ q z T x =
      -(compactTransition β μ q z (fun y => 2*M y*H y) x+
        parisiCDF μ z*compactTransition β μ q z (fun y => M y^3) x) := by
    have hn : (fun y => -(2*M y*H y+parisiCDF μ z*M y^3)) =
        fun y => (-1:ℝ)*(2*M y*H y+parisiCDF μ z*M y^3) := by funext y; ring
    rw [←compactTransition_linear_three β μ q z M (fun y => M y^3) T hM.measurable hM₃.measurable hTm hMb hM₃b hTb,
      funext hpoint,hn,compactTransition_mulConst,
      compactTransition_add β μ q z hM₂H.measurable (hM₃.const_mul (parisiCDF μ z)).measurable hM₂Hb hA₃b,
      compactTransition_mulConst]
    ring
  unfold laterTwigScalarDensity
  change -2*compactTransition β μ q z M x-
    ((nativeScalarWeights μ s).left z-2*(nativeScalarWeights μ s).right z)*
      compactTransition β μ q z (fun y => M y^3) x+
    2*(∫ u in Ioi z, compactTransition β μ q z (fun y => M y*L u y) x ∂η)+
    (∫ u in Ioo q z, pairMarkMoment β μ q z u x ∂η) = _
  rw [hleft,hright,ht₁,ht₂]
  have hh := scalarPairNode_balance β hβ μ q z hqz x hCDF
  change _ = compactTransition β μ q z (fun y => 2*M y*H y) x+
    parisiCDF μ z*compactTransition β μ q z (fun y => M y^3) x-
      (∫ u in Ioc q z, pairMarkMoment β μ q z u x ∂↑μ) at hh
  linear_combination he+hh

end
end SKSharp.Scalar
