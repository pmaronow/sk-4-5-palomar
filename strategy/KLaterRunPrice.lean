module
public import KLaterBinaryValue
public import KLaterMass

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem setIntegral_Iio_eq_Ioo_of_root_zero (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (q : Paper.Overlap) (hq : (0:Paper.Overlap) < q) (F : Paper.Overlap → ℝ) (hF : Integrable F ν)
    (h0 : F 0 = 0) : (∫ r in Iio q, F r ∂ν) = ∫ r in Ioo 0 q, F r ∂ν := by
  have hset : ({(0:Paper.Overlap)} : Set Paper.Overlap) ∪ Ioo 0 q = Iio q := by
    ext r
    change r = 0 ∨ (0 < r ∧ r < q) ↔ r < q
    have hr : (0:Paper.Overlap) ≤ r := r.property.1
    exact ⟨fun hh => hh.elim (fun h => h ▸ hq) And.right,
      fun h => (eq_or_lt_of_le hr).elim (fun hh => Or.inl hh.symm) (fun hh => Or.inr ⟨hh,h⟩)⟩
  have hd : Disjoint ({(0:Paper.Overlap)} : Set Paper.Overlap) (Ioo 0 q) := by
    apply disjoint_left.mpr
    intro r h hr
    exact (ne_of_gt hr.1) h
  rw [←hset,setIntegral_union hd measurableSet_Ioo hF.integrableOn hF.integrableOn,integral_singleton,h0,
    smul_zero,zero_add]

theorem laterBinaryScalarDensity_covariance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q z : Paper.Overlap)
    (hq0 : (0:Paper.Overlap) < q) (hqz : q ≤ z) (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (hCDF : ∀ t ∈ Ioo (0:ℝ) (q:ℝ), ContinuousAt (parisiCDF μ) t) :
    laterBinaryScalarDensity β μ s q z-
      (Gamma β μ q*Gamma β μ z)*(-parisiCDF μ q+(parisiFreeMeasure μ s).real (Ioo 0 q)) =
        -(2/β^2)*covarianceKernel β μ (q,z) := by
  let η := parisiFreeMeasure μ s
  let G := Gamma β μ q*Gamma β μ z
  let P (r : Paper.Overlap) := conditionalSquareProduct β μ q z r
  let H (r : Paper.Overlap) := conditionalSquareCovariance β μ q z r
  have hPi : Integrable P η := by
    have hc : Continuous (fun r : Paper.Overlap => P r) :=
      (continuous_conditionalSquareProduct β hβ μ q z).comp continuous_subtype_val
    exact (integrable_const ((uniformPolynomialMomentBound β gradientSquare)^2)).mono'
      hc.measurable.aestronglyMeasurable (.of_forall fun r => conditionalSquareProduct_bound β μ q z r)
  have hHi : Integrable H η := hPi.sub (integrable_const G)
  have h0 : H 0 = 0 := by
    change conditionalSquareProduct β μ q z ((0:Paper.Overlap):ℝ)-G = 0
    rw [show ((0:Paper.Overlap):ℝ) = 0 from rfl,conditionalSquareProduct_at_root β hβ μ]
    exact sub_self _
  have hS := scalarTriangle_covariance_collapse β hβ μ s hs hμ q z hqz hCDF
    (nativeFree_noAtom_of_noAtom μ s hs hμ q hq)
  change -2*kernelSampleMagnetization β μ gradientSquare q z-parisiCDF μ q*H q+
    (∫ r in Iio q, H r ∂η) = _ at hS
  rw [setIntegral_Iio_eq_Ioo_of_root_zero η q hq0 H hHi h0] at hS
  have hJ : (∫ r in Ioo 0 q, H r ∂η) = (∫ r in Ioo 0 q, P r ∂η)-η.real (Ioo 0 q)*G := by
    change (∫ r in Ioo (0:Paper.Overlap) q,P r-G ∂η) = _
    rw [integral_sub hPi.integrableOn (integrable_const G),setIntegral_const,smul_eq_mul]
  rw [hJ] at hS
  change -2*kernelSampleMagnetization β μ gradientSquare q z-parisiCDF μ q*(P q-G)+
    ((∫ r in Ioo 0 q,P r ∂η)-η.real (Ioo 0 q)*G) = _ at hS
  change (-2*kernelSampleMagnetization β μ gradientSquare q z-parisiCDF μ q*P q+
    (∫ r in Ioo 0 q,P r ∂η))-G*(-parisiCDF μ q+η.real (Ioo 0 q)) = _
  linear_combination hS

private theorem laterGamma_measurable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Measurable (fun q : Paper.Overlap => Gamma β μ q) :=
  (continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)).measurable

private theorem laterGamma_bound (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    ‖Gamma β μ q‖ ≤ 1 := by
  unfold Gamma
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := canonicalBrownianMeasure) (C := 1) (.of_forall fun ω => by
      simp only [M,jetProcess,parisiSpatialJet_one,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _))

set_option maxHeartbeats 900000 in

theorem scalarRun_later_covariance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap) (hq0 : (0:Paper.Overlap) < q)
    (hCDFq : ∀ t ∈ Ioo (0:ℝ) (q:ℝ), ContinuousAt (parisiCDF μ) t)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (hCDFz : ∀ z ∈ Ioc q 1, W z ≠ 0 → ∀ t ∈ Ioo (q:ℝ) (z:ℝ), ContinuousAt (parisiCDF μ) t)
    (hAtomz : ∀ z ∈ Ioc q 1, W z ≠ 0 → (μ:Measure Paper.Overlap) {z} = 0) :
    CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
        (laterSplitTest q x y W (scalarRootValue β μ))-
      CompactTree.run (nativeScalarWeights μ s) 0 [x,y] (scalarPairTree o p q)
        (laterSplitTest q x y (fun z => W z*(Gamma β μ q*Gamma β μ z)) (fun _ => 1)) =
      ∫ z in Ioc q 1, W z*(-(2/β^2)*covarianceKernel β μ (q,z)) ∂parisiFreeMeasure μ s := by
  let Z (z : Paper.Overlap) := W z*(Gamma β μ q*Gamma β μ z)
  have hZm : Measurable Z := hW.mul ((laterGamma_measurable β hβ μ).const_mul _)
  have hZb (z : Paper.Overlap) : ‖Z z‖ ≤ B := by
    unfold Z
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hWb z)
    exact (mul_le_of_le_one_right (norm_nonneg _) (laterGamma_bound β μ z)).trans (laterGamma_bound β μ q)
  let A := -parisiCDF μ q+(parisiFreeMeasure μ s).real (Ioo 0 q)
  have hZi : IntegrableOn (fun z => Z z*A) (Ioc q 1) (parisiFreeMeasure μ s) := by
    refine (integrable_const (B*‖A‖)).mono' (hZm.mul_const A).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hZb z) (norm_nonneg _)
  rw [scalarRun_later_value β hβ μ s hs hμ q hq o p x y hxy hxo hxp hyo hyp W hW hB hWb hCDFz hAtomz,
    laterBinary_const μ s hs hμ q hq o p x y hxy hxo hxp hyo hyp Z hZm hB hZb]
  change (∫ z in Ioc q 1, W z*laterBinaryScalarDensity β μ s q z ∂parisiFreeMeasure μ s)-
    (∫ z in Ioc q 1, Z z*A ∂parisiFreeMeasure μ s) = _
  rw [←integral_sub (integrableOn_laterBinaryScalarDensity β hβ μ s q W hW hB hWb) hZi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have he := laterBinaryScalarDensity_covariance β hβ μ s hs hμ q z hq0 hz.1.le hq hCDFq
  dsimp only [A,Z]
  linear_combination W z*he

end
end SKSharp.Scalar
