module
public import KLinearEarlierOdd
public import ShortThermalJetBV

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

def squareEndRate (β : ℝ) (μ : Paper.ParisiMeasure) (a q : Paper.Overlap) (x : ℝ) : ℝ :=
  β^2*conditionalMoment β μ hessianSquare a q x

def squareFieldEndRate (β : ℝ) (μ : Paper.ParisiMeasure) (a q : Paper.Overlap) (x : ℝ) : ℝ :=
  β^2*conditionalDerivative β μ hessianSquare a q x

theorem continuous_squareEndRate (β : ℝ) (μ : Paper.ParisiMeasure) :
    Continuous (fun p : Paper.Overlap × Paper.Overlap × ℝ => squareEndRate β μ p.1 p.2.1 p.2.2) :=
  (continuous_conditionalMoment β μ hessianSquare).const_mul _

theorem continuous_squareFieldEndRate (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) :
    Continuous (fun p : Paper.Overlap × Paper.Overlap × ℝ => squareFieldEndRate β μ p.1 p.2.1 p.2.2) :=
  (continuous_conditionalDerivative β hβ μ hessianSquare).const_mul _

theorem conditionalMoment_square_end_increment (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a q u : Paper.Overlap) (haq : a≤q) (hqu : q≤u) (x : ℝ) :
    conditionalMoment β μ gradientSquare a u x-conditionalMoment β μ gradientSquare a q x =
      ∫ r in (q:ℝ)..(u:ℝ),squareEndRate β μ a (kernelLevel r) x := by
  have h := conditionalMoment_end_increment β hβ μ gradientSquare a q u haq hqu x
  rw [momentDrift0_M_sq,momentDrift1_M_sq] at h
  refine h.trans (intervalIntegral.integral_congr (fun r _ => ?_))
  have h0 : conditionalMoment β μ 0 a (kernelLevel r) x=0 := by simp [conditionalMoment,polynomialJetField]
  change β^2*(conditionalMoment β μ hessianSquare a (kernelLevel r) x+
      parisiCDF μ r*conditionalMoment β μ 0 a (kernelLevel r) x)=_
  rw [h0,mul_zero,add_zero]
  rfl

theorem conditionalDerivative_square_end_increment (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a q u : Paper.Overlap) (haq : a≤q) (hqu : q≤u) (x : ℝ) :
    conditionalDerivative β μ gradientSquare a u x-conditionalDerivative β μ gradientSquare a q x =
      ∫ r in (q:ℝ)..(u:ℝ),squareFieldEndRate β μ a (kernelLevel r) x := by
  have h := conditionalDerivative_end_increment β hβ μ gradientSquare a q u haq hqu x
  rw [momentDrift0_M_sq,momentDrift1_M_sq] at h
  refine h.trans (intervalIntegral.integral_congr (fun r _ => ?_))
  have h0 : conditionalDerivative β μ 0 a (kernelLevel r) x=0 := by simp [conditionalDerivative,polynomialJetField,polynomialSpatialDerivative]
  change β^2*(conditionalDerivative β μ hessianSquare a (kernelLevel r) x+
      parisiCDF μ r*conditionalDerivative β μ 0 a (kernelLevel r) x)=_
  rw [h0,mul_zero,add_zero]
  rfl

private theorem hasDerivAt_of_ordered_end_increment (F D : Paper.Overlap→ℝ) (a : Paper.Overlap)
    (hD : Continuous D)
    (hi : ∀ u v : Paper.Overlap,a≤u→u≤v→F v-F u=∫ s in (u:ℝ)..(v:ℝ),D (kernelLevel s))
    {q : ℝ} (hq : q∈Ioo (a:ℝ) 1) :
    HasDerivAt (fun r => F (kernelLevel r)) (D (kernelLevel q)) q := by
  have h := hD.comp (continuous_projIcc : Continuous kernelLevel)
  have hd := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (a:ℝ) q)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add (F a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
  have hr' : r∈Icc (0:ℝ) 1 := ⟨a.property.1.trans hr.1.le,hr.2.le⟩
  have hπ : (kernelLevel r:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have ha : a≤kernelLevel r := by change (a:ℝ)≤(kernelLevel r:ℝ); rw [hπ]; exact hr.1.le
  have he := hi a (kernelLevel r) le_rfl ha
  rw [hπ] at he
  change F (kernelLevel r)=F a+(∫ s in (a:ℝ)..r,D (kernelLevel s))
  linarith only [he]

set_option maxHeartbeats 900000 in
theorem hasDerivAt_conditionalMoment_square_end (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) {q : ℝ} (hq : q∈Ioo (a:ℝ) 1) :
    HasDerivAt (fun r => conditionalMoment β μ gradientSquare a (kernelLevel r) x)
      (squareEndRate β μ a (kernelLevel q) x) q := by
  refine hasDerivAt_of_ordered_end_increment (fun u => conditionalMoment β μ gradientSquare a u x)
    (fun u => squareEndRate β μ a u x) a ?_ ?_ hq
  · have h : Continuous (fun u : Paper.Overlap => (a,u,x)) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def] using (continuous_squareEndRate β μ).comp h
  · exact fun u v hau huv => conditionalMoment_square_end_increment β hβ μ a u v hau huv x

set_option maxHeartbeats 900000 in
theorem hasDerivAt_conditionalDerivative_square_end (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) {q : ℝ} (hq : q∈Ioo (a:ℝ) 1) :
    HasDerivAt (fun r => conditionalDerivative β μ gradientSquare a (kernelLevel r) x)
      (squareFieldEndRate β μ a (kernelLevel q) x) q := by
  refine hasDerivAt_of_ordered_end_increment (fun u => conditionalDerivative β μ gradientSquare a u x)
    (fun u => squareFieldEndRate β μ a u x) a ?_ ?_ hq
  · have h : Continuous (fun u : Paper.Overlap => (a,u,x)) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def] using (continuous_squareFieldEndRate β hβ μ).comp h
  · exact fun u v hau huv => conditionalDerivative_square_end_increment β hβ μ a u v hau huv x

theorem hasDerivAt_Gamma_squareEndRate (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => Gamma β μ (kernelLevel r)) (squareEndRate β μ 0 (kernelLevel q) 0) q := by
  simpa only [scalarRoot_gradientSquare β hβ μ] using
    hasDerivAt_conditionalMoment_square_end β hβ μ (0:Paper.Overlap) 0 hq

theorem squareEndRate_bound {B β : ℝ} {R : ℕ→ℝ} (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (a q : Paper.Overlap) (x : ℝ) :
    ‖squareEndRate β μ a q x‖≤B^2*jetPrice R hessianSquare := by
  rw [squareEndRate,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hB (hR.conditional μ _ _ _ _) (norm_nonneg _) (sq_nonneg _)

theorem squareEndRate_end_lip {B β : ℝ} {R : ℕ→ℝ} (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (a q u : Paper.Overlap) (haq : a≤q) (hqu : q≤u) (x : ℝ) :
    ‖squareEndRate β μ a u x-squareEndRate β μ a q x‖ ≤
      B^2*jetRate B R hessianSquare*((u:ℝ)-q) := by
  rw [squareEndRate,squareEndRate,←mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul hB (hR.increment hβ μ hessianSquare hB haq hqu x) (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem conditionalDerivative_common {B β : ℝ} {R : ℕ→ℝ}
    (hr : JetCaps β R) (hB : β^2≤B^2) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a q : Paper.Overlap) (x : ℝ) :
    ‖conditionalDerivative β μ P a q x‖ ≤
      jetPrice R (polynomialSpatialDerivative P)*Real.exp (B^2) := by
  simpa only [conditionalDerivative,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
      (C := jetPrice R (polynomialSpatialDerivative P)*Real.exp (B^2)) (.of_forall fun W => by
        let r := kernelLevel ((q:ℝ)-a)
        obtain ⟨hp,hj⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W r r.property
        change 0<scalarFutureJacobianExtended β μ a q x W at hp
        change scalarFutureJacobianExtended β μ a q x W≤Real.exp (β^2) at hj
        rw [norm_mul,Real.norm_of_nonneg hp.le]
        have hF := hr.field μ (polynomialSpatialDerivative P) q (scalarFutureEndpointExtended β μ a q x W)
        exact mul_le_mul hF (hj.trans (Real.exp_le_exp.mpr hB)) hp.le ((norm_nonneg _).trans hF))

theorem conditionalDerivative_increment_common {B β : ℝ} {R : ℕ→ℝ}
    (hr : JetCaps β R) (hβ : β≠0) (hB : β^2≤B^2) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a q u : Paper.Overlap) (haq : a≤q) (hqu : q≤u) (x : ℝ) :
    ‖conditionalDerivative β μ P a u x-conditionalDerivative β μ P a q x‖ ≤
      B^2*(jetPrice R (polynomialSpatialDerivative (momentDrift0 P))*Real.exp (B^2) +
           jetPrice R (polynomialSpatialDerivative (momentDrift1 P))*Real.exp (B^2))*((u:ℝ)-q) := by
  rw [conditionalDerivative_end_increment β hβ μ P a q u haq hqu x,
    ←abs_of_nonneg (sub_nonneg.mpr (show (q:ℝ)≤u from hqu))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r _
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul hB ((norm_add_le _ _).trans (add_le_add
    (conditionalDerivative_common hr hB μ _ _ _ _) ?_)) (norm_nonneg _) (sq_nonneg _)
  rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ _)).trans
    (conditionalDerivative_common hr hB μ _ _ _ _)

theorem squareFieldEndRate_bound {B β : ℝ} {R : ℕ→ℝ} (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (a q : Paper.Overlap) (x : ℝ) :
    ‖squareFieldEndRate β μ a q x‖≤B^2*(jetPrice R (polynomialSpatialDerivative hessianSquare)*Real.exp (B^2)) := by
  rw [squareFieldEndRate,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hB (conditionalDerivative_common hR hB μ _ _ _ _) (norm_nonneg _) (sq_nonneg _)

theorem squareFieldEndRate_end_lip {B β : ℝ} {R : ℕ→ℝ} (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (a q u : Paper.Overlap) (haq : a≤q) (hqu : q≤u) (x : ℝ) :
    ‖squareFieldEndRate β μ a u x-squareFieldEndRate β μ a q x‖ ≤
      B^4*(jetPrice R (polynomialSpatialDerivative (momentDrift0 hessianSquare))*Real.exp (B^2) +
           jetPrice R (polynomialSpatialDerivative (momentDrift1 hessianSquare))*Real.exp (B^2))*((u:ℝ)-q) := by
  rw [squareFieldEndRate,squareFieldEndRate,←mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul hB (conditionalDerivative_increment_common hR hβ hB μ _ _ _ _ haq hqu x)
    (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

end
end SKSharp.Scalar
