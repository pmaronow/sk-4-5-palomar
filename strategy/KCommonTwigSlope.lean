module
public import KWeightedConditionalRate
public import KBinaryOffEntrance

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def anchoredConditionalPair (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (z q r : Paper.Overlap) : ℝ :=
  let V := fun ω : Paper.BrownianSample => optimalStateReal β μ ω r
  productExpectation (fun ω => conditionalMoment β μ P r (max r z) (V ω))
    (fun ω => conditionalMoment β μ Q r (max r q) (V ω))

theorem continuous_anchoredConditionalPair (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) :
    Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap =>
      anchoredConditionalPair β μ P Q p.1 p.2.1 p.2.2) := by
  let R (P : MomentPolynomial) (f : Paper.Overlap×Paper.Overlap×Paper.Overlap→Paper.Overlap)
      (p : Paper.Overlap×Paper.Overlap×Paper.Overlap) (ω : Paper.BrownianSample) :=
    conditionalMoment β μ P p.2.2 (max p.2.2 (f p)) (optimalStateReal β μ ω p.2.2)
  have hm (P) (f) (p) : Measurable (R P f p) := by
    have h : Continuous (fun x : ℝ => (p.2.2,max p.2.2 (f p),x)) := by fun_prop
    exact ((continuous_conditionalMoment β μ P).comp h).measurable.comp
      (measurable_optimalStateReal_time β hβ μ p.2.2.property)
  have hb (P) (f) (p) (ω) : ‖R P f p ω‖≤uniformPolynomialMomentBound β P := conditionalMoment_bound β μ P _ _ _
  have hc (P) (f) (hf : Continuous f) (ω : Paper.BrownianSample) : Continuous (fun p => R P f p ω) := by
    have hT : Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => p.2.2) :=
      continuous_snd.comp continuous_snd
    have hV : Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => optimalStateReal β μ ω p.2.2) :=
      (continuous_optimalStateReal β μ ω).comp (continuous_subtype_val.comp hT)
    simpa only [Function.comp_def,R] using (continuous_conditionalMoment β μ P).comp (hT.prodMk ((hT.max hf).prodMk hV))
  exact continuous_productExpectation (R P Prod.fst) (R Q (Prod.fst ∘ Prod.snd))
    (uniformPolynomialMomentBound_nonneg β P) (hm _ _) (hm _ _) (hb _ _) (hb _ _)
    (hc _ _ continuous_fst) (hc _ _ (continuous_fst.comp continuous_snd))

theorem anchoredConditionalPair_eq (β : ℝ) (μ : Paper.ParisiMeasure) (z q r : Paper.Overlap) :
    anchoredConditionalPair β μ gradientSquare gradientSquare z q r=conditionalSquareProduct β μ z q r := by
  simp only [anchoredConditionalPair,productExpectation,conditionalSquareProduct,kernelLevel_coe]

def commonTwigEndSlope (β : ℝ) (μ : Paper.ParisiMeasure) (z q r : Paper.Overlap) : ℝ :=
  β^2*anchoredConditionalPair β μ gradientSquare hessianSquare z q r-
    Gamma β μ z*squareEndRate β μ 0 q 0

theorem continuous_commonTwigEndSlope (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) :
    Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => commonTwigEndSlope β μ p.1 p.2.1 p.2.2) := by
  have hΓ := continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)
  have hG : Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => Gamma β μ p.1) :=
    hΓ.comp continuous_fst
  have hArg : Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => ((0:Paper.Overlap),p.2.1,(0:ℝ))) :=
    continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hR : Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => squareEndRate β μ 0 p.2.1 0) := by
    simpa only [Function.comp_def] using (continuous_squareEndRate β μ).comp hArg
  exact ((continuous_anchoredConditionalPair β hβ μ gradientSquare hessianSquare).const_mul _).sub (hG.mul hR)

theorem continuous_commonTwigCovariance (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) :
    Continuous (fun p : Paper.Overlap×Paper.Overlap×Paper.Overlap => conditionalSquareCovariance β μ p.1 p.2.1 p.2.2) := by
  simp_rw [conditionalSquareCovariance,←anchoredConditionalPair_eq]
  have hΓ := continuousOn_iff_continuous_domRestrict.mp (continuousOn_Gamma β hβ μ)
  exact (continuous_anchoredConditionalPair β hβ μ gradientSquare gradientSquare).sub
    ((hΓ.comp continuous_fst).mul (hΓ.comp (continuous_fst.comp continuous_snd)))

set_option maxHeartbeats 800000 in
theorem hasDerivAt_commonTwigCovariance (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (z r : Paper.Overlap) {q : ℝ} (hq : q∈Ioo (r:ℝ) 1) :
    HasDerivAt (fun p => conditionalSquareCovariance β μ z (kernelLevel p) r)
      (commonTwigEndSlope β μ z (kernelLevel q) r) q := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω r
  let C (ω : Paper.BrownianSample) := conditionalMoment β μ gradientSquare r (max r z) (V ω)
  let F (p : ℝ) := ∫ ω,C ω*conditionalMoment β μ gradientSquare r (kernelLevel p) (V ω) ∂canonicalBrownianMeasure
  let A := ∫ ω,C ω*squareEndRate β μ r (kernelLevel q) (V ω) ∂canonicalBrownianMeasure
  have hDer : HasDerivAt F A q := hasDerivAt_weighted_conditionalSquare β hβ μ r C
    (measurable_conditionalMoment_optimalState β hβ μ gradientSquare r (max r z))
    (uniformPolynomialMomentBound_nonneg β gradientSquare) (fun ω => conditionalMoment_bound β μ _ _ _ _) hq
  have hΓ := hasDerivAt_Gamma_squareEndRate β hβ μ
    (show q∈Ioo (0:ℝ) 1 from ⟨r.property.1.trans_lt hq.1,hq.2⟩)
  have hπ (p : ℝ) (hp : p∈Ioo (r:ℝ) 1) : r≤kernelLevel p := by
    have he : (kernelLevel p:ℝ)=p := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨r.property.1.trans hp.1.le,hp.2.le⟩)
    change (r:ℝ)≤(kernelLevel p:ℝ)
    rw [he]
    exact hp.1.le
  have he : (fun p => conditionalSquareCovariance β μ z (kernelLevel p) r) =ᶠ[𝓝 q]
      (fun p => F p-Gamma β μ z * Gamma β μ (kernelLevel p)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with p hp
    rw [conditionalSquareCovariance,←anchoredConditionalPair_eq]
    simp only [anchoredConditionalPair,productExpectation,max_eq_right (hπ p hp),F,C,V]
  have hA : A=β^2*anchoredConditionalPair β μ gradientSquare hessianSquare z (kernelLevel q) r := by
    unfold A anchoredConditionalPair productExpectation
    rw [←integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [C,V,squareEndRate,max_eq_right (hπ q hq)]
    ring
  simpa only [hA,commonTwigEndSlope] using (hDer.sub (hΓ.const_mul (Gamma β μ z))).congr_of_eventuallyEq he

theorem commonTwigEndSlope_uniform_bound {B β : ℝ} {R : ℕ→ℝ}
    (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (z q r : Paper.Overlap) :
    ‖commonTwigEndSlope β μ z q r‖≤2*jetPrice R gradientSquare*(B^2*jetPrice R hessianSquare) := by
  have hΓ := hR.conditional μ gradientSquare 0 z 0
  rw [scalarRoot_gradientSquare β hβ μ] at hΓ
  have hProd : ‖anchoredConditionalPair β μ gradientSquare hessianSquare z q r‖ ≤
      jetPrice R gradientSquare*jetPrice R hessianSquare :=
    productExpectation_bound ((norm_nonneg _).trans hΓ) (fun _ => hR.conditional μ _ _ _ _) (fun _ => hR.conditional μ _ _ _ _)
  have h₁ : ‖β^2*anchoredConditionalPair β μ gradientSquare hessianSquare z q r‖ ≤
      B^2*(jetPrice R gradientSquare*jetPrice R hessianSquare) := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hB hProd (norm_nonneg _) (sq_nonneg _)
  have h₂ : ‖Gamma β μ z*squareEndRate β μ 0 q 0‖≤jetPrice R gradientSquare*(B^2*jetPrice R hessianSquare) := by
    rw [norm_mul]
    exact mul_le_mul hΓ (squareEndRate_bound hB hR μ 0 q 0) (norm_nonneg _) ((norm_nonneg _).trans hΓ)
  unfold commonTwigEndSlope
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem commonTwigEndSlope_uniform_lip {B β : ℝ} {R : ℕ→ℝ}
    (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (z q u r : Paper.Overlap) (hrq : r≤q) (hqu : q≤u) :
    ‖commonTwigEndSlope β μ z u r-commonTwigEndSlope β μ z q r‖ ≤
      2*jetPrice R gradientSquare*(B^2*jetRate B R hessianSquare)*((u:ℝ)-q) := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω r
  let J (ω : Paper.BrownianSample) := conditionalMoment β μ gradientSquare r (max r z) (V ω)
  let L (v : Paper.Overlap) := anchoredConditionalPair β μ gradientSquare hessianSquare z v r
  let E (v : Paper.Overlap) := ∫ ω,J ω*conditionalMoment β μ hessianSquare r v (V ω) ∂canonicalBrownianMeasure
  have hΓ := hR.conditional μ gradientSquare 0 z 0
  rw [scalarRoot_gradientSquare β hβ μ] at hΓ
  have hE (v : Paper.Overlap) (hv : r≤v) : L v=E v := by
    simp only [L, E, anchoredConditionalPair,productExpectation,max_eq_right hv,J,V]
  have h₁ : ‖L u-L q‖≤jetPrice R gradientSquare*(jetRate B R hessianSquare*((u:ℝ)-q)) := by
    rw [hE q hrq,hE u (hrq.trans hqu)]
    exact weighted_conditionalMoment_increment_bound hβ hR hB μ hessianSquare r q u hrq hqu J
      (measurable_conditionalMoment_optimalState β hβ μ gradientSquare r (max r z))
      ((norm_nonneg _).trans hΓ) (fun _ => hR.conditional μ _ _ _ _)
  have h₂ := squareEndRate_end_lip hβ hB hR μ 0 q u q.property.1 hqu 0
  have he : commonTwigEndSlope β μ z u r-commonTwigEndSlope β μ z q r =
      β^2*(L u-L q)-Gamma β μ z*(squareEndRate β μ 0 u 0-squareEndRate β μ 0 q 0) := by
    unfold commonTwigEndSlope L
    ring
  rw [he]
  have h₁' : ‖β^2*(L u-L q)‖ ≤ B^2*(jetPrice R gradientSquare*(jetRate B R hessianSquare*((u:ℝ)-q))) := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hB h₁ (norm_nonneg _) (sq_nonneg _)
  have h₂' : ‖Gamma β μ z*(squareEndRate β μ 0 u 0-squareEndRate β μ 0 q 0)‖ ≤
      jetPrice R gradientSquare*(B^2*jetRate B R hessianSquare*((u:ℝ)-q)) := by
    rw [norm_mul]
    exact mul_le_mul hΓ h₂ (norm_nonneg _) ((norm_nonneg _).trans hΓ)
  exact ((norm_sub_le _ _).trans (add_le_add h₁' h₂')).trans_eq (by ring)

end
end SKSharp.Scalar
