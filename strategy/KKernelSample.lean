module
public import KKernelPolynomial
public import FRSB.ForwardStateLawLimit

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev kernelLevel : ℝ → Paper.Overlap := projIcc 0 1 zero_le_one

def kernelSample (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (l t : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  conditionalDerivative β μ P (kernelLevel l) (max (kernelLevel l) (kernelLevel t))
    (optimalStateReal β μ ω (kernelLevel l))

theorem kernelSample_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (l t : ℝ) (ω : Paper.BrownianSample) :
    ‖kernelSample β μ P l t ω‖ ≤
      uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2) :=
  conditionalDerivative_bound β μ P _ _ _

theorem measurable_kernelSample (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (l t : ℝ) : Measurable (kernelSample β μ P l t) := by
  have hm : Measurable (fun ω : Paper.BrownianSample =>
      (kernelLevel l,max (kernelLevel l) (kernelLevel t),optimalStateReal β μ ω (kernelLevel l))) :=
    measurable_const.prodMk (measurable_const.prodMk
      (measurable_optimalStateReal_time β hβ μ (kernelLevel l).property))
  unfold kernelSample
  convert! (continuous_conditionalDerivative β hβ μ P).measurable.comp hm using 1

theorem continuous_kernelSample (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (ω : Paper.BrownianSample) :
    Continuous (fun z : ℝ×ℝ => kernelSample β μ P z.1 z.2 ω) := by
  have hl : Continuous (fun z : ℝ×ℝ => kernelLevel z.1) := continuous_projIcc.comp continuous_fst
  have ht : Continuous (fun z : ℝ×ℝ => kernelLevel z.2) := continuous_projIcc.comp continuous_snd
  have hstate : Continuous (fun z : ℝ×ℝ => optimalStateReal β μ ω (kernelLevel z.1)) :=
    (continuous_optimalStateReal β μ ω).comp (continuous_subtype_val.comp hl)
  have harg : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1,max (kernelLevel z.1) (kernelLevel z.2),
      optimalStateReal β μ ω (kernelLevel z.1))) := hl.prodMk ((hl.max ht).prodMk hstate)
  unfold kernelSample
  convert! (continuous_conditionalDerivative β hβ μ P).comp harg using 1

theorem measurable_kernelSample_joint (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) : Measurable (fun z : (ℝ×ℝ)×Paper.BrownianSample =>
      kernelSample β μ P z.1.1 z.1.2 z.2) := by
  have hh := measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : ℝ×ℝ) => kernelSample β μ P q.1 q.2)
    (continuous_kernelSample β hβ μ P) (fun q => measurable_kernelSample β hβ μ P q.1 q.2)
  exact hh

theorem kernelSample_diagonal (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ω : Paper.BrownianSample) :
    kernelSample β μ (X j ^ 2) t t ω = 2*jetProcess β μ (j+1) t ω*jetProcess β μ (j+2) t ω := by
  unfold kernelSample
  rw [max_self,conditionalDerivative_self β hβ μ,polynomialSpatialDerivative_square]
  simp only [polynomialJetField,map_mul,map_ofNat,eval_X,jetProcess,
    show (kernelLevel t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]

theorem kernelSample_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (ω : Paper.BrownianSample) {l c b : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    kernelSample β μ (X 0 ^ 2) l b ω-kernelSample β μ (X 0 ^ 2) l c ω =
      ∫ t in c..b, β^2*kernelSample β μ (X 1 ^ 2) l t ω := by
  have hlev (t : ℝ) (ht : t ∈ Icc l b) : (kernelLevel t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hl.trans ht.1,ht.2.trans hb⟩)
  have hL : (kernelLevel l : ℝ) = l := hlev l ⟨le_rfl,hlc.trans hcb⟩
  have hB : (kernelLevel b : ℝ) = b := hlev b ⟨hlc.trans hcb,le_rfl⟩
  have hC : (kernelLevel c : ℝ) = c := hlev c ⟨hlc,hcb⟩
  have hLC : kernelLevel l ≤ kernelLevel c := by change (kernelLevel l : ℝ) ≤ kernelLevel c; rwa [hL,hC]
  have hCB : kernelLevel c ≤ kernelLevel b := by change (kernelLevel c : ℝ) ≤ kernelLevel b; rwa [hC,hB]
  let x := optimalStateReal β μ ω (kernelLevel l)
  have h := conditionalDerivative_end_increment β hβ μ (X 0 ^ 2) (kernelLevel l)
    (kernelLevel c) (kernelLevel b) hLC hCB x
  have hz (t : Paper.Overlap) : conditionalDerivative β μ 0 (kernelLevel l) t x = 0 := by
    simp [conditionalDerivative,polynomialSpatialDerivative,polynomialDirection,polynomialJetField]
  simp only [momentDrift0_M_sq,momentDrift1_M_sq,hz,mul_zero,add_zero,hC,hB] at h
  simp only [kernelSample,max_eq_right hLC,max_eq_right (hLC.trans hCB)]
  change conditionalDerivative β μ (X 0 ^ 2) (kernelLevel l) (kernelLevel b) x-
    conditionalDerivative β μ (X 0 ^ 2) (kernelLevel l) (kernelLevel c) x = _
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcb] at ht
  have hLt : kernelLevel l ≤ kernelLevel t := by
    change (kernelLevel l : ℝ) ≤ kernelLevel t
    rw [hL,hlev t ⟨hlc.trans ht.1,ht.2⟩]
    exact hlc.trans ht.1
  simp only [max_eq_right hLt]
  rfl

theorem kernelSample_end_lip (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ K : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (l : ℝ) (ω : Paper.BrownianSample),
      LipschitzWith K (fun t => kernelSample β μ P l t ω) := by
  obtain ⟨K,hK⟩ := conditionalDerivative_end_lip β hβ P
  refine ⟨K,?_⟩
  intro μ l ω
  apply LipschitzWith.of_dist_le_mul
  intro t u
  let a := kernelLevel l
  let b := max a (kernelLevel t)
  let c := max a (kernelLevel u)
  have hclip : LipschitzWith 1 (fun s : ℝ => (kernelLevel s : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul s t
  have hreal : LipschitzWith 1 (fun s : ℝ => max (a:ℝ) (kernelLevel s:ℝ)) := by
    simpa only [max_eq_right (zero_le_one : (0:ℝ≥0) ≤ 1)] using
      (LipschitzWith.const (a:ℝ)).max hclip
  have hlip : LipschitzWith 1 (fun s : ℝ => max a (kernelLevel s)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact hreal.dist_le_mul s t
  have h := hlip.dist_le_mul t u
  change dist b c ≤ (1:ℝ≥0)*dist t u at h
  simp only [NNReal.coe_one,one_mul] at h
  exact (hK μ a c b (le_max_left _ _) (le_max_left _ _) _).trans
    (mul_le_mul_of_nonneg_left h K.coe_nonneg)

end
end SKSharp.Scalar
