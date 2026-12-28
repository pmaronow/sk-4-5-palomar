module
public import Entropy
public import SKUpper.Definitions.Profile
public import QuantitativePaper.VectorReplicaDefectMeasurability

@[expose] public section

open SKUpper MeasureTheory QuantitativePaper
open scoped BigOperators

namespace SKSharp
noncomputable section

abbrev SpinPair (n : ℕ) := Configuration n × Configuration n

def localMoment (D : Trial) (z : Level) :=
  vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z

theorem localMoment_integrable (D : Trial) (hρ : 0 < D.ρ)
    (μ : Measure Level) [IsFiniteMeasure μ] : Integrable (localMoment D) μ := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  refine (integrable_const (4:ℝ)).mono'
    (measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' ht).aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨hl,hu⟩ := vectorConditionalReplicaDefect_bounds D.positiveSize D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D) z
  exact (Real.norm_of_nonneg hl).le.trans hu

theorem integratedBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : μ.real Set.univ ≤ 4) (f : Ω → ℝ)
    {v : Ω → ℝ} (hv : Integrable v μ) (H : ℝ)
    (h : ∀ z, (f z)^2 ≤ v z * H) :
    (∫ z, |f z| ∂μ)^2 ≤ 4 * (∫ z, v z ∂μ) * H := by
  let d := ∫ z, |f z| ∂μ
  have hd : 0 ≤ d := integral_nonneg fun z => abs_nonneg _
  have ha : 2*d*d ≤ ∫ z, 4*(v z * H) + d^2/4 ∂μ := by
    change 2*d*(∫ z, |f z| ∂μ) ≤ _
    rw [← integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (((hv.mul_const H).const_mul _).add (integrable_const _))
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity)]
    change 2*d*|f z| ≤ 4*(v z*H) + d^2/4
    have hf : |f z| ^ 2 ≤ v z * H := by rw [sq_abs]; exact h z
    linarith only [sq_nonneg (2*|f z|-d/2),hf]
  rw [integral_add ((hv.mul_const H).const_mul _) (integrable_const _), integral_const_mul,
    integral_mul_const, integral_const, smul_eq_mul] at ha
  change d^2 ≤ _
  linarith only [ha,mul_le_mul_of_nonneg_right hm (show 0 ≤ d^2/4 by positivity)]

variable (O : Trial) (p m : Profile O.s)

def clockChange (μ : Measure Level) : ℝ :=
  ∫ z, |expectedSelfOverlap (atProfile O p) z - expectedSelfOverlap (atProfile O m) z| ∂μ

end
end SKSharp
