module
public import MovingParts

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open scoped Topology NNReal
variable {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {B : ℝ} {a f : Level → ℝ}

omit [IsFiniteMeasure ν] in
lemma st_int (J : StieltjesFunction Level) (b : Level) (hf : Integrable f ν) :
    IntegrableOn (fun x => (J b-J x)*f x) (Iic b) ν := by
  have hm : Measurable (fun x => J b-J x) := measurable_const.sub J.mono.measurable
  refine hf.integrableOn.bdd_mul hm.aestronglyMeasurable (c := J ⊤-J ⊥) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (J.mono hx))]
  exact sub_le_sub (J.mono le_top) (J.mono bot_le)

omit [IsFiniteMeasure ν] in
lemma Change.int (h : Change L B a) (hf : Integrable f ν) :
    Integrable (fun x => a x * f x) ν :=
  hf.bdd_mul h.measurable.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (h.size x))

theorem Change.parts (h : Change L B a) (b : Level) (hf : Integrable f ν) :
    (∫ q in Iic b, leftValue ν f q ∂h.rising.measure) -
      (∫ q in Iic b, leftValue ν f q ∂h.falling.measure) =
    2*a b*(∫ x in Iic b, f x ∂ν) - 2*∫ x in Iic b, a x * f x ∂ν := by
  have hr := st_int h.rising b hf
  have hs := st_int h.falling b hf
  have hi : IntegrableOn (fun x => a x * f x) (Iic b) ν := (h.int hf).integrableOn
  have hf' : IntegrableOn f (Iic b) ν := hf.integrableOn
  rw [Moving.parts h.rising b hf,Moving.parts h.falling b hf,
    ← integral_sub hr hs,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hf'.const_mul _) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  change (B*L b+a b-(B*L x+a x))*f x - (B*L b-a b-(B*L x-a x))*f x =
    2*a b*f x - 2*(a x*f x)
  ring

end
end SKSharp.Moving
