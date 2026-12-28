module
public import EnergyWeightedResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 525000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem dyadicWeightedResidual_eq_node (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (j : ℕ) (z : MarkedSample n) :
    dyadicWeightedResidual μ β t ht q j z =
      finiteWeightedResidual (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
        (vectorDyadicTimeIndex q j) z := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let i := vectorDyadicTimeIndex q j
  let u := roundLevel j q
  let N := vectorDyadicIndex j+2-i
  have hI : i ≤ vectorDyadicIndex j+2 := vectorDyadicTimeIndex_le q j
  have hOff (o : Option (Fin N)) : i+stieltjesOffset o ≤ vectorDyadicIndex j+3 := by
    cases o with
    | none => simp only [stieltjesOffset,add_zero]; omega
    | some o =>
      have ho := o.isLt
      dsimp only [N] at ho
      dsimp only [stieltjesOffset]
      omega
  apply PiLp.ext
  intro l
  let e : ℝ → Paper.Overlap := projIcc 0 1 zero_le_one
  let f : ℝ → ℝ := fun x => finiteResidualAt s β t ht (e x) z l
  have hMe : Measurable (fun p : Paper.Overlap × MarkedSample n => finiteResidualAt s β t ht p.1 p.2) :=
    measurable_uncurry_finiteResidualAt s β t ht
  have hE : Measurable (fun x : ℝ => (e x,z)) := continuous_projIcc.measurable.prodMk measurable_const
  have hf : Measurable f := (EuclideanSpace.proj l).continuous.measurable.comp (hMe.comp hE)
  have hF (o : Option (Fin N)) : f (s.q (i+stieltjesOffset o)) =
      nodeRawResidual s β t ht (i+stieltjesOffset o) z l := by
    let v := i+stieltjesOffset o
    have hv : v ≤ (vectorDyadicIndex j+1)+2 := hOff o
    have he : e (s.q v) = ⟨s.q v,s.q_nonneg hv,s.q_le_one hv⟩ :=
      projIcc_of_mem zero_le_one ⟨s.q_nonneg hv,s.q_le_one hv⟩
    change finiteResidualAt s β t ht (e (s.q v)) z l = _
    rw [he,finiteResidualAt_node s β t ht v hv]
  have hfRound (r : Paper.Overlap) : f (roundLevel j r) = dyadicRawResidual μ β t ht r j z l := by
    have he : e (roundLevel j r) = roundLevel j r := projIcc_of_mem zero_le_one (roundLevel j r).2
    change finiteResidualAt s β t ht (e (roundLevel j r)) z l = _
    rw [he,dyadicRawResidual_eq_rounding]
    rfl
  let G := fun r : Paper.Overlap => if u < roundLevel j r then dyadicRawResidual μ β t ht r j z else 0
  have hG : Measurable G := Measurable.ite
    (measurableSet_lt measurable_const (Paper.measurable_parisiGridRound _))
    ((measurable_uncurry_dyadicRawResidual μ β t ht j).comp (measurable_id.prodMk measurable_const))
    measurable_const
  have hiG : Integrable G (μ : Measure Paper.Overlap) := Integrable.of_bound hG.aestronglyMeasurable
    (2*Real.sqrt (n:ℝ)) (.of_forall fun r => by
      change ‖if u < roundLevel j r then dyadicRawResidual μ β t ht r j z else 0‖ ≤ _
      split_ifs
      · exact dyadicRawResidual_bound μ β t ht r j z
      · simp)
  have he := gridTailStieltjesSum_pushforward μ j q f hf
  change (∑ o : Option (Fin N),vectorTailStieltjesWeight s N o*f (s.q (i+stieltjesOffset o))) =
    Paper.parisiCDF μ u * f u + ∫ r : Paper.Overlap, if u < roundLevel j r then f (roundLevel j r) else 0
      ∂(μ : Measure Paper.Overlap) at he
  unfold dyadicWeightedResidual weightedResidual finiteWeightedResidual
  simp only [WithLp.ofLp_add,Pi.add_apply,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply]
  rw [eval_integral_piLp (fun l => hiG.eval_piLp l)]
  change _ + (∫ r, G r l ∂(μ : Measure Paper.Overlap)) =
    ∑ o : Option (Fin N), vectorTailStieltjesWeight s N o * nodeRawResidual s β t ht (i+stieltjesOffset o) z l
  rw [show f u = dyadicRawResidual μ β t ht q j z l from hfRound q] at he
  simp_rw [hF,hfRound] at he
  rw [he]
  congr 1
  exact integral_congr_ae (.of_forall fun r => by
    change G r l = if u < roundLevel j r then dyadicRawResidual μ β t ht r j z l else 0
    by_cases hr : u < roundLevel j r
    · simp only [G,hr,ite_true]
    · simp only [G,hr,ite_false,PiLp.zero_apply])

end
end SKSharp.Energy
