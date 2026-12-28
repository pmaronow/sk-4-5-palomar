module
public import EnergyTailScore
public import QuantitativePaper.VectorFutureGridGeometry
public import QuantitativePaper.VectorDyadicHessianPassage

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ}

theorem tailStieltjesSum_eq_profileIntegral (s : RSBScheme k) (i : ℕ) (hi : i ≤ k+1)
    (horder : ∀ p : Fin (k+1), s.q i < s.q (p+1) ↔ i < (p:ℕ)+1)
    (f : ℝ → ℝ) :
    (∑ o : Option (Fin (k+1-i)), vectorTailStieltjesWeight s (k+1-i) o *
      f (s.q (i+stieltjesOffset o))) =
      s.m i*f (s.q i) + ∫ q : Paper.Overlap, if s.q i < (q:ℝ) then f q else 0
        ∂(Paper.parisiSchemeMeasure s : Measure Paper.Overlap) := by
  let N := k+1-i
  have hN : k+2-(k+1-i+1)=i := by omega
  have hFuture := (vectorDepthFutureSum_eq_Ico s i hi f).symm.trans
    (vectorDepthFutureSum_eq_profileIntegral s i hi horder f)
  rw [← hFuture,Fintype.sum_option]
  simp only [vectorTailStieltjesWeight,stieltjesOffset,add_zero,hN]
  congr 1
  let F := fun v : ℕ => (s.m (v+1)-s.m v)*f (s.q (v+1))
  change (∑ o : Fin N, (s.m (i+(o+1))-s.m (i+o))*f (s.q (i+(o+1)))) =
    ∑ v ∈ Finset.Ico i (k+1), F v
  rw [Finset.sum_Ico_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [F,N,add_assoc]

theorem gridTailStieltjesSum_pushforward (μ : Paper.ParisiMeasure) (j : ℕ) (q : Paper.Overlap)
    (f : ℝ → ℝ) (hf : Measurable f) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let i := vectorDyadicTimeIndex q j
    let u := Paper.parisiGridRound (vectorDyadicIndex j) q
    (∑ o : Option (Fin (vectorDyadicIndex j+2-i)), vectorTailStieltjesWeight s (vectorDyadicIndex j+2-i) o *
      f (s.q (i+stieltjesOffset o))) =
      Paper.parisiCDF μ u * f u +
        ∫ r : Paper.Overlap, if u < Paper.parisiGridRound (vectorDyadicIndex j) r
          then f (Paper.parisiGridRound (vectorDyadicIndex j) r) else 0
          ∂(μ : Measure Paper.Overlap) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let i := vectorDyadicTimeIndex q j
  let u := Paper.parisiGridRound (vectorDyadicIndex j) q
  have hi := vectorDyadicTimeIndex_le q j
  have hi0 : 0 < i := by unfold i vectorDyadicTimeIndex; omega
  have he : s.q i = (u:ℝ) := vectorDyadicTimeIndex_node μ q j
  have hm : s.m i = Paper.parisiCDF μ u := by
    have hm' := vectorDyadicNodeMass_eq_CDF μ q j
    unfold vectorDyadicNodeMass observableDepthMass at hm'
    rw [ite_eq_right (show vectorDyadicIndex j+3-i ≠ 0 by omega)] at hm'
    rw [show vectorDyadicIndex j+3-(vectorDyadicIndex j+3-i)=i by omega] at hm'
    exact hm'
  change (∑ o : Option (Fin ((vectorDyadicIndex j+1)+1-i)),
      vectorTailStieltjesWeight s ((vectorDyadicIndex j+1)+1-i) o * f (s.q (i+stieltjesOffset o))) = _
  rw [tailStieltjesSum_eq_profileIntegral s i hi
    (vectorGrid_future_node_order μ (vectorDyadicIndex j) i hi0 hi) f]
  change s.m i*f (s.q i) + (∫ r : Paper.Overlap, if s.q i < (r:ℝ) then f r else 0
    ∂(Paper.parisiSchemeMeasure s : Measure Paper.Overlap)) =
    Paper.parisiCDF μ u*f u + _
  rw [hm,he,FRSB.parisiSchemeMeasure_grid_eq,Paper.parisiGridMeasure,ProbabilityMeasure.toMeasure_map]
  have hMeas : Measurable (fun r : Paper.Overlap => if u < r then f r else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hf.comp measurable_subtype_coe) measurable_const
  congr 1
  exact integral_map_of_stronglyMeasurable (Paper.measurable_parisiGridRound _) hMeas.stronglyMeasurable

end
end SKSharp.Energy
