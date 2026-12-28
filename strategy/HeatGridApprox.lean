module
public import HeatGridScheme
public import HeatCompactRunLimit

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace SKSharp.Heat.GridLaw
noncomputable section

open Paper QuantitativePaper QuantitativeFollowup

def preservingNodes (S : Finset ClockLevel) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (j : ℕ) : GridNodes where
  nodes := S ∪ (FRSB.finite_range_preservingRound S j).toFinset
  zero_mem := Finset.mem_union_left _ h0
  one_mem := Finset.mem_union_left _ h1

theorem mem_preservingNodes (S : Finset ClockLevel) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (j : ℕ)
    {q : ClockLevel} (hq : q ∈ S) : q ∈ (preservingNodes S h0 h1 j).nodes :=
  Finset.mem_union_left _ hq

theorem preservingRound_mem_nodes (S : Finset ClockLevel) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (j : ℕ) (p : ClockLevel) :
    FRSB.preservingRound S j p ∈ (preservingNodes S h0 h1 j).nodes :=
  Finset.mem_union_right _ (by simpa only [Set.Finite.mem_toFinset] using Set.mem_range_self (f := FRSB.preservingRound S j) p)

def preserving (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1)
    (hμ : μ ∈ scalarFloor s) (hν0 : parisiFreeMeasure μ s {0} = 0) (hν1 : parisiFreeMeasure μ s {1} = 0)
    (S : Finset ClockLevel) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (j : ℕ) : GridLaw where
  toGridNodes := preservingNodes S h0 h1 j
  profile := FRSB.preservingMeasure μ S j
  floor := s
  floor_pos := hs.1
  free := (parisiFreeMeasure μ s).map (FRSB.preservingRound S j)
  finite_free := (parisiFreeMeasure μ s).isFiniteMeasure_map _
  ae_nodes := (ae_map_iff (FRSB.measurable_preservingRound S j).aemeasurable
    (preservingNodes S h0 h1 j).nodes.finite_toSet.measurableSet).mpr
      (Eventually.of_forall (preservingRound_mem_nodes S h0 h1 j))
  free_zero := by
    rw [Measure.map_apply (FRSB.measurable_preservingRound S j) (measurableSet_singleton _)]
    convert hν0 using 2
    exact Set.ext (fun p => FRSB.preservingRound_eq_iff S j p 0 h0)
  free_one := by
    rw [Measure.map_apply (FRSB.measurable_preservingRound S j) (measurableSet_singleton _)]
    convert hν1 using 2
    exact Set.ext (fun p => FRSB.preservingRound_eq_iff S j p 1 h1)
  combine := by
    rw [FRSB.preservingMeasure,ProbabilityMeasure.toMeasure_map]
    rw [← root_add_parisiFreeMeasure μ s ⟨hs.1.le,hs.2⟩ hμ, Measure.map_add _ _ (FRSB.measurable_preservingRound S j),
      Measure.map_smul _ (FRSB.measurable_preservingRound S j).aemeasurable,Measure.map_dirac' (FRSB.measurable_preservingRound S j)]
    have he : FRSB.preservingRound S j zeroOverlap = 0 := FRSB.preservingRound_fixed S j 0 h0
    rw [he]

end
end SKSharp.Heat.GridLaw
