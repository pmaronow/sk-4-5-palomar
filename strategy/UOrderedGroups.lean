module
public import UCommonCells
public import UPieceRectangles

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

variable {ι : Type*} [Fintype ι]

def orderedGeneration (η : Measure Level) (C : ι → Set Level) (j : ℕ) : Measure (Level × Level) :=
  ∑ i, SKPortable.rectangleLaw (η.restrict (C i)) (j+1)

def orderedPairs (η : Measure Level) (C : ι → Set Level) (J : ℕ) : Measure (Level × Level) :=
  ∑ i, SKPortable.truncatedRectangleLaw (η.restrict (C i)) J

def orderedRemainder (η : Measure Level) (C : ι → Set Level) (J : ℕ) : Measure Level :=
  ∑ i, rectangleRemainder (η.restrict (C i)) J

theorem sum_cell_restrict {η : Measure Level} {C : ι → Set Level}
    (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) : (∑ i, η.restrict (C i)) = η := by
  rw [← Measure.sum_fintype,← Measure.restrict_iUnion hd hC,Measure.restrict_eq_self_of_ae_mem hCover]

theorem orderedGeneration_marginals {η : Measure Level} [IsFiniteMeasure η] {C : ι → Set Level}
    (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (j : ℕ) :
    (orderedGeneration η C j).map Prod.snd ≤ η ∧ (orderedGeneration η C j).map Prod.fst ≤ (2:ℝ≥0∞) • η := by
  have hPartition := sum_cell_restrict hC hd hCover
  have h (i : ι) := rectangleLaw_marginals (η:=η.restrict (C i)) (show 1 ≤ j+1 by omega)
  unfold orderedGeneration
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable,Measure.map_finset_sum' measurable_fst.aemeasurable]
  exact ⟨(Finset.sum_le_sum fun i _ => (h i).1).trans_eq hPartition,
    (Finset.sum_le_sum fun i _ => (h i).2).trans_eq (by rw [← Finset.smul_sum,hPartition])⟩

theorem orderedGeneration_span {η : Measure Level} [IsFiniteMeasure η] {C : ι → Set Level}
    (hC : ∀ i, MeasurableSet (C i)) (hatom : ∀ q : Level, η {q} = 0) (j : ℕ) :
    ∀ᵐ z ∂orderedGeneration η C j, z.2 < z.1 ∧ ∃ i, z.1 ∈ C i ∧ z.2 ∈ C i := by
  unfold orderedGeneration
  rw [← Measure.sum_fintype,Measure.ae_sum_iff]
  intro i
  let μ := η.restrict (C i)
  let P := SKPortable.rectangleLaw μ (j+1)
  have h₀ := rectangleLaw_order (η:=μ) (fun q => nonpos_iff_eq_zero.mp (by
    simpa only [hatom q] using (Measure.restrict_le_self : μ ≤ η) {q})) (by omega : 1 ≤ j+1)
  have hP := rectangleLaw_marginals (η:=μ) (by omega : 1 ≤ j+1)
  have hS₀ : ∀ᵐ p ∂P, p.2 ∈ C i := ae_of_ae_map measurable_snd.aemeasurable
    ((ae_restrict_mem (hC i)).filter_mono (ae_mono hP.1))
  have hS₁ : ∀ᵐ p ∂P, p.1 ∈ C i := ae_of_ae_map measurable_fst.aemeasurable
    ((Measure.ae_smul_measure (ae_restrict_mem (hC i)) (2:ℝ≥0∞)).filter_mono (ae_mono hP.2))
  filter_upwards [h₀,hS₀,hS₁] with z hz hq hp
  exact ⟨hz, i, hp, hq⟩

theorem orderedPairs_eq_sum (η : Measure Level) (C : ι → Set Level) (J : ℕ) :
    orderedPairs η C J = ∑ j ∈ Finset.range J, orderedGeneration η C j := by
  unfold orderedPairs orderedGeneration SKPortable.truncatedRectangleLaw
  rw [Finset.sum_comm]

theorem orderedPairs_marginals {η : Measure Level} [IsFiniteMeasure η] {C : ι → Set Level}
    (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (J : ℕ) :
    (orderedPairs η C J).map Prod.snd + orderedRemainder η C J = η ∧
    (orderedPairs η C J).map Prod.fst ≤ (2:ℝ≥0∞) • η := by
  have hPartition := sum_cell_restrict hC hd hCover
  have h (i : ι) := rectangleRemainder_add (η.restrict (C i)) J
  unfold orderedPairs orderedRemainder
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable,Measure.map_finset_sum' measurable_fst.aemeasurable,
    ← Finset.sum_add_distrib]
  refine ⟨(Finset.sum_congr rfl (fun i _ => (h i).1)).trans hPartition,?_⟩
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans_eq (by rw [← Finset.smul_sum,hPartition])

theorem orderedRemainder_mass {η : Measure Level} [IsFiniteMeasure η] {C : ι → Set Level}
    (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (J : ℕ) :
    (orderedRemainder η C J).real univ = η.real univ/(2:ℝ)^J := by
  have hPartition := sum_cell_restrict hC hd hCover
  have hFin (i : ι) : IsFiniteMeasure (rectangleRemainder (η.restrict (C i)) J) :=
    isFiniteMeasure_of_le _ (rankSlice_le (sub_nonneg.mpr (div_le_self measureReal_nonneg
      (one_le_pow₀ (by norm_num)))) le_rfl)
  unfold orderedRemainder
  rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum]
  · simp only [← measureReal_def,rectangleRemainder_mass]
    rw [← Finset.sum_div]
    have hMass : ∑ i, (η.restrict (C i)).real univ = η.real univ := by
      calc
        _ = (∑ i, η.restrict (C i)).real univ := by
          rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
          rfl
        _ = _ := congrArg (fun μ : Measure Level => μ.real univ) hPartition
    rw [hMass]
  · exact fun i _ => measure_ne_top _ _

end
end SKSharp.UpperFlank
