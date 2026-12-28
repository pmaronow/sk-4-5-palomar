module
public import EnergySpineVector
public import ShortThermalTensorPrune

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp.Thermal

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type} {n : ℕ}

abbrev forestReadName (S : Type) [Inhabited S] (P : CompactForestShape X)
    (x : X) (σ : ForestOutcome S P) : S := readName (.fork P) σ x

mutual
  theorem kernel_readName (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (T : CompactShape X) (q : clocks T) (h : clockOrdered a T q) (x : X)
      (hx : (shapeLabels T).count x = 1) :
      (kernel D μ a T q).map (fun σ => readName T σ x) = anisotropicObservationTerminalSpinKernel D μ a := by
    cases T with
    | leaf A =>
      change A.count x = 1 at hx
      have hm : x ∈ A := Multiset.count_pos.mp (by rw [hx]; norm_num)
      have he : (fun σ : Configuration n => readName (.leaf A) σ x) = id :=
        funext fun σ => readName_of_occurs (.leaf A) σ x hx.le ⟨hm,rfl⟩
      rw [he,Kernel.map_id]
      rfl
    | fork P =>
      change a ≤ q.1 ∧ forestClockOrdered q.1 P q.2 at h
      change (forestKernel D μ q.1 P q.2 ∘ₖ anisotropicObservationTransition D μ a q.1).map
        (forestReadName (Configuration n) P x) = _
      rw [Kernel.map_comp, forestKernel_readName D μ q.1 P q.2 h.2 x hx]
      unfold anisotropicObservationTerminalSpinKernel
      rw [Kernel.comp_assoc, anisotropicObservationTransition_semigroup _ _ a q.1 1 h.1 q.1.property.2]
  theorem forestKernel_readName (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (a : ClockLevel) (P : CompactForestShape X) (q : forestClocks P) (h : forestClockOrdered a P q)
      (x : X) (hx : (forestShapeLabels P).count x = 1) :
      (forestKernel D μ a P q).map (forestReadName (Configuration n) P x) =
        anisotropicObservationTerminalSpinKernel D μ a := by
    cases P with
    | nil => simp [forestShapeLabels] at hx
    | cons T P =>
      change clockOrdered a T q.1 ∧ forestClockOrdered a P q.2 at h
      let _ := outcomeSingleton (S := Configuration n) T
      let _ := forestOutcomeSingleton (S := Configuration n) P
      let _ := kernel_markov D μ a T q.1
      let _ := forestKernel_markov D μ a P q.2
      have hsum : (shapeLabels T).count x + (forestShapeLabels P).count x = 1 := by
        simpa only [forestShapeLabels, Multiset.count_add] using hx
      by_cases hT : x ∈ shapeLabels T
      · have h₁ : (shapeLabels T).count x = 1 := by
          have := Multiset.count_pos.mpr hT
          omega
        have he : forestReadName (Configuration n) (.cons T P) x = (fun σ => readName T σ x) ∘ Prod.fst := by
          funext σ
          obtain ⟨b,hb⟩ := occurs_exists x T σ.1 hT
          exact (readName_of_occurs (.fork (.cons T P)) σ x hx.le (.inl hb)).trans
            (readName_of_occurs T σ.1 x h₁.le hb).symm
        rw [forestKernel, he, Kernel.map_comp_right _ measurable_fst (measurable_of_finite _),
          ← Kernel.fst_eq, Kernel.fst_prod]
        exact kernel_readName D μ a T q.1 h.1 x h₁
      · have h₀ : (shapeLabels T).count x = 0 := Multiset.count_eq_zero_of_notMem hT
        have h₁ : (forestShapeLabels P).count x = 1 := by omega
        have hP : x ∈ forestShapeLabels P := Multiset.count_pos.mp (by rw [h₁]; omega)
        have he : forestReadName (Configuration n) (.cons T P) x =
            forestReadName (Configuration n) P x ∘ Prod.snd := by
          funext σ
          obtain ⟨b,hb⟩ := occursForest_exists x P σ.2 hP
          exact (readName_of_occurs (.fork (.cons T P)) σ x hx.le (.inr hb)).trans
            (readName_of_occurs (.fork P) σ.2 x h₁.le hb).symm
        rw [forestKernel, he, Kernel.map_comp_right _ measurable_snd (measurable_of_finite _),
          ← Kernel.snd_eq, Kernel.snd_prod]
        exact forestKernel_readName D μ a P q.2 h.2 x h₁
end

end
end SKSharp.Heat.CompactShape
