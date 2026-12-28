module
public import ShortThermalStarProjection
public import ShortThermalScalarStar
public import ShortThermalScalarRename

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem starSource_injective {a b : Fin 5} (hab : a ≠ b) :
    Function.Injective (starSource a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [starSource,hab,hab.symm]

theorem starSelected_eq_singleton (a b : Fin 5) (hab : a ≠ b) (i : Fin 6) :
    starSelected a b (starSource a b i) = {i} := by
  apply Multiset.ext.mpr
  intro j
  rw [starSelected_count]
  by_cases he : j=i
  · subst j
    simp
  · have hs := (starSource_injective hab).ne he
    simp [he,hs]

theorem starSelected_eq_zero (a b : Fin 5) (k : StarName) (h : ¬∃ i, starSource a b i = k) :
    starSelected a b k = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro i hi
  exact h ⟨i,(mem_starSelected a b k i).mp hi⟩

def liftStarKeep (a b : Fin 5) (keep : Fin 6 → Bool) (k : StarName) : Bool :=
  decide (∃ i, starSource a b i = k ∧ keep i = true)

theorem starSelected_feature (a b : Fin 5) (hab : a ≠ b) (keep : Fin 6 → Bool)
    (k : StarName) (σ : Configuration 1) :
    ((starSelected a b k).map (fun i => selectedScalarFeature keep i σ)).prod =
      selectedScalarFeature (liftStarKeep a b keep) k σ := by
  by_cases h : ∃ i, starSource a b i = k
  · obtain ⟨j,rfl⟩ := h
    rw [starSelected_eq_singleton a b hab]
    have hex : (∃ i, starSource a b i = starSource a b j ∧ keep i = true) ↔ keep j = true := by
      constructor
      · rintro ⟨i,hij,hi⟩
        rwa [← starSource_injective hab hij]
      · exact fun hj => ⟨j,rfl,hj⟩
    simp only [Multiset.map_singleton,Multiset.prod_singleton,selectedScalarFeature,liftStarKeep,decide_eq_true_eq,
      hex]
  · rw [starSelected_eq_zero a b k h]
    have hz : ¬∃ i, starSource a b i = k ∧ keep i = true := fun ⟨i,hi,_⟩ => h ⟨i,hi⟩
    simp [selectedScalarFeature,liftStarKeep,hz]

def finiteStarTree (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) : CompactTree (Fin 6) :=
  realize (selectedStarShape U a b) (selectedStarClocks p U a b)

theorem finiteStar_namedMoment (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u)
    (a b : Fin 5) (hab : a ≠ b) (keep : Fin 6 → Bool) :
    scalarNamedMoment β hβ μ s (finiteStarTree p U a b) keep =
      compactTransition β μ 0 p (fun x => ∏ k, scalarArmMoment β μ p (U k)
        (liftStarKeep a b keep (k,false)) (liftStarKeep a b keep (k,true)) x) 0 := by
  have hn : (shapeLabels (selectedStarShape U a b)).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    exact fun i => (selectedStar_count U a b i).le
  unfold finiteStarTree selectedStarShape selectedStarClocks
  rw [scalarNamedMoment_decorate_tensor β hβ μ s (starSelected a b) (starShape U) (starClocks p U) keep hn]
  have he : (fun k σ => ((starSelected a b k).map (fun i => selectedScalarFeature keep i σ)).prod) =
      selectedScalarFeature (liftStarKeep a b keep) := funext fun k => funext fun σ =>
    starSelected_feature a b hab keep k σ
  rw [he]
  exact scalarStar_native_moment β hβ μ s p U hU _

end
end SKSharp.Thermal
