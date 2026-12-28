module
public import SKUpper.Marked.ScheduledMoveRows

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route.ScheduledMoveRows

variable {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {F : ScheduledAppends D I k}

abbrev rowMeasure (A : ScheduledMoveRows D F) (π : Measure I) (i : Fin A.rowCount) :
    Measure ((I × (ℝ × ℝ)) × (ℝ × ℝ)) :=
  (π.prod (rankPairLaw D (A.cell i).firstUsage)).prod (rankPairLaw D (A.cell i).secondUsage)

private theorem weightedDensity_eq_finsetSum_of_paying {ι : Type*}
    (A : ScheduledMoveRows D F) (weight : I → ℝ) (total : Readout F)
    (parts : ι → Readout F) (labels : Finset ι)
    (decomposition : ∀ (i : Fin A.rowCount) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)),
      z ∈ (A.cell i).occupied → (A.cell i).coefficient z ≠ 0 → weight z.1.1 ≠ 0 →
      let u := (A.cell i).firstMove z.1.1 z.1.2
      let v := (A.cell i).secondMove z.1.1 z.1.2 z.2
      total z.1.1 u v = ∑ j ∈ labels, parts j z.1.1 u v)
    (i : Fin A.rowCount) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) :
    weight z.1.1 * A.density total i z =
      ∑ j ∈ labels, weight z.1.1 * A.density (parts j) i z := by
  by_cases occupied : z ∈ (A.cell i).occupied
  · by_cases coefficient_zero : (A.cell i).coefficient z = 0
    · simp [density,occupied,coefficient_zero]
    by_cases weight_zero : weight z.1.1 = 0
    · simp [weight_zero]
    simp only [density, Set.indicator_of_mem occupied]
    rw [decomposition i z occupied coefficient_zero weight_zero, Finset.mul_sum, Finset.mul_sum]
  · simp [density,occupied]

theorem integral_weighted_native_eq_rows
    (A : ScheduledMoveRows D F) (π : Measure I) [SFinite π]
    (weight : I → ℝ) (f : Readout F)
    (expansion : ∀ᵐ x ∂π, nativeValue F f x = A.evaluate f x)
    (joint : ∀ i, Integrable (fun z => weight z.1.1 * A.density f i z) (A.rowMeasure π i)) :
    Integrable (fun x => weight x * nativeValue F f x) π ∧
      (∫ x, weight x * nativeValue F f x ∂π) =
        ∑ i, ∫ z, weight z.1.1 * A.density f i z ∂A.rowMeasure π i := by
  let row (i : Fin A.rowCount) (x : I) :=
    ∫ w, ∫ v, weight x * A.density f i ((x,w),v) ∂rankPairLaw D (A.cell i).secondUsage
      ∂rankPairLaw D (A.cell i).firstUsage
  have row_integrable (i : Fin A.rowCount) : Integrable (row i) π :=
    (joint i).integral_prod_left.integral_prod_left
  have exterior : (fun x => weight x * nativeValue F f x) =ᵐ[π] (fun x => ∑ i, row i x) := by
    filter_upwards [expansion] with x hx
    simp only [hx, evaluate, Finset.mul_sum, row, integral_const_mul]
  have sum_integrable := integrable_finsetSum Finset.univ (fun i _ => row_integrable i)
  refine ⟨sum_integrable.congr exterior.symm, ?_⟩
  rw [integral_congr_ae exterior, integral_finsetSum Finset.univ (fun i _ => row_integrable i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod _ (joint i), integral_prod _ (joint i).integral_prod_left]

theorem integral_weighted_native_eq_sum_of_paying {ι : Type*}
    (A : ScheduledMoveRows D F) (π : Measure I) [SFinite π]
    (weight : I → ℝ) (total : Readout F) (parts : ι → Readout F) (labels : Finset ι)
    (expansion : ∀ᵐ x ∂π, nativeValue F total x = A.evaluate total x)
    (decomposition : ∀ (i : Fin A.rowCount) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)),
      z ∈ (A.cell i).occupied → (A.cell i).coefficient z ≠ 0 → weight z.1.1 ≠ 0 →
      let u := (A.cell i).firstMove z.1.1 z.1.2
      let v := (A.cell i).secondMove z.1.1 z.1.2 z.2
      total z.1.1 u v = ∑ j ∈ labels, parts j z.1.1 u v)
    (joint : ∀ j ∈ labels, ∀ i,
      Integrable (fun z => weight z.1.1 * A.density (parts j) i z) (A.rowMeasure π i)) :
    Integrable (fun x => weight x * nativeValue F total x) π ∧
      (∫ x, weight x * nativeValue F total x ∂π) =
        ∑ j ∈ labels, ∑ i, ∫ z, weight z.1.1 * A.density (parts j) i z ∂A.rowMeasure π i := by
  have equality := weightedDensity_eq_finsetSum_of_paying A weight total parts labels decomposition
  have total_integrable (i : Fin A.rowCount) :
      Integrable (fun z => weight z.1.1 * A.density total i z) (A.rowMeasure π i) :=
    (integrable_finsetSum labels (fun j hj => joint j hj i)).congr
      (Filter.Eventually.of_forall fun z => (equality i z).symm)
  obtain ⟨exterior_integrable, row_sum⟩ :=
    A.integral_weighted_native_eq_rows π weight total expansion total_integrable
  refine ⟨exterior_integrable, ?_⟩
  rw [row_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (Filter.Eventually.of_forall (equality i)),
    integral_finsetSum labels (fun j hj => joint j hj i)]

private def componentOrRemainder (parts : Fin 13 → Readout F) (repeated unmarked : Readout F) :
    Fin 13 ⊕ Bool → Readout F
  | .inl c => parts c
  | .inr true => repeated
  | .inr false => unmarked

theorem integral_weighted_native_eq_classes_and_remainders
    (A : ScheduledMoveRows D F) (π : Measure I) [SFinite π]
    (weight : I → ℝ) (total : Readout F) (parts : Fin 13 → Readout F)
    (repeated unmarked : Readout F)
    (expansion : ∀ᵐ x ∂π, nativeValue F total x = A.evaluate total x)
    (decomposition : ∀ (i : Fin A.rowCount) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)),
      z ∈ (A.cell i).occupied → (A.cell i).coefficient z ≠ 0 → weight z.1.1 ≠ 0 →
      let u := (A.cell i).firstMove z.1.1 z.1.2
      let v := (A.cell i).secondMove z.1.1 z.1.2 z.2
      total z.1.1 u v = (∑ c, parts c z.1.1 u v) + (repeated z.1.1 u v + unmarked z.1.1 u v))
    (component_integrable : ∀ c i,
      Integrable (fun z => weight z.1.1 * A.density (parts c) i z) (A.rowMeasure π i))
    (repeated_integrable : ∀ i,
      Integrable (fun z => weight z.1.1 * A.density repeated i z) (A.rowMeasure π i))
    (unmarked_integrable : ∀ i,
      Integrable (fun z => weight z.1.1 * A.density unmarked i z) (A.rowMeasure π i)) :
    Integrable (fun x => weight x * nativeValue F total x) π ∧
      (∫ x, weight x * nativeValue F total x ∂π) =
        (∑ c, ∑ i, ∫ z, weight z.1.1 * A.density (parts c) i z ∂A.rowMeasure π i) +
          ((∑ i, ∫ z, weight z.1.1 * A.density repeated i z ∂A.rowMeasure π i) +
            (∑ i, ∫ z, weight z.1.1 * A.density unmarked i z ∂A.rowMeasure π i)) := by
  let allParts := componentOrRemainder parts repeated unmarked
  have result := A.integral_weighted_native_eq_sum_of_paying π weight total allParts Finset.univ
    expansion (by
      intro i z ho hc hw
      simpa only [Fintype.sum_sum_type, Fintype.sum_bool, allParts, componentOrRemainder]
        using decomposition i z ho hc hw)
    (by
      intro j _ i
      rcases j with c | flag
      · exact component_integrable c i
      · cases flag
        · exact unmarked_integrable i
        · exact repeated_integrable i)
  simpa only [Fintype.sum_sum_type, Fintype.sum_bool, allParts, componentOrRemainder] using result

end SKUpper.Route.ScheduledMoveRows
