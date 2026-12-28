module
public import ShortThermalNamedProduct
public import QuantitativeFollowup.AnisotropicObservationSemigroup

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativeFollowup QuantitativePaper

namespace SKSharp.Heat
noncomputable section

variable {n : ℕ} {X : Type}

mutual
  theorem conditionalTensor_one (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (t : CompactTree X)
      (hF : ∀ x ∈ t.labels, ∀ σ, F x σ = 1) (z : AnisotropicObservationState n) :
      conditionalTensor D μ F a t z = 1 := by
    cases t with
    | leaf A =>
      have he (σ : Configuration n) : (A.map (fun x => F x σ)).prod = 1 := by
        rw [show A.map (fun x => F x σ) = A.map (fun _ => (1:ℝ))
          from Multiset.map_congr rfl (fun x hx => hF x hx σ), Multiset.prod_map_one]
      simp only [conditionalTensor, SKSharp.Thermal.terminalRead, he, integral_const, probReal_univ, one_smul]
    | fork q ts =>
      simp only [conditionalTensor, conditionalForestTensor_one D μ F q ts hF,
        integral_const, probReal_univ, one_smul]
  theorem conditionalForestTensor_one (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (ts : CompactForest X)
      (hF : ∀ x ∈ CompactTree.forestLabels ts, ∀ σ, F x σ = 1) (z : AnisotropicObservationState n) :
      conditionalForestTensor D μ F a ts z = 1 := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [conditionalForestTensor, conditionalTensor_one D μ F a t
        (fun x hx => hF x (Multiset.mem_add.mpr (.inl hx))),
        conditionalForestTensor_one D μ F a ts (fun x hx => hF x (Multiset.mem_add.mpr (.inr hx))),
        one_mul]
end

theorem conditionalForestTensor_prune (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (q : ClockLevel) (L R : CompactForest X) (t : CompactTree X)
    (hF : ∀ x ∈ t.labels, ∀ σ, F x σ = 1) (z : AnisotropicObservationState n) :
    conditionalForestTensor D μ F q (L.append (.cons t R)) z =
      conditionalForestTensor D μ F q (L.append R) z := by
  simp only [conditionalForestTensor_append, conditionalForestTensor,
    conditionalTensor_one D μ F q t hF z, one_mul]

theorem conditionalTensor_prune (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (a q : ClockLevel) (L R : CompactForest X) (t : CompactTree X)
    (hF : ∀ x ∈ t.labels, ∀ σ, F x σ = 1) (z : AnisotropicObservationState n) :
    conditionalTensor D μ F a (.fork q (L.append (.cons t R))) z =
      conditionalTensor D μ F a (.fork q (L.append R)) z := by
  simp only [conditionalTensor, conditionalForestTensor_prune D μ F q L R t hF]

theorem conditionalTensor_unaryLeaf (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) {a q : ClockLevel} (haq : a ≤ q) (A : Multiset X)
    (z : AnisotropicObservationState n) :
    conditionalTensor D μ F a (.fork q (.cons (.leaf A) .nil)) z =
      conditionalTensor D μ F a (.leaf A) z := by
  simp only [conditionalTensor, conditionalForestTensor, mul_one, SKSharp.Thermal.terminalRead]
  rw [← Kernel.integral_comp Integrable.of_finite]
  simp only [anisotropicObservationTerminalSpinKernel]
  rw [Kernel.comp_assoc, anisotropicObservationTransition_semigroup _ _ a q 1 haq q.property.2]

theorem conditionalTensor_unaryFork (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) {a q u : ClockLevel} (haq : a ≤ q) (hqu : q ≤ u) (T : CompactForest X)
    (z : AnisotropicObservationState n)
    (hI : Integrable (fun y => conditionalForestTensor D μ F u T y)
      (anisotropicObservationTransition D μ a u z)) :
    conditionalTensor D μ F a (.fork q (.cons (.fork u T) .nil)) z =
      conditionalTensor D μ F a (.fork u T) z := by
  simp only [conditionalTensor, conditionalForestTensor, mul_one]
  have e := anisotropicObservationTransition_semigroup D μ a q u haq hqu
  rw [← e] at hI
  rw [← Kernel.integral_comp hI, e]

end
end SKSharp.Heat
