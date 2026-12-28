module
public import EnergySpineTrial
public import ShortThermalPrefixWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape FourPapersCommon

variable (D : Trial) {X : Type}

def armProjection (p : Level) (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) (ω : VectorMarkedSample D.N) : ℝ :=
  ∫ z, F z ∂trialTreeKernel D p T q (vectorTrialObservation D p ω.1)

def armTerminal : (T : CompactShape X) → (q : clocks T) →
    (Outcome (Configuration D.N) T → ℝ) → VectorMarkedSample D.N → ℝ
  | .leaf _, _, F, ω => F ω.2
  | .fork P, q, F, ω => ∫ z,F z ∂trialForestKernel D q.1 P q.2 (vectorTrialObservation D q.1 ω.1)

private theorem kernelOutcome_measurable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] {K : Kernel Ω S} [IsMarkovKernel K] (F : S → ℝ) :
    Measurable (fun ω => ∫ z,F z ∂K ω) := by
  let _ := Fintype.ofFinite S
  have he (ω : Ω) : (∫ z,F z ∂K ω)=∑ z, (K ω).real {z}*F z := by
    rw [integral_fintype Integrable.of_finite]
    rfl
  simp_rw [he]
  exact Finset.measurable_sum _ fun z _ => ((K.measurable_coe (measurableSet_singleton z)).ennreal_toReal).mul_const _

theorem armProjection_measurable (p : Level) (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) : Measurable (armProjection D p T q F) := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  let _ := trialTreeKernel_markov D p T q
  exact (kernelOutcome_measurable (K := trialTreeKernel D p T q) F).comp
    ((vectorTrialObservation_measurable D p).comp measurable_fst)

theorem armProjection_bound (p : Level) (T : CompactShape X) (q : clocks T) (F : Outcome (Configuration D.N) T → ℝ)
    {C : ℝ} (hC : ∀ z, ‖F z‖≤C) (ω : VectorMarkedSample D.N) : ‖armProjection D p T q F ω‖≤C := by
  let _ := trialTreeKernel_markov D p T q
  let μ := trialTreeKernel D p T q (vectorTrialObservation D p ω.1)
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (trialTreeKernel D p T q _))
  exact (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hC)).trans_eq (by rw [probReal_univ,mul_one])

theorem armTerminal_measurable (T : CompactShape X) (q : clocks T) (F : Outcome (Configuration D.N) T → ℝ) :
    Measurable (armTerminal D T q F) := by
  cases T with
  | leaf A => exact (measurable_of_finite F).comp measurable_snd
  | fork P =>
    let _ := forestOutcomeSingleton (S := Configuration D.N) P
    let _ := trialForestKernel_markov D q.1 P q.2
    exact (kernelOutcome_measurable (K := trialForestKernel D q.1 P q.2) F).comp
      ((vectorTrialObservation_measurable D q.1).comp measurable_fst)

theorem armTerminal_bound (T : CompactShape X) (q : clocks T) (F : Outcome (Configuration D.N) T → ℝ)
    {C : ℝ} (hC : ∀ z, ‖F z‖≤C) (ω : VectorMarkedSample D.N) : ‖armTerminal D T q F ω‖≤C := by
  cases T with
  | leaf A => exact hC ω.2
  | fork P =>
    let _ := trialForestKernel_markov D q.1 P q.2
    let μ := trialForestKernel D q.1 P q.2 (vectorTrialObservation D q.1 ω.1)
    let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (trialForestKernel D q.1 P q.2 _))
    exact (norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hC)).trans_eq (by rw [probReal_univ,mul_one])

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem armProjection_condExp (p : Level) (T : CompactShape X) (q : clocks T)
    (hOrder : clockOrdered p T q) (F : Outcome (Configuration D.N) T → ℝ)
    {C : ℝ} (hC : ∀ z, ‖F z‖≤C) :
    (physicalLaw D)[armTerminal D T q F | brownianPast D p] =ᵐ[physicalLaw D] armProjection D p T q F := by
  cases T with
  | leaf A =>
    have hC := vectorConditionalTerminalSpinKernel_condExp D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p F
    have hE := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) p
    filter_upwards [hC,hE] with ω hω hEω
    change _=∫ z,F z ∂trialTreeKernel D p (.leaf A) () (vectorTrialObservation D p ω.1)
    rw [trialTreeKernel,vectorTrialObservation,← hEω]
    exact hω
  | fork P =>
    let Δ := trialForestKernel D q.1 P q.2
    let V := vectorTrialTransition D p q.1
    let state := vectorTrialObservation D p
    let G (z : VectorState D.N) := ∫ σ,F σ ∂Δ z
    let _ := forestOutcomeSingleton (S := Configuration D.N) P
    let _ : IsMarkovKernel Δ := trialForestKernel_markov D q.1 P q.2
    let _ : IsMarkovKernel V := isMarkovKernel_independentNoiseKernel _ _
      (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) p q.1)
    have hGm : Measurable G := kernelOutcome_measurable (K := Δ) F
    have hG (z : VectorState D.N) : ‖G z‖≤C :=
      (norm_integral_le_of_norm_le_const (μ := Δ z) (.of_forall hC)).trans_eq (by rw [probReal_univ,mul_one])
    refine (vectorTrialTransition_condExp D hOrder.1 G hGm C hG).trans (.of_forall fun ω => ?_)
    change (∫ z, G z ∂V (state ω.1))=∫ z,F z ∂(Δ ∘ₖ V) (state ω.1)
    exact (Kernel.integral_comp (η := Δ) (κ := V) (a := state ω.1) Integrable.of_finite).symm

theorem armProjection_memLp (p : Level) (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) : MemLp (armProjection D p T q F) ⊤ (physicalLaw D) := by
  obtain ⟨C,hC⟩ := (finite_range (fun z => ‖F z‖)).bddAbove
  exact MemLp.of_bound (armProjection_measurable D p T q F).aestronglyMeasurable C
    (.of_forall (armProjection_bound D p T q F (fun z => hC (mem_range_self z))))

theorem armProjection_condExp_between {a b : Level} (hab : a≤b) (T : CompactShape X) (q : clocks T)
    (ha : clockOrdered a T q) (hb : clockOrdered b T q) (F : Outcome (Configuration D.N) T → ℝ) :
    (physicalLaw D)[armProjection D b T q F|brownianPast D a]=ᵐ[physicalLaw D] armProjection D a T q F := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  obtain ⟨C,hC⟩ := (finite_range (fun z => ‖F z‖)).bddAbove
  have h (z : Outcome (Configuration D.N) T) : ‖F z‖≤C := hC (mem_range_self z)
  have h₁ := armProjection_condExp D a T q ha F h
  have h₂ := armProjection_condExp D b T q hb F h
  have hPast : brownianPast D a ≤ brownianPast D b := vectorSpinPast_mono hab
  have hm : brownianPast D b ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  exact (condExp_congr_ae (m := brownianPast D a) h₂.symm).trans ((condExp_condExp_of_le hPast hm).trans h₁)

theorem armProjection_adapted (p : Level) (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) :
    Measurable[brownianPast D p] (armProjection D p T q F) := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  let _ := trialTreeKernel_markov D p T q
  have hx : Measurable[brownianPast D p] (fun ω : Sample D => vectorTrialObservation D p ω.1) :=
    (vectorTrialObservation_adapted D p).comp (comap_measurable Prod.fst)
  exact (kernelOutcome_measurable (K := trialTreeKernel D p T q) F).comp hx

end
end SKSharp.Heat.Cubic
