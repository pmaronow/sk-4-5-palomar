module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.RestartInnovationParts
import QuantitativePaper.VectorNoisePathTrajectoryStability
import Mathlib.Probability.ConditionalExpectation

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open scoped NNReal ENNReal Topology BigOperators
open Function

namespace SKUpper

private def eventOne {Ω : Type*} (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

private theorem measurable_eventOne {Ω : Type*} {m : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[m] A) : Measurable[m] (eventOne A) :=
  measurable_const.indicator hA

private theorem eventOne_mem_Icc {Ω : Type*} (A : Set Ω) (ω : Ω) :
    eventOne A ω ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ A <;> simp [eventOne, h]

private theorem integrable_eventOne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (eventOne A) P :=
  (integrable_const _).indicator hA

private theorem condExp_eventOne_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ ω ∂P, ‖P[eventOne A | m] ω‖ ≤ 1 := by
  letI : MeasurableSpace Ω := mΩ
  have h0 : 0 ≤ᵐ[P] P[eventOne A | m] :=
    condExp_nonneg (.of_forall fun ω => (eventOne_mem_Icc A ω).1)
  have h1 : P[eventOne A | m] ≤ᵐ[P] (fun _ => (1 : ℝ)) := by
    simpa only [condExp_const hm] using
      (condExp_mono (m := m) (integrable_eventOne (P := P) hA) (integrable_const (1 : ℝ))
        (.of_forall fun ω => (eventOne_mem_Icc A ω).2))
  filter_upwards [h0, h1] with ω hω hω'
  exact (Real.norm_of_nonneg hω).trans_le hω'

private theorem test_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Measurable[m] g)
    {C : ℝ} (hgC : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    (∫ ω, g ω * f ω ∂P) = ∫ ω, g ω * P[f | m] ω ∂P := by
  exact (integral_condExp (μ := P) (f := g * f) hm).symm.trans
    (integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hm hg.stronglyMeasurable hf C hgC))

private theorem eventOne_mul_norm {Ω : Type*} {A : Set Ω} {f : Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) {ω : Ω} (hf : ‖f ω‖ ≤ C) : ‖eventOne A ω * f ω‖ ≤ C := by
  by_cases h : ω ∈ A
  · simpa only [eventOne, Set.indicator_of_mem h, one_mul] using hf
  · simp [eventOne, h, hC]

private theorem integral_inter_eventOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : Ω → ℝ) :
    (∫ ω in A ∩ B, f ω ∂P) = ∫ ω, (eventOne A ω * f ω) * eventOne B ω ∂P := by
  rw [← integral_indicator (hA.inter hB)]
  congr 1
  funext ω
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [eventOne, ha, hb]

private theorem setIntegral_eq_on_sup {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hrect : ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      (∫ ω in A ∩ B, f ω ∂P) = ∫ ω in A ∩ B, g ω ∂P)
    {T : Set Ω} (hT : MeasurableSet[m₁ ⊔ m₂] T) :
    (∫ ω in T, f ω ∂P) = ∫ ω in T, g ω ∂P := by
  let C : Set (Set Ω) := image2 (· ∩ ·) {A | MeasurableSet[m₁] A}
    {B | MeasurableSet[m₂] B}
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro A hA
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, hA, univ, MeasurableSet.univ, inter_univ A⟩
      · intro B hB
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, MeasurableSet.univ, B, hB, univ_inter B⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      have hL : m₁ ≤ m₁ ⊔ m₂ := le_sup_left
      have hR : m₂ ≤ m₁ ⊔ m₂ := le_sup_right
      exact MeasurableSet.inter (m := m₁ ⊔ m₂) (hL A hA) (hR B hB)
  have hpi : IsPiSystem C := by
    rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨V, hV, W, hW, rfl⟩ _
    exact ⟨A ∩ V, MeasurableSet.inter (m := m₁) hA hV,
      B ∩ W, MeasurableSet.inter (m := m₂) hB hW, by
        ext ω
        simp only [mem_inter_iff]
        tauto⟩
  have huniv : (∫ ω, f ω ∂P) = ∫ ω, g ω ∂P := by
    simpa using hrect univ univ MeasurableSet.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
    (∫ ω in s, f ω ∂P) = ∫ ω in s, g ω ∂P) hgen hpi (by simp) ?_ ?_ ?_ T hT
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · intro s hs ih
    rw [setIntegral_compl (sup_le h₁ h₂ s hs) hf,
      setIntegral_compl (sup_le h₁ h₂ s hs) hg, huniv, ih]
  · intro s hd hs ih
    rw [integral_iUnion (fun i => sup_le h₁ h₂ _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => sup_le h₁ h₂ _ (hs i)) hd hg.integrableOn]
    simp only [ih]

private theorem entry_test {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m entry future : MeasurableSpace Ω}
    (hm : m ≤ entry) (he : entry ≤ mΩ) (hh : future ≤ mΩ)
    (h : ∀ A, MeasurableSet[future] A →
      P[eventOne A | entry] =ᵐ[P] P[eventOne A | m])
    {A : Set Ω} (hA : MeasurableSet[entry] A) {f : Ω → ℝ}
    (hf : Measurable[m ⊔ future] f) {C : ℝ} (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) :
    (∫ ω in A, f ω ∂P) = ∫ ω, f ω * P[eventOne A | m] ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let K := P[eventOne A | m]
  have hm₀ := hm.trans he
  have hk : Measurable[m] K := stronglyMeasurable_condExp.measurable
  have hkB : ∀ᵐ ω ∂P, ‖K ω‖ ≤ 1 := condExp_eventOne_bound hm₀ (he _ hA)
  have hiA := integrable_eventOne (P := P) (he _ hA)
  have hproj : K =ᵐ[P] P[eventOne A | m ⊔ future] := by
    have hl : m ≤ m ⊔ future := le_sup_left
    refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hm₀ hh) hiA
      (fun _ _ _ => integrable_condExp.integrableOn) ?_ ?_
    swap
    · exact (hk.stronglyMeasurable.mono hl).aestronglyMeasurable
    intro S hS _
    apply setIntegral_eq_on_sup hm₀ hh integrable_condExp hiA (hT := hS)
    intro B T hB hT
    let Q := P[eventOne T | m]
    have hQ : Measurable[m] Q := stronglyMeasurable_condExp.measurable
    have hQB : ∀ᵐ ω ∂P, ‖Q ω‖ ≤ 1 := condExp_eventOne_bound hm₀ (hh _ hT)
    have hiT := integrable_eventOne (P := P) (hh _ hT)
    rw [integral_inter_eventOne (hm₀ _ hB) (hh _ hT),
      integral_inter_eventOne (hm₀ _ hB) (hh _ hT)]
    calc
      _ = ∫ ω, (eventOne B ω * K ω) * Q ω ∂P :=
        test_condExp hm₀ hiT ((measurable_eventOne hB).mul hk)
          (hkB.mono fun _ hω => eventOne_mul_norm zero_le_one hω)
      _ = ∫ ω, (eventOne B ω * Q ω) * K ω ∂P := by
        congr 1
        funext ω
        ring
      _ = ∫ ω, (eventOne B ω * Q ω) * eventOne A ω ∂P :=
        (test_condExp hm₀ hiA ((measurable_eventOne hB).mul hQ)
          (hQB.mono fun _ hω => eventOne_mul_norm zero_le_one hω)).symm
      _ = ∫ ω, (eventOne B ω * eventOne A ω) * Q ω ∂P := by
        congr 1
        funext ω
        ring
      _ = _ := by
        rw [test_condExp (g := fun ω => eventOne B ω * eventOne A ω) he hiT
          ((measurable_eventOne (hm _ hB)).mul (measurable_eventOne hA))
          (.of_forall fun ω => eventOne_mul_norm zero_le_one
            (by
              rw [Real.norm_of_nonneg (eventOne_mem_Icc A ω).1]
              exact (eventOne_mem_Icc A ω).2))]
        exact integral_congr_ae ((h T hT).mono fun ω hω => congrArg (eventOne B ω * eventOne A ω * ·) hω.symm)
  rw [← integral_indicator (he _ hA)]
  calc
    _ = ∫ ω, f ω * eventOne A ω ∂P := by
      congr 1
      funext ω
      by_cases hω : ω ∈ A <;> simp [eventOne, hω]
    _ = ∫ ω, f ω * P[eventOne A | m ⊔ future] ω ∂P :=
      test_condExp (sup_le hm₀ hh) hiA hf hfC
    _ = _ := integral_congr_ae (hproj.mono fun ω hω => congrArg (f ω * ·) hω.symm)

private def fieldAt (D : Trial) (q : Level) (z : Sample D) : Field D.N :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1

private def spinProbability (D : Trial) (q : Level) (σ : Configuration D.N)
    (z : Sample D) : ℝ :=
  (pinRestartSpin D z.1.1 q (fieldAt D q z)).real {σ}

private theorem measurable_old_observed (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z : Sample D => z.1.1) :=
  (Measurable.of_comap_le le_rfl).mono
    (show MeasurableSpace.comap (fun z : Sample D => z.1.1) _ ≤ observedPast D q
      from le_sup_left) le_rfl

private theorem measurable_fieldAt_observed (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fieldAt D q) :=
  Measurable.of_comap_le (le_sup_of_le_right (le_iSup
    (fun r : {r : Level // r ≤ q} => MeasurableSpace.comap (fieldAt D r.val) inferInstance)
    ⟨q, le_rfl⟩))

private theorem observed_le_brownian (D : Trial) (q : Level) :
    observedPast D q ≤ brownianPast D q := by
  apply sup_le
  · exact ((stronglyMeasurable_initialVectorDisorder D.N (q : ℝ).toNNReal).measurable.comp
      (comap_measurable Prod.fst)).comap_le
  · apply iSup_le
    intro r
    have hr : (r.val : ℝ).toNNReal ≤ (q : ℝ).toNNReal := Real.toNNReal_mono r.property
    exact (((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (r.val : ℝ).toNNReal).measurable).mono
        ((vectorBrownianFiltration D.N).mono hr) le_rfl |>.comp
      (comap_measurable Prod.fst)).comap_le

private theorem observed_le_ambient (D : Trial) (q : Level) :
    observedPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) :=
  (observed_le_brownian D q).trans (vectorSpinPast_le D.N _)

private theorem measurable_spinProbability (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable[observedPast D q] (spinProbability D q σ) := by
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  exact (K.measurable_coe (measurableSet_singleton σ)).ennreal_toReal.comp
      ((measurable_old_observed D q).prodMk (measurable_fieldAt_observed D q))

private theorem pinRestartSpin_real_bound (D : Trial) (g : Couplings D.N × ℝ)
    (q : Level) (x : Field D.N) (σ : Configuration D.N) :
    ‖(pinRestartSpin D g q x).real {σ}‖ ≤ 1 := by
  haveI : IsProbabilityMeasure (pinRestartSpin D g q x) :=
    inferInstanceAs (IsProbabilityMeasure
      (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q (g, x)))
  rw [measureReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
    (prob_le_one (μ := pinRestartSpin D g q x) (s := {σ})))

private theorem native_spin_condExp (D : Trial) (q : Level) (σ : Configuration D.N) :
    (physicalLaw D)[(eventOne {σ} ∘ Prod.snd) | observedPast D q] =ᵐ[physicalLaw D]
      spinProbability D q σ := by
  letI := vectorMeasureSpinPathLaw_probability (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  haveI : IsProbabilityMeasure (physicalLaw D) := inferInstanceAs
    (IsProbabilityMeasure (vectorMeasureSpinPathLaw (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)))
  let d : Configuration D.N → ℝ := eventOne {σ}
  have h := vectorConditionalTerminalSpinKernel_condExp D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q d
  have hK := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  have hkernel : (physicalLaw D)[(d ∘ Prod.snd) | brownianPast D q] =ᵐ[physicalLaw D]
      spinProbability D q σ :=
    h.trans (hK.mono fun z hz => by
      change (∫ τ, d τ ∂vectorConditionalTerminalSpinKernel D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q z) = spinProbability D q σ z
      rw [show vectorConditionalTerminalSpinKernel D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q z = pinRestartSpin D z.1.1 q (fieldAt D q z) from hz]
      change (∫ τ, ({σ} : Set (Configuration D.N)).indicator (fun _ => (1 : ℝ)) τ
        ∂pinRestartSpin D z.1.1 q (fieldAt D q z)) = _
      rw [integral_indicator_const 1 (measurableSet_singleton σ), smul_eq_mul, mul_one]
      rfl)
  have hmeas := measurable_spinProbability D q σ
  have hi := (integrable_const (1 : ℝ) (μ := physicalLaw D)).mono'
    (hmeas.mono (observed_le_ambient D q) le_rfl).aestronglyMeasurable
    (.of_forall fun z => pinRestartSpin_real_bound D z.1.1 q (fieldAt D q z) σ)
  have hb : brownianPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le D.N _
  letI : IsFiniteMeasure (physicalLaw D) := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure ((physicalLaw D).trim hb) := isFiniteMeasure_trim hb
  exact (condExp_condExp_of_le (μ := physicalLaw D) (f := d ∘ Prod.snd)
    (observed_le_brownian D q) hb).symm.trans
    ((condExp_congr_ae (m := observedPast D q) hkernel).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (observed_le_ambient D q) hmeas.stronglyMeasurable hi)))

section Elapsed

variable {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]

@[instance_reducible] private def futureSpace (X : ElapsedExperiment D Ω) (a : Level) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X.futureRecord a) inferInstance

@[instance_reducible] private def observedSpace (X : ElapsedExperiment D Ω) (q : Level) : MeasurableSpace Ω :=
  (observedPast D q).comap X.sample

@[instance_reducible] private def segmentSpace (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

private theorem segment_le_future (X : ElapsedExperiment D Ω) (a q : Level) :
    segmentSpace X a q ≤ futureSpace X a := by
  apply iSup_le
  intro u
  exact ((measurable_pi_apply (⟨u.val, u.property.1⟩ : {r : Level // a ≤ r})).comp
    (comap_measurable (X.futureRecord a)).fst).comap_le

private theorem segment_le_observed (X : ElapsedExperiment D Ω) (a q : Level) :
    segmentSpace X a q ≤ observedSpace X q := by
  apply iSup_le
  intro u
  have h : Measurable[observedPast D q] (fieldAt D u.val) :=
    Measurable.of_comap_le (le_sup_of_le_right (le_iSup
      (fun r : {r : Level // r ≤ q} => MeasurableSpace.comap (fieldAt D r.val) inferInstance)
      ⟨u.val, u.property.2⟩))
  exact ((WithLp.measurable_ofLp 2 _).comp (h.comp (comap_measurable X.sample))).comap_le

private theorem observed_eq_sup (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) :
    observedSpace X q = X.entryPast a ⊔ segmentSpace X a q := by
  change (observedPast D q).comap X.sample = (observedPast D a).comap X.sample ⊔ _
  simp only [observedPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine le_antisymm (sup_le (le_sup_of_le_left le_sup_left) ?_) (sup_le ?_ ?_)
  · apply iSup_le
    intro u
    by_cases h : u.val ≤ a
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup_of_le ⟨u.val, h⟩ le_rfl))
    · apply le_sup_of_le_right
      have hle : MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) _ ≤
          segmentSpace X a q := le_iSup_of_le ⟨u.val, le_of_not_ge h, u.property⟩ le_rfl
      exact ((WithLp.measurable_toLp 2 _).comp (Measurable.of_comap_le hle)).comap_le
  · refine sup_le le_sup_left (iSup_le fun u => ?_)
    exact le_sup_of_le_right (le_iSup_of_le ⟨u.val, u.property.trans haq⟩ le_rfl)
  · simpa only [observedSpace, observedPast, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] using segment_le_observed X a q

private theorem compatibility_events (X : ElapsedExperiment D Ω) (a : Level)
    (hX : X.IsCompatible a) (A : Set Ω) (hA : MeasurableSet[futureSpace X a] A) :
    (X.law : Measure Ω)[eventOne A | X.entry] =ᵐ[(X.law : Measure Ω)]
      (X.law : Measure Ω)[eventOne A | X.entryPast a] := by
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have he : eventOne (X.futureRecord a ⁻¹' S) = elapsedIndicator (X.futureRecord a ⁻¹' S) := by
    classical
    funext ω
    by_cases h : ω ∈ X.futureRecord a ⁻¹' S <;> simp [eventOne, elapsedIndicator, h]
  rw [he]
  exact hX.2.2.2.2.2 S hS

private theorem raw_spin_condExp (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q)
    (hX : X.IsCompatible a) (σ : Configuration D.N) :
    (X.law : Measure Ω)[(fun ω => eventOne {σ} (X.sample ω).2) |
      X.entry ⊔ segmentSpace X a q] =ᵐ[(X.law : Measure Ω)]
      (spinProbability D q σ ∘ X.sample) := by
  let P := (X.law : Measure Ω)
  haveI : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hm : MeasurePreserving X.sample P (physicalLaw D) := ⟨hX.1, hX.2.1⟩
  let f : Ω → ℝ := fun ω => eventOne {σ} (X.sample ω).2
  let p := spinProbability D q σ ∘ X.sample
  have hF : Measurable (eventOne {σ} ∘ (Prod.snd : Sample D → Configuration D.N)) :=
    (measurable_eventOne (measurableSet_singleton σ)).comp measurable_snd
  have hiF : Integrable (eventOne {σ} ∘ (Prod.snd : Sample D → Configuration D.N))
      (physicalLaw D) := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (.of_forall fun z => (Real.norm_of_nonneg (eventOne_mem_Icc {σ} z.2).1).trans_le
      (eventOne_mem_Icc {σ} z.2).2)
  have hfi : Integrable f P := hm.integrable_comp_of_integrable hiF
  have hp : Measurable[observedSpace X q] p :=
    (measurable_spinProbability D q σ).comp (comap_measurable X.sample)
  have hf : Measurable[futureSpace X a] f :=
    (measurable_eventOne (measurableSet_singleton σ)).comp
      (comap_measurable (X.futureRecord a)).snd
  have hpb : ∀ ω, ‖p ω‖ ≤ 1 := fun ω =>
    pinRestartSpin_real_bound D (X.sample ω).1.1 q (fieldAt D q (X.sample ω)) σ
  have hpc : P[f | observedSpace X q] =ᵐ[P] p :=
    (FourPapersCommon.condExp_comp_of_measurePreserving P (physicalLaw D) X.sample hm
      (observedPast D q) (observed_le_ambient D q) _ hF hiF).trans
      (hm.quasiMeasurePreserving.ae (native_spin_condExp D q σ))
  have he := hX.2.2.2.1
  have hme := hX.2.2.1
  have hh : futureSpace X a ≤ mΩ := hX.2.2.2.2.1.comap_le
  have hseg := segment_le_future X a q
  have hlo : observedSpace X q ≤ mΩ :=
    (MeasurableSpace.comap_mono (observed_le_ambient D q)).trans hX.1.comap_le
  have hpi : Integrable p P := (integrable_const (1 : ℝ)).mono'
    (hp.mono hlo le_rfl).aestronglyMeasurable (.of_forall hpb)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le he (hseg.trans hh)) hfi
    (fun _ _ _ => hpi.integrableOn) ?_ ?_
  swap
  · exact (hp.mono (by rw [observed_eq_sup X haq]; exact sup_le_sup_right hme _) le_rfl).stronglyMeasurable.aestronglyMeasurable
  intro T hT _
  apply setIntegral_eq_on_sup he (hseg.trans hh) hpi hfi (hT := hT)
  intro A B hA hB
  have hsB := (hseg.trans hh) _ hB
  let c := P[eventOne A | X.entryPast a]
  have hBfull : MeasurableSet[X.entryPast a ⊔ futureSpace X a] B :=
    (show futureSpace X a ≤ X.entryPast a ⊔ futureSpace X a from le_sup_right) _ (hseg _ hB)
  have hff : Measurable[X.entryPast a ⊔ futureSpace X a] (B.indicator f) :=
    (hf.mono le_sup_right le_rfl).indicator hBfull
  have hpp : Measurable[X.entryPast a ⊔ futureSpace X a] (B.indicator p) :=
    (hp.mono (by rw [observed_eq_sup X haq]; exact sup_le_sup_left hseg _) le_rfl).indicator hBfull
  have hBobs : MeasurableSet[observedSpace X q] B := segment_le_observed X a q _ hB
  have hc : Measurable[observedSpace X q] c :=
    stronglyMeasurable_condExp.measurable.mono (by rw [observed_eq_sup X haq]; exact le_sup_left)
      le_rfl
  have hcb := condExp_eventOne_bound (P := P) (m := X.entryPast a) (hme.trans he) (he _ hA)
  have calculate (u : Ω → ℝ) (hu : Measurable[X.entryPast a ⊔ futureSpace X a] (B.indicator u))
      (hb : ∀ ω, ‖u ω‖ ≤ 1) :
      (∫ ω in A ∩ B, u ω ∂P) = ∫ ω, (eventOne B ω * c ω) * u ω ∂P := by
    rw [← setIntegral_indicator hsB]
    refine (entry_test (C := 1) hme he hh (compatibility_events X a hX) hA hu
      (.of_forall fun ω => ?_)).trans ?_
    · by_cases h : ω ∈ B
      · simpa only [Set.indicator_of_mem h] using hb ω
      · simp [h]
    · congr 1
      funext ω
      change B.indicator u ω * c ω = (eventOne B ω * c ω) * u ω
      by_cases h : ω ∈ B
      · simpa only [Set.indicator_of_mem h, eventOne, one_mul] using mul_comm (u ω) (c ω)
      · simp [eventOne, h]
  change (∫ ω in A ∩ B, p ω ∂P) = ∫ ω in A ∩ B, f ω ∂P
  rw [calculate p hpp hpb, calculate f hff (fun ω =>
    (Real.norm_of_nonneg (eventOne_mem_Icc {σ} (X.sample ω).2).1).trans_le
      (eventOne_mem_Icc {σ} (X.sample ω).2).2)]
  refine ((test_condExp (g := fun ω => eventOne B ω * c ω) hlo hfi
    ((measurable_eventOne hBobs).mul hc)
    (hcb.mono fun _ hω => eventOne_mul_norm zero_le_one hω)).trans ?_).symm
  exact integral_congr_ae (hpc.mono fun ω hω => congrArg (eventOne B ω * c ω * ·) hω)

end Elapsed

private theorem level_toNNReal_le_one (q : Level) : (q : ℝ).toNNReal ≤ 1 := by
  simpa using Real.toNNReal_mono q.property.2

private theorem level_add_elapsed {a q : Level} (h : a ≤ q) :
    (a : ℝ).toNNReal + ((q : ℝ) - (a : ℝ)).toNNReal = (q : ℝ).toNNReal := by
  rw [← Real.toNNReal_add a.property.1 (sub_nonneg.mpr h)]
  congr 1
  ring

private theorem level_elapsed_le_horizon {a q : Level} :
    ((q : ℝ) - (a : ℝ)).toNNReal ≤ vectorRestartHorizon a :=
  Real.toNNReal_mono (sub_le_sub_right q.property.2 _)

private def innovationRecord (D : Trial) (a : Level) (w : VectorDisorderBrownianSample D.N) :
    Level → Field D.N :=
  fun q => disorderVectorBrownian ((max a q : Level) : ℝ).toNNReal w -
    disorderVectorBrownian (a : ℝ).toNNReal w

private theorem innovationRecord_factor (D : Trial) (a : Level)
    (w : VectorDisorderBrownianSample D.N) :
    innovationRecord D a w =
      fun q => vectorContinuousNoise (vectorFutureBrownianPath (a : ℝ).toNNReal w)
        (((max a q : Level) : ℝ) - (a : ℝ)) := by
  funext q
  let r := ((max a q : Level) : ℝ) - (a : ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr (le_max_left a q)
  have hr1 : r.toNNReal ≤ 1 := by
    have h : r ≤ 1 := sub_le_iff_le_add.mpr
      ((max a q).property.2.trans (le_add_of_nonneg_right a.property.1))
    simpa using Real.toNNReal_mono h
  have h := vectorContinuousNoise_future (a : ℝ).toNNReal w r.toNNReal hr1
  rw [Real.coe_toNNReal _ hr, level_add_elapsed (le_max_left a q)] at h
  exact h.symm

private theorem measurable_level_family {A B : Type*} [MeasurableSpace B]
    (m : MeasurableSpace A) (f : A → Level → B)
    (hf : ∀ q, Measurable[m] (fun x => f x q)) : Measurable[m] f := by
  letI : MeasurableSpace A := m
  exact Measurable.of_eval hf

private theorem measurable_innovationRecord (D : Trial) (a : Level) :
    Measurable[MeasurableSpace.comap
      (vectorFutureBrownianPath (n := D.N) (a : ℝ).toNNReal) inferInstance]
      (innovationRecord D a) := by
  refine measurable_level_family _ _ (fun q => ?_)
  rw [show (fun w => innovationRecord D a w q) = (fun w => vectorContinuousNoise
      (vectorFutureBrownianPath (a : ℝ).toNNReal w) (((max a q : Level) : ℝ) - (a : ℝ)))
    from funext fun w => congrFun (innovationRecord_factor D a w) q]
  exact continuous_vectorContinuousNoise.measurable.comp
    (measurable_const.prodMk (comap_measurable (vectorFutureBrownianPath (a : ℝ).toNNReal)))

section Independence

variable {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]

private def continuationField (D : Trial) (a : Level) (z : Sample D) (s : ℝ) : Field D.N :=
  fieldAt D (max a (projIcc 0 1 zero_le_one s)) z

private theorem continuationField_at (D : Trial) (z : Sample D) {a t : Level} (ht : a ≤ t) :
    continuationField D a z (t : ℝ) = fieldAt D t z := by
  simp only [continuationField, projIcc_of_mem zero_le_one t.property, Subtype.coe_eta, max_eq_right ht]

private theorem subtract_adjacent {A : Type*} [AddCommGroup A] (v w i j : A) :
    (v + (i + j)) - (w + i) - j = v - w := by abel

private theorem recover_innovation (D : Trial) (z : Sample D) {a r : Level}
    (har : a ≤ r) (hρ : 0 < D.ρ) :
    disorderVectorBrownian (r : ℝ).toNNReal z.1 - disorderVectorBrownian (a : ℝ).toNNReal z.1 =
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2))⁻¹ •
        (continuationField D a z (r : ℝ) - continuationField D a z (a : ℝ) -
          ∫ s in (a : ℝ)..(r : ℝ),
            (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D)).drift
              s.toNNReal z.1.1 (continuationField D a z s)) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let c := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  have hc : c ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    rw [oldTime, sub_sub_cancel]
    exact mul_pos hρ (sq_pos_of_pos D.positiveBeta)
  let A : ℝ → Field D.N := fun s => d.drift s.toNNReal z.1.1
    (vectorAdditiveState d c 0 1 s.toNNReal z.1)
  have hAm : Measurable A := d.measurable.comp (continuous_real_toNNReal.measurable.prodMk
    ((measurable_const (a := z.1.1)).prodMk
      ((continuous_vectorAdditiveState d c 0 1 z.1).measurable.comp
        continuous_real_toNNReal.measurable)))
  have hA (l u : ℝ) : IntervalIntegrable A volume l u :=
    (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun'
      hAm.aestronglyMeasurable (.of_forall fun _ => d.norm_le _ _ _)
  have e (t : Level) :
      fieldAt D t z = c • disorderVectorBrownian (t : ℝ).toNNReal z.1 +
        ∫ s in (0 : ℝ)..(t : ℝ), A s := by
    have he := vectorAdditiveState_equation d c 0 1 (t : ℝ).toNNReal (level_toNNReal_le_one t) z.1
    change fieldAt D t z = 0 + c • disorderVectorBrownian (t : ℝ).toNNReal z.1 +
      ∫ s in (0 : ℝ)..(((t : ℝ).toNNReal : ℝ)), A s at he
    rw [zero_add, Real.coe_toNNReal _ t.property.1] at he
    exact he
  have hInt : (∫ s in (a : ℝ)..(r : ℝ), d.drift s.toNNReal z.1.1 (continuationField D a z s)) =
      ∫ s in (a : ℝ)..(r : ℝ), A s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show (a : ℝ) ≤ r from har)] at hs
    let t : Level := ⟨s, a.property.1.trans hs.1, hs.2.trans r.property.2⟩
    have ht : a ≤ t := hs.1
    change d.drift s.toNNReal z.1.1 (continuationField D a z (t : ℝ)) = A s
    rw [continuationField_at D z ht]
    rfl
  change _ = c⁻¹ • (continuationField D a z (r : ℝ) - continuationField D a z (a : ℝ) -
    ∫ s in (a : ℝ)..(r : ℝ), d.drift s.toNNReal z.1.1 (continuationField D a z s))
  rw [hInt, continuationField_at D z har, continuationField_at D z (le_refl a), e r, e a,
    ← intervalIntegral.integral_add_adjacent_intervals (hA 0 a) (hA a r),
    subtract_adjacent, ← smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem measurable_innovation_join (X : ElapsedExperiment D Ω) (a : Level)
    (hρ : 0 < D.ρ) :
    Measurable[X.entryPast a ⊔ futureSpace X a] (fun ω q => X.innovation a q ω) := by
  let m := X.entryPast a ⊔ futureSpace X a
  letI : MeasurableSpace Ω := mΩ
  let g : Ω → Couplings D.N × ℝ := fun ω => (X.sample ω).1.1
  have hg : Measurable[m] g := ((measurable_old_observed D a).comp
    (comap_measurable X.sample)).mono le_sup_left le_rfl
  let Y : ℝ → Ω → Field D.N := fun s ω => continuationField D a (X.sample ω) s
  have hY (s : ℝ) : Measurable[m] (Y s) := by
    let t : {q : Level // a ≤ q} :=
      ⟨max a (projIcc 0 1 zero_le_one s), le_max_left _ _⟩
    exact ((WithLp.measurable_toLp 2 _).comp
      ((measurable_pi_apply t).comp (comap_measurable (X.futureRecord a)).fst)).mono
      le_sup_right le_rfl
  have hY' (ω : Ω) : Continuous (fun s => Y s ω) :=
    (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (X.sample ω).1).comp (continuous_real_toNNReal.comp (continuous_subtype_val.comp
      (continuous_const.max (continuous_projIcc (h := zero_le_one)))))
  have hYm := measurable_uncurry_of_continuous_of_measurable hY' hY
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let F : Ω × ℝ → Field D.N := fun p => d.drift p.2.toNNReal (g p.1) (Y p.2 p.1)
  have hF : @Measurable (Ω × ℝ) _ (@Prod.instMeasurableSpace _ _ m _) _ F :=
    d.measurable.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
      ((hg.comp measurable_fst).prodMk (hYm.comp measurable_swap)))
  let c := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  refine measurable_level_family _ _ (fun q => ?_)
  let r := max a q
  have har : a ≤ r := le_max_left a q
  let I (ω : Ω) : Field D.N := ∫ s in (a : ℝ)..(r : ℝ), F (ω, s)
  have hi : Measurable[m] I := by
    dsimp only [I]
    simp only [intervalIntegral.integral_of_le (show (a : ℝ) ≤ r from har)]
    letI : MeasurableSpace Ω := m
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun ω => X.innovation a q ω) = c⁻¹ • (Y (r : ℝ) - Y (a : ℝ) - I) :=
    funext fun ω => recover_innovation D (X.sample ω) har hρ
  change Measurable[m] (fun ω => X.innovation a q ω)
  rw [he]
  exact (((hY (r : ℝ)).sub (hY (a : ℝ))).sub hi).const_smul (c⁻¹)

private theorem innovation_condExp_on_brownian (D : Trial) (a : Level)
    (T : Set (Level → Field D.N)) (hT : MeasurableSet T) :
    ∃ k : ℝ, (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s)[
      eventOne (innovationRecord D a ⁻¹' T) | vectorBrownianFiltration D.N (a : ℝ).toNNReal] =ᵐ[
        vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s] fun _ => k := by
  let ambient : MeasurableSpace (VectorDisorderBrownianSample D.N) := inferInstance
  let P := vectorDisorderBrownianMeasure D.N
  let H := vectorBrownianFiltration D.N (a : ℝ).toNNReal
  let G : MeasurableSpace (VectorDisorderBrownianSample D.N) :=
    MeasurableSpace.comap (vectorFutureBrownianPath (n := D.N) (a : ℝ).toNNReal) inferInstance
  letI : MeasurableSpace (VectorDisorderBrownianSample D.N) := ambient
  let w : VectorDisorderBrownianSample D.N → ℝ :=
    fun z => vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s z.1
  let Q := P.withDensity (fun z => ENNReal.ofReal (w z))
  haveI : IsProbabilityMeasure Q :=
    vectorMeasureDisorderTilt_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let f := eventOne (innovationRecord D a ⁻¹' T)
  have hfG : Measurable[G] f := measurable_eventOne (measurable_innovationRecord D a hT)
  have hG : G ≤ ambient := (measurable_vectorFutureBrownianPath (n := D.N) _).comap_le
  have hH := (vectorBrownianFiltration D.N).le (a : ℝ).toNNReal
  have hf := integrable_eventOne (P := P) (hG _ (measurable_innovationRecord D a hT))
  have hw : Measurable[H] w :=
    (measurable_vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
      (stronglyMeasurable_initialVectorDisorder D.N (a : ℝ).toNNReal).measurable
  have hw0 (z : VectorDisorderBrownianSample D.N) : 0 ≤ w z :=
    div_nonneg (Real.exp_pos _).le
      (vectorMeasureOuterPartition_pos D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).le
  have hwf : Integrable (w * f) P := by
    have h := (integrable_withDensity_iff_integrable_smul' (μ := P)
      (hw.mono hH le_rfl).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
        (integrable_eventOne (P := Q) (hG _ (measurable_innovationRecord D a hT)))
    change Integrable (fun z => w z * f z) P
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, f] using h
  refine ⟨∫ z, f z ∂P, (FourPapersCommon.condExp_withDensity_of_pastWeight H hH
    w f hw.stronglyMeasurable hw0 hf hwf).trans ?_⟩
  exact (withDensity_absolutelyContinuous P _).ae_eq
    (condExp_indep_eq hG hH hfG.stronglyMeasurable (indep_vectorFutureBrownianPath_filtration _))

private theorem elapsed_innovation_indep (X : ElapsedExperiment D Ω) (a : Level)
    (hρ : 0 < D.ρ) (hX : X.IsCompatible a) :
    Indep (MeasurableSpace.comap (fun ω q => X.innovation a q ω) inferInstance)
      X.entry (X.law : Measure Ω) := by
  let P := (X.law : Measure Ω)
  let Q := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  haveI : IsProbabilityMeasure Q :=
    vectorMeasureDisorderTilt_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let ambient : MeasurableSpace (VectorDisorderBrownianSample D.N) := inferInstance
  let H := vectorBrownianFiltration D.N (a : ℝ).toNNReal
  letI : MeasurableSpace (VectorDisorderBrownianSample D.N) := ambient
  let s : Ω → VectorDisorderBrownianSample D.N := fun ω => (X.sample ω).1
  have hpush : MeasurePreserving s P Q :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).comp ⟨hX.1, hX.2.1⟩
  have hHx : H.comap s ≤ mΩ :=
    (MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).le _)).trans
      hpush.measurable.comap_le
  have hmH : X.entryPast a ≤ H.comap s := by
    change (observedPast D a).comap X.sample ≤ H.comap (Prod.fst ∘ X.sample)
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (observed_le_brownian D a)
  have he := hX.2.2.2.1
  have hm := hX.2.2.1
  have hh : futureSpace X a ≤ mΩ := hX.2.2.2.2.1.comap_le
  rw [Indep_iff]
  intro S A hS hA
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  let U := (fun ω q => X.innovation a q ω) ⁻¹' T
  have hU : MeasurableSet[X.entryPast a ⊔ futureSpace X a] U :=
    measurable_innovation_join X a hρ hT
  have hUA : MeasurableSet U := (sup_le (hm.trans he) hh) _ hU
  let F := innovationRecord D a ⁻¹' T
  have hF : MeasurableSet F := ((measurable_innovationRecord D a).mono
    (measurable_vectorFutureBrownianPath _).comap_le le_rfl) hT
  obtain ⟨k, hk⟩ := innovation_condExp_on_brownian D a T hT
  have hkX : P[eventOne U | H.comap s] =ᵐ[P] fun _ => k :=
    (FourPapersCommon.condExp_comp_of_measurePreserving P Q s hpush H
      ((vectorBrownianFiltration D.N).le _) _ (measurable_eventOne hF)
      (integrable_eventOne (P := Q) hF)).trans (hpush.quasiMeasurePreserving.ae hk)
  have event_integral (B : Set Ω) (hB : MeasurableSet[mΩ] B) :
      (∫ ω, eventOne B ω ∂P) = P.real B := by
    unfold eventOne
    rw [integral_indicator_const 1 hB, smul_eq_mul, mul_one]
  have hk' : P.real U = k := by
    rw [← event_integral U hUA, ← integral_condExp (μ := P) (f := eventOne U) hHx]
    refine (integral_congr_ae hkX).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  let c := P[eventOne A | X.entryPast a]
  have hc : Measurable[H.comap s] c := stronglyMeasurable_condExp.measurable.mono hmH le_rfl
  have hcB := condExp_eventOne_bound (P := P) (m := X.entryPast a) (hm.trans he) (he _ hA)
  have hreal : P.real (U ∩ A) = P.real U * P.real A := calc
    _ = ∫ ω in A, eventOne U ω ∂P := by
      rw [eventOne, setIntegral_indicator hUA, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    _ = ∫ ω, eventOne U ω * c ω ∂P :=
      entry_test (C := 1) hm he hh (compatibility_events X a hX) hA (measurable_eventOne hU)
        (.of_forall fun ω => (Real.norm_of_nonneg (eventOne_mem_Icc U ω).1).trans_le
          (eventOne_mem_Icc U ω).2)
    _ = ∫ ω, c ω * P[eventOne U | H.comap s] ω ∂P := by
      simp_rw [mul_comm (eventOne U _)]
      exact test_condExp hHx (integrable_eventOne hUA) hc hcB
    _ = ∫ ω, c ω * k ∂P := integral_congr_ae (hkX.mono fun ω hω => congrArg (c ω * ·) hω)
    _ = _ := by
      change (∫ ω, P[eventOne A | X.entryPast a] ω * k ∂P) = _
      rw [integral_mul_const, integral_condExp (hm.trans he), event_integral A (he _ hA),
        hk', mul_comm]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (ENNReal.mul_ne_top
    (measure_ne_top P _) (measure_ne_top P _))).mp (by
      simpa only [measureReal_def, ENNReal.toReal_mul] using hreal)

end Independence

private theorem tendsto_round {fixed : Set Level} (M : RetainedMesh fixed) (q : Level) :
    Tendsto (fun j => M.round j q) atTop (𝓝 q) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := eventually_atTop.mp (M.uniform (ε / 2) (by positivity))
  refine ⟨j, fun k hk => ?_⟩
  have h : dist (M.round k q) q ≤ ε / 2 := hj k hk q
  exact h.trans_lt (by linarith)

private theorem tendsto_roundedCDF {fixed : Set Level} (D : Trial) (M : RetainedMesh fixed)
    (hM : NestedRightRounding M) {s : ℝ} (hs : ContinuousAt (cdf D) s)
    {sj : ℕ → ℝ} (hsj : Tendsto sj atTop (𝓝 s)) :
    Tendsto (fun j => cdf (pinRoundedTrial D M j) (sj j)) atTop (𝓝 (cdf D s)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hs ε hε
  have hc := hsj.eventually (Metric.ball_mem_nhds s (show 0 < δ / 4 by positivity))
  obtain ⟨j, hj⟩ := eventually_atTop.mp ((M.uniform (δ / 4) (by positivity)).and hc)
  refine ⟨j, fun n hn => ?_⟩
  obtain ⟨hu, hv⟩ := hj n hn
  have hv' : |sj n - s| < δ / 4 := hv
  have hu' (x : Level) : (M.round n x : ℝ) - (x : ℝ) ≤ δ / 4 :=
    (le_abs_self _).trans (hu x)
  have hle : cdf D (s - δ / 2) ≤ cdf (pinRoundedTrial D M n) (sj n) := by
    unfold cdf Paper.parisiCDF
    change ((D.profile.val : Measure Level) _).toReal ≤
      (((D.profile.val.map (M.round n)) : Measure Level) _).toReal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n)
      (measurableSet_le continuous_subtype_val.measurable measurable_const)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    have hxx : (x : ℝ) ≤ s - δ / 2 := hx
    change (M.round n x : ℝ) ≤ sj n
    linarith [(abs_lt.mp hv').1, hu' x]
  have hge : cdf (pinRoundedTrial D M n) (sj n) ≤ cdf D (s + δ / 2) := by
    unfold cdf Paper.parisiCDF
    change (((D.profile.val.map (M.round n)) : Measure Level) _).toReal ≤
      ((D.profile.val : Measure Level) _).toReal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n)
      (measurableSet_le continuous_subtype_val.measurable measurable_const)]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    have hxx : (M.round n x : ℝ) ≤ sj n := hx
    have hh : (x : ℝ) ≤ M.round n x := hM.1 n x
    change (x : ℝ) ≤ s + δ / 2
    linarith [(abs_lt.mp hv').2]
  have hminus : dist (s - δ / 2) s < δ := by
    rw [Real.dist_eq, show s - δ / 2 - s = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hplus : dist (s + δ / 2) s < δ := by
    rw [Real.dist_eq, show s + δ / 2 - s = δ / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have h₁ : |cdf D (s - δ / 2) - cdf D s| < ε := hclose hminus
  have h₂ : |cdf D (s + δ / 2) - cdf D s| < ε := hclose hplus
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp h₁).1], by linarith [(abs_lt.mp h₂).2]⟩

private theorem vectorRestartHorizon_real (q : Level) :
    (vectorRestartHorizon q : ℝ) = 1 - (q : ℝ) :=
  Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)

private theorem vectorRestartHorizon_le_one (q : Level) : vectorRestartHorizon q ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [vectorRestartHorizon_real, NNReal.coe_one]
  linarith [q.property.1]

private theorem restartPath_tendsto_of_drift {N : ℕ} (D : ℕ → VectorAdditiveDriftData N)
    (D₀ : VectorAdditiveDriftData N) (c : ℝ) (g : Couplings N × ℝ) (W : VectorWienerPath N)
    (hbound : ∀ j, (D j).bound = D₀.bound) (hlip : ∀ j, (D j).spatialLip = D₀.spatialLip)
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))
    (hdrift : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (D j).drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s))
        atTop (𝓝 (D₀.drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s)))) :
    Tendsto (fun j => vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseStatePath D₀ c 1 ((g, x), W) r)) := by
  let Y := vectorNoiseStatePath D₀ c 1 ((g, x), W)
  let A (j : ℕ) (s : ℝ) := ‖(D j).drift s.toNNReal g (Y s) - D₀.drift s.toNNReal g (Y s)‖
  have hY : Continuous Y := continuous_vectorNoiseStatePath _ _ _ _
  have hAm (j : ℕ) : Measurable (A j) :=
    (((D j).measurable.comp (continuous_real_toNNReal.measurable.prodMk
      (measurable_const.prodMk hY.measurable))).sub
      (D₀.measurable.comp (continuous_real_toNNReal.measurable.prodMk
        (measurable_const.prodMk hY.measurable)))).norm
  have hAb (j : ℕ) (s : ℝ) : ‖A j s‖ ≤ 2 * (D₀.bound : ℝ) := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      simpa only [two_mul, hbound j] using add_le_add ((D j).norm_le s.toNNReal g (Y s))
        (D₀.norm_le s.toNNReal g (Y s)))
  have hAi (j : ℕ) : IntervalIntegrable (A j) volume 0 1 :=
    (intervalIntegrable_const (c := (2 * (D₀.bound : ℝ)))).mono_fun'
      (hAm j).aestronglyMeasurable (.of_forall (hAb j))
  have hAlim : Tendsto (fun j => ∫ s in (0 : ℝ)..1, A j s) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have he : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
        Tendsto (fun j => A j s) atTop (𝓝 0) := by
      filter_upwards [hdrift] with s hs
      exact tendsto_iff_norm_sub_tendsto_zero.mp hs
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun _ => 2 * (D₀.bound : ℝ)) (.of_forall fun j => (hAm j).aestronglyMeasurable)
        (.of_forall fun j => .of_forall (hAb j)) (integrable_const _) he)
  have hb (j : ℕ) :
      dist (vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) (Y (rj j)) ≤
        (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) * Real.exp (D₀.spatialLip : ℝ) := by
    have hF := norm_vectorNoiseStatePath_sub_le_of_trajectory_forcing
      (D j) D₀ c 1 g g (xj j) x W (A j) (by rw [NNReal.coe_one]; exact hAi j)
      (fun _ _ => norm_nonneg _) (fun u _ => by simp only [A, Real.toNNReal_coe]; rfl)
      (rj j) (hj j)
    rw [NNReal.coe_one, hlip j] at hF
    rw [dist_eq_norm]
    refine hF.trans ?_
    have hrj : rj j ≤ 1 := by simpa only [NNReal.coe_one] using (hj j).2
    apply mul_le_mul_of_nonneg_left
    · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right D₀.spatialLip.coe_nonneg hrj)
    · exact add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => norm_nonneg _))
  have hbound' : Tendsto (fun j => (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) *
      Real.exp (D₀.spatialLip : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hx).add hAlim).mul_const (Real.exp (D₀.spatialLip : ℝ))
  have hdist := squeeze_zero (fun j => dist_nonneg) hb hbound'
  exact (hY.continuousAt.tendsto.comp hr).congr_dist
    (by simpa only [Function.comp_apply, dist_comm] using hdist)

private theorem restartDrift_ae_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    (Y : ℝ → Field N) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht)
          ((qj j : ℝ).toNNReal)).drift s.toNNReal g (Y s)) atTop
        (𝓝 ((vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
          ((q : ℝ).toNNReal)).drift s.toNNReal g (Y s))) := by
  have hbad : {s : ℝ | ¬ ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s)}.Countable :=
    (Paper.parisiCDF_monotone μ).countable_not_continuousAt.preimage (fun _ _ h => add_left_cancel h)
  have hCae : ∀ᵐ s ∂(volume : Measure ℝ), ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s) :=
    ae_iff.mpr (hbad.measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hCae] with s hs hsc
  have hqn : Tendsto (fun j => (qj j : ℝ) + s) atTop (𝓝 ((q : ℝ) + s)) :=
    (tendsto_subtype_rng.mp hq).add_const _
  have hg := tendstoUniformly_vectorMeasureGradient_of_CDFDistance (n := N) μ β t ht hD
  have hpar : Tendsto (fun j => (projIcc 0 1 zero_le_one ((qj j : ℝ) + s), g, Y s))
      atTop (𝓝 (projIcc 0 1 zero_le_one ((q : ℝ) + s), g, Y s)) :=
    ((continuous_projIcc (h := zero_le_one)).continuousAt.tendsto.comp hqn).prodMk_nhds
      tendsto_const_nhds
  have hgrad := hg.tendsto_comp (continuous_vectorMeasureGradient (n := N) μ β t ht).continuousAt hpar
  have hlim := ((hCDF hsc hqn).const_mul ((1 - t) * β ^ 2)).smul hgrad
  have hstep (ξ : Paper.ParisiMeasure) (u : Level) :
      (vectorTimeShiftDriftData (vectorMeasureDriftData ξ β t ht) ((u : ℝ).toNNReal)).drift
          s.toNNReal g (Y s) =
        (((1 - t) * β ^ 2) * Paper.parisiCDF ξ ((u : ℝ) + s)) •
          vectorMeasureGradient ξ β t (projIcc 0 1 zero_le_one ((u : ℝ) + s)) g (Y s) := by
    simp only [vectorTimeShiftDriftData, vectorMeasureDriftData, vectorMeasureDrift,
      NNReal.coe_add, Real.coe_toNNReal _ u.property.1, Real.coe_toNNReal _ hs.1.le]
  simpa only [hstep] using hlim

private theorem restartPath_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (W : VectorWienerPath N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc 0 (vectorRestartHorizon (qj j) : ℝ))
    (hrq : r ∈ Icc 0 (vectorRestartHorizon q : ℝ)) :
    Tendsto (fun j => vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) r)) := by
  have hunit (u : Level) : (vectorRestartHorizon u : ℝ) ≤ 1 := by
    rw [vectorRestartHorizon_real]
    linarith [u.property.1]
  have hf := restartPath_tendsto_of_drift
    (fun j => vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht) ((qj j : ℝ).toNNReal))
    (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht) ((q : ℝ).toNNReal))
    (Real.sqrt ((1 - t) * β ^ 2)) g W (fun _ => rfl) (fun _ => rfl) hx hr
    (fun j => ⟨(hj j).1, by rw [NNReal.coe_one]; exact (hj j).2.trans (hunit (qj j))⟩)
    (restartDrift_ae_tendsto β t ht hD hCDF g hq
      (vectorNoiseStatePath (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
        ((q : ℝ).toNNReal)) (Real.sqrt ((1 - t) * β ^ 2)) 1 ((g, x), W)))
  have he := hf.congr (fun j =>
    (vectorNoiseStatePath_horizon_eq _ _ _ 1 (vectorRestartHorizon_le_one (qj j))
      ((g, xj j), W) (rj j) (hj j)).symm)
  unfold vectorNoiseRestartStatePath
  exact he.trans_eq (congrArg nhds (vectorNoiseStatePath_horizon_eq _ _ _ 1
    (vectorRestartHorizon_le_one q) ((g, x), W) r hrq).symm)

private theorem spinKernel_real_eq_mean {N : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Level) (g : Couplings N × ℝ) (x : Field N) (σ : Configuration N) :
    (cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ} =
      ∫ W, terminalMean (vectorTerminalExponent N β t g
        (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ)))) (eventOne {σ})
        ∂vectorWienerMeasure N := by
  have h := cavityVectorEndpointSpinKernel_mean μ β t ht q (eventOne {σ}) (g, x)
  rw [eventOne, integral_indicator_const 1 (measurableSet_singleton σ), smul_eq_mul, mul_one] at h
  exact h

private theorem endpointSpin_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (σ : Configuration N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun j => (cavityVectorEndpointSpinKernel (ν j) β t ht (qj j) (g, xj j)).real {σ})
      atTop (𝓝 ((cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ})) := by
  simp_rw [spinKernel_real_eq_mean]
  have hG := continuous_vectorTerminalMean_joint (n := N) β t (eventOne {σ})
  have hh (u : Level) : 1 - (u : ℝ) ∈ Icc 0 (vectorRestartHorizon u : ℝ) := by
    rw [vectorRestartHorizon_real]
    exact ⟨sub_nonneg.mpr u.property.2, le_rfl⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro j
    exact (hG.measurable.comp (measurable_const.prodMk
      ((measurable_uncurry_vectorNoiseRestartStatePath _ _ _).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
  · intro j
    exact .of_forall fun W => by
      rw [Real.norm_eq_abs]
      apply terminalMean_bound
      intro τ
      rw [abs_of_nonneg (eventOne_mem_Icc {σ} τ).1]
      exact (eventOne_mem_Icc {σ} τ).2
  · apply Filter.Eventually.of_forall
    intro W
    let Xj (j : ℕ) := vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (1 - (qj j : ℝ))
    let X := vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ))
    have hcoe : Tendsto (fun j => (qj j : ℝ)) atTop (𝓝 (q : ℝ)) := tendsto_subtype_rng.mp hq
    have hre : Tendsto (fun j => 1 - (qj j : ℝ)) atTop (𝓝 (1 - (q : ℝ))) :=
      tendsto_const_nhds.sub hcoe
    have hX : Tendsto Xj atTop (𝓝 X) := by
      dsimp only [Xj, X]
      exact restartPath_tendsto (N := N) β t ht (μ := μ) (ν := ν) hD hCDF g W
        (qj := qj) (q := q) hq (xj := xj) (x := x) hx
        (rj := fun j => 1 - (qj j : ℝ)) (r := 1 - (q : ℝ)) hre
        (fun j => hh (qj j)) (hh q)
    have harg : Tendsto (fun j => (g, Xj j)) atTop (𝓝 (g, X)) :=
      tendsto_const_nhds.prodMk_nhds hX
    have hcomp := (hG.tendsto (g, X)).comp harg
    simpa only [Function.comp_def, Xj, X] using hcomp

private theorem fieldAt_tendsto (D : Trial) (z : Sample D)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q)) :
    Tendsto (fun j => fieldAt D (qj j) z) atTop (𝓝 (fieldAt D q z)) :=
  ((continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z.1).comp
    (continuous_real_toNNReal.comp continuous_subtype_val)).continuousAt.tendsto.comp hq

private theorem spinProbability_tendsto (D : Trial) (z : Sample D) (σ : Configuration D.N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q)) :
    Tendsto (fun j => spinProbability D (qj j) σ z) atTop (𝓝 (spinProbability D q σ z)) := by
  exact endpointSpin_tendsto (ν := fun _ => D.profile.val) D.β (oldTime D) (oldTimeBound D)
    (by simpa only [Paper.parisiCDFDistance, sub_self, abs_zero, intervalIntegral.integral_zero]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (fun {_} hs {_} h => hs.tendsto.comp h) z.1.1 σ hq (fieldAt_tendsto D z hq)

section Augmentation

variable {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]

@[instance_reducible] private def nullEvents (P : Measure Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | P A = 0}

private theorem sup_null_le_eventually (P : Measure Ω) (m : MeasurableSpace Ω) :
    m ⊔ @nullEvents Ω mΩ P ≤ eventuallyMeasurableSpace m (ae P) := by
  letI : MeasurableSpace Ω := mΩ
  refine sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le ?_)
  intro A hA
  have hnull : P A = 0 := hA
  have ha : ∀ᵐ ω ∂P, ω ∉ A := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)
  exact ⟨∅, @MeasurableSet.empty Ω m, eventuallyEqSet_empty.mpr ha⟩

private theorem ambient_le_completion (P : Measure Ω) :
    mΩ ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) :=
  fun _ hs => hs.nullMeasurableSet

private theorem raw_mono (X : ElapsedExperiment D Ω) (a : Level) :
    Monotone (fun q => X.entry ⊔ segmentSpace X a q) := by
  intro q r h
  apply sup_le_sup_left
  apply iSup_le
  intro u
  exact le_iSup_of_le ⟨u.val, u.property.1, u.property.2.trans h⟩ le_rfl

private theorem raw_le_past (X : ElapsedExperiment D Ω) (a q : Level) :
    X.entry ⊔ segmentSpace X a q ≤ X.past a q := by
  change _ ≤ augmentedPast (X.law : Measure Ω) (fun r => X.entry ⊔ segmentSpace X a r) q
  unfold augmentedPast
  split_ifs with h
  · exact le_sup_left
  · exact le_iInf fun r => (raw_mono X a r.property.le).trans le_sup_left

private theorem past_le_completion (X : ElapsedExperiment D Ω) {a q : Level}
    (hX : X.IsCompatible a) :
    X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) := by
  let P := (X.law : Measure Ω)
  change augmentedPast P (fun r => X.entry ⊔ segmentSpace X a r) q ≤ _
  have h (r : Level) : (X.entry ⊔ segmentSpace X a r) ⊔ nullEvents P ≤
      NullMeasurableSpace.instMeasurableSpace (μ := P) :=
    (sup_null_le_eventually P _).trans (fun S ⟨T, hT, hST⟩ =>
      ((sup_le hX.2.2.2.1 ((segment_le_future X a r).trans hX.2.2.2.2.1.comap_le))
        T hT).nullMeasurableSet.congr hST.symm)
  unfold augmentedPast
  split_ifs with hq
  · exact h q
  · have hq' : q < (1 : Level) := lt_of_le_of_ne (show q ≤ (1 : Level) from q.property.2) hq
    let top : {r : Level // q < r} := ⟨1, hq'⟩
    have ht := iInf_le (fun r : {r : Level // q < r} =>
      (X.entry ⊔ segmentSpace X a r.val) ⊔ nullEvents P) top
    exact ht.trans (h 1)

private theorem spin_projection (X : ElapsedExperiment D Ω) {a q : Level}
    (haq : a ≤ q) (hX : X.IsCompatible a) (σ : Configuration D.N) :
    X.project a q (fun ω => eventOne {σ} (X.sample ω).2) =ᵐ[(X.law : Measure Ω)]
      (spinProbability D q σ ∘ X.sample) := by
  let P := (X.law : Measure Ω)
  let mC : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let R : @Measure Ω mC := P.completion
  letI : MeasurableSpace Ω := mΩ
  letI : IsFiniteMeasure R := ⟨by
    change P univ < ⊤
    exact measure_lt_top _ _⟩
  let f : Ω → ℝ := fun ω => eventOne {σ} (X.sample ω).2
  let p (r : Level) : Ω → ℝ := spinProbability D r σ ∘ X.sample
  let fB : ∀ ω, ‖f ω‖ ≤ 1 := fun ω =>
    (Real.norm_of_nonneg (eventOne_mem_Icc {σ} (X.sample ω).2).1).trans_le
      (eventOne_mem_Icc {σ} (X.sample ω).2).2
  have pB (r : Level) (ω : Ω) : ‖p r ω‖ ≤ 1 :=
    pinRestartSpin_real_bound D (X.sample ω).1.1 r (fieldAt D r (X.sample ω)) σ
  have hf : Measurable f := ((measurable_eventOne (measurableSet_singleton σ)).comp
    measurable_snd).comp hX.1
  have hp (r : Level) : Measurable[observedSpace X r] (p r) :=
    (measurable_spinProbability D r σ).comp (comap_measurable X.sample)
  have hp₀ (r : Level) : Measurable[mΩ] (p r) := (hp r).mono
    ((MeasurableSpace.comap_mono (observed_le_ambient D r)).trans hX.1.comap_le) le_rfl
  have hraw (r : Level) (hr : a ≤ r) : Measurable[X.entry ⊔ segmentSpace X a r] (p r) :=
    (hp r).mono (by rw [observed_eq_sup X hr]; exact sup_le_sup_right hX.2.2.1 _) le_rfl
  have hR : mΩ ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) := ambient_le_completion P
  have htrim : R.trim hR = P :=
    @Measure.ext Ω mΩ _ _ (fun S hS =>
      (trim_measurableSet_eq hR hS).trans (Measure.completion_apply P S))
  let I (S : Set Ω) (u : Ω → ℝ) : ℝ :=
    @MeasureTheory.integral Ω ℝ _ _ mC (R.restrict S) u
  have setIntegral_eq (r : Level) (hr : a ≤ r) {S : Set Ω}
      (hS : MeasurableSet[(X.entry ⊔ segmentSpace X a r) ⊔ nullEvents P] S) :
      I S (p r) = I S f := by
    obtain ⟨T, hT, hST⟩ := sup_null_le_eventually P _ S hS
    have hT₀ : MeasurableSet[mΩ] T :=
      (sup_le hX.2.2.2.1 ((segment_le_future X a r).trans hX.2.2.2.2.1.comap_le)) T hT
    have hrST : R.restrict S = R.restrict T :=
      Measure.restrict_congr_set (show S =ᵐ[R] T from hST)
    have hs_eq (u : Ω → ℝ) : I S u = I T u :=
      congrArg (fun V : @Measure Ω mC => @MeasureTheory.integral Ω ℝ _ _ mC V u) hrST
    have tr {u : Ω → ℝ} (hu : Measurable[mΩ] u) :
        I T u = ∫ ω in T, u ω ∂P := by
      calc
        _ = @MeasureTheory.integral Ω ℝ _ _ mΩ ((R.restrict T).trim hR) u :=
          integral_trim (μ := R.restrict T) hR hu.stronglyMeasurable
        _ = _ := by rw [← restrict_trim hR R hT₀, htrim]
    rw [hs_eq (p r), hs_eq f, tr (hp₀ r), tr hf]
    exact (setIntegral_congr_ae hT₀ ((raw_spin_condExp X hr hX σ).symm.mono
      fun _ h _ => h)).trans
      (setIntegral_condExp
        (sup_le hX.2.2.2.1 ((segment_le_future X a r).trans hX.2.2.2.2.1.comap_le))
        ((integrable_const 1).mono' hf.aestronglyMeasurable (.of_forall fB)) hT)
  have hA : X.past a q ≤ mC := past_le_completion X (q := q) hX
  letI : IsFiniteMeasure (R.trim hA) := isFiniteMeasure_trim hA
  change R[f | X.past a q] =ᵐ[R] p q
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hA
    ((integrable_const 1).mono' (hf.mono hR le_rfl).aestronglyMeasurable (.of_forall fB))
    (fun _ _ _ => ((integrable_const 1).mono' ((hp₀ q).mono hR le_rfl).aestronglyMeasurable
      (.of_forall (pB q))).integrableOn) ?_
    (((hraw q haq).mono (raw_le_past X a q) le_rfl).stronglyMeasurable.aestronglyMeasurable)
  intro S hS _
  by_cases hq : q = 1
  · have heq : X.past a q = (X.entry ⊔ segmentSpace X a q) ⊔ nullEvents P := by
      change augmentedPast P (fun r => X.entry ⊔ segmentSpace X a r) q = _
      unfold augmentedPast
      simp only [ite_eq_left hq, nullEvents]
    exact setIntegral_eq q haq (heq ▸ hS)
  · have hq' : q < (1 : Level) := lt_of_le_of_ne (show q ≤ (1 : Level) from q.property.2) hq
    obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto' hq'
    have hle (u : Level) (hqu : q < u) :
        X.past a q ≤ (X.entry ⊔ segmentSpace X a u) ⊔ nullEvents P := by
      change augmentedPast P (fun v => X.entry ⊔ segmentSpace X a v) q ≤ _
      unfold augmentedPast
      rw [ite_eq_right hq]
      let mark : {v : Level // q < v} := ⟨u, hqu⟩
      exact iInf_le (fun v : {v : Level // q < v} =>
        (X.entry ⊔ segmentSpace X a v.val) ⊔ nullEvents P) mark
    have hs' (j : ℕ) : MeasurableSet[(X.entry ⊔ segmentSpace X a (r j)) ⊔ nullEvents P] S :=
      hle (r j) (hr j).1 S hS
    have hlim : Tendsto (fun j => I S (p (r j))) atTop (𝓝 (I S (p q))) :=
      tendsto_integral_of_dominated_convergence (μ := R.restrict S) (fun _ => 1)
        (fun j => ((hp₀ (r j)).mono hR le_rfl).aestronglyMeasurable)
        (integrable_const _) (fun j => .of_forall (pB (r j)))
        (.of_forall fun ω => spinProbability_tendsto D (X.sample ω) σ hr')
    have hval (j : ℕ) : I S (p (r j)) = I S f :=
      setIntegral_eq (r j) (haq.trans (hr j).1.le) (hs' j)
    have he : Tendsto (fun j => I S (p (r j))) atTop (𝓝 (I S f)) :=
      tendsto_const_nhds.congr (fun j => (hval j).symm)
    exact tendsto_nhds_unique hlim he

private def selectSpin {Γ : Type*} (E : Ω → Γ → Bool) (σ : Γ) (ω : Ω) : ℝ :=
  if E ω σ then 1 else 0

private theorem measurable_selectSpin (X : ElapsedExperiment D Ω)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) (σ : Configuration D.N) :
    Measurable[X.entry] (selectSpin E σ) :=
  (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp (hE σ)

omit mΩ in
private theorem selectSpin_bound {Γ : Type*} (E : Ω → Γ → Bool) (σ : Γ) (ω : Ω) :
    ‖selectSpin E σ ω‖ ≤ 1 := by cases h : E ω σ <;> simp [selectSpin, h]

private theorem event_projection (X : ElapsedExperiment D Ω) {a q : Level}
    (haq : a ≤ q) (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E) :
    X.project a q (X.eventIndicator E) =ᵐ[(X.law : Measure Ω)]
      fun ω => ∑ σ, selectSpin E σ ω * spinProbability D q σ (X.sample ω) := by
  classical
  let P := (X.law : Measure Ω)
  let mC : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let R : @Measure Ω mC := P.completion
  letI : MeasurableSpace Ω := mΩ
  letI : IsFiniteMeasure R := ⟨by
    change P univ < ⊤
    exact measure_lt_top _ _⟩
  let m := X.past a q
  letI : MeasurableSpace Ω := mΩ
  let f (σ : Configuration D.N) : Ω → ℝ := fun ω => eventOne {σ} (X.sample ω).2
  let w (σ : Configuration D.N) := (selectSpin E σ) * f σ
  have hm : m ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) := past_le_completion X hX
  have hs (σ : Configuration D.N) : Measurable[m] (selectSpin E σ) :=
    (measurable_selectSpin X hE σ).mono (le_sup_left.trans (raw_le_past X a q)) le_rfl
  have hf (σ : Configuration D.N) : Integrable (f σ) R :=
    (integrable_const 1).mono' (((measurable_eventOne (measurableSet_singleton σ)).comp
      measurable_snd).comp hX.1 |>.mono (ambient_le_completion P) le_rfl).aestronglyMeasurable
        (.of_forall fun ω => (Real.norm_of_nonneg (eventOne_mem_Icc {σ} (X.sample ω).2).1).trans_le
          (eventOne_mem_Icc {σ} (X.sample ω).2).2)
  have hw (σ : Configuration D.N) : Integrable (w σ) R := by
    refine (integrable_const 1).mono'
      (((hs σ).mono hm le_rfl).aestronglyMeasurable.mul (hf σ).aestronglyMeasurable) ?_
    exact .of_forall fun ω => by
      change ‖selectSpin E σ ω * eventOne {σ} (X.sample ω).2‖ ≤ 1
      rw [norm_mul, Real.norm_of_nonneg (eventOne_mem_Icc {σ} (X.sample ω).2).1]
      exact (mul_le_of_le_one_left (eventOne_mem_Icc {σ} (X.sample ω).2).1
        (selectSpin_bound E σ ω)).trans (eventOne_mem_Icc {σ} (X.sample ω).2).2
  have heq : X.eventIndicator E = ∑ σ, w σ := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (X.sample ω).2]
    · simp [ElapsedExperiment.eventIndicator, w, f, selectSpin, eventOne]
    · intro σ _ hσ
      simp [w, f, eventOne, hσ.symm]
    · simp
  change R[X.eventIndicator E | m] =ᵐ[R] _
  rw [heq]
  refine (condExp_finsetSum (fun σ _ => hw σ) m).trans ?_
  have h (σ : Configuration D.N) : R[w σ | m] =ᵐ[R]
      fun ω => selectSpin E σ ω * spinProbability D q σ (X.sample ω) :=
    (condExp_stronglyMeasurable_mul_of_bound hm (hs σ).stronglyMeasurable (hf σ) 1
      (.of_forall (selectSpin_bound E σ))).trans
      ((spin_projection X haq hX σ).mono fun ω hω => congrArg (selectSpin E σ ω * ·) hω)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun σ _ => hω σ)

end Augmentation

private theorem pinRestartField_eq_noise (D : Trial) (g : Couplings D.N × ℝ)
    {a r : Level} (har : a ≤ r) (x : Field D.N) (w : VectorBrownianSample D.N) :
    pinRestartField D g a r x w =
      vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a
        ((g, x), vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) ((r : ℝ) - a) := by
  have hm : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    simp only [fieldSpeed, oldTime, sub_sub_cancel, mul_comm]
  by_cases h : r ≤ a
  · have e := le_antisymm h har
    subst r
    rw [pinRestartField, ite_eq_left le_rfl, sub_self, vectorNoiseRestartStatePath]
    rw [vectorNoiseStatePath_equation _ _ _ _
      (0 : ℝ) ⟨le_rfl, (vectorRestartHorizon a).coe_nonneg⟩]
    simp
  · simp only [pinRestartField, ite_eq_right h, hm]

private theorem pinRestartField_canonical (D : Trial) (z : Sample D)
    {a q : Level} (haq : a ≤ q) :
    pinRestartField D z.1.1 a q (fieldAt D a z) z.1.2 = fieldAt D q z := by
  rw [pinRestartField_eq_noise D z.1.1 haq]
  have h := vectorAdditiveState_restart
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 a z.1
    ((q : ℝ) - (a : ℝ)).toNNReal level_elapsed_le_horizon
  rw [level_add_elapsed haq, Real.coe_toNNReal _ (sub_nonneg.mpr haq)] at h
  exact h.symm

private theorem restarted_spin_tendsto (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (hM : NestedRightRounding M)
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (pinRoundedTrial D M j).profile.val
      D.profile.val) atTop (𝓝 0))
    (z : Sample D) {a q : Level} (haq : a ≤ q) (σ : Configuration D.N)
    {qj : ℕ → Level} (hq : Tendsto qj atTop (𝓝 q)) (ha : ∀ j, a ≤ qj j) :
    Tendsto (fun j => (pinRestartSpin (pinRoundedTrial D M j) z.1.1 (qj j)
      (pinRestartField (pinRoundedTrial D M j) z.1.1 a (qj j) (fieldAt D a z) z.1.2)).real {σ})
      atTop (𝓝 (spinProbability D q σ z)) := by
  have hCDF {s : ℝ} (hs : ContinuousAt (cdf D) s) {sj : ℕ → ℝ}
      (hsj : Tendsto sj atTop (𝓝 s)) := tendsto_roundedCDF D M hM hs hsj
  have hr (r : Level) (har : a ≤ r) :
      (r : ℝ) - (a : ℝ) ∈ Icc 0 (vectorRestartHorizon a : ℝ) := by
    rw [vectorRestartHorizon_real]
    exact ⟨sub_nonneg.mpr har, sub_le_sub_right r.property.2 _⟩
  have hX := restartPath_tendsto D.β (oldTime D) (oldTimeBound D) hD hCDF z.1.1
    (vectorFutureBrownianPath (a : ℝ).toNNReal z.1)
    (qj := fun _ => a) (q := a) tendsto_const_nhds
    (xj := fun _ => fieldAt D a z) (x := fieldAt D a z) tendsto_const_nhds
    ((tendsto_subtype_rng.mp hq).sub_const (a : ℝ))
    (fun j => hr (qj j) (ha j)) (hr q haq)
  have hz : Tendsto (fun j => pinRestartField (pinRoundedTrial D M j) z.1.1 a
      (qj j) (fieldAt D a z) z.1.2) atTop (𝓝 (fieldAt D q z)) := by
    simp_rw [fun j => pinRestartField_eq_noise (pinRoundedTrial D M j) z.1.1 (ha j)
      (fieldAt D a z) z.1.2]
    rw [← pinRestartField_canonical D z haq, pinRestartField_eq_noise D z.1.1 haq]
    exact hX
  exact endpointSpin_tendsto D.β (oldTime D) (oldTimeBound D) hD hCDF z.1.1 σ hq hz

private theorem measurable_restartEvent {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]
    (L : MarkedLimitShiftedStartingStateStatement) (X : ElapsedExperiment D Ω)
    {a q : Level} (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (X.restartedEventProbability (pinRoundedTrial D M n) rfl a q E) := by
  classical
  let G := pinRoundedTrial D M n
  let g : Ω → Couplings D.N × ℝ := fun ω => (X.sample ω).1.1
  let x := fieldAt D a ∘ X.sample
  let w : Ω → VectorBrownianSample D.N := fun ω => (X.sample ω).1.2
  have hg : Measurable g := measurable_fst.comp (measurable_fst.comp hX.1)
  have hx : Measurable x := ((measurable_fieldAt_observed D a).mono
    (observed_le_ambient D a) le_rfl).comp hX.1
  have hw : Measurable w := measurable_snd.comp (measurable_fst.comp hX.1)
  have hW : Measurable (fun ω => pinRestartField G (g ω) a q (x ω) (w ω)) :=
    (L.2 G hN hρ).1.comp
      (hg.prodMk ((measurable_const (a := a)).prodMk
        ((measurable_const (a := q)).prodMk (hx.prodMk hw))))
  change Measurable (fun ω => ∑ σ : Configuration D.N,
    if E ω σ then (pinRestartSpin G (g ω) q (pinRestartField G (g ω) a q (x ω) (w ω))).real {σ}
    else 0)
  apply Finset.measurable_sum
  intro σ _
  let K := cavityVectorEndpointSpinKernel (n := D.N) G.profile.val G.β (oldTime G) (oldTimeBound G) q
  exact ((K.measurable_coe (measurableSet_singleton σ)).ennreal_toReal.comp
    (hg.prodMk hW)).ite ((hE σ).mono hX.2.2.2.1 le_rfl (measurableSet_singleton true)) measurable_const

public theorem restartInnovationRestartLimit_of_deps :
    SKUpper.MarkedLimitStatement → SKUpper.RestartInnovationFiniteEventScoreStatement →
      SKUpper.RestartInnovationRestartLimitStatement := by
  classical
  intro marked _ D hN hρ Ω mΩ X a b _ hX
  refine ⟨elapsed_innovation_indep X a hρ hX, ?_⟩
  intro fixed M hM _ _ E hE q haq rounded
  let r (j : ℕ) := if rounded then M.round j q else q
  have hr : Tendsto r atTop (𝓝 q) := by
    cases rounded
    · exact tendsto_const_nhds
    · exact tendsto_round M q
  have har (j : ℕ) : a ≤ r j := by
    cases rounded
    · exact haq
    · exact haq.trans (hM.1 j q)
  have hD : Tendsto (fun j => Paper.parisiCDFDistance (pinRoundedTrial D M j).profile.val
      D.profile.val) atTop (𝓝 0) :=
    (marked.1.2 D hN hρ fixed M hM).2.2.1
  let f (j : ℕ) := X.restartedEventProbability (pinRoundedTrial D M j) rfl a (r j) E
  let p (ω : Ω) := ∑ σ, selectSpin E σ ω * spinProbability D q σ (X.sample ω)
  have hproj : X.project a q (X.eventIndicator E) =ᵐ[(X.law : Measure Ω)] p :=
    event_projection X haq hX hE
  have hf (j : ℕ) : Measurable (f j) := measurable_restartEvent marked.2.1 X hX hE M j hN hρ
  have hp : Measurable p := by
    apply Finset.measurable_sum
    intro σ _
    exact ((measurable_selectSpin X hE σ).mono hX.2.2.2.1 le_rfl).mul
      (((measurable_spinProbability D q σ).mono (observed_le_ambient D q) le_rfl).comp hX.1)
  have hlim (ω : Ω) : Tendsto (fun j => f j ω) atTop (𝓝 (p ω)) := by
    change Tendsto (fun j => ∑ σ : Configuration D.N, if E ω σ then
      (pinRestartSpin (pinRoundedTrial D M j) (X.sample ω).1.1 (r j)
        (pinRestartField (pinRoundedTrial D M j) (X.sample ω).1.1 a (r j)
          (fieldAt D a (X.sample ω)) (X.sample ω).1.2)).real {σ} else 0) atTop (𝓝 (p ω))
    apply tendsto_finsetSum
    intro σ _
    cases h : E ω σ
    · simp [selectSpin, h]
    · simpa [selectSpin, h] using restarted_spin_tendsto D M hM hD (X.sample ω) haq σ hr har
  let C : ℝ := Fintype.card (Configuration D.N)
  have hpf (ω : Ω) : ‖p ω‖ ≤ C := by
    refine (norm_sum_le _ _).trans ?_
    have h (σ : Configuration D.N) : ‖selectSpin E σ ω * spinProbability D q σ (X.sample ω)‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (selectSpin_bound E σ ω)).trans
        (pinRestartSpin_real_bound D (X.sample ω).1.1 q (fieldAt D q (X.sample ω)) σ)
    simpa [C] using Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => h σ)
  have hff (j : ℕ) (ω : Ω) : ‖f j ω‖ ≤ C := by
    change ‖∑ σ : Configuration D.N, if E ω σ then
      (pinRestartSpin (pinRoundedTrial D M j) (X.sample ω).1.1 (r j)
        (pinRestartField (pinRoundedTrial D M j) (X.sample ω).1.1 a (r j)
          (fieldAt D a (X.sample ω)) (X.sample ω).1.2)).real {σ} else 0‖ ≤ C
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun σ (_ : σ ∈ Finset.univ) => ?_)).trans_eq ?_
    · split_ifs
      · exact pinRestartSpin_real_bound _ _ _ _ _
      · simp
    · simp [C]
  have hconv : Tendsto (fun j => ∫ ω, (f j ω - p ω)^2 ∂(X.law : Measure Ω))
      atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := (X.law : Measure Ω))
        (F := fun j ω => (f j ω - p ω)^2) (f := fun _ => 0) (fun _ => (C + C)^2)
        (fun j => ((hf j).sub hp |>.pow_const 2).aestronglyMeasurable) (integrable_const _)
        (fun j => .of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hn := (norm_sub_le (f j ω) (p ω)).trans (add_le_add (hff j ω) (hpf ω))
          simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hn 2)
        (.of_forall fun ω => by simpa using ((hlim ω).sub_const (p ω)).pow 2))
  exact hconv.congr (fun j => integral_congr_ae (hproj.mono fun ω hω => by
    change (f j ω - p ω)^2 = (f j ω - X.project a q (X.eventIndicator E) ω)^2
    rw [hω]))

end SKUpper
