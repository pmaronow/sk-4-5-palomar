module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.RestartInnovationParts
import QuantitativePaper.VectorNoisePathTrajectoryStability
import Mathlib.Probability.ConditionalExpectation

@[expose] public section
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

private theorem measurable_old_observed (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z : Sample D => z.1.1) :=
  (Measurable.of_comap_le le_rfl).mono
    (show MeasurableSpace.comap (fun z : Sample D => z.1.1) _ ≤ observedPast D q
      from le_sup_left) le_rfl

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

section
variable {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]

@[instance_reducible] private def futureSpace (X : ElapsedExperiment D Ω) (a : Level) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X.futureRecord a) inferInstance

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

end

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

theorem elapsedInnovation_indep_entry (X : ElapsedExperiment D Ω) (a : Level)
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

theorem pinRestartField_eq_vectorMeasureState (D : Trial) (z : Sample D)
    {a q : Level} (haq : a ≤ q) :
    pinRestartField D z.1.1 a q (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (a : ℝ).toNNReal z.1) z.1.2 = vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (q : ℝ).toNNReal z.1 := by
  rw [pinRestartField_eq_noise D z.1.1 haq]
  have h := vectorAdditiveState_restart
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 a z.1
    ((q : ℝ) - (a : ℝ)).toNNReal level_elapsed_le_horizon
  rw [level_add_elapsed haq, Real.coe_toNNReal _ (sub_nonneg.mpr haq)] at h
  exact h.symm

end SKUpper
