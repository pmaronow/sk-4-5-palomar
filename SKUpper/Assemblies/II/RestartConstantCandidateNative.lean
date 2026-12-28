module
public import SKUpper.Assemblies.II.RestartConstantCandidateBound
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import FourPapersCommon.LocalExponentialScoreIntegral
public import FourPapersCommon.ConditionalPullback
public import QuantitativePaper.VectorCoordinateSmooth
public import QuantitativePaper.VectorTailScoreBounds
public import QuantitativePaper.VectorJointResponseSquareInterval
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SKUpper.W.K_II_13_1_constantV2_19f1171b5101

def rectangleTests {Ω : Type} (G H : MeasurableSpace Ω) : Set (Set Ω) :=
  {s | ∃ A B, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧ s = A ∩ B}

theorem rectangleTests_generate {Ω : Type} (G H : MeasurableSpace Ω) :
    G ⊔ H = MeasurableSpace.generateFrom (rectangleTests G H) := by
  apply le_antisymm
  · apply sup_le
    · intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨A, univ, hA, MeasurableSet.univ, (inter_univ A).symm⟩
    · intro B hB
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨univ, B, MeasurableSet.univ, hB, (univ_inter B).symm⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A, B, hA, hB, rfl⟩
    exact ((show G ≤ G ⊔ H from le_sup_left) A hA).inter
      ((show H ≤ G ⊔ H from le_sup_right) B hB)

theorem rectangleTests_isPiSystem {Ω : Type} (G H : MeasurableSpace Ω) :
    IsPiSystem (rectangleTests G H) := by
  rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨U, V, hU, hV, rfl⟩ _
  refine ⟨A ∩ U, B ∩ V, hA.inter hU, hB.inter hV, ?_⟩
  ext x
  simp only [mem_inter_iff]
  tauto

def indicatorOne {Ω : Type} (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

theorem norm_indicatorOne_le {Ω : Type} (A : Set Ω) (u : Ω) :
    ‖indicatorOne A u‖ ≤ 1 := by
  by_cases h : u ∈ A <;> simp [indicatorOne, h]

theorem indicatorOne_integrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet A) : Integrable (indicatorOne A) P :=
  (integrable_const (1 : ℝ)).indicator hA

theorem integral_mul_conditional {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ m₀)
    {u v : Ω → ℝ} (hu : StronglyMeasurable[G] u) (hv : Integrable v P)
    {C : ℝ} (hC : ∀ᵐ x ∂P, ‖u x‖ ≤ C) :
    (∫ x, u x * v x ∂P) = ∫ x, u x * P[v | G] x ∂P := by
  have hI : Integrable (u * v) P := hv.bdd_mul (hu.mono hG).aestronglyMeasurable hC
  calc
    _ = ∫ x, P[u * v | G] x ∂P := (integral_condExp (f := u * v) hG).symm
    _ = _ := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hu hI hv)

theorem integral_on_enlargedEntry {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (G H R : MeasurableSpace Ω)
    (hGH : G ≤ H) (hH : H ≤ m₀) (hR : R ≤ m₀)
    (hLaw : ∀ B, MeasurableSet[R] B →
      P[indicatorOne B | H] =ᵐ[P] P[indicatorOne B | G])
    (A : Set Ω) (hA : MeasurableSet[H] A) (v : Ω → ℝ)
    (hv : StronglyMeasurable[G ⊔ R] v) :
    (∫ x in A, v x ∂P) = ∫ x, P[indicatorOne A | G] x * v x ∂P := by
  let _ : MeasurableSpace Ω := m₀
  let d := P[indicatorOne A | G]
  have hG := hGH.trans hH
  have hfull : G ⊔ R ≤ m₀ := sup_le hG hR
  have hd : StronglyMeasurable[G] d := stronglyMeasurable_condExp
  have hdn : ∀ᵐ x ∂P, 0 ≤ d x :=
    condExp_nonneg (.of_forall fun x => by
      by_cases h : x ∈ A <;> simp [indicatorOne, h])
  have hdb : ∀ᵐ x ∂P, ‖d x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall (norm_indicatorOne_le A))
  let Q := P.withDensity (fun x => ENNReal.ofReal (d x))
  have hν : IsFiniteMeasure Q := by
    constructor
    change P.withDensity (fun x => ENNReal.ofReal (d x)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply lt_of_le_of_lt _ (measure_lt_top P univ)
    rw [← lintegral_one]
    apply lintegral_mono_ae
    filter_upwards [hdn, hdb] with x hn hb
    rw [Real.norm_of_nonneg hn] at hb
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq ENNReal.ofReal_one
  have hQ (V : Ω → ℝ) : (∫ x, V x ∂Q) = ∫ x, d x * V x ∂P := by
    dsimp only [Q]
    rw [integral_withDensity_eq_integral_toReal_smul
      (hd.mono hG).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hdn] with x hx
    simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  have hp (E B : Set Ω) (hE : MeasurableSet[G] E) (hB : MeasurableSet[R] B) :
      (P.restrict A) (E ∩ B) = Q (E ∩ B) := by
    have hS := (hG E hE).inter (hR B hB)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (P.restrict A).real (E ∩ B) = Q.real (E ∩ B)
    rw [← integral_indicator_one hS, ← integral_indicator_one hS, hQ]
    have hAi := indicatorOne_integrable P (hH A hA)
    have hBi := indicatorOne_integrable P (hR B hB)
    have hEsm : StronglyMeasurable[G] (indicatorOne E) := stronglyMeasurable_const.indicator hE
    have hAsm : StronglyMeasurable[H] (indicatorOne A) := stronglyMeasurable_const.indicator hA
    have hBn : ∀ᵐ x ∂P, ‖P[indicatorOne B | G] x‖ ≤ 1 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall (norm_indicatorOne_le B))
    have hmul (U V : Ω → ℝ) (hu : ∀ᵐ x ∂P, ‖U x‖ ≤ 1)
        (hv₀ : ∀ᵐ x ∂P, ‖V x‖ ≤ 1) : ∀ᵐ x ∂P, ‖(U * V) x‖ ≤ 1 := by
      filter_upwards [hu, hv₀] with x hu hv₀
      simpa only [Pi.mul_apply, norm_mul, one_mul] using
        mul_le_mul hu hv₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    have hEB (x : Ω) : indicatorOne (E ∩ B) x = indicatorOne E x * indicatorOne B x := by
      by_cases h : x ∈ E <;> by_cases h' : x ∈ B <;> simp [indicatorOne, mem_inter_iff, h, h']
    change (∫ x in A, indicatorOne (E ∩ B) x ∂P) = _
    rw [← integral_indicator (hH A hA)]
    calc
      _ = ∫ x, (indicatorOne A * indicatorOne E) x * indicatorOne B x ∂P := by
        apply integral_congr_ae
        refine .of_forall fun x => ?_
        by_cases ha : x ∈ A
        · rw [Set.indicator_of_mem ha, hEB]
          simp [indicatorOne, ha]
        · simp [indicatorOne, ha]
      _ = ∫ x, (indicatorOne A * indicatorOne E) x * P[indicatorOne B | H] x ∂P :=
        integral_mul_conditional P hH (hAsm.mul (hEsm.mono hGH)) hBi
          (hmul _ _ (.of_forall (norm_indicatorOne_le A)) (.of_forall (norm_indicatorOne_le E)))
      _ = ∫ x, (indicatorOne E * P[indicatorOne B | G]) x * indicatorOne A x ∂P := by
        apply integral_congr_ae
        filter_upwards [hLaw B hB] with x hx
        simp only [Pi.mul_apply, hx]
        ring
      _ = ∫ x, (indicatorOne E * P[indicatorOne B | G]) x * d x ∂P :=
        integral_mul_conditional P hG (hEsm.mul stronglyMeasurable_condExp) hAi
          (hmul _ _ (.of_forall (norm_indicatorOne_le E)) hBn)
      _ = ∫ x, (d * indicatorOne E) x * P[indicatorOne B | G] x ∂P := by
        congr 1
        funext x
        simp only [Pi.mul_apply]
        ring
      _ = _ := by
        rw [← integral_mul_conditional P hG (hd.mul hEsm) hBi
          (hmul _ _ hdb (.of_forall (norm_indicatorOne_le E)))]
        change (∫ x, (d * indicatorOne E) x * indicatorOne B x ∂P) =
          ∫ x, d x * indicatorOne (E ∩ B) x ∂P
        simp only [Pi.mul_apply, mul_assoc, hEB]
  have hQeq (S : Set Ω) (hS : MeasurableSet[G ⊔ R] S) : (P.restrict A) S = Q S :=
    ext_on_measurableSpace_of_generate_finite m₀ (rectangleTests G R)
      (by rintro _ ⟨E, B, hE, hB, rfl⟩; exact hp E B hE hB)
      hfull (rectangleTests_generate G R) (rectangleTests_isPiSystem G R)
      (by simpa only [inter_univ] using hp univ univ MeasurableSet.univ MeasurableSet.univ) hS
  have htrim : (P.restrict A).trim hfull = Q.trim hfull := by
    refine @Measure.ext Ω (G ⊔ R) _ _ ?_
    intro S hS
    rw [trim_measurableSet_eq hfull hS, trim_measurableSet_eq hfull hS]
    exact hQeq S hS
  rw [integral_trim (μ := P.restrict A) hfull hv, htrim, ← integral_trim (μ := Q) hfull hv]
  exact hQ v

theorem condExp_enlargedEntry {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (G H R S : MeasurableSpace Ω)
    (hGH : G ≤ H) (hH : H ≤ m₀) (hR : R ≤ m₀) (hSR : S ≤ R)
    (hLaw : ∀ B, MeasurableSet[R] B →
      P[indicatorOne B | H] =ᵐ[P] P[indicatorOne B | G])
    (f : Ω → ℝ) (hf : StronglyMeasurable[G ⊔ R] f) (hfi : Integrable f P) :
    P[f | H ⊔ S] =ᵐ[P] P[f | G ⊔ S] := by
  let _ : MeasurableSpace Ω := m₀
  have hG := hGH.trans hH
  have hS := hSR.trans hR
  have hGS : G ⊔ S ≤ m₀ := sup_le hG hS
  have hHS : H ⊔ S ≤ m₀ := sup_le hH hS
  have hGS' : G ⊔ S ≤ G ⊔ R := sup_le_sup_left hSR G
  let p := P[f | G ⊔ S]
  have hp : StronglyMeasurable[G ⊔ S] p := stronglyMeasurable_condExp
  have hpi : Integrable p P := integrable_condExp
  have hpair (A B : Set Ω) (hA : MeasurableSet[H] A) (hB : MeasurableSet[S] B) :
      (∫ x in A ∩ B, f x ∂P) = ∫ x in A ∩ B, p x ∂P := by
    let d := P[indicatorOne A | G]
    have hd : StronglyMeasurable[G] d := stronglyMeasurable_condExp
    have hdb : ∀ᵐ x ∂P, ‖d x‖ ≤ 1 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall (norm_indicatorOne_le A))
    have hDb : ∀ᵐ x ∂P, ‖B.indicator d x‖ ≤ 1 := by
      filter_upwards [hdb] with x hx
      by_cases h : x ∈ B
      · simpa only [Set.indicator_of_mem h] using hx
      · simp [h]
    have hcalc (v : Ω → ℝ) (hv : StronglyMeasurable[G ⊔ R] v) :
        (∫ x in A ∩ B, v x ∂P) = ∫ x, B.indicator d x * v x ∂P := by
      calc
        _ = ∫ x in A, B.indicator v x ∂P := by
          rw [integral_indicator (hS B hB), Measure.restrict_restrict (hS B hB), inter_comm]
        _ = ∫ x, d x * B.indicator v x ∂P :=
          integral_on_enlargedEntry P G H R hGH hH hR hLaw A hA (B.indicator v)
            (hv.indicator ((show R ≤ G ⊔ R from le_sup_right) _ (hSR B hB)))
        _ = _ := by
          congr 1
          funext x
          by_cases h : x ∈ B <;> simp [h]
    rw [hcalc f hf, hcalc p (hp.mono hGS')]
    exact integral_mul_conditional P hGS
      ((hd.mono le_sup_left).indicator ((show S ≤ G ⊔ S from le_sup_right) B hB)) hfi hDb
  have huniv : (∫ x, f x ∂P) = ∫ x, p x ∂P := (integral_condExp (f := f) hGS).symm
  have hset (U : Set Ω) (hU : MeasurableSet[H ⊔ S] U) :
      (∫ x in U, f x ∂P) = ∫ x in U, p x ∂P := by
    induction U, hU using MeasurableSpace.induction_on_inter
        (rectangleTests_generate H S) (rectangleTests_isPiSystem H S) with
    | empty => simp
    | basic U hU =>
      obtain ⟨A, B, hA, hB, rfl⟩ := hU
      exact hpair A B hA hB
    | compl U hU ih =>
      rw [setIntegral_compl (hHS U hU) hfi, setIntegral_compl (hHS U hU) hpi, huniv, ih]
    | iUnion T hdis hT ih =>
      rw [integral_iUnion (fun j => hHS _ (hT j)) hdis hfi.integrableOn,
        integral_iUnion (fun j => hHS _ (hT j)) hdis hpi.integrableOn]
      exact tsum_congr ih
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hHS hfi
    (fun _ _ _ => hpi.integrableOn) (fun U hU _ => (hset U hU).symm)
    ((hp.mono (sup_le_sup_right hGH S)).aestronglyMeasurable)

@[instance_reducible]
def observedContinuation {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun x => elapsedField D u.val (X.sample x)) inferInstance

def restartObservable (D : Trial) (d : Configuration D.N → ℝ) (q : Level)
    (z : Sample D) : ℝ :=
  ∫ σ, d σ ∂pinRestartSpin D z.1.1 q
    (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (q : ℝ).toNNReal z.1)

theorem old_measurable_observedPast (D : Trial) (q : Level) :
    Measurable[observedPast D q] (fun z : Sample D => z.1.1) := by
  apply measurable_iff_comap_le.mpr
  exact le_sup_left

theorem state_measurable_brownianPast (D : Trial) {u q : Level} (hu : u ≤ q) :
    Measurable[brownianPast D q] (fun z : Sample D => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (u : ℝ).toNNReal z.1) := by
  have hnn : (u : ℝ).toNNReal ≤ (q : ℝ).toNNReal := Real.toNNReal_mono hu
  have hadapt :=
    (stronglyAdapted_vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) (u : ℝ).toNNReal).mono ((vectorBrownianFiltration D.N).mono hnn)
  change Measurable[(vectorBrownianFiltration D.N (q : ℝ).toNNReal).comap Prod.fst] _
  exact hadapt.measurable.comp (comap_measurable _)

theorem observedPast_le_brownianPast (D : Trial) {a q : Level} (haq : a ≤ q) :
    observedPast D a ≤ brownianPast D q := by
  unfold observedPast
  apply sup_le
  · exact ((stronglyMeasurable_initialVectorDisorder D.N (q : ℝ).toNNReal).measurable.comp
      (comap_measurable Prod.fst)).comap_le
  · exact iSup_le fun r => (state_measurable_brownianPast D (r.property.trans haq)).comap_le

theorem observedJointState_measurable {D : Trial} {Ω : Type} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) {a r : Level}
    (har : a ≤ r) (hm : X.entryPast a ≤ m) :
    Measurable[m ⊔ observedContinuation X a r]
      (fun x => vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (r : ℝ).toNNReal (X.sample x).1) := by
  let _ : MeasurableSpace Ω := m₀
  have hold : Measurable[m ⊔ observedContinuation X a r] (fun x => (X.sample x).1.1) :=
    ((old_measurable_observedPast D a).comp (comap_measurable X.sample)).mono (hm.trans le_sup_left) le_rfl
  let u : {u : Level // a ≤ u ∧ u ≤ r} := ⟨r, har, le_rfl⟩
  have hx : Measurable[observedContinuation X a r] (fun x => elapsedField D r (X.sample x)) :=
    measurable_iff_comap_le.mpr (by
      unfold observedContinuation
      exact le_iSup (fun k : {u : Level // a ≤ u ∧ u ≤ r} =>
        MeasurableSpace.comap (fun x => elapsedField D k.val (X.sample x)) inferInstance) u)
  exact hold.prodMk (((WithLp.measurable_toLp 2 _).comp hx).mono le_sup_right le_rfl)

set_option maxHeartbeats 1000000 in
theorem condExp_from_physical_raw {D : Trial} {Ω : Type} [m₀ : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (haq : a ≤ q) (hX : X.IsCompatible a)
    (f u : Sample D → ℝ) (hfm : Measurable f) (hfi : Integrable f (physicalLaw D))
    (hfR : StronglyMeasurable[(X.entryPast a) ⊔ (MeasurableSpace.comap (X.futureRecord a) inferInstance)]
      (f ∘ X.sample))
    (hu : StronglyMeasurable[(X.entryPast a) ⊔ observedContinuation X a q] (u ∘ X.sample))
    (hb : (physicalLaw D)[f | brownianPast D q] =ᵐ[physicalLaw D] u) :
    (X.law : Measure Ω)[f ∘ X.sample | X.entry ⊔ observedContinuation X a q]
      =ᵐ[(X.law : Measure Ω)] u ∘ X.sample := by
  let _ : MeasurableSpace Ω := m₀
  let P := (X.law : Measure Ω)
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hlaw : MeasurePreserving X.sample P (physicalLaw D) := ⟨hX.1, hX.2.1⟩
  have hfXi : Integrable (f ∘ X.sample) P := hlaw.integrable_comp_of_integrable hfi
  have hG : (X.entryPast a) ≤ X.entry := hX.2.2.1
  have hH : X.entry ≤ m₀ := hX.2.2.2.1
  have hXm : Measurable (X.futureRecord a) := hX.2.2.2.2.1
  let R := MeasurableSpace.comap (X.futureRecord a) inferInstance
  let _ : MeasurableSpace Ω := m₀
  have hR : R ≤ m₀ := hXm.comap_le
  have hSR : observedContinuation X a q ≤ R := by
    unfold observedContinuation
    apply iSup_le
    intro r
    have heval : Measurable (fun y : ({r : Level // a ≤ r} → Fin D.N → ℝ) ×
        Configuration D.N => y.1 ⟨r.val, r.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
    exact (heval.comp (comap_measurable (X.futureRecord a))).comap_le
  have hLawR (E : Set Ω) (hE : MeasurableSet[R] E) :
      P[indicatorOne E | X.entry] =ᵐ[P] P[indicatorOne E | (X.entryPast a)] := by
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
    exact hX.2.2.2.2.2 A hA
  have hBs : brownianPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le D.N (q : ℝ).toNNReal
  have hB : ((brownianPast D q).comap X.sample) ≤ m₀ := (hX.1.mono le_rfl hBs).comap_le
  have hGB : (X.entryPast a) ≤ ((brownianPast D q).comap X.sample) :=
    MeasurableSpace.comap_mono (observedPast_le_brownianPast D haq)
  have hSB : (observedContinuation X a q) ≤ ((brownianPast D q).comap X.sample) := by
    unfold observedContinuation
    apply iSup_le
    intro r
    exact (((WithLp.measurable_ofLp 2 _).comp (state_measurable_brownianPast D r.property.2)).comp
      (comap_measurable X.sample)).comap_le
  have hGS := sup_le hGB hSB
  have hPull : P[f ∘ X.sample | ((brownianPast D q).comap X.sample)] =ᵐ[P] u ∘ X.sample :=
    (condExp_comp_of_measurePreserving P (physicalLaw D) X.sample hlaw
      (brownianPast D q) hBs f hfm hfi).trans (hlaw.quasiMeasurePreserving.ae_eq_comp hb)
  have hInt : Integrable (u ∘ X.sample) P := integrable_condExp.congr hPull
  refine (condExp_enlargedEntry P (X.entryPast a) X.entry R (observedContinuation X a q)
    hG hH hR hSR hLawR _ hfR hfXi).trans ?_
  refine (condExp_condExp_of_le (μ := P) hGS hB).symm.trans ?_
  exact (condExp_congr_ae (m := (X.entryPast a) ⊔ (observedContinuation X a q)) hPull).trans
    (.of_eq (condExp_of_stronglyMeasurable (hGS.trans hB) hu hInt))

set_option maxHeartbeats 1200000 in

theorem condExp_restartObservable_raw {D : Trial} {Ω : Type} [m₀ : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (haq : a ≤ q) (hX : X.IsCompatible a)
    (d : Configuration D.N → ℝ) :
    (X.law : Measure Ω)[(fun x => d (X.sample x).2) | X.entry ⊔ observedContinuation X a q]
      =ᵐ[(X.law : Measure Ω)] fun x => restartObservable D d q (X.sample x) := by
  let _ : MeasurableSpace Ω := m₀
  let P := (X.law : Measure Ω)
  let f (z : Sample D) : ℝ := d z.2
  have hfm : Measurable f := (measurable_of_finite d).comp measurable_snd
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hfi : Integrable f (physicalLaw D) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (∑ σ : Configuration D.N, ‖d σ‖)
      (.of_forall fun z => ?_)
    exact Finset.single_le_sum (fun σ _ => norm_nonneg (d σ)) (Finset.mem_univ z.2)
  have hlaw : MeasurePreserving X.sample P (physicalLaw D) := ⟨hX.1, hX.2.1⟩
  have hfXi : Integrable (f ∘ X.sample) P := hlaw.integrable_comp_of_integrable hfi
  have hG : (X.entryPast a) ≤ X.entry := hX.2.2.1
  have hH : X.entry ≤ m₀ := hX.2.2.2.1
  have hXm : Measurable (X.futureRecord a) := hX.2.2.2.2.1
  have hR : (MeasurableSpace.comap (X.futureRecord a) inferInstance) ≤ m₀ := hXm.comap_le
  have hSR : (observedContinuation X a q) ≤ (MeasurableSpace.comap (X.futureRecord a) inferInstance) := by
    unfold observedContinuation
    apply iSup_le
    intro u
    have heval : Measurable (fun y : ({r : Level // a ≤ r} → Fin D.N → ℝ) ×
        Configuration D.N => y.1 ⟨u.val, u.property.1⟩) :=
      (measurable_pi_apply _).comp measurable_fst
    have hmeas : Measurable[(MeasurableSpace.comap (X.futureRecord a) inferInstance)]
        (fun x => elapsedField D u.val (X.sample x)) :=
      heval.comp (comap_measurable (X.futureRecord a))
    exact hmeas.comap_le
  have hfR : StronglyMeasurable[(X.entryPast a) ⊔ (MeasurableSpace.comap (X.futureRecord a) inferInstance)] (f ∘ X.sample) :=
    (((measurable_of_finite d).comp measurable_snd).comp
      (comap_measurable (X.futureRecord a))).stronglyMeasurable.mono le_sup_right
  have hLawR (E : Set Ω) (hE : MeasurableSet[(MeasurableSpace.comap (X.futureRecord a) inferInstance)] E) :
      P[indicatorOne E | X.entry] =ᵐ[P] P[indicatorOne E | (X.entryPast a)] := by
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
    exact hX.2.2.2.2.2 A hA
  have hBs : brownianPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le D.N (q : ℝ).toNNReal
  have hB : ((brownianPast D q).comap X.sample) ≤ m₀ := (hX.1.mono le_rfl hBs).comap_le
  have hGB : (X.entryPast a) ≤ ((brownianPast D q).comap X.sample) := MeasurableSpace.comap_mono (observedPast_le_brownianPast D haq)
  have hSB : (observedContinuation X a q) ≤ ((brownianPast D q).comap X.sample) := by
    unfold observedContinuation
    apply iSup_le
    intro r
    exact (((WithLp.measurable_ofLp 2 _).comp (state_measurable_brownianPast D r.property.2)).comp
      (comap_measurable X.sample)).comap_le
  have hGS := sup_le hGB hSB
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q
  have hK : Measurable (fun p : VectorState D.N => ∫ σ, d σ ∂K p) := by
    have hsum (p : VectorState D.N) : (∫ σ, d σ ∂K p) =
        ∑ σ : Configuration D.N, (K p).real {σ} * d σ := by
      rw [integral_fintype (Integrable.of_finite : Integrable d (K p))]
      exact Finset.sum_congr rfl fun σ _ => rfl
    simp_rw [hsum]
    exact Finset.measurable_fun_sum _ fun σ _ =>
      ((K.measurable_coe (measurableSet_singleton σ)).ennreal_toReal).mul_const _
  have hold : Measurable[(X.entryPast a) ⊔ (observedContinuation X a q)] (fun x => (X.sample x).1.1) :=
    ((old_measurable_observedPast D a).comp (comap_measurable X.sample)).mono le_sup_left le_rfl
  have hx : Measurable[(X.entryPast a) ⊔ (observedContinuation X a q)] (fun x => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal (X.sample x).1) := by
    let u : {u : Level // a ≤ u ∧ u ≤ q} := ⟨q, haq, le_rfl⟩
    have h : Measurable[(observedContinuation X a q)] (fun x => elapsedField D q (X.sample x)) :=
      measurable_iff_comap_le.mpr (by
        unfold observedContinuation
        exact le_iSup (fun r : {u : Level // a ≤ u ∧ u ≤ q} =>
          MeasurableSpace.comap (fun x => elapsedField D r.val (X.sample x)) inferInstance) u)
    exact ((WithLp.measurable_toLp 2 _).comp h).mono le_sup_right le_rfl
  have hrestart : StronglyMeasurable[(X.entryPast a) ⊔ (observedContinuation X a q)] (fun x => restartObservable D d q (X.sample x)) :=
    (hK.comp (hold.prodMk hx)).stronglyMeasurable
  have hbase : (physicalLaw D)[f | brownianPast D q] =ᵐ[physicalLaw D]
      restartObservable D d q := by
    refine (vectorConditionalTerminalSpinKernel_condExp D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) q d).trans ?_
    filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val
      D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
    rw [hz]
    rfl
  have hPull : P[f ∘ X.sample | ((brownianPast D q).comap X.sample)] =ᵐ[P]
      fun x => restartObservable D d q (X.sample x) :=
    (condExp_comp_of_measurePreserving P (physicalLaw D) X.sample hlaw
      (brownianPast D q) hBs f hfm hfi).trans (hlaw.quasiMeasurePreserving.ae_eq_comp hbase)
  have hInt : Integrable (fun x => restartObservable D d q (X.sample x)) P :=
    integrable_condExp.congr hPull
  change P[f ∘ X.sample | X.entry ⊔ (observedContinuation X a q)] =ᵐ[P] _
  refine (condExp_enlargedEntry P (X.entryPast a) X.entry (MeasurableSpace.comap (X.futureRecord a) inferInstance) (observedContinuation X a q) hG hH hR hSR hLawR _ hfR hfXi).trans ?_
  refine (condExp_condExp_of_le (μ := P) hGS hB).symm.trans ?_
  exact (condExp_congr_ae (m := (X.entryPast a) ⊔ (observedContinuation X a q)) hPull).trans
    (.of_eq (condExp_of_stronglyMeasurable (hGS.trans hB) hrestart hInt))

theorem continuous_restartSpinMean (D : Trial) (hρ : 0 < D.ρ) (p : Couplings D.N × ℝ)
    (d : Configuration D.N → ℝ) (x : Level → Field D.N) (hx : Continuous x) :
    Continuous (fun q => ∫ σ, d σ ∂pinRestartSpin D p q (x q)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ : D.β ≠ 0 := D.positiveBeta.ne'
  let η := Real.sqrt ((1 - oldTime D) * D.β^2)
  have hη : η ≠ 0 := (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ))).ne'
  let A := standardSKOffDiagonalModel D.N D.β (oldTime D) hβ ht
  let g : AnisotropicDisorder D.N := WithLp.toLp 2 (fun e =>
    (standardSKCouplingEquiv D.N e).elim p.1 (fun _ => 0))
  let p₀ : Couplings D.N × ℝ := (p.1, 0)
  have hg : standardSKOffDiagonalCompression g = p₀ := by
    apply Prod.ext
    · funext e
      change (standardSKCouplingEquiv D.N ⟨e.1, e.2.le⟩).elim p.1 (fun _ => 0) = p.1 e
      simp [standardSKCouplingEquiv, e.2]
    · rfl
  let restart (q : Level) (W : VectorWienerPath D.N) :=
    vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      η q ((p₀, x q), W) (1 - (q : ℝ))
  have hpath (q : Level) (W : VectorWienerPath D.N) :
      restart q W = η • anisotropicRestartNoiseStatePath A D.profile.val q
        ((g, η⁻¹ • x q), W) (1 - (q : ℝ)) := by
    have hr : 1-(q:ℝ) ∈ Icc (0:ℝ) (vectorRestartHorizon q) := by
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
      exact ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
    have he := standardSKOffDiagonalRestartNoiseState D.profile.val D.β (oldTime D)
      hβ ht q g (η⁻¹ • x q) W _ hr
    change _ = vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      η q ((standardSKOffDiagonalCompression g, η • (η⁻¹ • x q)), W) (1 - (q : ℝ)) at he
    rw [hg, smul_smul, mul_inv_cancel₀ hη, one_smul] at he
    exact he.symm
  let f (y : VectorState D.N) := terminalMean (vectorTerminalExponent D.N D.β (oldTime D) y.1 y.2) d
  have hf : Continuous f := continuous_vectorTerminalMean_joint D.β (oldTime D) d
  have hmean (q : Level) : (∫ σ, d σ ∂pinRestartSpin D p q (x q)) =
      ∫ W, f (p₀, restart q W) ∂vectorWienerMeasure D.N := by
    unfold pinRestartSpin
    rw [cavityVectorEndpointSpinKernel_removeDiagonal]
    exact cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D)
      (oldTimeBound D) q d (p₀, x q)
  simp_rw [hmean]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hqs
  let C := ∑ σ : Configuration D.N, |d σ|
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    have hm : Measurable (fun W : VectorWienerPath D.N => ((p₀, x (qs n)), W)) :=
      measurable_const.prodMk measurable_id
    exact (hf.measurable.comp ((measurable_cavityVectorEndpointAdvance
      D.profile.val D.β (oldTime D) (oldTimeBound D) (qs n)).comp hm)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact .of_forall fun W => terminalMean_bound _ d C (fun σ =>
      Finset.single_le_sum (fun τ _ => abs_nonneg (d τ)) (Finset.mem_univ σ))
  · exact .of_forall fun W => by
      simp_rw [hpath]
      have hd : Tendsto (fun n => 1 - (qs n : ℝ)) atTop (𝓝 (1 - (q : ℝ))) :=
        tendsto_const_nhds.sub ((continuous_subtype_val.tendsto q).comp hqs)
      have hrestart := tendsto_anisotropicRestartNoiseStatePath_level A D.profile.val g hqs
        ((hx.tendsto q |>.comp hqs).const_smul η⁻¹) W hd
        (fun n => ⟨sub_nonneg.mpr (qs n).property.2, le_rfl⟩) ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
      exact (hf.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hrestart.const_smul η))

theorem continuous_restartObservable (D : Trial) (hρ : 0 < D.ρ)
    (d : Configuration D.N → ℝ) (z : Sample D) :
    Continuous (fun q => restartObservable D d q z) :=
  continuous_restartSpinMean D hρ z.1.1 d _
    ((continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z.1).comp
      (continuous_real_toNNReal.comp continuous_subtype_val))

end SKUpper.W.K_II_13_1_constantV2_19f1171b5101
