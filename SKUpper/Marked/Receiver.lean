module
public import SKUpper.Definitions.ReceiverBinding
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace SKUpper.Marked

@[instance_reducible] private def aeField {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅, .empty, .rfl⟩
  measurableSet_compl := by
    rintro s ⟨t, ht, he⟩
    exact ⟨tᶜ, ht.compl, he.compl⟩
  measurableSet_iUnion := by
    intro s hs
    choose t ht he using hs
    exact ⟨⋃ n, t n, MeasurableSet.iUnion ht, .countable_iUnion he⟩

theorem condExp_adjoin_null {Ω : Type} [full : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    (h : m ⊔ MeasurableSpace.generateFrom {s : Set Ω | P s = 0} ≤ full)
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    P[Y | m ⊔ MeasurableSpace.generateFrom {s : Set Ω | P s = 0}] =ᵐ[P] P[Y | m] := by
  have hm : m ≤ full := le_sup_left.trans h
  have hsp : m ⊔ MeasurableSpace.generateFrom {s : Set Ω | P s = 0} ≤ @aeField Ω full P m := by
    refine sup_le (fun s hs => ⟨s, hs, .rfl⟩) (MeasurableSpace.generateFrom_le ?_)
    intro s hs
    exact ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hs⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq h hY (fun _ _ _ => integrable_condExp.integrableOn)
    ?_ ((stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable)).symm
  intro s hs _
  obtain ⟨t, ht, he⟩ := hsp s hs
  rw [Measure.restrict_congr_set he]
  exact setIntegral_condExp hm hY ht

def JointTerminalLaw {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω)
    (observe : Ω → A) (Y : Ω → ℝ) (K : Kernel A ℝ) : Prop :=
  P.map (fun x => (observe x, Y x)) = P.map observe ⊗ₘ K

theorem condExp_of_jointTerminalLaw {Ω A : Type} [MeasurableSpace Ω] [mA : MeasurableSpace A]
    (P : Measure Ω) [IsFiniteMeasure P] {observe : Ω → A} (ho : Measurable observe)
    {Y : Ω → ℝ} (hy : Integrable Y P) (K : Kernel A ℝ) [IsMarkovKernel K]
    (h : JointTerminalLaw P observe Y K) :
    P[Y | mA.comap observe] =ᵐ[P] fun x => ∫ r, r ∂K (observe x) := by
  have hc := condDistrib_ae_eq_of_measure_eq_compProd ho.aemeasurable hy.1.aemeasurable h
  have pull := ae_of_ae_map ho.aemeasurable hc
  filter_upwards [condExp_ae_eq_integral_condDistrib' ho hy, pull] with x he hk
  rw [he, hk]

theorem fixedReceiverOn_of_kernels {I Ω Γ A : Type} [MeasurableSpace I] [mΩ : MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [mA : MeasurableSpace A] (R : RetainedData I Ω Γ A)
    {S : Set I} (hS : MeasurableSet S) (hpay : ∀ᵐ i ∂ R.pay, i ∈ S)
    (Y : I → Ω → ℝ) (Z : Γ → ℝ) (hY : Measurable (Function.uncurry Y))
    (hZ : Integrable Z (R.model : Measure Γ))
    (K : Kernel (I × A) ℝ) [IsMarkovKernel K]
    (Ksep : (i : I) → @Kernel A ℝ (R.separatorField i) inferInstance)
    (hK : ∀ i a, Ksep i a = K (i,a))
    (matchData : ∀ i ∈ S, (R.actual : Measure Ω).map (R.observe i) =
      (R.model : Measure Γ).map (R.represent i))
    (actual : ∀ i ∈ S, Integrable (Y i) (R.actual : Measure Ω) ∧
      JointTerminalLaw (R.actual : Measure Ω) (R.observe i) (Y i) (K.sectR i))
    (model : ∀ i ∈ S, @JointTerminalLaw Γ A mΓ (R.separatorField i)
      (R.model : Measure Γ) (R.represent i) Z (Ksep i)) :
    FixedReceiverOn R S Y Z (fun i a => ∫ r, r ∂K (i,a)) := by
  refine ⟨hS, hpay, hY, ?_, hZ, ?_⟩
  · exact (StronglyMeasurable.integral_kernel stronglyMeasurable_id).measurable
  intro i hi
  obtain ⟨hy, ha⟩ := actual i hi
  have ho : Measurable (R.observe i) := R.observedMeasurable.comp (measurable_const.prodMk (measurable_id (α := Ω)))
  have hr : Measurable (R.represent i) := R.representedMeasurable.comp (measurable_const.prodMk (measurable_id (α := Γ)))
  have hr' : @Measurable Γ A mΓ (R.separatorField i) (R.represent i) :=
    (show Measurable (R.represent i) from hr).mono le_rfl (R.separatorSub i)
  have : @IsMarkovKernel A ℝ (R.separatorField i) _ (Ksep i) :=
    ⟨fun a => by rw [hK]; infer_instance⟩
  refine ⟨matchData i hi, hy, ?_, ?_⟩
  · have sub := R.actualSub i
    rw [R.actualDataField] at sub ⊢
    exact (condExp_adjoin_null _ _ sub hy).trans
      (condExp_of_jointTerminalLaw _ ho hy (K.sectR i) ha)
  · have sub := R.prefixSub (R.departure i)
    rw [R.usualSeparator] at sub ⊢
    refine (condExp_adjoin_null _ _ sub hZ).trans ?_
    simpa only [hK] using @condExp_of_jointTerminalLaw Γ A mΓ (R.separatorField i) (R.model : Measure Γ) _ (R.represent i) hr' Z hZ (Ksep i) ‹_› (model i hi)

end SKUpper.Marked
