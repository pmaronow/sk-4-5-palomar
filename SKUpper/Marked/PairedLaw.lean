module
public import SKUpper.Marked.Normalization

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SKUpper.Marked
open QuantitativePaper

def rawPayingValue {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (D : Trial)
    (ζ : SourceParameters) (s : (Level × Level) → Level → RecordAppends ((D.N-1)+2) protectedTree A B)
    (Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ) (z : Level × Level) (t : Level) :=
  ∫ x, Z ((s z t).read x) ∂rawLaw (twoProbeRow D ζ) (protectedSchedule t z.2) (s z t).second.after

def stagedPayingValue {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (D : Trial)
    (ζ : SourceParameters) (s : (Level × Level) → Level → RecordAppends ((D.N-1)+2) protectedTree A B)
    (Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ) (z : Level × Level) (t : Level) :=
  let R := twoProbeRow D ζ
  let Q := protectedSchedule t z.2
  ∫ x, Z x ∂(s z t).staged R Q (rowScheduleKernel R Q)

theorem recordAppends_on {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {m j : ℕ}
    {T : FourPapersCommon.FiniteTerminalGenealogy j} (R : CascadeRow m) (hr : AdmissibleRow R)
    (Q : ℕ → Level) (hQ : Antitone Q) (a : RecordAppends m T A B)
    (hn : ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge R g l r x)) :
    let e := rowScheduleKernel R Q
    IsProbabilityMeasure (rawLaw R Q a.second.after) ∧
    (rawLaw R Q a.first.after).map a.first.read = rawLaw R Q T ⊗ₘ a.first.kernel R Q e ∧
    (rawLaw R Q a.second.after).map a.read = a.staged R Q e := by
  intro e
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hr.2.2.2 i).2.1.measurable
  have hU := measurable_rowPotential R hc
  have hM := rowScheduleKernel_markov R Q hc hU hn hQ
  have hA := rowScheduleKernel_apply R Q hc hU
  let := rowRoot_probability R (rootTilt m R hr)
  refine ⟨?_, a.law R Q e hM hA⟩
  let := rowRecordKernel_markov R Q e hM a.second.after
  let : IsMarkovKernel (rowRootRecordKernel R Q e a.second.after) := by
    unfold rowRootRecordKernel
    infer_instance
  rw [rawLaw_eq_compProd R Q e hM hA]
  infer_instance

theorem pairedLaw {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (D : Trial)
    (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) (edge : ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g l r x))
    (π : Measure (Level × Level)) (ordered : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (outside : Level × Level → ℝ)
    (s : (Level × Level) → Level → RecordAppends ((D.N-1)+2) protectedTree A B)
    (Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ) (hZ : Measurable Z)
    (M : ℝ) (hM : ∀ x, |Z x| ≤ M)
    (hpay : Integrable (fun z => outside z * (rawPayingValue D ζ s Z z z.2 -
      rawPayingValue D ζ s Z z z.1)) π) :
    let R := twoProbeRow D ζ
    (∀ᵐ z ∂π, ∀ t ∈ ({z.1,z.2} : Set Level),
      let Q := protectedSchedule t z.2
      let e := rowScheduleKernel R Q
      let a := s z t
      IsProbabilityMeasure (rawLaw R Q a.second.after) ∧
      Integrable (fun x => Z (a.read x)) (rawLaw R Q a.second.after) ∧
      (rawLaw R Q a.first.after).map a.first.read = rawLaw R Q protectedTree ⊗ₘ a.first.kernel R Q e ∧
      (rawLaw R Q a.second.after).map a.read = a.staged R Q e ∧
      rawPayingValue D ζ s Z z t = stagedPayingValue D ζ s Z z t) ∧
    Integrable (fun z => outside z * (stagedPayingValue D ζ s Z z z.2 -
      stagedPayingValue D ζ s Z z z.1)) π ∧
    (∫ z, outside z * (rawPayingValue D ζ s Z z z.2 - rawPayingValue D ζ s Z z z.1) ∂π) =
      (∫ z, outside z * (stagedPayingValue D ζ s Z z z.2 - stagedPayingValue D ζ s Z z z.1) ∂π) ∧
    ∀ z : Level × Level, z.1 = z.2 → rawPayingValue D ζ s Z z z.2 - rawPayingValue D ζ s Z z z.1 = 0 := by
  intro R
  have law (z : Level × Level) (t : Level) (hle : z.2 ≤ t) :=
    recordAppends_on R hr (protectedSchedule t z.2) ((protectedSchedule_antitone_iff _ _).2 hle) (s z t) edge
  have equal (z : Level × Level) (t : Level) (hle : z.2 ≤ t) :
      rawPayingValue D ζ s Z z t = stagedPayingValue D ζ s Z z t := by
    dsimp only [rawPayingValue, stagedPayingValue]
    rw [← (law z t hle).2.2, integral_map (s z t).measurable_read.aemeasurable hZ.aestronglyMeasurable]
  have ae : (fun z => outside z * (rawPayingValue D ζ s Z z z.2 - rawPayingValue D ζ s Z z z.1)) =ᵐ[π]
      (fun z => outside z * (stagedPayingValue D ζ s Z z z.2 - stagedPayingValue D ζ s Z z z.1)) := by
    filter_upwards [ordered] with z hz
    rw [equal z _ le_rfl, equal z _ hz]
  refine ⟨?_,hpay.congr ae,integral_congr_ae ae, fun z h => by rw [h, sub_self]⟩
  filter_upwards [ordered] with z hz
  intro t ht
  have hle : z.2 ≤ t := by rcases ht with he | he <;> simp_all
  obtain ⟨hp, h₁, h₂⟩ := law z t hle
  refine ⟨hp, ?_, h₁, h₂, equal z t hle⟩
  let := hp
  exact Integrable.of_bound (hZ.comp (s z t).measurable_read).aestronglyMeasurable M
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hM ((s z t).read x)))

end SKUpper.Marked
