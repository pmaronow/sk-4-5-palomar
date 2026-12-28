module
public import SKUpper.Marked.ScheduledRecords

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked
open QuantitativePaper

private theorem measurable_protected_schedule {I : Type} [MeasurableSpace I] {p q : I → Level}
    (hp : Measurable p) (hq : Measurable q) (d : ℕ) :
    Measurable (fun i => protectedSchedule (p i) (q i) d) := by
  cases d with
  | zero => exact measurable_const
  | succ d =>
    cases d with
    | zero => exact hp
    | succ d => cases d <;> first | exact hq | exact measurable_const

private theorem abs_integral_le_of_probability {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (M : ℝ) (h : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  calc
    |∫ x, f x ∂μ| ≤ M * μ.real univ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
          (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using h x))
    _ = M := by rw [probReal_univ, mul_one]

private theorem measurable_fixed_append_value {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (a : RecordAppends ((D.N-1)+2) protectedTree A B)
    {Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ} (hZ : Measurable Z)
    {t : Level × Level → Level} (ht : Measurable t) :
    Measurable (fun z => rawPayingValue D ζ (fun _ _ => a) Z z (t z)) :=
  scheduledRecordIntegral (twoProbeRow D ζ) hr (fun z => protectedSchedule (t z) z.2)
    (measurable_protected_schedule ht measurable_snd) a.second.after
    (Z := fun x => Z (a.read x)) (hZ.comp a.measurable_read)

private theorem abs_fixed_append_value_le {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (edge : ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g l r x))
    (a : RecordAppends ((D.N-1)+2) protectedTree A B)
    {Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ} {M : ℝ} (bZ : ∀ x, |Z x| ≤ M)
    (z : Level × Level) (t : Level) (h : z.2 ≤ t) :
    |rawPayingValue D ζ (fun _ _ => a) Z z t| ≤ M := by
  let R := twoProbeRow D ζ
  let Q := protectedSchedule t z.2
  exact @abs_integral_le_of_probability _ _ (rawLaw R Q a.second.after)
    (recordAppends_on R hr Q ((protectedSchedule_antitone_iff _ _).2 h) a edge).1
    (fun x => Z (a.read x)) M (fun x => bZ (a.read x))

theorem integrable_append_payment {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ))
    (edge : ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g l r x))
    (π : Measure (Level × Level)) (ordered : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (w : Level × Level → ℝ) (hw : Integrable w π)
    (a : RecordAppends ((D.N-1)+2) protectedTree A B)
    (Z : (RawSample ((D.N-1)+2) protectedTree × A) × B → ℝ) (hZ : Measurable Z)
    (M : ℝ) (bZ : ∀ x, |Z x| ≤ M) :
    Integrable (fun z => w z * (rawPayingValue D ζ (fun _ _ => a) Z z z.2 -
      rawPayingValue D ζ (fun _ _ => a) Z z z.1)) π := by
  let F := rawPayingValue D ζ (fun _ _ => a) Z
  have hTie : Measurable (fun z => F z z.2) := measurable_fixed_append_value D ζ hr a hZ measurable_snd
  have hStrict : Measurable (fun z => F z z.1) := measurable_fixed_append_value D ζ hr a hZ measurable_fst
  refine (hw.abs.mul_const (M + M)).mono'
    (hw.aestronglyMeasurable.mul (hTie.sub hStrict).aestronglyMeasurable) (ordered.mono ?_)
  intro z hz
  change |w z * (F z z.2 - F z z.1)| ≤ |w z| * (M + M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (abs_fixed_append_value_le D ζ hr edge a bZ z z.2 le_rfl)
    (abs_fixed_append_value_le D ζ hr edge a bZ z z.1 hz))) (abs_nonneg _)

abbrev atomicIntegratedAppends (D : Trial) (ζ : SourceParameters)
    (π : Measure (Level × Level)) (ordered : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (w : Level × Level → ℝ) (hw : Integrable w π)
    (Z : (RawSample (((rootAtomTrial D).N-1)+2) protectedTree × Configuration (((rootAtomTrial D).N-1)+2)) ×
      Configuration (((rootAtomTrial D).N-1)+2) → ℝ) (hZ : Measurable Z) (M : ℝ) (bZ : ∀ x, |Z x| ≤ M) :=
  let E := rootAtomTrial D
  let a := protectedSpinAppends ((E.N-1)+2)
  pairedLaw E ζ (rootAtomTrial_admissible D ζ) (rootAtomTrial_edges D ζ) π ordered w
    (fun _ _ => a) Z hZ M bZ (integrable_append_payment E ζ (rootAtomTrial_admissible D ζ)
      (rootAtomTrial_edges D ζ) π ordered w hw a Z hZ M bZ)

end SKUpper.Marked
