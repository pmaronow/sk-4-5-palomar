module
public import SKUpper.Assemblies.VI.ReservedClassReadoutV5
public import SKUpper.Marked.ScheduledRecords

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem measurable_fieldAlongOnScheduleV5 {I : Type} [MeasurableSpace I] {m d : ℕ}
    (R : CascadeRow m) (hclock : ∀ i, Measurable (R.clock i))
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun i => q i j))
    (r : I → Level) (hr : Measurable r)
    (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T) :
    Measurable (fun z : I × (Fin m → ℝ) × RowRecords m T =>
      fieldAlong R (q z.1) T leaf z.2.1 z.2.2 (r z.1)) := by
  induction T with
  | leaf =>
    exact measurable_snd.fst
  | @advance d U ih =>
    let Ω := I × (Fin m → ℝ) × RowRecords m (.advance U)
    have level (j : ℕ) : Measurable (fun z : Ω => q z.1 j) := (hq j).comp measurable_fst
    have readLevel : Measurable (fun z : Ω => r z.1) := hr.comp measurable_fst
    have clock := measurable_edgeField R hclock
    have segment : Measurable (fun z : Ω => observedSegment R (q z.1 (d+1)) (q z.1 d)
        z.2.1 z.2.2.1 (r z.1)) :=
      clock.comp ((level (d+1)).prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.fst.prodMk ((level (d+1)).max ((level d).min readLevel)))))
    have endpoint : Measurable (fun z : Ω => edgeField R (q z.1 (d+1)) z.2.1 z.2.2.1 (q z.1 d)) :=
      clock.comp ((level (d+1)).prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (level d))))
    have tail := (ih leaf).comp (measurable_fst.prodMk (endpoint.prodMk measurable_snd.snd.snd))
    exact Measurable.ite (measurableSet_le readLevel (level d)) segment tail
  | fork U V ihU ihV =>
    cases leaf with
    | inl a =>
      exact (ihU a).comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst))
    | inr a =>
      exact (ihV a).comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.snd))

theorem measurable_observedTreeIntegralOnScheduleV5 {I : Type} [MeasurableSpace I]
    {m d k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (rows : RowKernelStatement)
    (T : FiniteTerminalGenealogy d) (labels : Fin k ≃ SpinAddress T)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun i => q i j))
    (schedule : ∀ i, Antitone (q i) ∧ q i 0 = 1 ∧ q i d = 0)
    (path : Fin l → Fin k) (mark : I → Fin l → Level) (hm : ∀ j, Measurable (fun i => mark i j))
    (Z : I × ObservedTreeSample m k l → ℝ) (hZ : Measurable Z) :
    Measurable (fun i =>
      ∫ x, Z (i,x) ∂observedTreeLaw R ⟨d,T,q i,schedule i,labels⟩ path (mark i)) := by
  have hclock : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  let read := fun z : I × Marked.RawSample m T =>
    (z.2.1, (fun a => spinAt (E := VectorBrownianSample m) (labels a) z.2.2),
      fun j => fieldAlong R (q z.1) T (labels (path j)) 0 z.2.2 (mark z.1 j))
  have hread : Measurable read := by
    refine measurable_snd.fst.prodMk ((Measurable.of_eval fun a => ?_).prodMk
      (Measurable.of_eval fun j => ?_))
    · exact (measurable_observationLeafSpin T (labels a)).comp measurable_snd.snd
    · exact (measurable_fieldAlongOnScheduleV5 R hclock q hq (fun i => mark i j) (hm j) T
        (labels (path j))).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  let κ : Kernel I (Marked.RawSample m T) := ⟨_, Marked.scheduledRawLaw R hR q hq T⟩
  let _ : IsMarkovKernel κ := ⟨fun i => (rows m R hR).2.2.2.2.2.2.2 d (q i) T
    (schedule i).2.1 (schedule i).1 (schedule i).2.2⟩
  have hraw : Measurable (fun i => ∫ x, Z (i,read (i,x)) ∂κ i) :=
    (hZ.comp (measurable_fst.prodMk hread)).stronglyMeasurable.integral_kernel_prod_right'.measurable
  convert hraw using 1
  funext i
  change (∫ x, Z (i,x) ∂(κ i).map (fun x => read (i,x))) = _
  exact integral_map (hread.comp measurable_prodMk_left).aemeasurable
    (hZ.comp measurable_prodMk_left).aestronglyMeasurable

end SKUpper
