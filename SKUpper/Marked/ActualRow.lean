module
public import SKUpper.Marked.Leaves
public import SKUpper.Marked.Potential
public import SKUpper.Marked.TwoAppends

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SKUpper.Marked
open QuantitativePaper

theorem protectedSchedule_antitone_iff (p q : Level) :
    Antitone (protectedSchedule p q) ↔ q ≤ p := by
  constructor
  · intro h
    exact h (show 1 ≤ 2 by decide)
  · intro h
    apply antitone_nat_of_succ_le
    intro i
    match i with
    | 0 => exact p.2.2
    | 1 => exact h
    | 2 => exact q.2.1
    | i+3 => exact le_rfl

theorem protectedSchedule_max (p q : Level) : Antitone (protectedSchedule (max q p) q) :=
  (protectedSchedule_antitone_iff _ _).2 (le_max_left _ _)

theorem actualRecordAppends {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (ζ : SourceParameters) (p q : Level) (hp : q ≤ p)
    (s : RecordAppends ((D.N-1)+2) protectedTree A B)
    (hR : AdmissibleRow (twoProbeRow D ζ))
    (hr : Integrable (fun g => Real.exp (D.s * rowPotential (twoProbeRow D ζ) g 0 0))
      (couplingLaw ((D.N-1)+2))) (he : PositiveEdgeStatement) :
    let R := twoProbeRow D ζ
    let Q := protectedSchedule p q
    let e := rowScheduleKernel R Q
    IsProbabilityMeasure (rowRoot R) ∧
    IsProbabilityMeasure (rawLaw R Q s.second.after) ∧
    (rawLaw R Q s.first.after).map s.first.read = rawLaw R Q protectedTree ⊗ₘ s.first.kernel R Q e ∧
    (rawLaw R Q s.second.after).map s.read = s.staged R Q e := by
  intro R Q e
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hU := measurable_rowPotential R hc
  have hM := rowScheduleKernel_markov R Q hc hU (freshEdge_normalization_closed he hR)
    ((protectedSchedule_antitone_iff p q).2 hp)
  have hA := rowScheduleKernel_apply R Q hc hU
  letI := rowRoot_probability R hr
  refine ⟨inferInstance, ?_, s.law R Q e hM hA⟩
  letI := rowRecordKernel_markov R Q e hM s.second.after
  letI : IsMarkovKernel (rowRootRecordKernel R Q e s.second.after) := by
    unfold rowRootRecordKernel
    infer_instance
  rw [rawLaw_eq_compProd R Q e hM hA]
  infer_instance

end SKUpper.Marked
