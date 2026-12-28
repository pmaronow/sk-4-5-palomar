module
public import SKUpper.Assemblies.VI.ReservedClassReadoutV5
public import SKUpper.Marked.ScheduledRecords
public import SKUpper.Definitions.Local.III.ScalarCumulant

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def reservedScalarMomentOnScheduleV5 (D : Trial) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (q : ℕ → Level) (pair : Fin 3 → SpinAddress T × SpinAddress T) (B : Finset (Fin 3)) : ℝ :=
  ∫ z : Marked.RawSample 1 T, ∏ b ∈ B,
    Paper.spinSign (spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (pair b).1 z.2 0) *
      Paper.spinSign (spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (pair b).2 z.2 0)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ q) T

def reservedScalarCumulantOnScheduleV5 (D : Trial) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (q : ℕ → Level) (pair : Fin 3 → SpinAddress T × SpinAddress T) : ℝ :=
  let m := reservedScalarMomentOnScheduleV5 D T q pair
  scalarThirdCumulant (m {0}) (m {1}) (m {2}) (m {0,1}) (m {0,2}) (m {1,2}) (m {0,1,2})

theorem scalarSourceCumulant_eq_scheduleV5 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) :
    scalarSourceCumulant D X left right =
      reservedScalarCumulantOnScheduleV5 D X.history.original.tree X.history.original.level
        (fun i => let ab := X.pair left right i
          (X.history.original.labels ab.1, X.history.original.labels ab.2)) :=
  rfl

theorem measurable_reservedScalarCumulantOnScheduleV5 {I : Type} [MeasurableSpace I]
    (D : Trial) (hRow : AdmissibleRow (responseScalarRow D)) (hVar : Measurable (varianceMap D))
    {d : ℕ} (T : FiniteTerminalGenealogy d) (q : I → ℕ → Level)
    (hq : ∀ j, Measurable (fun i => q i j))
    (pair : Fin 3 → SpinAddress T × SpinAddress T) :
    Measurable (fun i => reservedScalarCumulantOnScheduleV5 D T (q i) pair) := by
  have sign (a : SpinAddress T) :
      Measurable (fun z : Marked.RawSample 1 T =>
        Paper.spinSign (spinAt (E := VectorBrownianSample 1) (S := Configuration 1) a z.2 0)) :=
    (measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      ((measurable_observationLeafSpin T a).comp measurable_snd)
  have moment (B : Finset (Fin 3)) :
      Measurable (fun i => reservedScalarMomentOnScheduleV5 D T (q i) pair B) :=
    Marked.scheduledRecordIntegral (responseScalarRow D) hRow (fun i => varianceMap D ∘ q i)
      (fun j => hVar.comp (hq j)) T
      (Finset.measurable_prod B (fun b _ => (sign (pair b).1).mul (sign (pair b).2)))
  exact ((((moment {0,1,2}).sub ((moment {0}).mul (moment {1,2}))).sub
      ((moment {1}).mul (moment {0,2}))).sub ((moment {2}).mul (moment {0,1}))).add
    ((((moment {0}).const_mul 2).mul (moment {1})).mul (moment {2}))

end SKUpper
