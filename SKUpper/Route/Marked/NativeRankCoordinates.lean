module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.Assemblies.VI.ReservedRankProductsV4

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

abbrev rankCount : Bool → ℕ
  | false => 0
  | true => 1

def rankCoordinate (used : Bool) : (Fin (rankCount used) → ℝ) → ℝ :=
  match used with
  | false => fun _ => 0
  | true => fun w => w 0

theorem rankCoordinate_preserving (D : Trial) (used : Bool) :
    MeasurePreserving (rankCoordinate used) (Measure.pi fun _ : Fin (rankCount used) => freeRanks D.s)
      (Route.rankSlotLaw D used) := by
  let _ := Marked.freeRanks_finite D
  cases used with
  | false =>
    refine ⟨measurable_const, ?_⟩
    change Measure.map (fun _ : Fin 0 → ℝ => (0 : ℝ))
      (Measure.pi fun _ : Fin 0 => freeRanks D.s) = Measure.dirac 0
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.map_dirac' measurable_const]
  | true =>
    change MeasurePreserving (fun w : Fin 1 → ℝ => w 0)
      (Measure.pi fun _ : Fin 1 => freeRanks D.s) (freeRanks D.s)
    exact measurePreserving_funUnique (freeRanks D.s) (Fin 1)

def rankPairCoordinates (used : Bool × Bool) :
    (Fin (rankCount used.1 + rankCount used.2) → ℝ) → ℝ × ℝ :=
  Prod.map (rankCoordinate used.1) (rankCoordinate used.2) ∘
    (reservedRankAppendV4 (rankCount used.1) (rankCount used.2)).symm

theorem rankPairCoordinates_preserving (D : Trial) (used : Bool × Bool) :
    MeasurePreserving (rankPairCoordinates used)
      (Measure.pi fun _ : Fin (rankCount used.1 + rankCount used.2) => freeRanks D.s)
      (Route.rankPairLaw D used) := by
  let _ := Marked.freeRanks_finite D
  exact ((rankCoordinate_preserving D used.1).prod (rankCoordinate_preserving D used.2)).comp
    ((reservedRankAppendV4_preserving D _ _).symm (reservedRankAppendV4 _ _))

theorem rankPairCoordinates_canonical {v k : ℕ} (s : Route.MoveSlot v k)
    (w : Fin (rankCount s.usage.1 + rankCount s.usage.2) → ℝ) :
    s.canonical (rankPairCoordinates s.usage w) = rankPairCoordinates s.usage w := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

end SKUpper.Marked.NativeSchedule
