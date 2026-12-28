module
public import SX.Long.Statements.SpineFresh

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long
noncomputable section
namespace Spine

def ErrorPrice (d : Row) (t : ℝ) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ∀ j, Err j → ∀ s,
    Paid (law d s) (piece d b h r j) (t^8 * scale d b)

def ErrorPriceStatement : Prop :=
  TrackPriceStatement → ∀ d t, Data d → Band d t → Regular d → LossPrice d t →
    OldGate d t → OldPair d → Windows d t → Energy d t →
    Tracks d .currentError → Tracks d .clipError → ErrorPrice d t

def WholePrice (d : Row) (t : ℝ) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ s,
    Paid (law d s) (total d b h .actual) (t^10 * scale d b)

def AddStatement : Prop :=
  ∀ d t, Data d → Band d t → Regular d → LossPrice d t →
    (∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ z, Good d z →
      (panels.map fun r => if old r then piece d b h r .reduced z else 0).sum = 0) →
    ErrorPrice d t → ReducedPrice d t → WholePrice d t

def IntegrateStatement : Prop :=
  ∀ d t, Data d → Band d t → Regular d → WholePrice d t →
    (∀ z, Good d z →
      Integrable (fun h => total d false h .actual z) unitLaw ∧
      d.linear z = -width d z * ∫ h, total d false h .actual z ∂unitLaw) →
    Paid d.π d.linear (t^11*d.linScale)

def SubtractStatement : Prop :=
  ∀ d t, Data d → Band d t → WholePrice d t →
    (∀ z, Good d z → d.term 4 z = total d true 0 .actual z) →
    Paid d.π d.mixed (t^11*d.restScale)

def ThermalLeavesStatement : Prop :=
  ClipStatement ∧ OldGateStatement ∧ OldPairStatement ∧ CurrentTrackStatement ∧
  ClipTrackStatement ∧ EnergyStatement ∧ TrackPriceStatement ∧ BandStatement ∧
  LossPriceStatement ∧ ErrorPriceStatement

def FreshLeavesStatement : Prop :=
  LipschitzTestStatement ∧ TimePriceStatement ∧ WindowStatement ∧ WeightedStatement ∧
    OnPathStatement ∧ OffPathStatement ∧ ReducedPriceStatement

def SharedLeavesStatement : Prop :=
  LawStatement ∧ ProductStatement ∧ CarrierStatement ∧ RegularStatement ∧
    StrictDeletionStatement ∧ DeletionStatement ∧
    ThermalLeavesStatement ∧ FreshLeavesStatement ∧ AddStatement

def PanelStatement : Prop :=
  Inputs (Across fun d t => Data d ∧ Carrier d ∧ Regular d ∧ Band d t ∧ WholePrice d t)

end Spine

def SpineMovementLeavesStatement : Prop :=
  Spine.SharedLeavesStatement ∧ Spine.MotionStatement ∧ Spine.IntegrateStatement

def SpineMixedLeavesStatement : Prop :=
  Spine.SharedLeavesStatement ∧ Spine.OrdersStatement ∧ Spine.TieStatement ∧
    Spine.SubtractStatement

end
end SKSharp.Long
