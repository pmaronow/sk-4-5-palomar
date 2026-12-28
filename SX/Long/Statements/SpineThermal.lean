module
public import SX.Long.Statements.SpineRoutes
public import ShortThermalPairing
public import EnergyRoughThermal
public import ULongLocalPrice

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long.Spine
noncomputable section
open Heat Heat.Sites UpperFlank

def tau (d : Row) (q : Level) := Real.sqrt (physicalThermalSquare d.D q)
def loss (d : Row) (b : Mode) (z : LongList) : ℝ :=
  32 * (if b then d.B * tau d z.2 +
    d.H * (tau d z.1 + Real.sqrt (actualConeAt d.D d.B z))
    else tau d z.2)
def scale (d : Row) (b : Mode) := if b then d.restScale else 1/d.M

def shifted (d : Row) (b : Mode) (z : LongList) (atOld : Bool)
    (ω : Sample d.D × Path.PairSpin d.D) : ℝ :=
  let u := centeredSelf d.D z.2 ω.1
  let w := centeredSelf d.D z.1 ω.1
  let f := centeredPairClipAt d.D d.H z.2 ω.2.1 ω.2.2
  let g := if atOld then projectedClipAt d.D d.H z.2 ω.1 * (if b then w else 1)
    else test d b z u w - (if b then 0 else clipMeanAt d.D d.H z.2)
  f * (if b then w else 1) - g

def Clip (d : Row) : Prop :=
  ∀ b z, Good d z → ∀ a,
    let f := shifted d b z a
    Integrable (fun u => f u ^ 2) (replicaLaw d.D z.2) ∧
    (∫ u, f u ^ 2 ∂replicaLaw d.D z.2) ≤ loss d b z ^ 2

def ClipStatement : Prop := ∀ d, Data d → Clip d

def Err (j : Stage) : Prop := j = .currentError ∨ j = .clipError

def weight (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r) (z : LongList)
    (y : Level) := scalar d b r (assign d b h r u z y)

def OldGate (d : Row) (t : ℝ) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, old r →
    ∀ z, Good d z → ∀ᵐ u ∂auxLaw d r, |weight d b h r u z z.2| ≤ t*d.v

def OldGateStatement : Prop := NormalizeStatement → Across fun d t => Data d → OldGate d t

def OldPair (d : Row) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, old r → ∀ j, Err j →
    ∀ z, Good d z → ∀ᵐ u ∂auxLaw d r,
      |slice d b h r u j z| ≤ |weight d b h r u z z.2| * tau d z.2 * loss d b z

def OldPairStatement : Prop :=
  NormalizeStatement → JointErrorsStatement → ∀ d, Data d → Clip d → OldPair d

def Track (d : Row) (e : ℝ) (c f : Level → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (path : Ω → Sample d.D) (U : Ω → ℝ),
    IsProbabilityMeasure μ ∧ MeasurePreserving path μ (physicalLaw d.D) ∧
    Measurable U ∧ Integrable (fun ω => U ω ^ 2) μ ∧
    (∫ ω, U ω ^ 2 ∂μ) ≤ e^2 ∧
    ∀ᵐ y ∂freeMeasure d.D,
      Integrable (fun ω => U ω * centeredSelf d.D y (path ω)) μ ∧
      |f y - c y * (∫ ω, U ω * centeredSelf d.D y (path ω) ∂μ)| ≤ |c y| * e * tau d y

def Tracks (d : Row) (j : Stage) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ¬old r →
    ∀ z, Good d z → ∀ᵐ u ∂auxLaw d r,
      Track d (loss d b z) (weight d b h r u z) (integrand d b h r u j z)

def CurrentTrackStatement : Prop :=
  NormalizeStatement → JointErrorsStatement → ∀ d, Data d → Tracks d .currentError

def ClipTrackStatement : Prop :=
  NormalizeStatement → JointErrorsStatement → ∀ d, Data d → Clip d → Tracks d .clipError

def Energy (d : Row) (t : ℝ) : Prop :=
  Integrable (tau d) (freeMeasure d.D) ∧
  (∫ y, tau d y ∂freeMeasure d.D) ≤ t / Real.sqrt d.M ∧
  ∀ c : Level → ℝ, Measurable c → (∀ᵐ y ∂freeMeasure d.D, |c y| ≤ t) →
    let f := fun ω => ∫ y, c y * centeredSelf d.D y ω ∂freeMeasure d.D
    Integrable (fun ω => f ω ^ 2) (physicalLaw d.D) ∧
      (∫ ω, f ω ^ 2 ∂physicalLaw d.D) ≤ t^4 / d.M

def EnergyStatement : Prop := NormalizeStatement → Across fun d t => Data d → Energy d t

def TrackPriceStatement : Prop :=
  ∀ d t, Data d → 16 ≤ t → Energy d t → ∀ e, 0 ≤ e → ∀ c f,
    Measurable c → (∀ᵐ y ∂freeMeasure d.D, |c y| ≤ t) →
    Integrable f (freeMeasure d.D) → Track d e c f →
    |∫ y, f y ∂freeMeasure d.D| ≤ 2*t^2*e/Real.sqrt d.M

def Band (d : Row) (t : ℝ) : Prop :=
  (panels.length : ℝ) ≤ t ∧ 16 ≤ t ∧ d.R*d.L^d.R ≤ t ∧
  ∀ s,
    let μ := law d s
    let cone := actualConeAt d.D d.B
    Integrable cone μ ∧ (∫ z, cone z ∂μ) ≤ actualCone d.D d.B d.π ∧
    ∀ g ∈ ({Prod.fst, Prod.snd} : Set (LongList → Level)),
      Integrable (fun z => tau d (g z) ^ 2) μ ∧
      (∫ z, tau d (g z) ^ 2 ∂μ) ≤ t^2/(d.M*d.v)

def BandStatement : Prop := NormalizeStatement → Across fun d t => Data d → Band d t

def LossPrice (d : Row) (t : ℝ) : Prop :=
  ∀ s b,
    let f := fun z => (d.v*tau d z.2 + 1/Real.sqrt d.M) * loss d b z
    Paid (law d s) f (t^5 * scale d b) ∧
      (if b then d.B else 1) / d.M ≤ t * scale d b

def LossPriceStatement : Prop := ∀ d t, Data d → Band d t → LossPrice d t

end
end SKSharp.Long.Spine
