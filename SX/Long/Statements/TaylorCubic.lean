module
public import SX.Long.Statements.TaylorParity
public import HeatCombPanel
public import HeatCubicTrialFamily
public import HeatCubicPrescribedPanel
public import HeatSharedChild
public import PlacementSlotsOrder
public import PlacementCount
public import PlacementMultiplicity

@[expose] public section

open Filter MeasureTheory Set QuantitativePaper SKUpper
open scoped Classical

namespace SKSharp.Long.Taylor
noncomputable section
open Heat Heat.CompactRow Heat.MarkedNames Heat.Sites Heat.Placement Cavity UpperFlank

abbrev Stamps := List (X × Level)
abbrev W (d : Row) := CompactWeights.ofFree d.D.s (Law d)
abbrev forest (d : Row) (z : LongList) (l : Stamps) := routes 0 l (oldTree d z)
abbrev realized (r : Route X) (σ : Times) := r.tree.retimeClocks σ

def literal (d : Row) (z : LongList) (I : Labels) :=
  productResponse d.D d.ht.1 d.Q (seed d z) (pair a b) (oldTree d z) I

def panel (d : Row) (z : LongList) (I : Labels) (r : Route X) :=
  r.panel (W d) (endpointCubicTest d.D d.ht.1 d.Q id (seed d z) (pair a b) I)

def Template (d : Row) (z : LongList) (I : Labels) (l : Stamps) : Prop :=
  CombPanel a b z.1 0 (jointPast (args d.D d.H z).1.1) l I ∧ l.length = 6

def Panels (d : Row) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 →
    ∃ l : Stamps, Template d z I l ∧ (forest d z l).length ≤ 36^6 ∧
      literal d z I = ((forest d z l).map (fun r =>
        integrateSlots (Law d) (panel d z I r) r.freeSlots id)).sum ∧
      ∀ r ∈ forest d z l, Heat.Placement.Regular (panel d z I r)

structure Valid (z : LongList) (I : Labels) (r : Route X) (σ : Times) : Prop where
  old : σ 0 = 0 ∧ σ z.1 = z.1 ∧ σ z.2 = z.2 ∧ σ 1 = 1
  fresh : ∀ u ∈ r.freeSlots, σ u ≠ z.1 ∧ σ u ≠ z.2 ∧ σ u ∈ Ioo (0:Level) 1
  separate : ∀ u ∈ r.freeSlots, ∀ v ∈ r.freeSlots, u ≠ v → σ u ≠ σ v
  unique : ((realized r σ).windowForks univ).Nodup
  order : r.allowed σ → (realized r σ).orderedForks ∧ (realized r σ).forward 0
  size : (realized r σ).size ≤ 18
  labels : (realized r σ).labels = (active I).val
  split : ∀ i ∈ I, ¬shared (realized r σ) i →
    markedLevel (realized r σ) i = z.1 ∨ markedLevel (realized r σ) i = z.2 ∨
    ∃ u ∈ r.freeSlots, markedLevel (realized r σ) i = σ u

def Assignments (d : Row) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 → ∀ l, Template d z I l →
    ∀ r ∈ forest d z l, r.freeSlots.Nodup ∧ r.freeSlots.length ≤ 6 ∧
      SlotsAE (Law d) (Valid z I r) r.freeSlots id

def NewChild (T : PTree) (u : Level) : Prop :=
  ∃ (S : Heat.Spine X) (V U : PTree),
    T = S.plug (.fork u (.cons V (.cons U .nil))) ∧
    ∀ o : O, Sum.inl o ∉ U.labels

def Births (d : Row) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 → ∀ l, Template d z I l →
    ∀ r ∈ forest d z l, ∀ u ∈ r.freeSlots,
      (∃ k, Draw.join u k ∈ r.draws) ∨ NewChild r.tree u

def AllCross (T : PTree) (I : Labels) (u : Level) : Prop :=
  ∀ i ∈ I, ¬shared T i ∧ markedLevel T i = u

def OddBranch (T : PTree) (u : Level) (keep : X → Bool) : Prop :=
  ∃ (S : Heat.Spine X) (V U : PTree),
    T = S.plug (.fork u (.cons V (.cons U .nil))) ∧ oddOn keep U

def coeff (d : Row) (I : Labels) (r : Route X) (σ : Times) :=
  r.factor (W d) σ * scalarFactor d.Q d.D.profile.val (pair a b) I (realized r σ)

def Coefficient (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 → ∀ l, Template d z I l →
    ∀ r ∈ forest d z l, ∀ σ, Valid z I r σ → r.allowed σ →
      |coeff d I r σ| ≤ t ∧
      ∀ u ∈ r.freeSlots, AllCross (realized r σ) I (σ u) →
        |coeff d I r σ| ≤ t * gain d (σ u)

def Physical (d : Row) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 → ∀ T : PTree,
    T.orderedForks → T.labels = (active I).val →
    let F := productMoment d.D d.ht.1 (seed d z) I T
    ((∃ i ∈ I, shared T i) → F = 0) ∧
    |F| ≤ 2*d.H*(∏ i ∈ I, (m d 3 (markedLevel T i)) ^ (1/3:ℝ))

def weight (d : Row) (x : Level) :=
  1 + (d.M * m d 3 x)^(2/3:ℝ) + d.M * gain d x * m d 3 x

structure Weight (d : Row) (t : ℝ) : Prop where
  one : ∀ x, 1 ≤ weight d x
  meas : Measurable (weight d)
  int : Integrable (weight d) (Law d)
  price : (∫ x, weight d x ∂Law d) ≤ t

def Pointwise (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z → ∀ I : Labels, I.card = 3 → ∀ l, Template d z I l →
    ∀ r ∈ forest d z l, ∀ σ, Valid z I r σ →
      |panel d z I r σ| ≤ t*(d.H*basicMass d 3 z) *
        (r.freeSlots.map (fun u => weight d (σ u))).prod

def PanelsStatement : Prop :=
  ∀ d : Row, Base d → ∀ t : ℝ, Cut d t → Panels d

def AssignmentsStatement : Prop :=
  ∀ d : Row, Base d → Assignments d

def BirthsStatement : Prop :=
  ∀ d : Row, Births d

def OddBranchStatement : Prop :=
  ∀ (T : PTree) (I : Labels) (u : Level), T.orderedForks → T.labels = (active I).val →
    (T.windowForks univ).Nodup → NewChild T u → AllCross T I u →
    ∀ (o : Bool) (J : Labels), J ⊆ I → Odd J.card →
      ¬oddOn (siteMask a b o J) T ∧ OddBranch T u (siteMask a b o J)

def AncestorStatement : Prop :=
  ∀ (T : PTree) (u : Level) (keep : X → Bool), T.orderedForks →
    ¬oddOn keep T → OddBranch T u keep → OddPair T u keep

def Binary (T : PTree) (I : Labels) (u : Level) : Prop :=
  T.orderedForks → T.labels = (active I).val → (T.windowForks univ).Nodup →
    NewChild T u → AllCross T I u → OddBlocks T I u

def CoefficientStatement : Prop :=
  Across fun d t => Base d → Births d → (∀ T I u, Binary T I u) →
    OddCoefficient d (t^3) → Coefficient d (t^4)

def PhysicalStatement : Prop :=
  ∀ d : Row, Base d → ∀ t : ℝ, Cut d t → Physical d

def WeightStatement : Prop :=
  Across fun d t => Base d → Moments d t → Weight d (t^3)

def PointwiseStatement : Prop :=
  ∀ d : Row, ∀ t : ℝ, 20 ≤ t → Base d → Moments d t → Coefficient d (t^4) →
    Physical d → Weight d (t^3) → Pointwise d (t^5)

def SlotsStatement : Prop :=
  ∀ ν : Measure Level, IsFiniteMeasure ν → ∀ w : Level → ℝ, Integrable w ν →
    (∀ x, 0 ≤ w x) → ∀ F : Times → ℝ, Heat.Placement.Regular F →
    ∀ C : ℝ, 0 ≤ C → ∀ l : List Level, l.Nodup → ∀ σ,
    SlotsAE ν (fun τ => |F τ| ≤ C * (l.map (fun u => w (τ u))).prod) l σ →
    |integrateSlots ν F l σ| ≤ C * (∫ x, w x ∂ν)^l.length

def CubicStatement : Prop :=
  SlotsStatement → Across fun d t => Base d → Moments d t → Panels d → Assignments d →
    Weight d (t^3) → Pointwise d (t^5) →
    StrictBound d (d.term 6) (fun z => d.H*basicMass d 3 z) (t^24)

end
end SKSharp.Long.Taylor
