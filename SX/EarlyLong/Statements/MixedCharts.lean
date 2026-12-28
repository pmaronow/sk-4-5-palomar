module
public import SX.EarlyLong.Statements.Path
public import HeatTrimSelected
public import HeatFarNormal
public import EnergyMixedRead
public import PlacementInnerPrice
public import ShortMixedStampedRun

@[expose] public section
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.EL
noncomputable section
open Heat Heat.Spine Heat.CompactShape Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity

abbrev MName := Name (JointName 0)
abbrev mLeft : JointName 0 := (none,false)
abbrev mRight : JointName 0 := (none,true)

structure MixRoute where
  i : ℕ
  j : ℕ
  diff : i ≠ j
  pivot : Level
  slots : List (MName × Level)
  template : CombPanel mLeft mRight pivot 0 [] slots {i,j}
  path : Placement.Route MName
  valid : path ∈ routes 0 slots (historyTree mLeft mRight pivot [])
  birth : Level
  fresh : path.pairSlot (mark i false) (mark i true) birth
  current : path.pairSlot (mark j false) (mark j true) pivot
  different : birth ≠ pivot

namespace MixRoute
variable (r : MixRoute)

def selected : Finset MName :=
  {mark r.i false, mark r.i true, mark r.j false, mark r.j true}

def assign (σ : Times) (p : Level) : Times :=
  patchTimes {0,r.pivot,1} σ (Function.update id r.pivot p)
def tree (σ : Times) (p : Level) := r.path.tree.retimeClocks (r.assign σ p)
def cell (σ : Times) (p : Level) : Prop :=
  p ∈ physicalInterior ∧ StrictAt 0 (r.tree σ p)
def phys (s : Site) (σ : Times) (p : Level) : ℝ :=
  endpointProductMoment s.D s.time.1 id (fun _ => 1) {r.i,r.j} (r.tree σ p)
def coeff (s : Site) (σ : Times) (p : Level) : ℝ :=
  if r.cell σ p then r.path.multiplier (.ofFree s.D.s (freeMeasure s.D)) (r.assign σ p) *
    scalarFactor s.Q s.D.profile.val (pair mLeft mRight) {r.i,r.j} (r.tree σ p)
  else 0
def panel (s : Site) (p : Level) (σ : Times) : ℝ := r.coeff s σ p * r.phys s σ p
def value (s : Site) (p : Level) : ℝ :=
  integrateSlots (freeMeasure s.D) (r.panel s p) r.path.freeSlots id
def slice (s : Site) (σ : Times) (p z : Level) : ℝ :=
  r.coeff s (Function.update σ r.birth z) p

structure Valid : Prop where
  names : r.path.tree.labels = (active {r.i,r.j}).val
  nodup : r.path.freeSlots.Nodup
  mem : r.birth ∈ r.path.freeSlots
  slot : ∀ (σ : Times) (p : Level), r.assign σ p r.birth = σ r.birth
  stamp : ∀ (σ : Times) (p : Level), r.assign σ p r.pivot = p
  top : ∀ (σ : Times) (p : Level), r.assign σ p 1 = 1

end MixRoute

def arm (s : Site) (p : Level) (ω : Path.Point s.D) : ℝ :=
  centeredSelf s.D p ω + Thermal.longitudinalResidual s.D p ω

def project (s : Site) (u : Option Level) (f : Path.Point s.D → ℝ) :=
  match u with
  | none => f
  | some y => (Path.law s.D)[f | Path.past s.D y]

def armProduct (s : Site) (u : Option Level) (p z : Level) : ℝ :=
  ∫ ω, project s u (arm s p) ω * arm s z ω ∂Path.law s.D

structure Four where
  a : MName
  b : MName
  x : MName
  y : MName
  distinct : FourDistinct a b x y

namespace Four
variable (f : Four)
def labels : Finset MName := {f.x,f.y,f.a,f.b}
def Names (r : MixRoute) : Prop :=
  (∃ b : Bool, f.a = mark r.j b ∧ f.b = mark r.j (!b)) ∧
  (∃ b : Bool, f.x = mark r.i b ∧ f.y = mark r.i (!b))
def pay (s : Site) (p z : Level) (T : CompactTree MName) : ℝ :=
  namedTrialEndpoint s.D s.time.1 f.labels (fun v =>
    (overlap s.D.N (readAssignment v f.a) (readAssignment v f.b) - expectedSelfOverlap s.D p) *
    (overlap s.D.N (readAssignment v f.x) (readAssignment v f.y) - expectedSelfOverlap s.D z)) T
def pivot (p z : Level) : CompactTree MName :=
  (pivotPairSlots p z f.b f.y).plug (.leaf (f.a ::ₘ {f.x}))
def branch (p z u : Level) : CompactTree MName :=
  (pairBranchSlots p u z f.a f.b f.y).plug (CompactTree.twig f.x)
def leaves (p z u : Level) : CompactTree MName :=
  (leafPairSlots p u z f.a f.b f.y).plug (CompactTree.twig f.x)
end Four

def Trimmed (r : MixRoute) (T : CompactTree MName) : Prop :=
  T.Reduced ∧ T.labels.Nodup ∧
  (∃ f : Four, f.Names r ∧ T.labels = f.labels.val ∧
    PureCompanion T f.x f.y r.birth ∧ ¬T.shareLeaf f.a f.b ∧
    T.sharedLevel f.a f.b = r.pivot) ∧
  ∀ (σ : Times) (p : Level), r.cell σ p →
    (T.retimeClocks (r.assign σ p)).orderedForks ∧
    ∀ f : Four, f.Names r →
      (r.tree σ p).trimKeep (fun x => x ∈ f.labels) = some (T.retimeClocks (r.assign σ p))

def Chart (T : CompactTree MName) (f : Four) (p z : Level) (u : Option Level) : Prop :=
  (u = none ∧ Rearranged T (f.pivot p z)) ∨
    ∃ t, u = some t ∧
      ((t ≤ p ∧ Rearranged T (f.branch p z t)) ∨
       (p ≤ t ∧ Rearranged T (f.leaves p z t)))

structure SymbolicTrim (V T : CompactTree MName) (M : Finset MName) : Prop where
  trim : V.trimKeep (fun x => x ∈ M) = some T
  reduced : T.Reduced
  labels : T.labels = M.val
  pairs : ∀ x ∈ M, ∀ y ∈ M, (V.shareLeaf x y ↔ T.shareLeaf x y) ∧
    V.sharedLevel x y = T.sharedLevel x y

def MixedSymbolicStatement : Prop :=
  ∀ (V : CompactTree MName), V.labels.Nodup →
    ∀ M : Finset MName, M.Nonempty → (∀ x ∈ M, x ∈ V.labels) →
      ∃ T, SymbolicTrim V T M

def MixedSelectStatement : Prop :=
  ∀ (r : MixRoute) (T : CompactTree MName), r.Valid →
    SymbolicTrim r.path.tree T r.selected → Trimmed r T

def MixedTrimStatement : Prop :=
  ∀ r : MixRoute, r.Valid → ∃ T, Trimmed r T

def MixedRolesStatement : Prop :=
  ∀ (r : MixRoute) (T : CompactTree MName), r.Valid → Trimmed r T →
    ∃ u : Option Level, ∀ (σ : Times) (p : Level), r.cell σ p →
      ∃ f : Four, f.Names r ∧
        Chart (T.retimeClocks (r.assign σ p)) f p (σ r.birth) (u.map (r.assign σ p))

def MixedPruneStatement : Prop :=
  ∀ (s : Site) (r : MixRoute) (T : CompactTree MName), r.Valid → Trimmed r T →
    ∀ (σ : Times) (p : Level), r.cell σ p → ∀ f : Four, f.Names r →
    ∀ V, Rearranged (T.retimeClocks (r.assign σ p)) V →
      r.phys s σ p = f.pay s p (σ r.birth) V

def MixedPivotStatement : Prop :=
  ∀ (s : Site) (f : Four) (p z : Level),
    f.pay s p z (f.pivot p z) = armProduct s none p z

def MixedBranchStatement : Prop :=
  ∀ (s : Site) (f : Four) (p z t : Level), t ≤ p →
    f.pay s p z (f.branch p z t) = armProduct s (some t) p z

def MixedLeavesStatement : Prop :=
  ∀ (s : Site) (f : Four) (p z t : Level), p ≤ t →
    f.pay s p z (f.leaves p z t) = armProduct s (some t) p z

def MixedPhysicalStatement : Prop :=
  ∀ (s : Site) (r : MixRoute), r.Valid → ∃ u : Option Level,
    ∀ (σ : Times) (p : Level), r.cell σ p →
      r.phys s σ p = armProduct s (u.map (r.assign σ p)) p (σ r.birth)

end
end SKSharp.EL
