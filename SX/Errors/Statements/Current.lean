module
public import SX.Errors.Statements.Run
public import SX.Errors.Statements.Scalar
public import SitesPrices
public import SidesGrowth

@[expose] public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.CompactRow Heat.Placement
open Heat.CompactTree Cavity Scalar

structure ErrRow where
  D : Trial
  beta : 1 < D.β
  m : ℕ
  hm : 0 < m
  hN : D.N = m+1
  ht : D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock D
  mass : VarianceClockMassTransport D
  j : ℕ
  x : JointTimes j
  hx : x ∈ jointDomain D j (· < ·)
  G : JointTest j D.N
  ignore : IgnoresMovingPair (D := D) G (none,false) (none,true)

namespace ErrRow
variable (r : ErrRow)
abbrev X := Name (JointName r.j)
def p := r.x.2
def a : JointName r.j := (none,false)
def b : JointName r.j := (none,true)
def u : r.X := .inl r.a
def v : r.X := .inl r.b
def S := comb (jointPast r.x.1)
def Q := ofTrial r.D r.hm r.ht r.hc
def side : Finset (JointName r.j) := (Finset.univ.erase r.a).erase r.b
def P : CompactForest r.X := .cons (twig r.u) (.cons (twig r.v) .nil)
def tree := jointTree r.x
def obs := pair r.a r.b
def I := twicePrefixPredictor r.D r.ht.1 r.p r.S r.G
def V := twicePrefixThermal r.D r.ht.1 r.p r.S r.G
def g := errGain r.D r.p

structure Frame : Prop where
  hp : r.p ∈ Ioo (0:Level) 1
  hS : r.S.ordered 0
  hSide : r.S.sideOrdered
  hClock : r.S.excludesClock r.p
  hCut : r.S.cut 0 ≤ r.p
  ho : r.tree.orderedForks
  names : r.tree.labels = (active (O := JointName r.j) ∅).val
  hG : ∀ f g, (∀ o ∈ r.side, f o = g o) → r.G f = r.G g
  hR : ∀ o ∈ r.side, Sum.inl o ∈ r.S.labels
  atom : freeMeasure r.D {r.p} = 0
  weights : ErrWeightData r.D r.p

def tags (i l : ℕ) : List r.X := marks i ++ marks l
def gate (i l : ℕ) (U : CompactTree r.X) :=
  clockGateProduct (hardClockGate r.p) [pairClockGate i true,pairClockGate l true] U
def coeff (i l : ℕ) := scalarFactor r.Q r.D.profile.val r.obs {i,l}
def moment (i l : ℕ) := productMoment r.D r.ht.1 r.G {i,l}
def response (i l : ℕ) :=
  combGateResponse r.D r.ht.1 r.Q r.a r.b r.G r.tree r.p i l true true
def scalarRun (i l : ℕ) := twiceScalarRun r.D r.Q r.p r.tree r.obs i l
def localTest (i l : ℕ) (U : CompactTree r.X) :=
  r.gate i l U * (r.coeff i l (r.S.plug U) * (r.moment i l (r.S.plug U) - r.I))

structure Output (i l : ℕ) (U : CompactForest r.X) : Prop where
  protectedRoot : ErrProtected r.p r.u r.v U
  size : U.size ≤ 10
  labels : forestLabels U = (↑(r.tags i l) : Multiset r.X) + forestLabels r.P

structure Active (i l : ℕ) (U : CompactForest r.X) : Prop where
  ordered : (r.S.plug (.fork r.p U)).orderedForks
  names : (r.S.plug (.fork r.p U)).labels = (active (O := JointName r.j) {i,l}).val
  members : ∀ k ∈ ({i,l} : Labels), ∀ b, mark k b ∈ forestLabels U
  first : separatedAtFork (mark i false) (mark i true) U
  second : separatedAtFork (mark l false) (mark l true) U
  leaf : ∀ k ∈ ({i,l} : Labels),
    ¬(r.S.plug (.fork r.p U)).shareLeaf (mark k false) (mark k true)
  clock : ∀ k ∈ ({i,l} : Labels),
    (r.S.plug (.fork r.p U)).sharedLevel (mark k false) (mark k true) = r.p

def maskA := keepPair r.u r.v
def maskI (i : ℕ) : r.X → Bool := keepPair (mark i false) (mark i true)
def connected (i l : ℕ) :=
  scalarThreeConnected (Real.sqrt (scalarSpeed r.D)) (imageProfile r.D)
    r.maskA (r.maskI i) (r.maskI l)

def binary (i l : ℕ) (Y Z : CompactTree r.X) : Prop :=
  Y.size ≤ 11 ∧ Z.size ≤ 11 ∧
  errOddBoth Y Z r.maskA ∧ errOddBoth Y Z (r.maskI i) ∧ errOddBoth Y Z (r.maskI l) ∧
  errOddBoth Y Z (errTripleMask r.maskA (r.maskI i) (r.maskI l))

end ErrRow

def errCurrentCap (β : ℝ) := 512 + 6*errOddCap β 11
def errCurrentCost (β : ℝ) := β^4/8 * (512^4 * errCurrentCap β)

def ErrClocksStatement : Prop :=
  ∀ r : ErrRow, r.p ∈ Ioo (0:Level) 1 ∧ r.S.ordered 0 ∧ r.S.sideOrdered ∧
    r.S.excludesClock r.p ∧ r.S.cut 0 ≤ r.p ∧ r.tree.orderedForks

def ErrNamesStatement : Prop :=
  ∀ r : ErrRow, r.tree.labels = (active (O := JointName r.j) ∅).val ∧
    (∀ f g, (∀ o ∈ r.side, f o = g o) → r.G f = r.G g) ∧
    ∀ o ∈ r.side, Sum.inl o ∈ r.S.labels

def ErrFrameStatement : Prop := ∀ r : ErrRow, r.Frame

def ErrSubtractStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l →
    r.response i l - r.I*r.scalarRun i l =
      r.tree.run (errWeights r.D) 0 (r.tags i l) (fun U =>
        r.gate i l U * (r.coeff i l U * (r.moment i l U - r.I)))

def ErrLocalizeStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l →
    r.response i l - r.I*r.scalarRun i l =
      (.fork r.p r.P : CompactTree r.X).run (errWeights r.D) r.p (r.tags i l)
        (r.localTest i l)

def ErrActiveStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.gate i l (.fork r.p U) ≠ 0 → r.Active i l U

def ErrPhysicalStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.Active i l U → |r.moment i l (r.S.plug (.fork r.p U)) - r.I| ≤ r.V

def ErrSpineEraseStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.Active i l U →
    r.coeff i l (r.S.plug (.fork r.p U)) =
      r.connected i l ((.fork r.p U : CompactTree r.X).retimeClocks (varianceMap r.D))

def ErrBinaryStatement : Prop :=
  ∀ r : ErrRow, ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.Active i l U → U.length = 2 →
    ∃ Y Z, (.fork r.p U : CompactTree r.X).retimeClocks (varianceMap r.D) =
      fork₂ (varianceMap r.D r.p) Y Z ∧ r.binary i l Y Z

def ErrBinaryPriceStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.Active i l U → U.length = 2 →
    |r.coeff i l (r.S.plug (.fork r.p U))| ≤
      6 * (errOddCap (Real.sqrt (scalarSpeed r.D)) 11 * (varianceMap r.D r.p : ℝ))

def ErrSpeedCapStatement : Prop :=
  ∀ β d : ℝ, 1 < β → d ∈ Icc (β^2/2) (β^2) →
    0 ≤ errOddCap (Real.sqrt d) 11 ∧ errOddCap (Real.sqrt d) 11 ≤ errOddCap β 11

def ErrCoefficientStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    r.Active i l U →
    |r.coeff i l (r.S.plug (.fork r.p U))| ≤ errCurrentCap r.D.β * errWeight r.D r.p U.length

def ErrPayoffStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l → ∀ U : CompactForest r.X, r.Output i l U →
    |r.localTest i l (.fork r.p U)| ≤ errCurrentCap r.D.β * r.V * errWeight r.D r.p U.length

def ErrGateStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l →
    |r.response i l - r.I*r.scalarRun i l| ≤ 512^4 * (errCurrentCap r.D.β * r.V) * r.g

end
end SKSharp
