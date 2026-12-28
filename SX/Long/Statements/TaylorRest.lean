module
public import SX.Long.Statements.TaylorBasic
public import SitesListPrice

@[expose] public section

open Filter MeasureTheory Set QuantitativePaper SKUpper
open scoped Classical

namespace SKSharp.Long.Taylor
noncomputable section
open Heat Heat.CompactRow Heat.MarkedNames Heat.Sites Cavity UpperFlank

abbrev O := JointName 1
abbrev X := Name O
abbrev PTree := CompactTree X
abbrev a : O := (none,false)
abbrev b : O := (none,true)
abbrev seed (d : Row) (z : LongList) := (args d.D d.H z).2
abbrev oldTree (d : Row) (z : LongList) := jointTree (args d.D d.H z).1

def clip (d : Row) (z : LongList) (n : ℕ) : JointTest 1 n := fun w =>
  SKUpper.clip d.H (overlap n (w (some 0,false)) (w (some 0,true)) -
    expectedSelfOverlap d.D z.2) - clipMeanAt d.D d.H z.2

def Cut (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z →
    let F := clip d z d.m
    let G := clip d z (d.m+1)
    (∀ w, |F w| ≤ 2*d.H) ∧ (∀ w, |seed d z w| ≤ 2*d.H) ∧
    Casts d.D d.size G (seed d z) ∧ Invariant G ∧
    IgnoresMovingPair (D := d.D) (seed d z) a b ∧
    siteError d.Q d.D.profile.val F G (oldTree d z) ≤ t/(d.D.N:ℝ)

def markedLevel (T : PTree) (i : ℕ) := T.sharedLevel (mark i false) (mark i true)
def shared (T : PTree) (i : ℕ) := T.shareLeaf (mark i false) (mark i true)

def Fourth (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z → ∀ i : ℕ, ∀ T : PTree, T.orderedForks →
    T.labels = (active {i}).val → (∀ x ∈ T.forkNodes, x ∈ freeSupport d.D) →
    let f := fun w => |clip d z d.m w|
    let V := d.Q.powerMoment d.D.profile.val f {i} (singlePower i 4) T
    if shared T i then V = 0 else V ≤ t*d.H*(m d 4 (markedLevel T i) + 1/d.M)

def singles (d : Row) (z : LongList) :=
  ∑ i ∈ pool, singlePrice d.D d.Q (clip d z d.m) (oldTree d z) i 4

def SiteBound (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z →
    d.term 7 z = 0 ∧ |d.rem z| ≤ t*(singles d z + t/(d.D.N:ℝ))

def SingleBound (d : Row) (t : ℝ) : Prop :=
  ∀ z, Strict d z → singles d z ≤ t^4 * (d.H*basicMass d 4 z)

def CutStatement : Prop := Across fun d t => Base d → Cut d t
def FourthStatement : Prop :=
  NormalizeStatement → Across fun d t => Base d → Cut d t → Fourth d t
def SingleStatement : Prop :=
  Across fun d t => Base d → Moments d t → Cut d t → Fourth d t → SingleBound d t
def SiteStatement : Prop :=
  StrictExpansionStatement → JointGrowthStatement →
    Across fun d t => Base d → Cut d t → SiteBound d t

end
end SKSharp.Long.Taylor
