module
public import SX.Joint.SharpJoint
public import SX.Errors.Interface
public import SX.Lower.Interface
public import SX.Long.Path
public import SX.EarlyLong.Interface
public import SX.EarlyShort.Interface
public import SX.Mid.Interface

@[expose] public section

namespace SKSharp

def EarlyStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ far : ℝ, 1 ≤ far → EarlyHighNearVariance β far

def ExactOrderStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ)^(-(4/5 : ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n : ℝ)^(-(4/5 : ℝ))

theorem early_of_packages (long : EarlyLongStatement) (short : EarlyShortSelectedStatement) :
    EarlyStatement := by
  intro β hβ far hf
  let K : SKUpper.Constants β := {
    tiltLimit := β/4
    scalarCost := 1
    cutoff := 1
    far := far
    rootFactor := 1
    reserveFraction := 1
    guardFraction := 1
    lagFraction := 1
    middleFraction := 1
    defectFactor := 1
    regularFactor := 1
    tiltRange := ⟨by positivity,le_rfl⟩
    positive := ⟨by norm_num,by norm_num,zero_lt_one.trans_le hf,
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  }
  exact UpperFlank.early_high_near_of_response_rows hβ K (long β hβ K)
    (earlyShortSummableOfSelected short hβ K)

theorem exactOrder_of_packages (l : LowerCavityStatement)
    (el : EarlyLongStatement) (es : EarlyShortSelectedStatement) (mid : MidStatement) :
    ExactOrderStatement :=
  fun β hβ => exactOrder_of_joint β hβ (l β hβ) (early_of_packages el es β hβ) (mid β hβ)

def ExpandTransferStatement : Prop := NormalizeStatement → ExpandStatement

def MoveTransferStatement : Prop := NormalizeStatement → ExpandStatement → MoveStatement

def ErrorsTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement

def LowerTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement → LowerSplitRowsStatement

def LongProjectionTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement → LongProjectionStatement

def LongFreshTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongProjectionStatement → LongFreshStatement

def LongCostTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongProjectionStatement → LongFreshStatement → LongPricesStatement

def LongTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongFreshStatement ∧ LongPricesStatement

theorem longTransfer_of_parts (p : LongProjectionTransferStatement) (f : LongFreshTransferStatement)
    (g : LongCostTransferStatement) : LongTransferStatement := by
  intro n x v e
  have proj := p n x v e
  have fresh := f n x v e proj
  exact ⟨fresh, g n x v e proj fresh⟩

def ShortTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement → ShortResponseStatement

def EarlyLongTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongFreshStatement → EarlyLongPreparationStatement

theorem exactOrder_of_transfers
    (n : NormalizeStatement) (x : ExpandTransferStatement) (v : MoveTransferStatement)
    (e : ErrorsTransferStatement) (l : LowerTransferStatement) (g : LongTransferStatement)
    (s : ShortTransferStatement) (el : EarlyLongTransferStatement)
    (es : ShortGeometryStatement) (mid : MidPreparationStatement) : ExactOrderStatement := by
  have expand := x n
  have move := v n expand
  have price := e n expand move
  obtain ⟨fresh, rows⟩ := g n expand move price
  have long := long_of_prices rows
  exact exactOrder_of_packages (lowerCavity_of_splitRows (l n expand move price))
    (earlyLong_of_rows long (el n expand move price fresh))
    (earlyShortSelectedOfPrices (s n expand move price) es)
    (mid_of_geometry long mid)

end SKSharp
