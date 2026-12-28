module
public import SX.Errors.Interface
public import SitesPrices
public import SidesGrowth

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

open Heat Heat.Sites Heat.SKRow.Schedule Sides

def ErrGrowthTestStatement : Prop := JointGrowthStatement

def errGrowthPrefactor (k : ℕ) : ℝ := ((k : ℝ)+2)*2^((k+2)^2)

def errGrowthPartitionBase (β : ℝ) (k : ℕ) : ℝ :=
  Real.exp (β^2 * (4*((k : ℝ)+3))^2)

def errGrowthExpansionPower (β : ℝ) (k : ℕ) : ℕ :=
  (⌈errGrowthPrefactor k⌉₊ + ⌈errGrowthPartitionBase β k⌉₊) + (4*(k+2))*(2*k)

def errGrowthMarks (β : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ)^((k+1)^2) * ((1+(k : ℝ)) * (1+2*β^2)^k)

def errGrowthSizeCap (k j : ℕ) : ℕ := (3+4*k)*(j+1)

def errGrowthStep (β : ℝ) (k j : ℕ) : ℝ :=
  (3 * (errGrowthSizeCap k j : ℝ)^2)^(2*k) * errGrowthMarks β k

def errGrowthStepPower (β : ℝ) (k : ℕ) : ℕ :=
  (3+(3+4*k)*2)*(2*k) + ⌈errGrowthMarks β k⌉₊

def errGrowthSitePower (β : ℝ) (k : ℕ) : ℕ :=
  1 + (0 + (⌈(k : ℝ)+1⌉₊ + errGrowthStepPower β k))

def ErrGrowthCountStatement : Prop :=
  ∀ (j : ℕ) (x : JointTimes j),
    (jointTree x).leafCount = 2*(j+1) ∧ (jointTree x).size = 3*j+3

def ErrGrowthPartitionStatement : Prop :=
  ∀ β d : ℝ, d ≤ β^2 → ∀ k j : ℕ,
    Small j ⌈errGrowthPartitionBase β k⌉₊ (partitionLoss d (2*(j+1)+2*(k+1)))

def ErrGrowthRetentionStatement : Prop :=
  ∀ k j : ℕ, Small j (4*(k+2)*(2*k)) (retention k (2*(j+1)))

def ErrGrowthMarkStatement : Prop :=
  ∀ (m : ℕ) (Q : CompactRow m) (k i : ℕ), i ≤ k → ∀ E : ℝ, 0 ≤ E →
    (2 : ℝ)^((i+1)^2) * (markedLoss Q i * E) ∈ Icc 0 (errGrowthMarks Q.beta k * E)

def ErrGrowthEnvelopeStatement : Prop :=
  ∀ K F Z : ℝ, K ∈ Icc (0 : ℝ) 3 → F ∈ Icc 0 Z →
    ∀ h w H U : ℕ, 1 ≤ U → h ≤ H → w+2*h ≤ U →
      compactRunEnvelope K F h w ≤ (3*(U : ℝ)^2)^H * Z

def ErrGrowthSumStatement : Prop :=
  ∀ (m : ℕ) (Q : CompactRow m) (ν : Measure ClockLevel) (k z : ℕ) (F E : ℝ),
    0 ≤ F → 0 ≤ E → (∀ i : ℕ, i ≤ k → siteAllowance Q ν i z E ≤ F * E) →
    siteBudget Q ν k z E ≤ (1 + ((k : ℝ)+1)*F) * E

def ErrGrowthExpansionStatement : Prop :=
  ∀ β d : ℝ, d ≤ β^2 → ∀ k j : ℕ,
    Small j (errGrowthExpansionPower β k) (expansionFactor d k (2*(j+1)))

def ErrGrowthAllowanceStatement : Prop :=
  ∀ (m : ℕ) (Q : CompactRow m) (ν : Measure ClockLevel), Q.floor + ν.real univ = 1 →
    ∀ k j i : ℕ, i ≤ k → ∀ E : ℝ, 0 ≤ E →
      siteAllowance Q ν i (3*j+3) E ≤ errGrowthStep Q.beta k j * E

def ErrGrowthPowerStatement : Prop :=
  ∀ (j a : ℕ) (x : ℝ), Small j a x → ∀ n : ℕ, Small j (a*n) (x^n)

def ErrGrowthStepStatement : Prop :=
  ∀ (β : ℝ) (k j : ℕ), Small j (errGrowthStepPower β k) (errGrowthStep β k j)

def ErrGrowthSiteStatement : Prop :=
  ∀ (m : ℕ) (Q : CompactRow m) (ν : Measure ClockLevel), Q.floor + ν.real univ = 1 →
    ∀ k j : ℕ, ∀ E : ℝ, 0 ≤ E →
      siteBudget Q ν k (3*j+3) E ≤ price j (errGrowthSitePower Q.beta k) * E

def ErrGrowthRowStatement : Prop :=
  ∀ (β : ℝ) (k : ℕ), ∃ C : ℕ,
    ∀ (m : ℕ) (Q : CompactRow m) (ν : Measure ClockLevel), Q.beta = β →
    Q.floor + ν.real univ = 1 → ∀ j : ℕ,
      expansionFactor Q.scalarRate k (2*(j+1)) ≤ price j C ∧
      ∀ E : ℝ, 0 ≤ E → siteBudget Q ν k (3*j+3) E ≤ price j C * E

def ErrGrowthOffsetStatement : Prop :=
  ∀ C j m : ℕ, j ≤ m+2 → price j C ≤ price m (9*C)

end
end SKSharp
