module
public import SX.Long.Statements.Projection
public import UShortPhysicalTriangle

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.Long
noncomputable section
open UpperFlank

def Available (D : Trial) (i : ℕ) (t : ℝ) : Prop :=
  ∀ χ, ListLaw D i χ → ∀ L f, Test L f → ∀ w, Allowed w →
    ∃ P, LongVersion D χ f w P ∧ Sq D (average χ P) (t^8 * rate D i χ L)

abbrev Axis (D : Trial) := ℝ → Path.Point D → ℝ
def ranked (D : Trial) (b : Bool) : Axis D :=
  fun r => longFreshObservation D b (freeQuantile D r)

def Pieces {X : Type} [MeasurableSpace X] {ι : Type} (S : ι → Set X) :=
  (∀ j, MeasurableSet (S j)) ∧ Pairwise (fun i j => Disjoint (S i) (S j))

def Squares {X : Type} [MeasurableSpace X] (D : Trial) (μ : Measure X)
    (A : X → Path.Point D → ℝ) (a : ℝ) :=
  ∀ (ι : Type) [Fintype ι] (S : ι → Set X), Pieces S →
    (∀ j, Integrable (fun ω => (∫ x in S j, A x ω ∂μ)^2) (Path.law D)) ∧
    (∑ j, ∫ ω, (∫ x in S j, A x ω ∂μ)^2 ∂Path.law D) ≤ a

def FreshAxisStatement : Prop :=
  ∀ (D : Trial), MomentTrial D → ∀ b,
    Measurable (Function.uncurry (longFreshObservation D b)) ∧
    (∀ y ω, |longFreshObservation D b y ω| ≤ 4) ∧
    Measurable (Function.uncurry (ranked D b)) ∧ (∀ y ω, |ranked D b y ω| ≤ 4)

def PhysicalScoreSquaresStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t →
    Squares D (freeMeasure D) (Thermal.planted D) (16*t / mass D)

def ResidualSquaresStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t →
    Squares D (freeMeasure D) (Thermal.longitudinalResidual D) (t^4 / mass D)

def PrefixSquaresStatement : Prop :=
  PhysicalScoreSquaresStatement → ResidualSquaresStatement →
    ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t → ∀ b,
      Squares D (freeMeasure D) (longFreshObservation D b) (t^6 / mass D)

def Ranks (D : Trial) : Prop :=
  cdf D 0 = D.s ∧ ContinuousOn (cdf D) (Icc (0:ℝ) 1) ∧
  (freeMeasure D).map (fullFreeRank D) = freeRanks D.s ∧
  (∀ᵐ q ∂freeMeasure D, freeQuantile D (fullFreeRank D q) = q) ∧
  (∀ q, fullFreeRank D q ∈ Icc (0:ℝ) 1)

def RankStatement : Prop :=
  ∀ (D : Trial), (∀ q, freeMeasure D {q} = 0) → Ranks D

def RankSquaresStatement : Prop :=
  FreshAxisStatement → ∀ (D : Trial), MomentTrial D → Ranks D → ∀ b a,
    Squares D (freeMeasure D) (longFreshObservation D b) a →
    Squares D (freeRanks D.s) (ranked D b) a

def VersionPriceStatement : Prop :=
  Local fun D i t χ L f => Available D i t → ∀ w, Allowed w →
    ∀ P, LongVersion D χ f w P → Sq D (average χ P) (t^8 * rate D i χ L)

def SignsStatement : Prop :=
  Local fun D i _ χ L f => ∀ w, Allowed w → ∀ P, LongVersion D χ f w P →
    ∀ (s : LongList → ℝ), Measurable s → (∀ z, |s z| ≤ 1) →
    ∀ E, MeasurableSet E →
      let g : LongTest := fun z x y => s z * f z x y
      let U : Field D := fun z ω => s z * P z ω
      ListLaw D i (χ.restrict E) ∧ Test L g ∧ LongVersion D (χ.restrict E) g w U

def ListSquaresStatement : Prop :=
  Local fun D i t χ L f => Available D i t → ∀ w, Allowed w →
    ∀ P, LongVersion D χ f w P →
    ∀ (s : LongList → ℝ), Measurable s → (∀ z, |s z| ≤ 1) →
      Squares D χ (fun z ω => s z * P z ω) (t^8 * L^2 / mass D)

def Hfun (D : Trial) (P : Field D) (b : Bool) (z : LongList) (y : Level) :=
  ∫ ω, P z ω * longFreshObservation D b y ω ∂Path.law D

def interval (D : Trial) (P : Field D) (b : Bool) (l u : LongList → Level) (z : LongList) :=
  ∫ y in Icc (l z) (u z), Hfun D P b z y ∂freeMeasure D

def Prefix (D : Trial) (χ : Measure LongList) (U : Field D) (b : Bool) (x : LongList → ℝ) :=
  ∫ p in cutPrefix 1 (fun _ => 0) x, cutCovKernel (Path.law D) U (ranked D b) p
    ∂χ.prod (freeRanks D.s)

def GoodField (D : Trial) (χ : Measure LongList) (t L : ℝ) (U : Field D) :=
  Measurable (Function.uncurry U) ∧ (∀ z ω, |U z ω| ≤ 4*L) ∧
    Squares D χ U (t^8 * L^2 / mass D)

def PricedVersion (D : Trial) (χ : Measure LongList) (L : ℝ) (f : LongTest)
    (w : When) (P : Field D) :=
  LongVersion D χ f w P ∧ (∀ z ω, |P z ω| ≤ 4*L)

def ClampStatement : Prop :=
  Local fun D _ _ χ L f => ∀ w, Allowed w → ∀ P, LongVersion D χ f w P →
    Bounded D χ L P →
    ∃ U, PricedVersion D χ L f w U ∧
      ∀ b, ∀ᵐ z ∂χ, ∀ y, Hfun D P b z y = Hfun D U b z y

def VerticalStatement : Prop :=
  FreshAxisStatement → Local fun D _ _ χ L f => ∀ w P, PricedVersion D χ L f w P →
    ∀ b l u, Measurable l → Measurable u →
    Measurable (interval D P b l u) ∧
    Integrable (Function.uncurry (Hfun D P b)) (χ.prod (freeMeasure D)) ∧
    Integrable (interval D P b l u) χ

def signAt (D : Trial) (P : Field D) (b : Bool) (l u : LongList → Level) (z : LongList) : ℝ :=
  if l z ≤ u z then (if 0 ≤ interval D P b l u z then 1 else -1) else 0

def RankIdentityStatement : Prop :=
  FreshAxisStatement → Local fun D _ _ χ L f => Ranks D → ∀ w P, PricedVersion D χ L f w P →
    ∀ b l u, Measurable l → Measurable u →
    Measurable (interval D P b l u) → Integrable (interval D P b l u) χ →
    let s := signAt D P b l u
    let U : Field D := fun z ω => s z * P z ω
    Measurable s ∧ (∀ z, |s z| ≤ 1) ∧
    (∫ z, |interval D P b l u z| ∂χ) =
      Prefix D χ U b (fullFreeRank D ∘ u) - Prefix D χ U b (fullFreeRank D ∘ l)

def PrefixData (D : Trial) (χ : Measure LongList) (U : Field D) (b : Bool)
    (x : LongList → ℝ) (t L : ℝ) :=
  let F := cutCovKernel (Path.law D) U (ranked D b)
  let μ := χ.prod (freeRanks D.s)
  let N := cellIndex 1 0 + 1
  let z : LongList → ℝ := fun _ => 0
  Integrable F μ ∧
    (∀ n : Fin (depth D.N), (∑ a : Fin N × Fin (2^n.val),
      |∫ p in cutRect 1 z x (⟨n,a⟩ : CutAddress (depth D.N) N), F p ∂μ|) ≤
        t^7 * L / mass D) ∧
    |∫ p in cutLast 1 z x (depth D.N), F p ∂μ| ≤ 16*L / mass D

def StaircaseStatement : Prop :=
  FreshAxisStatement → ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t →
    ∀ χ, ListLaw D i χ → ∀ L : ℝ, 0 ≤ L → ∀ U, GoodField D χ t L U → ∀ b,
    Squares D (freeRanks D.s) (ranked D b) (t^6 / mass D) →
    ∀ x : LongList → ℝ, Measurable x → (∀ z, x z ∈ Icc (0:ℝ) 1) →
      PrefixData D χ U b x t L

def PrefixStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t →
    ∀ χ, ListLaw D i χ → ∀ L : ℝ, 0 ≤ L → ∀ U, GoodField D χ t L U → ∀ b,
    ∀ x : LongList → ℝ, Measurable x → (∀ z, x z ∈ Icc (0:ℝ) 1) →
      |Prefix D χ U b x| ≤ (t^8+16)*L/mass D

def IntervalData (D : Trial) (χ : Measure LongList) (t L : ℝ) (P : Field D)
    (b : Bool) (l u : LongList → Level) :=
  Integrable (Function.uncurry (Hfun D P b)) (χ.prod (freeMeasure D)) ∧
    Integrable (interval D P b l u) χ ∧
    (∫ z, |interval D P b l u z| ∂χ) ≤ t^10*L/mass D

def ClampedStatement : Prop :=
  Local fun D i t χ L f => Available D i t → ∀ w, Allowed w →
    ∀ P, PricedVersion D χ L f w P →
    ∀ b l u, Measurable l → Measurable u → IntervalData D χ t L P b l u

def UnclampStatement : Prop :=
  ∀ (D : Trial) (χ : Measure LongList), IsFiniteMeasure χ →
    ∀ t L P U b l u, (∀ᵐ z ∂χ, ∀ y, Hfun D P b z y = Hfun D U b z y) →
      IntervalData D χ t L U b l u → IntervalData D χ t L P b l u

def FreshStatement : Prop :=
  Local fun D i t χ L f => Available D i t → ∀ w, Allowed w →
    ∀ P, LongVersion D χ f w P →
    ∀ b l u, Measurable l → Measurable u → IntervalData D χ t L P b l u

def FreshLeavesStatement : Prop :=
  FreshAxisStatement ∧ PhysicalScoreSquaresStatement ∧ ResidualSquaresStatement ∧
    PrefixSquaresStatement ∧ RankStatement ∧ RankSquaresStatement ∧ VersionPriceStatement ∧
    SignsStatement ∧ ClampStatement ∧ VerticalStatement ∧ RankIdentityStatement ∧
    StaircaseStatement ∧ UnclampStatement

end
end SKSharp.Long
