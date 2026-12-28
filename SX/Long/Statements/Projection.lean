module
public import SX.Long.Statements.Pin
public import SKUpper.Statements.II.DepartureProjectionV2

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.Long
noncomputable section

abbrev Flow (D : Trial) := Filtration Level (inferInstance : MeasurableSpace (Path.Point D))

def Usual (D : Trial) (F : Flow D) : Prop :=
  UsualProjectionFiltration (Path.law D) F ∧ ∀ q, F q = Path.past D q

def FiltrationStatement : Prop :=
  ∀ D : Trial, MomentTrial D → ∃ F, Usual D F

def atList (w : When) : LongList → Level := w.getD (fun _ => 1)

def SectionData (D : Trial) (χ : Measure LongList) (L : ℝ) (f : LongTest)
    (w : When) (P : Field D) : Prop :=
  Bounded D χ L P ∧ Measurable (atList w) ∧
    ∀ᵐ z ∂χ, P z =ᵐ[Path.law D] (Path.law D)[longCenteredTest D f z | Path.past D (atList w z)]

def SectionsStatement : Prop :=
  TestBoundsStatement → Local fun D _ _ χ L f =>
    ∀ F, Usual D F → ∀ w, Allowed w →
      (∃ P, LongVersion D χ f w P) ∧
        ∀ P, LongVersion D χ f w P → SectionData D χ L f w P

def pinRadius (D : Trial) (i : ℕ) (t : ℝ) (χ : Measure LongList) (L : ℝ) :=
  t^2 * Real.sqrt (rate D i χ L)

def MasksStatement : Prop :=
  RawStatement → Local fun D i t χ L f =>
    MaskedPinBound χ (Path.law D) (longCenteredTest D f) (pinRadius D i t χ L)

def Terminal (D : Trial) (Z : Path.Point D → ℝ) (B : ℝ) (V : Level → Path.Point D → ℝ) : Prop :=
  Measurable Z ∧ (∀ᵐ ω ∂Path.law D, |Z ω| ≤ B) ∧
  Integrable (fun ω => Z ω ^ 2) (Path.law D) ∧
  lpNorm Z 2 (Path.law D) ^ 2 = ∫ ω, Z ω ^ 2 ∂Path.law D ∧
  Measurable (Function.uncurry V) ∧ (∀ q ω, |V q ω| ≤ B) ∧
  ∀ q, V q =ᵐ[Path.law D] (Path.law D)[Z | Path.past D q]

def TerminalStatement : Prop :=
  ∀ (D : Trial), MomentTrial D → ∀ F, Usual D F →
    ∀ (χ : Measure LongList), IsFiniteMeasure χ → ∀ L : ℝ, 0 ≤ L →
    ∀ P, Bounded D χ L P → ∃ V, Terminal D (average χ P) (4*L*χ.real univ) V

def dual (D : Trial) (χ : Measure LongList) (f : LongTest)
    (w : When) (V : Level → Path.Point D → ℝ) (ω : Path.Point D) :=
  ∫ z, longCenteredTest D f z ω * V (atList w z) ω ∂χ

def DualityStatement : Prop :=
  Local fun D _ _ χ L f =>
    Bounded D χ L (longCenteredTest D f) →
    ∀ w P, SectionData D χ L f w P →
    ∀ V, Terminal D (average χ P) (4*L*χ.real univ) V →
      Integrable (dual D χ f w V) (Path.law D) ∧
      (∫ ω, average χ P ω ^ 2 ∂Path.law D) = ∫ ω, dual D χ f w V ω ∂Path.law D

def precision (D : Trial) : ℝ := ((2:ℝ)^depth D.N)⁻¹
def bill (D : Trial) (i : ℕ) (t : ℝ) (χ : Measure LongList) (L X : ℝ) (j : ℕ) :=
  ((Nat.log2 (j+1)+1:ℕ):ℝ) * pinRadius D i t χ L * X +
    precision D * (4*L) * (4*L*χ.real univ) * χ.real univ

def ChronologyStatement : Prop :=
  Local fun D i t χ L f =>
    ∀ F, Usual D F → Bounded D χ L (longCenteredTest D f) →
    (∀ z, ∀ᵐ ω ∂Path.law D, |longCenteredTest D f z ω| ≤ 4*L) →
    MaskedPinBound χ (Path.law D) (longCenteredTest D f) (pinRadius D i t χ L) →
    ∀ w, Measurable (atList w) →
    ∀ Z V, Terminal D Z (4*L*χ.real univ) V →
      ∃ G, DepartureGridOn (Path.law D) F Z (precision D) (4*L*χ.real univ) G ∧
        |∫ ω, dual D χ f w V ω ∂Path.law D| ≤
          bill D i t χ L (lpNorm Z 2 (Path.law D)) G.last

def PrecisionStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t → ∀ χ, ListLaw D i χ →
    ∀ L X : ℝ, 0 ≤ L → 0 ≤ X →
    ∀ j : ℕ, j+1 ≤ ⌈(precision D)⁻¹ ^ 2⌉₊ + 2 →
    X^2 ≤ bill D i t χ L X j → X^2 ≤ t^8 * rate D i χ L

def DualBoundStatement : Prop :=
  Local fun D i t χ L f => ∀ F, Usual D F →
    ∀ w P, SectionData D χ L f w P → Sq D (average χ P) (t^8 * rate D i χ L)

def ProjectionLeavesStatement : Prop :=
  FiltrationStatement ∧ SectionsStatement ∧ MasksStatement ∧ TerminalStatement ∧
    DualityStatement ∧ ChronologyStatement ∧ PrecisionStatement

end
end SKSharp.Long
