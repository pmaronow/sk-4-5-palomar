module
public import SKUpper.Definitions.Geometry
public import SKUpper.Definitions.Local.V.SweepScales

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper

def sweepSpin (D : Trial) (z : Sample D) : EuclideanSpace ℝ (Fin D.N) :=
  (Real.sqrt (D.N : ℝ))⁻¹ •
    (WithLp.toLp 2 (fun i : Fin D.N => Paper.spinSign (z.2 i)))

def sweepMean (D : Trial) (q : Level) (z : Sample D) : EuclideanSpace ℝ (Fin D.N) :=
  (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1

def sweepEarlier (q : Level) (a : ℝ) : Level :=
  projIcc 0 1 zero_le_one ((q : ℝ) - a)

inductive SweepLagTerm
  | oldest
  | resolved (j : ℕ)

def sweepLagLength (D : Trial) (K : Constants D.β) (i : ℕ) (j : ℕ) : ℝ :=
  sweepLag K.lagFraction (bandValue D.s i) (bandScale D.N D.ρ) j

def sweepLastLag (D : Trial) (K : Constants D.β) (i : ℕ) : ℕ :=
  lastLagIndex K.lagFraction (bandValue D.s i) (bandScale D.N D.ρ) 2 (sweepLog D.N)

def sweepElapsedLength (D : Trial) (K : Constants D.β) (i : ℕ) : SweepLagTerm → ℝ
  | .oldest => 2 * sweepLagLength D K i 0
  | .resolved j => sweepLagLength D K i j

def sweepDirection (D : Trial) (K : Constants D.β) (i : ℕ) (term : SweepLagTerm)
    (q : Level) (z : Sample D) : EuclideanSpace ℝ (Fin D.N) :=
  let a := sweepElapsedLength D K i term
  match term with
  | .oldest => sweepMean D (sweepEarlier q a) z
  | .resolved _ => sweepMean D (sweepEarlier q a) z - sweepMean D (sweepEarlier q (2 * a)) z

def sweepUnit (D : Trial) (d : EuclideanSpace ℝ (Fin D.N)) :
    EuclideanSpace ℝ (Fin D.N) :=
  ‖d‖⁻¹ • d

def sweepRawDotSquare (D : Trial) (q : Level) (z : Sample D)
    (d : EuclideanSpace ℝ (Fin D.N)) : ℝ :=
  (∑ j : Fin D.N, d j * (sweepSpin D z j - sweepMean D q z j)) ^ 2

def sweepProjectedDotSquare (D : Trial) (q : Level) (z : Sample D)
    (d : EuclideanSpace ℝ (Fin D.N)) : ℝ :=
  (∑ j : Fin D.N, ∑ k : Fin D.N, d j * (spinCovariance D q z.1 j k) * d k) /
    (D.N : ℝ)

def sweepDotSquare (D : Trial) (projected : Bool) (q : Level) (z : Sample D)
    (d : EuclideanSpace ℝ (Fin D.N)) : ℝ :=
  if projected then sweepProjectedDotSquare D q z d else sweepRawDotSquare D q z d

def sweepDirectionalSquare (D : Trial) (K : Constants D.β) (i : ℕ) (term : SweepLagTerm)
    (projected : Bool) (q : Level) (z : Sample D) : ℝ :=
  clockMass D.N D.β D.ρ * sweepElapsedLength D K i term * (bandValue D.s i) ^ 2 *
    sweepDotSquare D projected q z (sweepUnit D (sweepDirection D K i term q z))

def sweepBadDirection (D : Trial) (K : Constants D.β) (i : ℕ) (term : SweepLagTerm)
    (projected : Bool) (b : ℝ) (π : Measure Level) (z : Sample D) : ℝ :=
  ∫ q, let J := sweepDirectionalSquare D K i term projected q z
       if b < J then ‖sweepDirection D K i term q z‖ ^ 2 * J /
         sweepElapsedLength D K i term else 0 ∂π

def sweepDividedDisplacement (D : Trial) (K : Constants D.β) (i j : ℕ)
    (π : Measure Level) (z : Sample D) : ℝ :=
  ∫ q, ‖sweepDirection D K i (.resolved j) q z‖ ^ 2 / sweepLagLength D K i j ∂π

def sweepUnresolvedSquare (D : Trial) (K : Constants D.β) (i : ℕ) (projected : Bool)
    (π : Measure Level) (z : Sample D) : ℝ :=
  let e := sweepLagLength D K i (sweepLastLag D K i)
  ∫ q, sweepDotSquare D projected q z (sweepMean D q z - sweepMean D (sweepEarlier q e) z) ∂π

def sweepPinSquare (D : Trial) (projected : Bool) (π : Measure Level) (z : Sample D) : ℝ :=
  ∫ q, sweepDotSquare D projected q z (sweepMean D q z) ∂π

def sweepSquaredDisplacement (D : Trial) (a b : Level) (z : Sample D) : ℝ :=
  ‖sweepMean D a z - sweepMean D b z‖ ^ 2

end SKUpper
