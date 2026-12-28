module
public import SKUpper.Definitions.Response

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open QuantitativePaper
namespace SKUpper

abbrev ColumnFuture (D : Trial) :=
  VectorBrownianSample (D.N + 1) × Configuration (D.N + 1)

def columnProbeSpin (D : Trial) (σ : Configuration (D.N + 1)) : ℝ :=
  Paper.spinSign (σ ⟨D.N, Nat.lt_succ_self _⟩)

def columnOldSpins (D : Trial) (σ : Configuration (D.N + 1)) : Configuration D.N :=
  fun i => σ i.castSucc

def columnFutureLaw (D : Trial) (θ : Fin D.N → ℝ) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) : Measure (ColumnFuture D) :=
  let R := columnRow D θ
  (freshEdge R g q 1 x).bind fun w =>
    (rowGibbs R g (edgeField R q x w 1)).map (fun σ => (w, σ))

def columnFutureReference (D : Trial) : Measure (ColumnFuture D) :=
  (vectorBrownianMeasure (D.N + 1)).prod Measure.count

def columnFutureLogLikelihood (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (q : Level) (x : Fin (D.N + 1) → ℝ)
    (y : ColumnFuture D) : ℝ :=
  let R := columnRow D θ
  rowEnergy R g (edgeField R q x y.1 1) y.2 -
    cdf D q * rowPotential R g q x -
    ∫ z in Ioo q (1 : Level), rowPotential R g z (edgeField R q x y.1 z) ∂freeMeasure D

def columnProtectedTest (D : Trial) (q : Level) (y : ColumnFuture D × ColumnFuture D) : ℝ :=
  centeredPairClip D q (columnOldSpins D y.1.2) (columnOldSpins D y.2.2)

def columnProtectedConditional (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (q : Level) (x : Fin (D.N + 1) → ℝ) : ℝ :=
  let P := columnFutureLaw D θ g q x
  ∫ y, columnProtectedTest D q y ∂P.prod P

def columnStemLaw (D : Trial) (θ : Fin D.N → ℝ) (p : Level) :
    Measure (Couplings (D.N + 1) × VectorBrownianSample (D.N + 1)) :=
  let R := columnRow D θ
  (rowRoot R).bind fun g => (freshEdge R g 0 p 0).map (fun w => (g, w))

def columnStemCovariance (D : Trial) (p q : Level) (θ κ : Fin D.N → ℝ) : ℝ :=
  let R := columnRow D θ
  let P := columnStemLaw D θ p
  let f := fun gw : Couplings (D.N + 1) × VectorBrownianSample (D.N + 1) =>
    (∫ y, columnProbeSpin D y.2 ∂columnFutureLaw D θ gw.1 p (edgeField R 0 0 gw.2 p)) ^ 2
  let H := fun gw : Couplings (D.N + 1) × VectorBrownianSample (D.N + 1) =>
    columnProtectedConditional D κ gw.1 q (edgeField R 0 0 gw.2 q)
  (∫ gw, f gw * H gw ∂P) - (∫ gw, f gw ∂P) * ∫ gw, H gw ∂P

def columnDirection {n : ℕ} (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j => if j = i then t else 0

def fullColumnTrace (D : Trial) (Z : (Fin D.N → ℝ) → ℝ) : ℝ :=
  (((D.N : ℝ) - 1) / (D.N : ℝ)) * (incidentVariance D / (2 * (D.N : ℝ))) *
    ∑ i : Fin D.N, deriv (deriv (fun t : ℝ => Z (columnDirection i t))) 0

def columnCommonPart (D : Trial) (p q : Level) : ℝ :=
  fullColumnTrace D (fun θ => columnStemCovariance D p q θ 0) -
    responseFactor D * imageMultiplier D (varianceMap D p) * clippedCovariance D p q

def columnPrivatePart (D : Trial) (p q : Level) : ℝ :=
  fullColumnTrace D (fun θ => columnStemCovariance D p q θ θ) -
    fullColumnTrace D (fun θ => columnStemCovariance D p q θ 0)

def columnHeatRow (D : Trial) (ζ : Level) : CascadeRow (D.N + 1) :=
  let R := columnRow D 0
  { R with
    bondVar := fun e => if e.val.2.val = D.N then
      (ζ : ℝ) * incidentVariance D / (D.N : ℝ) else R.bondVar e
    clock := fun i q => if i.val = D.N then R.clock i q -
      (ζ : ℝ) * incidentVariance D * extendedMean D q else R.clock i q }

def columnHeatCovariance (D : Trial) (p q : Level) (ζ : Level) : ℝ :=
  let P := rawLaw (columnHeatRow D ζ) (protectedSchedule p q) protectedTree
  let spins := FourPapersCommon.FiniteTerminalGenealogy.spins
    (E := VectorBrownianSample (D.N + 1)) (S := Configuration (D.N + 1)) protectedTree
  let f := fun gw : ColumnSample D =>
    columnProbeSpin D (spins gw.2).1.1 * columnProbeSpin D (spins gw.2).1.2
  let H := fun gw : ColumnSample D =>
    centeredPairClip D q (columnOldSpins D (spins gw.2).2.1) (columnOldSpins D (spins gw.2).2.2)
  (∫ gw, f gw * H gw ∂P) - (∫ gw, f gw ∂P) * ∫ gw, H gw ∂P

def columnFeatureProfile (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (t : ℝ) : ℝ :=
  rowPotential (columnRow D (columnDirection i t)) g q x

def columnChildScore (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (y : ColumnFuture D) : ℝ :=
  let R := columnRow D 0
  columnProbeSpin D y.2 * Paper.spinSign (columnOldSpins D y.2 i) -
    cdf D q * deriv (columnFeatureProfile D i g q x) 0 -
    ∫ z in Ioo q (1 : Level),
      deriv (columnFeatureProfile D i g z (edgeField R q x y.1 z)) 0 ∂freeMeasure D

def columnChildLogHessian (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (y : ColumnFuture D) : ℝ :=
  let R := columnRow D 0
  0 - cdf D q * deriv (deriv (columnFeatureProfile D i g q x)) 0 -
    (∫ z in Ioo q (1 : Level),
      deriv (deriv (columnFeatureProfile D i g z (edgeField R q x y.1 z))) 0 ∂freeMeasure D)

def columnChildPairScore (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (y : ColumnFuture D × ColumnFuture D) : ℝ :=
  columnChildScore D i g q x y.1 + columnChildScore D i g q x y.2

def columnChildPairRelativeHessian (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (y : ColumnFuture D × ColumnFuture D) : ℝ :=
  (columnChildPairScore D i g q x y) ^ 2 +
    columnChildLogHessian D i g q x y.1 + columnChildLogHessian D i g q x y.2

abbrev ColumnStemSample (D : Trial) := Couplings (D.N + 1) × VectorBrownianSample (D.N + 1)

def columnStemLogDensity (D : Trial) (p : Level) (θ : Fin D.N → ℝ)
    (gw : ColumnStemSample D) : ℝ :=
  let R := columnRow D θ
  D.s * rowPotential R gw.1 0 0 - Real.log (rootNormalizer R) +
    (if p = 0 then 0 else
      (D.profile.val : Measure Level).real (Iio p) *
        rowPotential R gw.1 p (edgeField R 0 0 gw.2 p) -
      cdf D 0 * rowPotential R gw.1 0 0 -
      ∫ z in Ioo 0 p, rowPotential R gw.1 z (edgeField R 0 0 gw.2 z) ∂freeMeasure D)

def columnActiveConditional (D : Trial) (p : Level) (θ : Fin D.N → ℝ)
    (gw : ColumnStemSample D) : ℝ :=
  let x := edgeField (columnRow D θ) 0 0 gw.2 p
  (∫ y, columnProbeSpin D y.2 ∂columnFutureLaw D θ gw.1 p x) ^ 2

end SKUpper
