module
public import SKUpper.Definitions.Local.VI.ReservedPairedSourceV3
public import SKUpper.Definitions.Local.VI.ReservedPhaseExhaustionV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

def reservedPairedPieceIntegrandV3 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior} (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) : P.key.Labels → ℝ :=
  P.term.native.occupied.indicator (fun y =>
    P.term.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂P.term.native.paying.testLaw y))

def reservedPairedReplacementPhaseV3 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError tied : Bool)
    (z : Level × Level) : ℝ :=
  if h : z ∈ exterior then
    (if tied then 1 else -1) * responseWeight D z *
      reservedReplacementWith D z.2 a (paired.appends tied ⟨z,h⟩) rawError
  else 0

structure ReservedPairedPhaseExhaustionV3 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired) : Prop where
  finite : IsFiniteMeasure π
  integrable : ∀ j, Integrable (reservedPairedPieceIntegrandV3 (pieces j))
    (π.prod (Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)))
  phaseAgreement : ∀ᵐ z ∂π,
    reservedReplacementPhaseV2 D a rawError true z + reservedReplacementPhaseV2 D a rawError false z =
      reservedPairedReplacementPhaseV3 paired a rawError true z +
        reservedPairedReplacementPhaseV3 paired a rawError false z
  phase : ∀ᵐ z ∂π, ∀ tied : Bool,
    reservedPairedReplacementPhaseV3 paired a rawError tied z =
      ∑ j, if (pieces j).key.tied = tied then
        ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w)
          ∂Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)
      else 0

private theorem freeRanks_finiteV2 (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem reservedPiece_price_as_sections {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} [IsFiniteMeasure π] {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired)
    (h : Integrable (reservedPairedPieceIntegrandV3 P)
      (π.prod (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)))) :
    P.term.price = ∫ z, (∫ w, reservedPairedPieceIntegrandV3 P (z,w)
      ∂Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)) ∂π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := freeRanks_finiteV2 _
  let μ := Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)
  have hLaw : P.term.native.paying.law = (π.prod μ).restrict P.term.native.occupied := by
    change (P.term.native.base.prod μ).restrict _ = _
    rw [P.term.base_eq]
  unfold ReservedPairedNativePieceV3.price
  rw [hLaw]
  change (∫ y in P.term.native.occupied, _ ∂π.prod μ) = _
  rw [← integral_indicator P.term.native.occupiedMeasurable]
  exact integral_prod (reservedPairedPieceIntegrandV3 P) h

theorem reservedReplacementIntegral_eq_pairedPricesV3 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (h : ReservedPairedPhaseExhaustionV3 pieces) :
    reservedReplacementIntegral D π a rawError = ∑ j, (pieces j).term.price := by
  let _ : IsFiniteMeasure π := h.finite
  let _ : IsFiniteMeasure (freeRanks D.s) := freeRanks_finiteV2 _
  let sections := fun (j : Fin n) z => ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w)
    ∂Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)
  calc
    _ = ∫ z, (reservedReplacementPhaseV2 D a rawError true z +
        reservedReplacementPhaseV2 D a rawError false z) ∂π := by
      unfold reservedReplacementIntegral pairedExterior
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [reservedReplacementPhaseV2, Bool.false_eq_true, ite_true,
        ite_false, one_mul, neg_one_mul, responseWeight]
      ring
    _ = ∫ z, (reservedPairedReplacementPhaseV3 paired a rawError true z +
        reservedPairedReplacementPhaseV3 paired a rawError false z) ∂π :=
      integral_congr_ae h.phaseAgreement
    _ = ∫ z, ∑ j, sections j z ∂π := by
      apply integral_congr_ae
      filter_upwards [h.phase] with z hz
      rw [hz true, hz false, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases (pieces j).key.tied <;> simp [sections]
    _ = ∑ j, ∫ z, sections j z ∂π :=
      integral_finsetSum _ (fun j _ => (h.integrable j).integral_prod_left)
    _ = _ := Finset.sum_congr rfl fun j _ => (reservedPiece_price_as_sections _ (h.integrable j)).symm

end SKUpper
