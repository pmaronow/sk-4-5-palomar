module
public import SKUpper.Definitions.Local.VI.ReservedSourcesV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

def reservedPieceIntegrandV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} (P : ReservedNativeCoverPieceV2 D π a rawError) : P.key.Labels → ℝ :=
  P.term.native.occupied.indicator (fun y =>
    P.term.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂P.term.native.paying.testLaw y))

def reservedReplacementPhaseV2 (D : Trial) (a : ℝ) (rawError tied : Bool)
    (z : Level × Level) : ℝ :=
  (if tied then 1 else -1) * responseWeight D z *
    withProtectedAppends D (if tied then z.2 else z.1) z.2
      (fun A => reservedReplacementWith D z.2 a A rawError)

structure ReservedPhaseExhaustionV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} (pieces : Fin n → ReservedNativeCoverPieceV2 D π a rawError) : Prop where
  finite : IsFiniteMeasure π
  integrable : ∀ j, Integrable (reservedPieceIntegrandV2 (pieces j))
    (π.prod (Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)))
  phase : ∀ᵐ z ∂π, ∀ tied : Bool,
    reservedReplacementPhaseV2 D a rawError tied z =
      ∑ j, if (pieces j).key.tied = tied then
        ∫ w, reservedPieceIntegrandV2 (pieces j) (z,w)
          ∂Measure.pi (fun _ : Fin (pieces j).key.rankCount => freeRanks D.s)
      else 0

private theorem freeRanks_finiteV2 (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem reservedPiece_price_as_sections {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} [IsFiniteMeasure π] (P : ReservedNativeCoverPieceV2 D π a rawError)
    (h : Integrable (reservedPieceIntegrandV2 P)
      (π.prod (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)))) :
    P.term.price = ∫ z, (∫ w, reservedPieceIntegrandV2 P (z,w)
      ∂Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)) ∂π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := freeRanks_finiteV2 _
  let μ := Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)
  have hLaw : P.term.native.paying.law = (π.prod μ).restrict P.term.native.occupied := by
    change (P.term.native.base.prod μ).restrict _ = _
    rw [P.term.base_eq]
  unfold ReservedNativePieceV2.price
  rw [hLaw]
  change (∫ y in P.term.native.occupied, _ ∂π.prod μ) = _
  rw [← integral_indicator P.term.native.occupiedMeasurable]
  exact integral_prod (reservedPieceIntegrandV2 P) h

theorem reservedReplacementIntegral_eq_nativePricesV2 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {rawError : Bool} {n : ℕ} {pieces : Fin n → ReservedNativeCoverPieceV2 D π a rawError}
    (h : ReservedPhaseExhaustionV2 pieces) :
    reservedReplacementIntegral D π a rawError = ∑ j, (pieces j).term.price := by
  let _ : IsFiniteMeasure π := h.finite
  let _ : IsFiniteMeasure (freeRanks D.s) := freeRanks_finiteV2 _
  let sections := fun (j : Fin n) z => ∫ w, reservedPieceIntegrandV2 (pieces j) (z,w)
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
