module
public import SKUpper.Marked.ReceivingV2
public import SKUpper.Marked.Receiver

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SKUpper.Marked
open QuantitativePaper

structure SourceMoves (D : Trial) (k : ℕ) where
  base : HistoryTree k
  firstSource : AddressedSource D base
  firstMove : WithinMove base.vertices k
  secondSource : AddressedSource D (firstMove.apply firstSource).after
  secondMove : WithinMove (firstMove.apply firstSource).after.vertices (firstMove.apply firstSource).arity

namespace SourceMoves
variable {D : Trial} {k : ℕ}

abbrev first (s : SourceMoves D k) := s.firstMove.apply s.firstSource
abbrev second (s : SourceMoves D k) := s.secondMove.apply s.secondSource

def coefficient (s : SourceMoves D k) : ℝ :=
  s.firstMove.coefficient D s.base.skeleton * s.secondMove.coefficient D s.first.after.skeleton

def choiceRanks {v : ℕ} : AddressChoice v → List ℝ
  | .inl _ => []
  | .inr (_,w) => [w]

def moveRanks {v k : ℕ} : WithinMove v k → List ℝ
  | .oldPair .. => []
  | .oldFresh _ b | .same b => choiceRanks b
  | .separate b c => choiceRanks b ++ choiceRanks c
  | .branch b w => choiceRanks b ++ [w]

def ranks (s : SourceMoves D k) := moveRanks s.firstMove ++ moveRanks s.secondMove
end SourceMoves

def chartMoves {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (iw : I × ℝ) : SourceMoves D k :=
  ⟨A.history iw.1, A.firstSource iw.1, A.firstMove iw.1 iw.2,
    A.secondSource iw.1 iw.2, A.secondMove iw.1 iw.2⟩

def sourceObservationLaw {D : Trial} {k m : ℕ} {Y B : Type} [MeasurableSpace B]
    (R : CascadeRow m) (s : Y → SourceMoves D k) {u l : ℕ}
    (draw : (y : Y) → Fin u → Fin (s y).second.arity) (path : Fin l → Fin u)
    (mark : Y → Fin l → Level) (test : Y → ObservedTreeSample m u l → B × ℝ × ℝ)
    (y : Y) : Measure (B × ℝ × ℝ) :=
  let G := (s y).second.after.original
  (observedTreeLaw R G (draw y ∘ path) (mark y)).map (fun z =>
    test y (z.1,z.2.1 ∘ draw y,z.2.2))

def sourcePayingHistory {D : Trial} {k m : ℕ} {Y B : Type} [MeasurableSpace Y] [MeasurableSpace B]
    (R : CascadeRow m) (s : Y → SourceMoves D k) (law : Measure Y) (outside : Y → ℝ)
    (exterior : Y → Level × Level) (slot : ℕ) {u l : ℕ}
    (draw : (y : Y) → Fin u → Fin (s y).second.arity) (path : Fin l → Fin u)
    (mark : Y → Fin l → Level) (test : Y → ObservedTreeSample m u l → B × ℝ × ℝ)
    (hm : Measurable (sourceObservationLaw R s draw path mark test)) : PayingHistory Y B where
  law := law
  coefficient y := outside y * (s y).coefficient
  exterior := exterior
  rank y := ((s y).ranks[slot]?).getD 0
  testLaw := sourceObservationLaw R s draw path mark test
  measurableTestLaw _ hs := (Measure.measurable_coe hs).comp hm

def CarriesSource {D : Trial} {I Y : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (s : Y → SourceMoves D k)
    (record : I × ℝ → Y) (slot : ℕ) : Prop :=
  ∀ iw ∈ A.orderPiece, chartMoves A iw = s (record iw) ∧
    (s (record iw)).ranks[slot]? = some iw.2

theorem no_old_old_paying_rank {D : Trial} {I Y : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) {s : Y → SourceMoves D k}
    {record : I × ℝ → Y} {slot : ℕ} (h : CarriesSource A s record slot)
    {iw : I × ℝ} (hi : iw ∈ A.orderPiece) :
    (chartMoves A iw).ranks ≠ [] := by
  rw [(h iw hi).1]
  intro e
  have he := (h iw hi).2
  rw [e] at he
  simp at he

def EvaluatedSelectorsV2 {I : Type} [MeasurableSpace I] (D : Trial) (payBand rankBand : ℕ)
    (μ : Measure I) (original : I → Level × Level) (π : Measure (Level × Level))
    (basePrice price V : ℝ) (k : I → ℝ → ℝ) (order : ReceivingOrder) (B : ChronologyChoice I)
    (tied : Bool) : Prop :=
  0 ≤ basePrice ∧ 0 ≤ price ∧ basePrice * V ≤ price ∧
  Measurable original ∧ μ.map original ≤ ENNReal.ofReal basePrice • π ∧
  Measurable (Function.uncurry k) ∧ (∀ i w, w ∉ Ioo 0 (1-D.s) → k i w = 0) ∧ RankVariationBound k V ∧
  (order = .forward → Measurable B.exteriorDeparture) ∧ (order = .reverse → Measurable B.rankDeparture) ∧
  (∀ d h, h ∈ rankCells d → Measurable (B.approx d h)) ∧ ∀ d j,
    let C := B.prefixLengthsV2
    let eval := if tied then diagonalMap ∘ original else original
    let sections := selectorSections D.s k d order C j
    let base := selectorSections D.s k d .unprojected C j
    (∀ h ∈ rankCells d, ∀ b < C.count d h j,
      (order = .forward → MeasurableSet {i | C.exterior d h j i = some b}) ∧
      (order = .reverse → MeasurableSet {w | C.rank d h j w = some b})) ∧
    (∀ f ∈ sections ++ base, Measurable f ∧ Integrable f μ) ∧
    (∀ fs ∈ [sections, base], let weights := fs.map (fun f => μ.withDensityᵥ f)
      let ν := ENNReal.ofReal price • (freeMeasure D).restrict (cdfBand D payBand)
      exteriorOccurrences original weights ≤ ENNReal.ofReal price • π ∧
      (exteriorOccurrences eval weights).map Prod.fst ≤ ν ∧ (exteriorOccurrences eval weights).map Prod.snd ≤ ν) ∧
    (order = .reverse → let J := (rankCells d).flatMap (fun h =>
      let signed : SignedMeasure I := μ.withDensityᵥ (rankContrast D.s k d h)
      (List.range (C.count d h j)).map (fun b =>
        (signed.totalVariation.prod (reverseSelectorRank D rankBand C d h j b)).map (original ∘ Prod.fst)))
      J.sum ≤ ENNReal.ofReal price • π)

def PairedExteriorDomainV2 (D : Trial) (π : Measure (Level × Level)) (strict tied : Level × Level → ℝ) :
    Prop :=
  IsFiniteMeasure π ∧ (∀ᵐ z ∂π, z.2 ≤ z.1 ∧ multiplierGap D z.2 ≠ 0 ∧
    (z.1 = z.2 → strict z = tied z)) ∧
  Integrable (fun z => (D.ρ / multiplierGap D z.2) * strict z) π ∧
  Integrable (fun z => (D.ρ / multiplierGap D z.2) * tied z) π

theorem PairedExteriorDomain.toV2 {D π strict tied} (h : PairedExteriorDomain D π strict tied) :
    PairedExteriorDomainV2 D π strict tied :=
  ⟨h.1, h.2.1.mono (fun _ hz => ⟨hz.1, hz.2.1.ne', hz.2.2⟩), h.2.2⟩

end SKUpper.Marked
