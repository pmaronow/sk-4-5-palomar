module
public import SKUpper.Definitions.ReceiverBinding
public import SKUpper.Marked.ChronologyV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal
namespace SKUpper

def ChronologyChoice.zeroOrigin {I : Type} (B : ChronologyChoice I) : ChronologyChoice I :=
  B.prefixLengthsV2

def prefixValueIncrement (f : ℕ → ℝ) (j b : ℕ) : ℝ :=
  let a := b * 2^(j+1)
  f (a + 2^j - 1) - (if a = 0 then 0 else f (a-1))

def prefixChronologyIncrement {I Γ : Type} [MeasurableSpace Γ] (P : Measure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (depth : Option ℕ)
    (h j b : ℕ) (Z : Γ → ℝ) (x : Γ) : ℝ :=
  prefixValueIncrement (fun l => P[Z | past (B.level depth h l)] x) j b

def PrefixChronologyContract {I Γ : Type} [MeasurableSpace Γ] (P : ProbabilityMeasure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (ε : ℝ)
    (Z : Option ℕ → ℕ → Γ → ℝ) : Prop :=
  0 ≤ ε ∧ Monotone past ∧ (∀ q, past q ≤ ‹MeasurableSpace Γ›) ∧
  ∀ depth h, h ∈ rankCells depth →
    let Y := Z depth h
    Integrable Y (P : Measure Γ) ∧ (∃ C : ℝ, ∀ x, |Y x| ≤ C) ∧
    ∀ q : Level,
      let Q := (P : Measure Γ)
      let u := B.approx depth h q
      let L := B.level depth h
      (∫ x, |Q[Y | past (L u)] x - Q[Y | past q] x|^2 ∂Q) ≤ ε^2 ∧
      Q[Y | past (L u)] =ᵐ[Q] (fun x =>
        ∑ j ∈ Finset.range (Nat.log2 (B.last depth h + 1) + 1),
          match chronologicalBlock (u+1) j with
          | none => 0
          | some b => prefixChronologyIncrement Q past B depth h j b Y x)

def PrefixSelectorCertificate {I : Type} [MeasurableSpace I] (D : Trial) (payBand rankBand : ℕ)
    (μ : Measure I) (original : I → Level × Level) (π : Measure (Level × Level))
    (C V : ℝ) (k : I → ℝ → ℝ) (order : ReceivingOrder) (B : ChronologyChoice I) : Prop :=
  SelectorCertificate D payBand rankBand μ original π C V k order B.zeroOrigin

def TwoAppendChart.PrefixSelectors {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (payBand rankBand : ℕ) (π : Measure (Level × Level))
    (C V : ℝ) (order : ReceivingOrder) (B : ChronologyChoice I) : Prop :=
  PrefixSelectorCertificate D payBand rankBand A.base A.original π C V A.coefficient order B

def PrefixForwardChartReceives {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (I × ℝ) Ω Γ B)
    (C : ChronologyChoice I) (rankBand : ℕ) (ε : ℝ)
    (Y : I × ℝ → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (I × ℝ) → B → ℝ) : Prop :=
  A.OnRankBand rankBand ∧
  FamilyReceiver R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture Y V v ∧
  FamilyRetainedFactor R A.orderPiece a U ∧
  PrefixChronologyContract R.model R.modelPrefix C ε (fun depth h =>
    forwardRankTerminal D rankBand depth h V)

def PrefixReverseChartReceives {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (ℝ × I) Ω Γ B)
    (C : ChronologyChoice I) (rankBand : ℕ) (ε : ℝ)
    (Y : ℝ × I → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (ℝ × I) → B → ℝ) : Prop :=
  let S := {wi : ℝ × I | (wi.2,wi.1) ∈ A.orderPiece}
  A.OnRankBand rankBand ∧
  FamilyReceiver R (freeRanks D.s) A.base S C.rankDeparture Y U v ∧
  FamilyRetainedFactor R S a V ∧
  PrefixChronologyContract R.model R.modelPrefix C ε (fun depth h =>
    reverseRankTerminal A depth h U)

def PrefixBoundForwardChartReceives {D : Trial} {I Ω Γ B E Y₀ : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace Y₀] {k m n : ℕ} (A : TwoAppendChart D I k) (R : RetainedData (I × ℝ) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n) (u l : ℕ)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : I × ℝ → H.Sample → B) (modelPay : I → H.Sample → ℝ)
    (modelTest : ℝ → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : I × ℝ → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (I × ℝ) → B → ℝ) : Prop :=
  A.Realizes piece record (fun iw => (R.actual : Measure Ω).map (fun x =>
    (R.observe iw x, a iw (R.observe iw x), Y iw x))) ∧
  A.PrefixSelectors payBand rankBand π price variation .forward C ∧
  ChartReceiverObservations A R row u l X actualData actualTest Y ∧
  RepresentativeReceiverOn R modelRow H A.orderPiece modelData modelPay modelTest U V ∧
  PrefixForwardChartReceives A R C rankBand ε Y U V v a

def PrefixBoundReverseChartReceives {D : Trial} {I Ω Γ B E Y₀ : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace Y₀] {k m n : ℕ} (A : TwoAppendChart D I k) (R : RetainedData (ℝ × I) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n) (u l : ℕ)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : ℝ × I → H.Sample → B) (modelPay : ℝ → H.Sample → ℝ)
    (modelTest : I → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : ℝ × I → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (ℝ × I) → B → ℝ) : Prop :=
  let S := {wi : ℝ × I | (wi.2,wi.1) ∈ A.orderPiece}
  A.Realizes piece record (fun iw =>
    let wi := (iw.2, iw.1)
    (R.actual : Measure Ω).map (fun x => (R.observe wi x, Y wi x, a wi (R.observe wi x)))) ∧
  A.PrefixSelectors payBand rankBand π price variation .reverse C ∧
  ReverseChartReceiverObservations A R row u l X actualData actualTest Y ∧
  RepresentativeReceiverOn R modelRow H S modelData modelPay modelTest V U ∧
  PrefixReverseChartReceives A R C rankBand ε Y U V v a

theorem prefixValueIncrement_eq (f : ℕ → ℝ) (j b : ℕ) :
    prefixValueIncrement f j b = chronologyIncrementV2 f j b := by
  have pos : 0 < b * 2^(j+1) + 2^j := by positivity
  unfold prefixValueIncrement chronologyIncrementV2
  generalize he : b * 2^(j+1) + 2^j = e at *
  generalize ha : b * 2^(j+1) = a at *
  cases e <;> cases a <;> simp_all [prefixValueV2]

theorem prefixChronology_of_budget {I Γ : Type} [MeasurableSpace Γ] (P : ProbabilityMeasure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (N K : ℕ) (ε : ℝ)
    (Z : Option ℕ → ℕ → Γ → ℝ) (H : ChronologyProjectionContractV2 P past B N K ε Z) :
    PrefixChronologyContract P past B ε Z := by
  refine ⟨H.1, H.2.1, H.2.2.1, ?_⟩
  intro d h hh
  obtain ⟨_, hi, hb, hq⟩ := H.2.2.2 d h hh
  refine ⟨hi, hb, fun q => ⟨hq q, Filter.Eventually.of_forall (fun x => ?_)⟩⟩
  apply (B.projection_sumV2 (P : Measure Γ) past d h (Z d h) q x).symm.trans
  apply Finset.sum_congr rfl
  intro j _
  cases chronologicalBlock (B.approx d h q + 1) j with
  | none => rfl
  | some b => exact (prefixValueIncrement_eq _ j b).symm

def SelectorCertificateV2 {I : Type} [MeasurableSpace I] (D : Trial) (payBand rankBand : ℕ)
    (μ : Measure I) (original : I → Level × Level) (π : Measure (Level × Level))
    (basePrice price V : ℝ) (k : I → ℝ → ℝ) (order : ReceivingOrder)
    (B : ChronologyChoice I) : Prop :=
  0 ≤ basePrice ∧ μ.map original ≤ ENNReal.ofReal basePrice • π ∧
  basePrice * V ≤ price ∧ PrefixSelectorCertificate D payBand rankBand μ original π price V k order B

end SKUpper
