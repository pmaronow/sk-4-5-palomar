module
public import SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows
import all SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows
import all SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativePaper
open scoped BigOperators ENNReal Classical

set_option maxHeartbeats 900000

namespace SKUpper.Route
open Marked.NativeSchedule

open private singleForkScheduledFlatPayoff_zero from SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows
open private nativeRowIndex from SKUpper.Assemblies.III.RouteSingleForkOccupiedCount

variable {D : Trial} {choices : SourceChoices D}

def singleForkNativeRankOrigins (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (first second : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) : Prop :=
  ∀ (q : SingleForkExterior) (w : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ),
    singleForkScheduledFlatPayoff g J q.val w ≠ 0 →
    let z := shapePoint q J.shapeKey.1 J.shapeKey.2 w
    let A := (singleForkScheduledChoice choices g q).val
    let X := A.summand ((J.row g).firstMove q z.1.2) ((J.row g).secondMove q z.1.2 z.2)
    X.history.testedOrigin X.first = .drawn (singleForkRowRankName J first) (w first) ∧
    X.history.testedOrigin X.second = .drawn (singleForkRowRankName J second) (w second)

def SingleForkNativeRankPriceOn (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (C : ℝ) : Prop :=
  (∀ q w, singleForkScheduledFlatPayoff g J q w = 0) ∨
  ∃ first second : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
    singleForkNativeRankOrigins g J first second ∧
    ∀ᵐ w ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      (∀ q : Level, |singleForkScheduledFlatPayoff g J q w| ≤ C * singleForkNamedRankPrice D first second w) ∧
      eVariationOn (fun q => singleForkScheduledFlatPayoff g J q w) univ ≤
        ENNReal.ofReal (C * singleForkNamedRankPrice D first second w)

private theorem nativeRankPrice_measured (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {C : ℝ} (hC : 0 ≤ C) (prices : J.occupied.Nonempty → SingleForkNativeRankPriceOn g J C) :
    ∃ R : SelectedCorrectorMeasuredRow,
      (∀ q, R.value q = ∫ w, singleForkScheduledFlatPayoff g J q w
        ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) ∧
      R.amplitudeMass + R.variationMass ≤ 2 * C * paddedDefect D ∧
      (¬ J.occupied.Nonempty → R.amplitudeMass + R.variationMass = 0) := by
  let n := J.shapeKey.1.rankCount + J.shapeKey.2.rankCount
  let ν := reservedRankLawV4 D n
  let f := singleForkScheduledFlatPayoff g J
  let _ := Marked.freeRanks_finite D
  let _ : IsFiniteMeasure ν := by dsimp [ν,reservedRankLawV4]; infer_instance
  have hm := measurable_singleForkScheduledFlatPayoff g J clock mass
  have hsec (q : Level) : AEStronglyMeasurable (f q) ν :=
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hpad : 0 ≤ paddedDefect D :=
    add_nonneg (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _) (sq_nonneg _)
  have zero (hzero : ∀ q w, f q w = 0) : ∃ R : SelectedCorrectorMeasuredRow,
      (∀ q, R.value q = ∫ w, f q w ∂ν) ∧
      R.amplitudeMass + R.variationMass ≤ 2 * C * paddedDefect D ∧
      (¬ J.occupied.Nonempty → R.amplitudeMass + R.variationMass = 0) := by
    let R : SelectedCorrectorMeasuredRow :=
      { Rank := Fin n → ℝ
        law := ν
        finiteLaw := inferInstance
        payoff := f
        amplitude := 0
        variation := 0
        amplitudeInt := integrable_zero _ _ ν
        variationInt := integrable_zero _ _ ν
        sections := hsec
        bounds := .of_forall fun w => by
          have hv : eVariationOn (fun q => f q w) univ = 0 :=
            (eVariationOn.eq_zero_iff _).2 fun a _ b _ => by rw [hzero a w, hzero b w, edist_self]
          refine ⟨le_rfl, le_rfl, ?_, ?_⟩
          · intro q
            rw [hzero q w, abs_zero]
            exact le_rfl
          · simpa only [Pi.zero_apply, ENNReal.ofReal_zero] using hv.le }
    have hcost : R.amplitudeMass + R.variationMass = 0 := by
      simp [SelectedCorrectorMeasuredRow.amplitudeMass, SelectedCorrectorMeasuredRow.variationMass, R]
    refine ⟨R, fun _ => rfl, ?_, fun _ => hcost⟩
    rw [hcost]
    positivity
  by_cases hJ : J.occupied.Nonempty
  · rcases prices hJ with h | ⟨first,second,_origins,price⟩
    · exact zero h
    let M (w : Fin n → ℝ) := C * singleForkNamedRankPrice D first second w
    obtain ⟨hInt,hPrice⟩ := singleForkNamedRankPrice_integral D clock.1.1 first second univ
    rw [Measure.restrict_univ] at hInt hPrice
    have hi : Integrable M ν := hInt.const_mul C
    let R : SelectedCorrectorMeasuredRow :=
      { Rank := Fin n → ℝ
        law := ν
        finiteLaw := inferInstance
        payoff := f
        amplitude := M
        variation := M
        amplitudeInt := hi
        variationInt := hi
        sections := hsec
        bounds := price.mono fun w hw =>
          let hn := mul_nonneg hC (singleForkNamedRankPrice_nonneg D first second w)
          ⟨hn,hn,hw.1,hw.2⟩ }
    have hPrice' : (∫ w, singleForkNamedRankPrice D first second w ∂ν) ≤ paddedDefect D := by
      refine hPrice.trans ?_
      have hd : defect D ≤ paddedDefect D := le_add_of_nonneg_right (sq_nonneg _)
      split
      · exact hd
      · exact (singleForkDistinctRankMass_le_defect D clock.1.1).trans hd
    have hm' : (∫ w, M w ∂ν) ≤ C * paddedDefect D := by
      change (∫ w, C * singleForkNamedRankPrice D first second w ∂ν) ≤ _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hPrice' hC
    refine ⟨R, fun _ => rfl, ?_, fun h => (h hJ).elim⟩
    change (∫ w, M w ∂ν) + (∫ w, M w ∂ν) ≤ _
    exact (add_le_add hm' hm').trans_eq (by ring)
  · exact zero (singleForkScheduledFlatPayoff_zero g J hJ)

theorem singleForkMeasuredRows_of_nativeRankPrices (g : AllGeometry choices)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (pruning : CompensatedSourcePrunedRecordLawStatement) (B : SingleForkRestoredBindingV4 D)
    {C : ℝ} (hC : 0 ≤ C)
    (prices : ∀ J : Marked.NativeSchedule.RowIndex choices singleForkFamily, J.occupied.Nonempty →
      SingleForkNativeRankPriceOn g J C) :
    ∃ n : ℕ, ∃ row : Fin n → SelectedCorrectorMeasuredRow,
      (∀ q ∈ physicalInterior, B.source.bothFresh q = ∑ i, (row i).value q) ∧
      (∑ i, ((row i).amplitudeMass + (row i).variationMass)) ≤
        (singleForkOccupiedRowBound : ℝ) * (2 * C * paddedDefect D) := by
  let R := scheduledRows choices g singleForkFamily
  let e := nativeRowIndex choices g
  let cell (i : Fin R.rowCount) := nativeRankPrice_measured g (e i) clock mass hC (prices (e i))
  let row (i : Fin R.rowCount) := (cell i).choose
  have expand (q : Level) (hq : q ∈ physicalInterior) : B.source.bothFresh q = ∑ i, (row i).value q := by
    let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices singleForkFamily)
    rw [singleForkSelectedBothFresh_eq_flatRows g clock mass pruning B q hq]
    refine (e.sum_comp fun J => ∫ w, singleForkScheduledFlatPayoff g J q w
      ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact ((cell i).choose_spec.1 q).symm
  have hInactive (i : Fin R.rowCount) (hi : i ∉ singleForkOccupiedRows choices g) :
      (row i).amplitudeMass + (row i).variationMass = 0 :=
    (cell i).choose_spec.2.2 (fun hn => hi ((mem_singleForkOccupiedRows choices g i).2 hn))
  have hp : 0 ≤ paddedDefect D :=
    add_nonneg (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _) (sq_nonneg _)
  refine ⟨R.rowCount, row, expand, ?_⟩
  apply singleForkScheduled_sum_le_of_occupied choices g _ (cap := 2 * C * paddedDefect D)
  · positivity
  · exact hInactive
  · exact fun i _ => (cell i).choose_spec.2.1

def SingleForkSelectedNativeRowMajorantsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → ∀ trial : SectionFive D K tag,
      let domain : sourceTestDomain D K tag := ⟨trial.1,trial.2.1,trial⟩
      let choices := selectedChoices K tag domain
      let geometry := selectedGeometry K tag domain
      ∀ J : Marked.NativeSchedule.RowIndex choices singleForkFamily, J.occupied.Nonempty →
        SingleForkNativeRankPriceOn geometry J (C * logSize D.N ^ k)

theorem selectedCorrectorMeasuredRows_of_nativeRankPrices
    (clock : VarianceMapTransportStatement) (binding : SingleForkRestoredBindingV4Statement)
    (pruning : CompensatedSourcePrunedRecordLawStatement)
    (majorants : SingleForkSelectedNativeRowMajorantsStatement) : SelectedCorrectorMeasuredRowsStatement := by
  intro β hβ
  obtain ⟨C,k,hC,hk,N₀,hOn⟩ := majorants β hβ
  let R := (singleForkOccupiedRowBound : ℝ)
  refine ⟨2 * (R + 1) * C,k,by dsimp [R]; positivity,hk,N₀,?_⟩
  intro D K tag hβD hN hTag trial
  have hDomain : sourceTestDomain D K tag := ⟨trial.1,trial.2.1,trial⟩
  have hClock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := clock D K tag trial
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact h
    | middle => exact h
  obtain ⟨B⟩ := binding D K tag hTag trial
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have hN' : (1 : ℝ) ≤ 2 + D.N := by linarith [Nat.cast_nonneg (α := ℝ) D.N]
    exact add_nonneg (by norm_num) (Real.log_nonneg hN')
  have hins : 0 ≤ C * logSize D.N ^ k := mul_nonneg hC.le (Real.rpow_nonneg hlog _)
  obtain ⟨n,row,expand,hCap⟩ := singleForkMeasuredRows_of_nativeRankPrices
    (selectedGeometry K tag hDomain) hClock.1 hClock.2 pruning B hins
    (hOn D K tag hβD hN hTag trial)
  refine ⟨B,n,row,expand,hCap.trans ?_⟩
  have hd : 0 ≤ paddedDefect D :=
    add_nonneg (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _) (sq_nonneg _)
  change R * (2 * (C * logSize D.N ^ k) * paddedDefect D) ≤ _
  nlinarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hins hd)]

theorem selectedCorrectorPrice_of_nativeRankPrices
    (clock : VarianceMapTransportStatement) (binding : SingleForkRestoredBindingV4Statement)
    (pruning : CompensatedSourcePrunedRecordLawStatement)
    (majorants : SingleForkSelectedNativeRowMajorantsStatement) : SingleForkSelectedCorrectorPriceStatement :=
  selectedCorrectorPrice_of_measuredRows clock
    (selectedCorrectorMeasuredRows_of_nativeRankPrices clock binding pruning majorants)

end SKUpper.Route
