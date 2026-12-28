module
public import SKUpper.Assemblies.III.SinglePrimitiveSelectedPrice
public import Mathlib.Analysis.BoundedVariation
public import SKUpper.Route.BothFreshDemo
public import SKUpper.Route.BothFreshReusedPair
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.SingleForkPrimitiveV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SKUpper.Route

open private integral_variation_le from SKUpper.Assemblies.III.RouteSingleForkRankVariation
open private variation_sum_le from SKUpper.Assemblies.III.SingleForkPrimitiveV2

structure SelectedCorrectorMeasuredRow where
  Rank : Type
  [rankSpace : MeasurableSpace Rank]
  law : Measure Rank
  finiteLaw : IsFiniteMeasure law
  payoff : Level → Rank → ℝ
  amplitude : Rank → ℝ
  variation : Rank → ℝ
  amplitudeInt : Integrable amplitude law
  variationInt : Integrable variation law
  sections : ∀ q, AEStronglyMeasurable (payoff q) law
  bounds : ∀ᵐ r ∂law,
    0 ≤ amplitude r ∧ 0 ≤ variation r ∧
      (∀ q, |payoff q r| ≤ amplitude r) ∧
      eVariationOn (fun q => payoff q r) univ ≤ ENNReal.ofReal (variation r)

def SelectedCorrectorMeasuredRow.value (R : SelectedCorrectorMeasuredRow) (q : Level) : ℝ :=
  letI := R.rankSpace
  ∫ r, R.payoff q r ∂(R.law)

def SelectedCorrectorMeasuredRow.amplitudeMass (R : SelectedCorrectorMeasuredRow) : ℝ :=
  letI := R.rankSpace
  ∫ r, R.amplitude r ∂(R.law)

def SelectedCorrectorMeasuredRow.variationMass (R : SelectedCorrectorMeasuredRow) : ℝ :=
  letI := R.rankSpace
  ∫ r, R.variation r ∂(R.law)

private theorem variation_sub_constant (f : Level → ℝ) (x : ℝ) :
    eVariationOn (fun q => f q - x) univ = eVariationOn f univ := by
  simp only [eVariationOn, edist_dist, Real.dist_eq, sub_sub_sub_cancel_right]

theorem SelectedCorrectorMeasuredRow.integratedBounds (R : SelectedCorrectorMeasuredRow) :
    0 ≤ R.amplitudeMass ∧ 0 ≤ R.variationMass ∧
      (∀ q, |R.value q| ≤ R.amplitudeMass) ∧
      eVariationOn R.value univ ≤ ENNReal.ofReal R.variationMass := by
  let := R.rankSpace
  let := R.finiteLaw
  have hi (q : Level) : Integrable (R.payoff q) R.law :=
    R.amplitudeInt.mono' (R.sections q) <| R.bounds.mono fun r h => by
      rw [Real.norm_eq_abs]
      exact h.2.2.1 q
  refine ⟨integral_nonneg_of_ae (R.bounds.mono fun _ h => h.1),
    integral_nonneg_of_ae (R.bounds.mono fun _ h => h.2.1), ?_, ?_⟩
  · intro q
    exact abs_integral_le_integral_abs.trans <|
      integral_mono_ae (hi q).abs R.amplitudeInt (R.bounds.mono fun _ h => h.2.2.1 q)
  · let centered := fun q r => R.payoff q r - R.payoff 0 r
    have hs (q : Level) : AEStronglyMeasurable (centered q) R.law :=
      (R.sections q).sub (R.sections 0)
    have hbound : ∀ᵐ r ∂(R.law), 0 ≤ R.variation r ∧
        (∀ q ∈ (univ : Set Level), |centered q r| ≤ R.variation r) ∧
        eVariationOn (fun q => centered q r) univ ≤ ENNReal.ofReal (R.variation r) := by
      filter_upwards [R.bounds] with r hr
      refine ⟨hr.2.1, ?_, ?_⟩
      · intro q _
        apply (ENNReal.ofReal_le_ofReal_iff hr.2.1).1
        simpa only [centered, edist_dist, Real.dist_eq] using
          (eVariationOn.edist_le (fun q => R.payoff q r) (mem_univ q) (mem_univ (0 : Level))).trans
            hr.2.2.2
      · exact (variation_sub_constant (fun q => R.payoff q r) (R.payoff 0 r)).trans_le hr.2.2.2
    have h := (integral_variation_le R.law univ centered R.variation R.variationInt
      (B := R.variationMass) le_rfl (fun q _ => hs q) hbound).2
    have eq : (fun q => ∫ r, centered q r ∂(R.law)) = fun q => R.value q - R.value 0 := by
      funext q
      exact integral_sub (hi q) (hi 0)
    rw [eq, variation_sub_constant] at h
    exact h

theorem selectedCorrector_of_integratedRows {D : Trial} (clock : VarianceClockGeometry D)
    {n : ℕ} (value : Fin n → Level → ℝ) (A V : Fin n → ℝ)
    (hA₀ : ∀ i, 0 ≤ A i) (hV₀ : ∀ i, 0 ≤ V i)
    (hA : ∀ i q, |value i q| ≤ A i)
    (hV : ∀ i, eVariationOn (value i) univ ≤ ENNReal.ofReal (V i)) :
    ∃ P : Level → ℝ, Measurable P ∧
      (∀ q : Level, P (varianceMap D q) = -(∑ i, value i q)) ∧
      ∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
        ENNReal.ofReal (∑ i, (A i + V i)) := by
  classical
  let total := fun q => ∑ i, value i q
  let f := fun q => -total q
  have hAmp (q : Level) : |f q| ≤ ∑ i, A i := by
    change |-(∑ i, value i q)| ≤ _
    rw [abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hA i q)
  have hVar : eVariationOn f univ ≤ ENNReal.ofReal (∑ i, V i) := by
    have hneg : eVariationOn f univ = eVariationOn total univ := by
      simp only [f, eVariationOn, edist_neg_neg]
    rw [hneg, ENNReal.ofReal_sum_of_nonneg (fun i _ => hV₀ i)]
    exact (variation_sum_le univ Finset.univ value).trans (Finset.sum_le_sum fun i _ => hV i)
  obtain ⟨_, _, _, ⟨e, he⟩, hclock, _⟩ := clock
  have inverseMono : Monotone e.symm := by
    intro a b hab
    apply hclock.le_iff_le.mp
    simpa only [← he, Homeomorph.apply_symm_apply] using hab
  let P := f ∘ e.symm
  have hPvar : eVariationOn P univ ≤ ENNReal.ofReal (∑ i, V i) :=
    (eVariationOn.comp_le_of_monotoneOn f e.symm (inverseMono.monotoneOn univ)
      (fun _ _ => mem_univ _)).trans hVar
  have hP : Measurable P := by
    have hBV : BoundedVariationOn P univ := ne_of_lt (hPvar.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨a, b, ha, hb, eq⟩ :=
      hBV.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    rw [eq]
    exact (monotoneOn_univ.mp ha).measurable.sub (monotoneOn_univ.mp hb).measurable
  refine ⟨P, hP, ?_, ?_⟩
  · intro q
    simp only [P, Function.comp_apply, ← he, Homeomorph.symm_apply_apply, f, total]
  · intro w
    calc
      _ ≤ ENNReal.ofReal (∑ i, A i) + ENNReal.ofReal (∑ i, V i) :=
        add_le_add (ENNReal.ofReal_le_ofReal (hAmp _)) hPvar
      _ = _ := by
        rw [← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hA₀ i))
          (Finset.sum_nonneg (fun i _ => hV₀ i)), Finset.sum_add_distrib]

def SelectedCorrectorMeasuredRowsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∃ B : SingleForkRestoredBindingV4 D, ∃ n : ℕ, ∃ row : Fin n → SelectedCorrectorMeasuredRow,
        (∀ q ∈ physicalInterior, B.source.bothFresh q = ∑ i, (row i).value q) ∧
        (∑ i, ((row i).amplitudeMass + (row i).variationMass)) ≤
          C * logSize D.N ^ k * paddedDefect D

theorem selectedCorrectorPrice_of_measuredRows
    (clock : VarianceMapTransportStatement) (rows : SelectedCorrectorMeasuredRowsStatement) :
    SingleForkSelectedCorrectorPriceStatement := by
  intro β hβ
  obtain ⟨C, k, hC, hk, N₀, source⟩ := rows β hβ
  refine ⟨C, k, hC, hk, N₀, ?_⟩
  intro D K tag hβD hN hTag hTrial
  have geom : VarianceClockGeometry D := by
    have h := clock D K tag hTrial
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact h.1
    | middle => exact h.1
  obtain ⟨B, n, row, expand, cap⟩ := source D K tag hβD hN hTag hTrial
  have h (i : Fin n) := (row i).integratedBounds
  obtain ⟨P, measurable, read, bound⟩ := selectedCorrector_of_integratedRows geom
    (fun i => (row i).value) (fun i => (row i).amplitudeMass) (fun i => (row i).variationMass)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2)
  exact ⟨B, P, measurable, fun q hq => (read q).trans (congrArg Neg.neg (expand q hq).symm),
    fun w => (bound w).trans (ENNReal.ofReal_le_ofReal cap)⟩

theorem selectedCorrector_of_bothFreshDemos {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (source : SingleForkRealizedSourceV4 D) :
    let distinctLaw := (reservedRankLawV4 D 2).restrict (bothFreshDemoRankDomain D)
    let reusedLaw := (reservedRankLawV4 D 1).restrict (bothFreshReusedRankDomain D)
    let distinct := fun q => ∫ r, bothFreshDemoRow D source.choices source.realized q r ∂distinctLaw
    let reused := fun q => ∫ r, bothFreshReusedRow D source.choices source.realized q r ∂reusedLaw
    let B := 2 * (96 * (4 * (D.β ^ 4 / 8)) * singleForkDistinctRankMass D +
      96 * (D.β ^ 4 / 8) * defect D)
    ∃ P : Level → ℝ, Measurable P ∧
      (∀ q : Level, P (varianceMap D q) = -(distinct q + reused q)) ∧
      ∀ w, ENNReal.ofReal |P w| + eVariationOn P univ ≤ ENNReal.ofReal B := by
  intro distinctLaw reusedLaw distinct reused B
  let A := 96 * (4 * (D.β ^ 4 / 8)) * singleForkDistinctRankMass D
  let R := 96 * (D.β ^ 4 / 8) * defect D
  let value : Fin 2 → Level → ℝ := ![distinct,reused]
  let cap : Fin 2 → ℝ := ![A,R]
  have hDistinct := bothFreshDemo_distinctBudget D K tag dom clock.1.1 source.choices source.realized
  have hReused := bothFreshReused_budget D K tag dom clock.1.1 source.choices source.realized
  have hc : ∀ i, 0 ≤ cap i := by
    intro i
    fin_cases i
    · change 0 ≤ A
      unfold A singleForkDistinctRankMass
      positivity
    · change 0 ≤ R
      have hd : 0 ≤ defect D :=
        QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
      unfold R
      positivity
  have ha : ∀ i q, |value i q| ≤ cap i := by
    intro i q
    fin_cases i
    · exact hDistinct.2.1 q
    · exact hReused.2.1 q
  have hv : ∀ i, eVariationOn (value i) univ ≤ ENNReal.ofReal (cap i) := by
    intro i
    fin_cases i
    · exact hDistinct.2.2
    · exact hReused.2.2
  obtain ⟨P, hP, read, bound⟩ := selectedCorrector_of_integratedRows clock value cap cap hc hc ha hv
  refine ⟨P, hP, ?_, ?_⟩
  · intro q
    simpa only [Fin.sum_univ_two, value, Matrix.cons_val_zero, Matrix.cons_val_one] using read q
  · intro w
    have hcost : (∑ i, (cap i + cap i)) = B := by
      simp only [Fin.sum_univ_two, cap, Matrix.cons_val_zero, Matrix.cons_val_one]
      change A + A + (R + R) = 2 * (A + R)
      ring
    rw [← hcost]
    exact bound w

end SKUpper.Route
