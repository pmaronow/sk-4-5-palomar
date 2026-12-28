module
public import SKUpper.Statements.IV.ActualCurvatureParts
public import SKUpper.Statements.IV.ActualCurvatureSupport
public import QuantitativeFollowup.ScalarJetDynkin
public import FRSB.MomentQuotient
public import Paper.ParisiStateShift
public import HexagonPaper.CurrentScalarBasics

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Paper MvPolynomial
open scoped NNReal Topology BigOperators

namespace SKUpper

private theorem thirdSquareSpatialDerivative :
    FRSB.polynomialSpatialDerivative FRSB.quotientNumeratorPolynomial =
      2 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  classical
  unfold FRSB.quotientNumeratorPolynomial
  rw [FRSB.polynomialSpatialDerivative_eq]
  have hv : (MvPolynomial.X 2 ^ 2 : FRSB.MomentPolynomial).vars = {2} := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact MvPolynomial.vars_monomial_single 2 (by norm_num) one_ne_zero
  rw [hv]
  simp

private theorem scalarDynkinSource_thirdSquare {Ω : Type*}
    (X d : ℝ≥0 → Ω → ℝ) (beta : ℝ) (μ : Paper.ParisiMeasure)
    (a r : ℝ) (ω : Ω) :
    QuantitativeFollowup.scalarDynkinSource X d beta beta μ
        FRSB.quotientNumeratorPolynomial a r ω =
      beta ^ 2 * (FRSB.parisiSpatialJet beta μ 4 (a + r) (X r.toNNReal ω) ^ 2 -
        6 * Paper.parisiCDF μ (a + r) *
          FRSB.parisiSpatialJet beta μ 2 (a + r) (X r.toNNReal ω) *
          FRSB.parisiSpatialJet beta μ 3 (a + r) (X r.toNNReal ω) ^ 2) +
        (d r.toNNReal ω - beta ^ 2 * Paper.parisiCDF μ (a + r) *
          FRSB.parisiSpatialJet beta μ 1 (a + r) (X r.toNNReal ω)) *
          (2 * FRSB.parisiSpatialJet beta μ 3 (a + r) (X r.toNNReal ω) *
            FRSB.parisiSpatialJet beta μ 4 (a + r) (X r.toNNReal ω)) := by
  let J : ℕ → ℝ := fun j => FRSB.parisiSpatialJet beta μ (j + 1) (a + r) (X r.toNNReal ω)
  have h0 : QuantitativeFollowup.scalarDynkinField X beta μ
      (FRSB.momentDrift0 FRSB.quotientNumeratorPolynomial) a r ω = J 3 ^ 2 := by
    unfold QuantitativeFollowup.scalarDynkinField FRSB.polynomialJetField
    simpa only [J, Nat.reduceAdd] using
      FRSB.eval_momentDrift0_quotientNumerator J
  have h1 : QuantitativeFollowup.scalarDynkinField X beta μ
      (FRSB.momentDrift1 FRSB.quotientNumeratorPolynomial) a r ω =
        -6 * J 1 * J 2 ^ 2 := by
    unfold QuantitativeFollowup.scalarDynkinField FRSB.polynomialJetField
    simpa only [J, Nat.reduceAdd] using
      FRSB.eval_momentDrift1_quotientNumerator J
  have hsp : QuantitativeFollowup.scalarDynkinField X beta μ
      (FRSB.polynomialSpatialDerivative FRSB.quotientNumeratorPolynomial) a r ω =
        2 * J 2 * J 3 := by
    rw [thirdSquareSpatialDerivative]
    simp [QuantitativeFollowup.scalarDynkinField, FRSB.polynomialJetField, J]
  have h1' : MvPolynomial.eval J
      (FRSB.momentDrift1 FRSB.quotientNumeratorPolynomial) = -6 * J 1 * J 2 ^ 2 := by
    simpa only [QuantitativeFollowup.scalarDynkinField, FRSB.polynomialJetField, J] using h1
  have hsp' : MvPolynomial.eval J
      (FRSB.polynomialSpatialDerivative FRSB.quotientNumeratorPolynomial) =
        2 * J 2 * J 3 := by
    simpa only [QuantitativeFollowup.scalarDynkinField, FRSB.polynomialJetField, J] using hsp
  have htr : QuantitativeFollowup.scalarDynkinField X beta μ
      (QuantitativeFollowup.dynkinTransportPolynomial FRSB.quotientNumeratorPolynomial) a r ω =
        -6 * J 1 * J 2 ^ 2 - J 0 * (2 * J 2 * J 3) := by
    unfold QuantitativeFollowup.scalarDynkinField
      QuantitativeFollowup.dynkinTransportPolynomial FRSB.polynomialJetField
    simp only [map_sub, map_mul, eval_X]
    rw [h1', hsp']
  unfold QuantitativeFollowup.scalarDynkinSource
  rw [h0, htr, hsp]
  simp only [sub_self, zero_div, zero_mul, add_zero]
  dsimp only [J]
  ring

private def actualThirdSquareSourcePointwise (theta : ℝ) (μ : Paper.ParisiMeasure)
    (p : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  theta ^ 2 * (FRSB.parisiSpatialJet theta μ 4 p (FRSB.optimalStateReal theta μ ω p) ^ 2 -
    6 * Paper.parisiCDF μ p * FRSB.parisiSpatialJet theta μ 2 p
      (FRSB.optimalStateReal theta μ ω p) *
      FRSB.parisiSpatialJet theta μ 3 p (FRSB.optimalStateReal theta μ ω p) ^ 2)

private theorem shiftedThirdSquareSource_eq {theta d : ℝ} (hθ : theta ≠ 0)
    (hθsq : theta ^ 2 = d) (μ : Paper.ParisiMeasure) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - a))
    (ω : Paper.BrownianSample) :
    let aNN : ℝ≥0 := ⟨a, ha.1⟩
    let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
    let hv : Continuous (Function.uncurry v) := by
      have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
        funext p
        rcases p with ⟨s, x⟩
        rfl
      rw [heq]
      exact Paper.continuous_parisiGradient theta μ
    let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
    let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
    let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
    let δ := Paper.canonicalParisiShiftDrift theta 0 μ v hv hvb hvl aNN
    QuantitativeFollowup.scalarDynkinSource X δ theta theta μ
      FRSB.quotientNumeratorPolynomial a r ω =
      actualThirdSquareSourcePointwise theta μ (a + r) ω := by
  let aNN : ℝ≥0 := ⟨a, ha.1⟩
  let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
  let hv : Continuous (Function.uncurry v) := by
    have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
      funext p
      rcases p with ⟨s, x⟩
      rfl
    rw [heq]
    exact Paper.continuous_parisiGradient theta μ
  let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
  let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
  let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
  let δ := Paper.canonicalParisiShiftDrift theta 0 μ v hv hvb hvl aNN
  have hsumNN : aNN + r.toNNReal = (a + r).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg ha.1 hr.1),
      Real.coe_toNNReal _ hr.1]
    change a + (r : ℝ) = a + r
    rfl
  have hstate : X r.toNNReal ω = FRSB.optimalStateReal theta μ ω (a + r) := by
    change Paper.canonicalParisiItoState theta 0 μ v hv hvb hvl
      (aNN + r.toNNReal) ω = _
    rw [hsumNN]
    change Paper.selectedParisiItoState theta 0 hθ μ (a + r).toNNReal ω = _
    rw [← FRSB.optimalState_eq_selected theta hθ μ]
    have hp : 0 ≤ a + r := add_nonneg ha.1 hr.1
    have hh : (a + r).toNNReal ≤ 1 := by
      have hp1 : a + r ≤ 1 := by linarith [hr.2]
      apply NNReal.coe_le_coe.mpr
      exact_mod_cast (show ((a + r).toNNReal : ℝ) ≤ (1 : ℝ) by
        rw [Real.coe_toNNReal _ hp]
        exact hp1)
    have hopt := FRSB.optimalState_eq_real theta μ hh ω
    rw [Real.coe_toNNReal _ hp] at hopt
    exact hopt
  have htime : ((aNN + r.toNNReal : ℝ≥0) : ℝ) = a + r := by
    have hh := congrArg (fun t : ℝ≥0 => (t : ℝ)) hsumNN
    simpa only [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg ha.1 hr.1)] using hh
  have htimele : ((aNN + r.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [htime]
    linarith [hr.2]
  have hdr : δ r.toNNReal ω = theta ^ 2 * Paper.parisiCDF μ (a + r) *
      FRSB.parisiSpatialJet theta μ 1 (a + r) (X r.toNNReal ω) := by
    change Paper.canonicalParisiItoDrift theta 0 μ v hv hvb hvl
      (aNN + r.toNNReal) ω = _
    have htimele' : a + r ≤ 1 := by linarith [hr.2]
    simp only [Paper.canonicalParisiItoDrift, htime, if_pos htimele',
      FRSB.parisiSpatialJet_one]
    rfl
  change QuantitativeFollowup.scalarDynkinSource X δ theta theta μ
    FRSB.quotientNumeratorPolynomial a r ω = _
  rw [scalarDynkinSource_thirdSquare, hdr, hstate, FRSB.parisiSpatialJet_one]
  dsimp only [actualThirdSquareSourcePointwise]
  ring

private theorem shiftedOptimalState {theta : ℝ} (hθ : theta ≠ 0)
    (μ : Paper.ParisiMeasure) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - a)) (ω : Paper.BrownianSample) :
    let aNN : ℝ≥0 := ⟨a, ha.1⟩
    let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
    let hv : Continuous (Function.uncurry v) := by
      have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
        funext p
        rcases p with ⟨s, x⟩
        rfl
      rw [heq]
      exact Paper.continuous_parisiGradient theta μ
    let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
    let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
    let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
    X r.toNNReal ω = FRSB.optimalStateReal theta μ ω (a + r) := by
  let aNN : ℝ≥0 := ⟨a, ha.1⟩
  let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
  let hv : Continuous (Function.uncurry v) := by
    have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
      funext p
      rcases p with ⟨s, x⟩
      rfl
    rw [heq]
    exact Paper.continuous_parisiGradient theta μ
  let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
  let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
  let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
  have hsumNN : aNN + r.toNNReal = (a + r).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg ha.1 hr.1),
      Real.coe_toNNReal _ hr.1]
    change a + (r : ℝ) = a + r
    rfl
  change Paper.canonicalParisiItoState theta 0 μ v hv hvb hvl
    (aNN + r.toNNReal) ω = _
  rw [hsumNN]
  change Paper.selectedParisiItoState theta 0 hθ μ (a + r).toNNReal ω = _
  rw [← FRSB.optimalState_eq_selected theta hθ μ]
  have hp : 0 ≤ a + r := add_nonneg ha.1 hr.1
  have hp1 : a + r ≤ 1 := by linarith [hr.2]
  have hh : (a + r).toNNReal ≤ 1 := by
    apply NNReal.coe_le_coe.mpr
    exact_mod_cast (show ((a + r).toNNReal : ℝ) ≤ (1 : ℝ) by
      rw [Real.coe_toNNReal _ hp]
      exact hp1)
  have hopt := FRSB.optimalState_eq_real theta μ hh ω
  rw [Real.coe_toNNReal _ hp] at hopt
  exact hopt

private def actualThirdSquareSourceMoment (theta : ℝ) (μ : Paper.ParisiMeasure)
    (p : ℝ) : ℝ :=
  ∫ω, actualThirdSquareSourcePointwise theta μ p ω ∂Paper.canonicalBrownianMeasure

private theorem actualThirdSquare_tail (d : ℝ) (hd : 0 < d) (μ : Paper.ParisiMeasure)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    actualScalarCurvatureA d μ 1 - actualScalarCurvatureA d μ a =
      ∫t in a..1, actualThirdSquareSourceMoment (Real.sqrt d) μ t := by
  let theta := Real.sqrt d
  have hθ : theta ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hθsq : theta ^ 2 = d := by dsimp [theta]; exact Real.sq_sqrt hd.le
  let aNN : ℝ≥0 := ⟨a, ha.1⟩
  let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
  let hv : Continuous (Function.uncurry v) := by
    have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
      funext p
      rcases p with ⟨s, x⟩
      rfl
    rw [heq]
    exact Paper.continuous_parisiGradient theta μ
  let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
  let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
  let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
  let δ := Paper.canonicalParisiShiftDrift theta 0 μ v hv hvb hvl aNN
  let hc := Paper.boundedDriftItoCharacteristics_canonicalParisiShift
    theta 0 μ v hv hvb hvl aNN
  let F : FRSB.MomentPolynomial := FRSB.quotientNumeratorPolynomial
  let T := 1 - a
  have hT : 0 ≤ T := by dsimp [T]; linarith [ha.2]
  have htail := QuantitativeFollowup.scalarDynkin_tail hc theta hθ μ F a ha
  have hstart : QuantitativeFollowup.scalarDynkinMoment Paper.canonicalBrownianMeasure
      X theta μ F a 0 = actualScalarCurvatureA d μ a := by
    unfold QuantitativeFollowup.scalarDynkinMoment actualScalarCurvatureA
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    have hx := shiftedOptimalState hθ μ a ha 0
      ⟨le_rfl, by linarith [ha.2]⟩ ω
    have hx' : X 0 ω = FRSB.optimalStateReal theta μ ω a := by
      simpa only [aNN, v, hv, hvb, hvl, X, Real.toNNReal_zero, add_zero] using hx
    rw [QuantitativeFollowup.scalarDynkinField]
    simp only [FRSB.polynomialJetField, F, FRSB.quotientNumeratorPolynomial,
      map_pow, eval_X, Real.toNNReal_zero, add_zero]
    rw [hx']
    simp [FRSB.D, FRSB.jetProcess, theta]
  have hterm : QuantitativeFollowup.scalarDynkinMoment Paper.canonicalBrownianMeasure
      X theta μ F a T = actualScalarCurvatureA d μ 1 := by
    unfold QuantitativeFollowup.scalarDynkinMoment actualScalarCurvatureA
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    have hx := shiftedOptimalState hθ μ a ha T
      ⟨hT, by dsimp [T]; linarith [ha.1]⟩ ω
    change X T.toNNReal ω = FRSB.optimalStateReal theta μ ω (a + T) at hx
    rw [QuantitativeFollowup.scalarDynkinField]
    simp only [FRSB.polynomialJetField, F, FRSB.quotientNumeratorPolynomial,
      map_pow, eval_X]
    rw [hx]
    have htime : a + T = 1 := by dsimp [T]; ring
    rw [htime]
    simp [FRSB.D, FRSB.jetProcess, theta]
  have hsrc : (∫r in (0 : ℝ)..T, ∫ω,
      QuantitativeFollowup.scalarDynkinSource X δ theta theta μ F a r ω
        ∂Paper.canonicalBrownianMeasure) =
      ∫r in (0 : ℝ)..T, actualThirdSquareSourceMoment theta μ (a + r) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hT
    intro r hr
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    have hr' : r ∈ Icc (0 : ℝ) (1 - a) := Ioo_subset_Icc_self hr
    exact shiftedThirdSquareSource_eq hθ hθsq μ a ha r hr' ω
  rw [hstart, hterm] at htail
  change actualScalarCurvatureA d μ 1 - actualScalarCurvatureA d μ a =
    ∫r in (0 : ℝ)..T, ∫ω,
      QuantitativeFollowup.scalarDynkinSource X δ theta theta μ F a r ω
        ∂Paper.canonicalBrownianMeasure at htail
  rw [hsrc] at htail
  calc
    actualScalarCurvatureA d μ 1 - actualScalarCurvatureA d μ a =
        ∫r in (0 : ℝ)..T, actualThirdSquareSourceMoment theta μ (a + r) := by
      exact htail
    _ = ∫t in a..1, actualThirdSquareSourceMoment theta μ t := by
      rw [intervalIntegral.integral_comp_add_left]
      congr 1
      simp [T]
      ring

private theorem actualThirdSquareSource_intervalIntegrable (d : ℝ) (hd : 0 < d)
    (μ : Paper.ParisiMeasure) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    IntervalIntegrable (actualThirdSquareSourceMoment (Real.sqrt d) μ) volume a b := by
  let theta := Real.sqrt d
  have hθ : theta ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hθsq : theta ^ 2 = d := by dsimp [theta]; exact Real.sq_sqrt hd.le
  let aNN : ℝ≥0 := ⟨a, ha.1⟩
  let v : ℝ → ℝ → ℝ := fun s x => Paper.parisiGradient theta μ (s, x)
  let hv : Continuous (Function.uncurry v) := by
    have heq : Function.uncurry v = Paper.parisiGradient theta μ := by
      funext p
      rcases p with ⟨s, x⟩
      rfl
    rw [heq]
    exact Paper.continuous_parisiGradient theta μ
  let hvb := fun s x => Paper.norm_parisiGradient_le_one theta μ (s, x)
  let hvl := Paper.lipschitzWith_parisiGradient theta hθ μ
  let X := Paper.canonicalParisiShiftState theta 0 μ v hv hvb hvl aNN
  let δ := Paper.canonicalParisiShiftDrift theta 0 μ v hv hvb hvl aNN
  let hc := Paper.boundedDriftItoCharacteristics_canonicalParisiShift
    theta 0 μ v hv hvb hvl aNN
  let F : FRSB.MomentPolynomial := FRSB.quotientNumeratorPolynomial
  let T := b - a
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hE := QuantitativeFollowup.scalarDynkinSource_expected_intervalIntegrable
    hc theta μ F a 0 T
  have hcomp : IntervalIntegrable
      (fun r => actualThirdSquareSourceMoment theta μ (a + r)) volume 0 T := by
    apply hE.congr
    intro r hr
    rw [uIoc_of_le hT] at hr
    have hrI : r ∈ Icc (0 : ℝ) (1 - a) := by
      constructor
      · exact hr.1.le
      · dsimp [T] at hr
        have hr2 := hr.2
        linarith [hr2, hb.2]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    exact shiftedThirdSquareSource_eq hθ hθsq μ a ha r hrI ω
  have hcomp' : IntervalIntegrable
      (fun r => actualThirdSquareSourceMoment theta μ (a + r)) volume (a - a) (b - a) := by
    simpa only [sub_self, T] using hcomp
  exact (IntervalIntegrable.comp_add_left_iff
    (f := actualThirdSquareSourceMoment theta μ) (a := a) (b := b) (c := a)).mp hcomp'

private theorem actualThirdSquare_interval (d : ℝ) (hd : 0 < d) (μ : Paper.ParisiMeasure)
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    actualScalarCurvatureA d μ b - actualScalarCurvatureA d μ a =
      ∫t in a..b, actualThirdSquareSourceMoment (Real.sqrt d) μ t := by
  have htailA := actualThirdSquare_tail d hd μ a ha
  have htailB := actualThirdSquare_tail d hd μ b hb
  have hsourceAB := actualThirdSquareSource_intervalIntegrable d hd μ a b ha hb hab
  have hsourceB1 := actualThirdSquareSource_intervalIntegrable d hd μ b 1 hb
    ⟨by norm_num, by norm_num⟩ hb.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hsourceAB hsourceB1
  linarith [htailA, htailB, hsplit]

private theorem spatialJet_bound (β : ℝ) (hβ : 0 < β) (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, d ∈ Icc (β ^ 2 / 2) (β ^ 2) → ∀ μ : Paper.ParisiMeasure,
      ∀ q x : ℝ, q ∈ Icc (0 : ℝ) 1 →
        ‖FRSB.parisiSpatialJet (Real.sqrt d) μ j q x‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := HexagonPaper.currentScalarPositiveSpatialJetBound β hβ j hj
  refine ⟨K, hK.le, fun d hd μ q x hq => ?_⟩
  rw [FRSB.parisiSpatialJet_eq_iteratedDeriv (Real.sqrt d) μ j q x hq]
  exact h d hd μ q x hq

private theorem sourceMoment_bound (β d K2 K3 K4 : ℝ) (μ : Paper.ParisiMeasure) (t : ℝ)
    (hd0 : 0 ≤ d) (hdβ : d ≤ β ^ 2) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h2 : ∀ q x : ℝ, q ∈ Icc (0 : ℝ) 1 → ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 2 q x‖ ≤ K2)
    (h3 : ∀ q x : ℝ, q ∈ Icc (0 : ℝ) 1 → ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 3 q x‖ ≤ K3)
    (h4 : ∀ q x : ℝ, q ∈ Icc (0 : ℝ) 1 → ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 4 q x‖ ≤ K4) :
    ‖actualThirdSquareSourceMoment (Real.sqrt d) μ t‖ ≤ β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) := by
  have hθ2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd0
  have hpt : ∀ ω : Paper.BrownianSample,
      ‖actualThirdSquareSourcePointwise (Real.sqrt d) μ t ω‖ ≤
        β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) := by
    intro ω
    unfold actualThirdSquareSourcePointwise
    have a2 := h2 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ht
    have a3 := h3 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ht
    have a4 := h4 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ht
    have hc0 := Paper.parisiCDF_nonneg μ t
    have hc1 := Paper.parisiCDF_le_one μ t
    have hX : ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 4 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ^ 2
        - 6 * Paper.parisiCDF μ t * FRSB.parisiSpatialJet (Real.sqrt d) μ 2 t
            (FRSB.optimalStateReal (Real.sqrt d) μ ω t) *
          FRSB.parisiSpatialJet (Real.sqrt d) μ 3 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ^ 2‖
        ≤ K4 ^ 2 + 6 * K2 * K3 ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_pow]
        gcongr
      · have e : ‖6 * Paper.parisiCDF μ t * FRSB.parisiSpatialJet (Real.sqrt d) μ 2 t
              (FRSB.optimalStateReal (Real.sqrt d) μ ω t) *
            FRSB.parisiSpatialJet (Real.sqrt d) μ 3 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t) ^ 2‖
            = 6 * Paper.parisiCDF μ t * ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 2 t
              (FRSB.optimalStateReal (Real.sqrt d) μ ω t)‖ *
            ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 3 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t)‖ ^ 2 := by
          have h6 : ‖(6 : ℝ)‖ = 6 := by norm_num
          rw [norm_mul, norm_mul, norm_mul, norm_pow, h6, Real.norm_of_nonneg hc0]
        rw [e]
        calc 6 * Paper.parisiCDF μ t * ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 2 t
              (FRSB.optimalStateReal (Real.sqrt d) μ ω t)‖ *
              ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 3 t (FRSB.optimalStateReal (Real.sqrt d) μ ω t)‖ ^ 2
            ≤ 6 * 1 * K2 * K3 ^ 2 := by gcongr
          _ = 6 * K2 * K3 ^ 2 := by ring
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), hθ2]
    exact mul_le_mul hdβ hX (norm_nonneg _) (sq_nonneg β)
  have hint : ‖∫ ω, actualThirdSquareSourcePointwise (Real.sqrt d) μ t ω
      ∂Paper.canonicalBrownianMeasure‖ ≤
        β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) * Paper.canonicalBrownianMeasure.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ hpt)
  rw [probReal_univ, mul_one] at hint
  exact hint

end SKUpper

public theorem SKUpper.W.K_IV_3_1b_3a9ec1d61be7.main :
    SKUpper.ActualCurvatureActualSpeedJetsStatement →
      SKUpper.ActualCurvatureThirdSquareLipschitzStatement := by
  intro _hjets
  unfold SKUpper.ActualCurvatureThirdSquareLipschitzStatement
  intro β hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨K2, hK2, hb2⟩ := SKUpper.spatialJet_bound β hβ0 2 (by norm_num)
  obtain ⟨K3, hK3, hb3⟩ := SKUpper.spatialJet_bound β hβ0 3 (by norm_num)
  obtain ⟨K4, hK4, hb4⟩ := SKUpper.spatialJet_bound β hβ0 4 (by norm_num)
  refine ⟨Real.toNNReal (β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2)), fun d hd μ => ?_⟩
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.1
  have hdpos : 0 < d := lt_of_lt_of_le (div_pos (pow_pos hβ0 2) (by norm_num)) hd.1
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖SKUpper.actualThirdSquareSourceMoment (Real.sqrt d) μ t‖ ≤
      β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) := fun t ht =>
    SKUpper.sourceMoment_bound β d K2 K3 K4 μ t hd0 hd.2 hK2 hK3 hK4 ht
      (fun q x hq => hb2 d hd μ q x hq) (fun q x hq => hb3 d hd μ q x hq)
      (fun q x hq => hb4 d hd μ q x hq)
  have key : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      |SKUpper.actualScalarCurvatureA d μ b - SKUpper.actualScalarCurvatureA d μ a| ≤
        β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) * |b - a| := by
    intro a b ha hb hab
    have hI := SKUpper.actualThirdSquare_interval d hdpos μ a b ha hb hab
    have hnorm : ‖∫ t in a..b, SKUpper.actualThirdSquareSourceMoment (Real.sqrt d) μ t‖ ≤
        β ^ 2 * (K4 ^ 2 + 6 * K2 * K3 ^ 2) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hbound t (by
        rw [Set.uIoc_of_le hab] at ht
        exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, hb.2]⟩))
    rw [← hI, Real.norm_eq_abs] at hnorm
    exact hnorm
  refine LipschitzOnWith.of_dist_le' ?_
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have h := key x y hx hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (SKUpper.actualScalarCurvatureA d μ x), abs_sub_comm x y]
    exact h
  · have h := key y x hy hx hxy
    rw [Real.dist_eq, Real.dist_eq]
    exact h
