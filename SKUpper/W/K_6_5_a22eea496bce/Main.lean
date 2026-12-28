module
public import SKUpper.Statements.III.SingleForkResponse
public import SKUpper.Statements.III.PositiveTaylorPrice
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Statements.I.MiddleTrialConstruction
public import SKUpper.Statements.I.OrdinaryScalarExcess
public import SKUpper.Statements.I.OrdinaryShell
public import SKUpper.Statements.III.SingleForkRemainder

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

theorem singleForkRemainder_of_deps :
    SingleForkResponseStatement → PositiveTaylorPriceStatement → HardTrialBudgetStatement →
    MiddleTrialConstructionStatement → OrdinaryScalarExcessStatement → OrdinaryShellStatement →
    SingleForkRemainderStatement := by
  intro _ hprice _ _ _ _
  rcases hprice with ⟨hthird, hfourth, hactual⟩
  refine ⟨hactual, ?_⟩
  intro β widthConstant fourthConstant domination hβ hwidth hfourthPos hdomPos
  obtain ⟨C3, hC3, hthird⟩ := hthird β widthConstant fourthConstant domination
    hβ hwidth hfourthPos hdomPos
  obtain ⟨C4, hC4, hfourth⟩ := hfourth β widthConstant fourthConstant domination
    hβ hwidth hfourthPos hdomPos
  let C := C3 * (2 + fourthConstant) + C4 + C3 + C4 + fourthConstant + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D K trial hD hDomain hCriterion j Λ hpres hdom
  let ν : Measure Level := Λ.totalVariation
  let diag : Level → Level × Level := fun p => (p, p)
  let π : Measure (Level × Level) := ν.map diag
  let L := logSize D.N
  let Δ := comparisonWidth D trial widthConstant widthConstant
  let v := bandValue D.s j
  let M := clockMass D.N D.β D.ρ
  have hN : 2 ≤ D.N := hDomain.2.1
  have hβD : 1 < D.β := by rw [hD]; exact hβ
  have hρ : 0 < D.ρ := by
    rcases hDomain with ⟨_, _, hSection⟩
    cases trial with
    | ordinary =>
        have h : 1 < D.β ∧ 2 ≤ D.N ∧ Ordinary D ∧ 0 < D.ρ ∧ D.ρ < 1 ∧
            1 ≤ clockMass D.N D.β D.ρ := by
          simpa [SectionFive] using hSection
        exact h.2.2.2.1
    | hard =>
        have h : 1 < D.β ∧ 2 ≤ D.N ∧ Standing K D.N ∧
            D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff) ∧ HardTrial D := by
          simpa [SectionFive] using hSection
        have hstart : 0 < hardStart D.N := by
          unfold hardStart endpointWidth
          positivity
        exact lt_of_lt_of_le hstart h.2.2.2.1.1
    | middle =>
        have h : 1 < D.β ∧ 2 ≤ D.N ∧ Standing K D.N ∧
            D.ρ ∈ Icc (middleStart D.N K.cutoff) (stableStart D.N) ∧ MiddleTrial D := by
          simpa [SectionFive] using hSection
        have hstart : 0 < hardStart D.N := by
          unfold hardStart endpointWidth
          positivity
        rcases h.2.2.1 with ⟨_, _, _, hlt, _⟩
        exact lt_of_lt_of_le (lt_trans hstart hlt) h.2.2.2.1.1
  have hM : 0 < M := by
    dsimp [M, clockMass, fieldSpeed]
    positivity
  have hv : 0 < v := by
    dsimp [v, bandValue]
    exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hL : 1 ≤ L := by
    dsimp [L, logSize]
    have hNnonneg : (0 : ℝ) ≤ (D.N : ℝ) := by positivity
    have harg : (1 : ℝ) ≤ 2 + (D.N : ℝ) := by linarith
    linarith [Real.log_nonneg harg]
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hΔ : 0 ≤ Δ := by
    cases trial with
    | ordinary =>
        have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
          unfold scalarExcess
          rw [Paper.parisiPDEValue_eq_finiteStep D.β D.positiveBeta.ne' 0]
          exact sub_nonneg.mpr
            (Paper.parisiValue_le_parisiPDEFunctional D.β D.positiveBeta.ne' 0 D.profile.val)
        have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
          le_min zero_le_one (Real.rpow_nonneg hexcess _)
        have hpow : 0 ≤ logSize D.N ^ widthConstant :=
          Real.rpow_nonneg (by linarith [hL]) _
        have hraw : 0 ≤ uninflatedWidth D := by
          unfold uninflatedWidth
          have hs : 0 ≤ D.s := D.floorRange.1.le
          have hNinv : 0 ≤ (D.N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
          exact add_nonneg (add_nonneg hs hroot) hNinv
        dsimp [Δ, comparisonWidth]
        exact mul_nonneg (mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hwidth) hpow) hraw
    | hard =>
        have hbase : 0 ≤ baseDefect D.N D.β D.ρ := by
          unfold baseDefect
          exact Real.rpow_nonneg hM.le _
        have hwidthHard : 0 ≤ baseDefect D.N D.β D.ρ ^ (1 / 5 : ℝ) :=
          Real.rpow_nonneg hbase _
        have hpow : 0 ≤ logSize D.N ^ widthConstant :=
          Real.rpow_nonneg (by linarith [hL]) _
        have hraw : 0 ≤ D.s + baseDefect D.N D.β D.ρ ^ (1 / 5 : ℝ) + (D.N : ℝ)⁻¹ := by
          have hs : 0 ≤ D.s := D.floorRange.1.le
          have hNinv : 0 ≤ (D.N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
          exact add_nonneg (add_nonneg hs hwidthHard) hNinv
        dsimp [Δ, comparisonWidth]
        exact mul_nonneg (mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hwidth) hpow) hraw
    | middle =>
        have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
          unfold scalarExcess
          rw [Paper.parisiPDEValue_eq_finiteStep D.β D.positiveBeta.ne' 0]
          exact sub_nonneg.mpr
            (Paper.parisiValue_le_parisiPDEFunctional D.β D.positiveBeta.ne' 0 D.profile.val)
        have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
          le_min zero_le_one (Real.rpow_nonneg hexcess _)
        have hpow : 0 ≤ logSize D.N ^ widthConstant :=
          Real.rpow_nonneg (by linarith [hL]) _
        have hraw : 0 ≤ uninflatedWidth D := by
          unfold uninflatedWidth
          have hs : 0 ≤ D.s := D.floorRange.1.le
          have hNinv : 0 ≤ (D.N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
          exact add_nonneg (add_nonneg hs hroot) hNinv
        dsimp [Δ, comparisonWidth]
        exact mul_nonneg (mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hwidth) hpow) hraw
  have hpowL : ∀ a : ℝ, 0 ≤ L ^ a := fun a => Real.rpow_nonneg (le_of_lt hLpos) a
  have hdiagMeas : Measurable diag := by
    dsimp [diag]
    fun_prop
  have hpresMeas : MeasurableSet {p : Level | prescribedOriginal D p} := by
    have hphysical : MeasurableSet (physicalInterior : Set Level) := by
      unfold physicalInterior
      have hgt : MeasurableSet {p : Level | (0 : ℝ) < (p : ℝ)} :=
        isOpen_Ioi.measurableSet.preimage measurable_subtype_coe
      have hlt : MeasurableSet {p : Level | (p : ℝ) < 1} :=
        isOpen_Iio.measurableSet.preimage measurable_subtype_coe
      simpa [Set.setOf_and] using hgt.inter hlt
    have hsupport : MeasurableSet (freeSupport D) := by
      exact (freeMeasure D).isClosed_support.measurableSet
    simpa [prescribedOriginal] using hphysical.inter hsupport
  have hpairMeas : MeasurableSet
      {z : Level × Level | prescribedOriginal D z.1 ∧ z.1 = z.2} := by
    have hfstMeas : MeasurableSet {z : Level × Level | prescribedOriginal D z.1} :=
      hpresMeas.preimage measurable_fst
    have heqMeas : MeasurableSet {z : Level × Level | z.1 = z.2} := by
      measurability
    exact hfstMeas.inter heqMeas
  have hpresDiag : ∀ᵐ z ∂π, prescribedOriginal D z.1 ∧ z.1 = z.2 := by
    change ∀ᵐ z ∂(ν.map diag), prescribedOriginal D z.1 ∧ z.1 = z.2
    rw [ae_map_iff hdiagMeas.aemeasurable hpairMeas]
    filter_upwards [hpres] with p hp
    simpa [diag] using And.intro hp (show (p : Level) = p by rfl)
  have hfst : π.map Prod.fst = ν := by
    dsimp [π]
    rw [Measure.map_map measurable_fst hdiagMeas]
    have hcomp : Prod.fst ∘ diag = id := by funext p; rfl
    rw [hcomp, Measure.map_id]
  have hsnd : π.map Prod.snd = ν := by
    dsimp [π]
    rw [Measure.map_map measurable_snd hdiagMeas]
    have hcomp : Prod.snd ∘ diag = id := by funext p; rfl
    rw [hcomp, Measure.map_id]
  have hpriceDomain : TaylorPriceDomain D .oneOriginal j domination π := by
    refine ⟨inferInstance, hpresDiag, ?_, ?_⟩
    · rw [hfst]
      exact hdom
    · rw [hsnd]
      exact hdom
  have hthirdApplied := hthird D K trial hD hDomain hCriterion .oneOriginal j π hpriceDomain
  rcases hthirdApplied with ⟨hCubInt, hCubBound⟩
  have hfourthApplied := hfourth D K trial hD hDomain hCriterion .oneOriginal j π hpriceDomain
  rcases hfourthApplied with ⟨hPureInt, hRestInt, hFourthBound⟩
  have hCubBoundPair :
      (∫ z, |activeCubic D .oneOriginal z.1 z.2 1 true| ∂π) ≤
        C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant := by
    simpa [L, TaylorScalePrice] using hCubBound
  have hFourthBoundPair :
      (∫ z, |pureFourthTaylorPrice D .oneOriginal z.1 z.2| +
        |restoredFourthTaylorPrice D .oneOriginal z.1 z.2| ∂π) ≤
        C4 * L ^ C4 / M := by
    simpa [L, M, TaylorScalePrice] using hFourthBound
  have hCubComp : Integrable (fun p : Level => activeCubic D .oneOriginal p p 1 true) ν := by
    have h := (integrable_map_measure hCubInt.aestronglyMeasurable hdiagMeas.aemeasurable).1 hCubInt
    simpa [diag, Function.comp_def] using h
  have hPureComp : Integrable (fun p : Level => pureFourthTaylorPrice D .oneOriginal p p) ν := by
    have h := (integrable_map_measure hPureInt.aestronglyMeasurable hdiagMeas.aemeasurable).1 hPureInt
    simpa [diag, Function.comp_def] using h
  have hRestComp : Integrable (fun p : Level => restoredFourthTaylorPrice D .oneOriginal p p) ν := by
    have h := (integrable_map_measure hRestInt.aestronglyMeasurable hdiagMeas.aemeasurable).1 hRestInt
    simpa [diag, Function.comp_def] using h
  have hFint : Integrable (fun p : Level => signedHigherRemainder D .oneOriginal p p) ν := by
    change Integrable (fun p =>
      (activeCubic D .oneOriginal p p 1 true + pureFourthTaylorPrice D .oneOriginal p p) +
        restoredFourthTaylorPrice D .oneOriginal p p) ν
    exact (hCubComp.add hPureComp).add hRestComp
  have hCubMap :
      (∫ p, |activeCubic D .oneOriginal p p 1 true| ∂ν) =
        ∫ z, |activeCubic D .oneOriginal z.1 z.2 1 true| ∂π := by
    have h := MeasureTheory.integral_map hdiagMeas.aemeasurable hCubInt.abs.aestronglyMeasurable
    simpa [diag, π] using h.symm
  have hfourthMap :
      (∫ p, |pureFourthTaylorPrice D .oneOriginal p p| +
        |restoredFourthTaylorPrice D .oneOriginal p p| ∂ν) =
        ∫ z, |pureFourthTaylorPrice D .oneOriginal z.1 z.2| +
          |restoredFourthTaylorPrice D .oneOriginal z.1 z.2| ∂π := by
    have h := MeasureTheory.integral_map hdiagMeas.aemeasurable
      (hPureInt.abs.aestronglyMeasurable.add hRestInt.abs.aestronglyMeasurable)
    simpa [diag, π] using h.symm
  have hQupper :
      (∫ p, |signedHigherRemainder D .oneOriginal p p| ∂ν) ≤
        (∫ p, |activeCubic D .oneOriginal p p 1 true| ∂ν) +
          (∫ p, |pureFourthTaylorPrice D .oneOriginal p p| +
            |restoredFourthTaylorPrice D .oneOriginal p p| ∂ν) := by
    have hsumInt : Integrable
        (fun p : Level => |activeCubic D .oneOriginal p p 1 true| +
          (|pureFourthTaylorPrice D .oneOriginal p p| +
            |restoredFourthTaylorPrice D .oneOriginal p p|)) ν :=
      hCubComp.abs.add (hPureComp.abs.add hRestComp.abs)
    have hpoint : ∀ p : Level,
        |signedHigherRemainder D .oneOriginal p p| ≤
          |activeCubic D .oneOriginal p p 1 true| +
            (|pureFourthTaylorPrice D .oneOriginal p p| +
              |restoredFourthTaylorPrice D .oneOriginal p p|) := by
      intro p
      rw [signedHigherRemainder]
      calc
        |activeCubic D .oneOriginal p p 1 true +
            pureFourthTaylorPrice D .oneOriginal p p +
            restoredFourthTaylorPrice D .oneOriginal p p|
            ≤ |activeCubic D .oneOriginal p p 1 true +
                pureFourthTaylorPrice D .oneOriginal p p| +
                |restoredFourthTaylorPrice D .oneOriginal p p| := abs_add_le _ _
        _ ≤ (|activeCubic D .oneOriginal p p 1 true| +
              |pureFourthTaylorPrice D .oneOriginal p p|) +
              |restoredFourthTaylorPrice D .oneOriginal p p| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = |activeCubic D .oneOriginal p p 1 true| +
              (|pureFourthTaylorPrice D .oneOriginal p p| +
                |restoredFourthTaylorPrice D .oneOriginal p p|) := by ring
    calc
      _ ≤ ∫ p, |activeCubic D .oneOriginal p p 1 true| +
          (|pureFourthTaylorPrice D .oneOriginal p p| +
            |restoredFourthTaylorPrice D .oneOriginal p p|) ∂ν :=
          integral_mono_ae hFint.abs hsumInt (Filter.Eventually.of_forall hpoint)
      _ = _ := by
        calc
          _ = (∫ p, |activeCubic D .oneOriginal p p 1 true| ∂ν) +
              (∫ p, |pureFourthTaylorPrice D .oneOriginal p p| +
                |restoredFourthTaylorPrice D .oneOriginal p p| ∂ν) := by
                simpa using integral_add hCubComp.abs (hPureComp.abs.add hRestComp.abs)
          _ = _ := by
                simpa using integral_add hPureComp.abs hRestComp.abs
  have hscale_ge : 1 / M ≤ TaylorScalePrice D trial .oneOriginal j widthConstant := by
    have hscale : TaylorScalePrice D trial .oneOriginal j widthConstant = (1 + Δ / v) / M := by
      simp [TaylorScalePrice, Δ, v, M]
    rw [hscale]
    have hdiv : 0 ≤ Δ / v := div_nonneg hΔ hv.le
    exact (div_le_div_iff_of_pos_right hM).2 (by linarith)
  have hscale_inv : M⁻¹ ≤ TaylorScalePrice D trial .oneOriginal j widthConstant := by
    simpa [one_div] using hscale_ge
  have hCubBoundSource :
      (∫ p, |activeCubic D .oneOriginal p p 1 true| ∂ν) ≤
        C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant := by
    rw [hCubMap]
    exact hCubBoundPair
  have hFourthBoundSource :
      (∫ p, |pureFourthTaylorPrice D .oneOriginal p p| +
        |restoredFourthTaylorPrice D .oneOriginal p p| ∂ν) ≤ C4 * L ^ C4 / M := by
    rw [hfourthMap]
    exact hFourthBoundPair
  have hFourthScale :
      C4 * L ^ C4 / M ≤ C4 * L ^ C4 * TaylorScalePrice D trial .oneOriginal j widthConstant := by
    calc
      C4 * L ^ C4 / M = C4 * L ^ C4 * M⁻¹ := by ring
      _ ≤ C4 * L ^ C4 * TaylorScalePrice D trial .oneOriginal j widthConstant :=
        mul_le_mul_of_nonneg_left hscale_inv (by positivity)
  have hLpowC3 : L ^ C3 ≤ L ^ C := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    dsimp [C]
    nlinarith [mul_nonneg hC3.le (by linarith : 0 ≤ 2 + fourthConstant)]
  have hLpowC4 : L ^ C4 ≤ L ^ C := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    dsimp [C]
    nlinarith [mul_nonneg hC3.le (by linarith : 0 ≤ 2 + fourthConstant)]
  have hmain :
      (∫ p, |signedHigherRemainder D .oneOriginal p p| ∂ν) ≤
        C * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant := by
    have hcoeff : 0 ≤ C3 * L ^ C3 := by positivity
    have hcoeff4 : 0 ≤ C4 * L ^ C4 := by positivity
    have hscale_nonneg : 0 ≤ TaylorScalePrice D trial .oneOriginal j widthConstant :=
      le_trans (by positivity) hscale_ge
    calc
      _ ≤ C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant +
          C4 * L ^ C4 * TaylorScalePrice D trial .oneOriginal j widthConstant := by
            apply hQupper.trans
            exact add_le_add hCubBoundSource (le_trans hFourthBoundSource hFourthScale)
      _ ≤ (C3 + C4) * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant := by
            have hpow3 := mul_le_mul_of_nonneg_right hLpowC3 hscale_nonneg
            have hpow4 := mul_le_mul_of_nonneg_right hLpowC4 hscale_nonneg
            have hterm3 : C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant ≤
                C3 * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant := by
              calc
                _ = C3 * (L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant) := by ring
                _ ≤ C3 * (L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant) :=
                  mul_le_mul_of_nonneg_left hpow3 hC3.le
                _ = _ := by ring
            have hterm4 : C4 * L ^ C4 * TaylorScalePrice D trial .oneOriginal j widthConstant ≤
                C4 * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant := by
              calc
                _ = C4 * (L ^ C4 * TaylorScalePrice D trial .oneOriginal j widthConstant) := by ring
                _ ≤ C4 * (L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant) :=
                  mul_le_mul_of_nonneg_left hpow4 hC4.le
                _ = _ := by ring
            calc
              _ ≤ C3 * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant +
                  C4 * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant :=
                    add_le_add hterm3 hterm4
              _ = _ := by ring
      _ ≤ C * L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant := by
            have hcoeffsum : C3 + C4 ≤ C := by
              dsimp [C]
              nlinarith [mul_nonneg hC3.le (by linarith : 0 ≤ 2 + fourthConstant)]
            calc
              _ = (C3 + C4) * (L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant) := by ring
              _ ≤ C * (L ^ C * TaylorScalePrice D trial .oneOriginal j widthConstant) :=
                mul_le_mul_of_nonneg_right hcoeffsum (by positivity)
              _ = _ := by ring
  have hDeltaSq : Δ ^ 2 ≤ fourthConstant * L ^ fourthConstant := by
    have hcriterion : Δ ^ 2 / D.s ≤ fourthConstant * L ^ fourthConstant := by
      simpa [TaylorFourthCriterion, Δ, L] using hCriterion
    have hcriterion' := (div_le_iff₀ D.floorRange.1).mp hcriterion
    have hsle : D.s ≤ 1 := le_trans D.floorRange.2 (by norm_num)
    have hrhs : 0 ≤ fourthConstant * L ^ fourthConstant := by positivity
    calc
      Δ ^ 2 ≤ (fourthConstant * L ^ fourthConstant) * D.s := hcriterion'
      _ ≤ fourthConstant * L ^ fourthConstant := by
        nlinarith [mul_nonneg hrhs (sub_nonneg.mpr hsle)]
  have hDeltaBound : Δ ≤ 1 + fourthConstant * L ^ fourthConstant := by
    have hbasic : Δ ≤ 1 + Δ ^ 2 := by nlinarith [sq_nonneg (Δ - 1 / 2)]
    linarith
  have hpowFourthOne : 1 ≤ L ^ fourthConstant := Real.one_le_rpow hL hfourthPos.le
  have hden : 0 < M * v := mul_pos hM hv
  have hscaleExpr : TaylorScalePrice D trial .oneOriginal j widthConstant = (1 + Δ / v) / M := by
    simp [TaylorScalePrice, Δ, v, M]
  have hscaleEq :
      TaylorScalePrice D trial .oneOriginal j widthConstant = (v + Δ) / (M * v) := by
    rw [hscaleExpr]
    field_simp [ne_of_gt hM, ne_of_gt hv]
  have hpowC3Fourth : L ^ C3 * L ^ fourthConstant = L ^ (C3 + fourthConstant) := by
    rw [← Real.rpow_add hLpos]
  have hCprod : 0 ≤ C3 * (2 + fourthConstant) :=
    mul_nonneg hC3.le (by linarith [hfourthPos.le])
  have hExp : C3 + fourthConstant ≤ C := by
    dsimp [C]
    linarith [hCprod]
  have hExpPow : L ^ (C3 + fourthConstant) ≤ L ^ C :=
    Real.rpow_le_rpow_of_exponent_le hL hExp
  have hCoeffCubic : C3 * (2 + fourthConstant) ≤ C := by
    dsimp [C]
    linarith [hCprod, hC3.le, hC4.le, hfourthPos.le]
  have hCoeffFourth : C4 ≤ C := by
    dsimp [C]
    linarith [hCprod, hC3.le, hC4.le, hfourthPos.le]
  have hnumerator : ∀ hvle : v ≤ 1,
      v + Δ ≤ (2 + fourthConstant) * L ^ fourthConstant := by
    intro hvle
    have htwo' := mul_le_mul_of_nonneg_left hpowFourthOne
      (show 0 ≤ (2 : ℝ) by norm_num)
    have htwo : 2 ≤ 2 * L ^ fourthConstant := by simpa using htwo'
    calc
      v + Δ ≤ 2 + fourthConstant * L ^ fourthConstant := by
        linarith [hvle, hDeltaBound]
      _ ≤ 2 * L ^ fourthConstant + fourthConstant * L ^ fourthConstant := by
        linarith [htwo]
      _ = (2 + fourthConstant) * L ^ fourthConstant := by ring
  have hCubImproved :
      v ≤ 1 →
      C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant ≤
        C3 * (2 + fourthConstant) * L ^ (C3 + fourthConstant) / (M * v) := by
    intro hvle
    have hnumerator := hnumerator hvle
    rw [hscaleEq]
    have hcoeff : 0 ≤ C3 * L ^ C3 := mul_nonneg hC3.le (hpowL C3)
    calc
      C3 * L ^ C3 * ((v + Δ) / (M * v)) =
          (C3 * L ^ C3 * (v + Δ)) / (M * v) := by ring
      _ ≤ (C3 * L ^ C3 * ((2 + fourthConstant) * L ^ fourthConstant)) / (M * v) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnumerator hcoeff) hden.le
      _ = C3 * (2 + fourthConstant) * L ^ (C3 + fourthConstant) / (M * v) := by
        calc
          _ = C3 * (2 + fourthConstant) * (L ^ C3 * L ^ fourthConstant) / (M * v) := by ring
          _ = _ := by rw [← Real.rpow_add hLpos]
  have hFourthImproved :
      v ≤ 1 → C4 * L ^ C4 / M ≤ C4 * L ^ C / (M * v) := by
    intro hvle
    have hfourthInv : 1 / M ≤ 1 / (M * v) := by
      apply one_div_le_one_div_of_le hden
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hvle hM.le
    calc
      C4 * L ^ C4 / M = C4 * L ^ C4 * (1 / M) := by ring
      _ ≤ C4 * L ^ C * (1 / M) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpowC4 hC4.le)
          (by positivity)
      _ ≤ C4 * L ^ C * (1 / (M * v)) :=
        mul_le_mul_of_nonneg_left hfourthInv (by positivity)
      _ = C4 * L ^ C / (M * v) := by ring
  have himproved : ∀ hvle : v ≤ 1,
      (∫ p, |signedHigherRemainder D .oneOriginal p p| ∂ν) ≤
        C * L ^ C / (M * v) := by
    intro hvle
    have hnumerator := hnumerator hvle
    have hfourthInv : 1 / M ≤ 1 / (M * v) := by
      apply one_div_le_one_div_of_le hden
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hvle hM.le
    have hCubImproved' := hCubImproved hvle
    have hFourthImproved' := hFourthImproved hvle
    have hCubExp :
        C3 * (2 + fourthConstant) * L ^ (C3 + fourthConstant) / (M * v) ≤
          C3 * (2 + fourthConstant) * L ^ C / (M * v) := by
      apply div_le_div_of_nonneg_right ?_ hden.le
      exact mul_le_mul_of_nonneg_left hExpPow (by positivity)
    have hsum :
        (∫ p, |signedHigherRemainder D .oneOriginal p p| ∂ν) ≤
          C3 * (2 + fourthConstant) * L ^ C / (M * v) + C4 * L ^ C / (M * v) := by
      calc
        _ ≤ C3 * L ^ C3 * TaylorScalePrice D trial .oneOriginal j widthConstant +
            C4 * L ^ C4 / M := hQupper.trans (add_le_add hCubBoundSource hFourthBoundSource)
        _ ≤ C3 * (2 + fourthConstant) * L ^ (C3 + fourthConstant) / (M * v) +
            C4 * L ^ C / (M * v) := add_le_add hCubImproved' hFourthImproved'
        _ ≤ _ := add_le_add hCubExp le_rfl
    have hcoeff : C3 * (2 + fourthConstant) + C4 ≤ C := by
      dsimp [C]
      linarith [hC3.le, hC4.le, hfourthPos.le]
    calc
      _ ≤ C3 * (2 + fourthConstant) * L ^ C / (M * v) +
          C4 * L ^ C / (M * v) := hsum
      _ = (C3 * (2 + fourthConstant) + C4) * L ^ C / (M * v) := by ring
      _ ≤ C * L ^ C / (M * v) := by
        apply div_le_div_of_nonneg_right ?_ hden.le
        exact mul_le_mul_of_nonneg_right hcoeff (hpowL C)
  refine ⟨?_, ?_, ?_⟩
  · simpa [ν] using hFint
  · simpa [L, ν] using hmain
  · intro hvle
    simpa [L, M, v, ν] using himproved hvle

end SKUpper
