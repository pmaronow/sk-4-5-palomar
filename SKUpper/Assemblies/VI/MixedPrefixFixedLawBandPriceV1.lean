module
public import SKUpper.Statements.II.SingleProjectionRanks
public import SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route

open private measurable_centeredSelfV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
open private cdfBand_measurable from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
open private centeredSelf_abs_le_one from SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3

private theorem freeRankFiniteForMixedPrefix (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  constructor
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem measurable_mixedPrefixCenteredReadV1 {I : Type} [MeasurableSpace I]
    (D : Trial) (q : I → Level) (sample : I → Sample D)
    (hq : Measurable q) (hs : Measurable sample) :
    Measurable (fun i => centeredSelf D (q i) (sample i)) := by
  let z : I → Level × Sample D := fun i => (q i,sample i)
  have hz : Measurable z := hq.prodMk hs
  change Measurable ((Function.uncurry (centeredSelf D)) ∘ z)
  exact (measurable_centeredSelfV6 D).comp hz

set_option maxHeartbeats 900000 in

theorem mixedPrefixFixedLawBandPriceV1
    (pins : SingleProjectionRanksStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ A p : ℝ, 0 < A ∧ 0 ≤ p ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
        2 ≤ D.N → SectionFive D K tag → ∀ (i j : ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
        (original fresh : Ω → Sample D),
        Measurable original → (P : Measure Ω).map original = physicalLaw D →
        Measurable fresh → (P : Measure Ω).map fresh = physicalLaw D →
      ∀ (f : Level → ℝ), Measurable f → (∀ q, |f q| ≤ 1) →
      ∀ (S : Set (Level × ℝ)) (k : Level → ℝ → ℝ) (V : ℝ),
        RankCoefficientOn D S k V →
        |∫ q, ∫ w, f q * k q w *
            (∫ x, centeredSelf D q (original x) * centeredSelf D (freeQuantile D w) (fresh x)
              ∂(P : Measure Ω))
            ∂((freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D j))
            ∂((freeMeasure D).restrict (cdfBand D i))| ≤
          A * logSize D.N ^ p * ((clockMass D.N D.β D.ρ)⁻¹ + (D.N : ℝ) ^ (-(2 : ℝ))) * V := by
  obtain ⟨A,p,hA,hp,price⟩ := pins β 2 1 hβ (by norm_num) zero_lt_one
  refine ⟨A,p,hA,hp,?_⟩
  intro D K tag hD hN hFive i j Ω _ P original fresh hmO hO hmF hF f hf hb S k V hK
  let Q := (P : Measure Ω)
  let μ := (freeMeasure D).restrict (cdfBand D i)
  let ν := freeRanks D.s
  let B := freeQuantile D ⁻¹' cdfBand D j
  let U := fun q x => unaryProjectionTest D original false q x
  let W := bandRankProjectionTest D j fresh false
  have hQuantile : Measurable (freeQuantile D) :=
    parisiFreeQuantile_measurable D.profile.val D.s
  have hB : MeasurableSet B := hQuantile (cdfBand_measurable D j)
  have hU : Measurable (Function.uncurry U) := by
    change Measurable (fun z : Level × Ω => centeredSelf D z.1 (original z.2))
    exact measurable_mixedPrefixCenteredReadV1 D Prod.fst (original ∘ Prod.snd)
      measurable_fst (hmO.comp measurable_snd)
  have hFresh : Measurable (fun z : ℝ × Ω => centeredSelf D (freeQuantile D z.1) (fresh z.2)) :=
    measurable_mixedPrefixCenteredReadV1 D (freeQuantile D ∘ Prod.fst) (fresh ∘ Prod.snd)
      (hQuantile.comp measurable_fst) (hmF.comp measurable_snd)
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (fun z : ℝ × Ω => if z.1 ∈ B then
      centeredSelf D (freeQuantile D z.1) (fresh z.2) else 0)
    exact hFresh.ite ((measurable_fst : Measurable (Prod.fst : ℝ × Ω → ℝ)) hB) measurable_const
  obtain ⟨S₀,B₀,hS₀,hB₀,hV,hKBound,_⟩ := hK.2.2.2
  have hKCap (q w) : |k q w| ≤ V := (hKBound q w).trans (by linarith)
  have hV₀ : 0 ≤ V := by linarith
  have hWBound (w : ℝ) (x : Ω) : |W w x| ≤ 1 := by
    unfold W bandRankProjectionTest
    split
    · exact centeredSelf_abs_le_one D _ _
    · norm_num
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure ν := freeRankFiniteForMixedPrefix D.s
  have hAnalytic := ((price D K tag hD hN hFive i j Ω P original fresh hmO hO hmF hF
    false hW).1 false f 1 hU hf zero_le_one (.of_forall hb) S k V hK).1
  have hPay := (hAnalytic.2.2 (fun _ => 1) 1 measurable_const (.of_forall (fun _ => abs_one.le))).2
  simp only [one_mul] at hPay
  let g (y : (Level × ℝ) × Ω) : ℝ := k y.1.1 y.1.2 * (f y.1.1 * U y.1.1 y.2) * W y.1.2 y.2
  have hg : Measurable g := by
    let readOriginal : (Level × ℝ) × Ω → Level × Ω := fun x => (x.1.1,x.2)
    let readFresh : (Level × ℝ) × Ω → ℝ × Ω := fun x => (x.1.2,x.2)
    have hReadOriginal : Measurable readOriginal := measurable_fst.fst.prodMk measurable_snd
    have hReadFresh : Measurable readFresh := measurable_fst.snd.prodMk measurable_snd
    have hκ : Measurable ((Function.uncurry k) ∘ (Prod.fst : (Level × ℝ) × Ω → Level × ℝ)) :=
      hK.2.1.comp measurable_fst
    have hMask : Measurable (fun x : (Level × ℝ) × Ω => f x.1.1) := hf.comp measurable_fst.fst
    change Measurable (fun y => ((Function.uncurry k) ∘ Prod.fst) y *
      (f y.1.1 * ((Function.uncurry U) ∘ readOriginal) y) *
      ((Function.uncurry W) ∘ readFresh) y)
    exact (hκ.mul (hMask.mul (hU.comp hReadOriginal))).mul (hW.comp hReadFresh)
  have hInt : Integrable g ((μ.prod ν).prod Q) := by
    apply Integrable.of_bound hg.aestronglyMeasurable V
    exact .of_forall (fun y => by
      simp only [g, Real.norm_eq_abs, abs_mul, U, unaryProjectionTest, Bool.false_eq_true, ite_false]
      calc
        _ ≤ V * (1 * 1) * 1 := by
          exact mul_le_mul (mul_le_mul (hKCap _ _)
            (mul_le_mul (hb _) (centeredSelf_abs_le_one D _ _) (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hV₀)
            (hWBound _ _) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
  have hExchange : (∫ q, ∫ w, ∫ x, g ((q,w),x) ∂Q ∂ν ∂μ) =
      ∫ x, ∫ q, ∫ w, g ((q,w),x) ∂ν ∂μ ∂Q := by
    calc
      _ = ∫ y : Level × ℝ, ∫ x, g (y,x) ∂Q ∂(μ.prod ν) :=
        (integral_prod _ hInt.integral_prod_left).symm
      _ = ∫ x, ∫ y : Level × ℝ, g (y,x) ∂(μ.prod ν) ∂Q :=
        integral_integral_swap hInt
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hInt.prod_left_ae] with x hx
        exact integral_prod _ hx
  have hWeight : (∫ q, ∫ w, ∫ x, g ((q,w),x) ∂Q ∂ν ∂μ) =
      ∫ q, ∫ w, f q * k q w *
        (∫ x, centeredSelf D q (original x) * centeredSelf D (freeQuantile D w) (fresh x) ∂Q)
        ∂ν.restrict B ∂μ := by
    congr 1
    funext q
    rw [← integral_indicator hB]
    congr 1
    funext w
    by_cases h : w ∈ B
    · rw [indicator_of_mem h, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      have h' : freeQuantile D w ∈ cdfBand D j := h
      simp only [g, U, W, bandRankProjectionTest, unaryProjectionTest, Bool.false_eq_true, ite_false,
        ite_eq_left h']
      ring
    · rw [indicator_of_notMem h]
      have h' : freeQuantile D w ∉ cdfBand D j := h
      simp [g, W, bandRankProjectionTest, h']
  rw [← hWeight, hExchange]
  simpa only [g,U,W,mul_one] using hPay

end SKUpper.Route
