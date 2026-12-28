module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import SKUpper.MarkedAdapters.EuclideanParameterJetsV4
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.Marked.SubdivisionObservedRecords
import QuantitativePaper.NormalizedExponentialObservableJets
import Mathlib.Data.Nat.Choose.Sum
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Topology NNReal ENNReal ContDiff BigOperators

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private continuationLogDensity measurable_continuationLogDensity
  continuation_reference_density measurable_readTreeTest rootWeight_heatBounds incident_axis_admissible
  from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

@[no_expose] def ContinuationSpatialLogControlV4 : Prop := by
  exact ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (d : ℕ) (q : ℕ → Level), Antitone q → ∀ T : FiniteTerminalGenealogy d,
      ∃ K : ℝ≥0, ∀ x y,
        let L := fun g : EuclideanSpace ℝ (Edge m) => continuationLogDensity R (WithLp.ofLp g) q T x y
        ContDiff ℝ 2 L ∧ (∀ g, ‖fderiv ℝ L g‖ ≤ K) ∧ (∀ g, ‖fderiv ℝ (fderiv ℝ L) g‖ ≤ K)

theorem normalized_exponential_integral_jetsV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (L : EuclideanSpace ℝ I → Ω → ℝ) (P : Ω → ℝ)
    (mL : Measurable (fun p : Ω × EuclideanSpace ℝ I => L p.2 p.1))
    (mP : Measurable P) (A : ℝ) (hA : 0 ≤ A) (hP : ∀ y, ‖P y‖ ≤ A) (K : ℝ≥0)
    (hL : ∀ y, ContDiff ℝ 2 (fun g => L g y) ∧
      (∀ g, ‖fderiv ℝ (fun u => L u y) g‖ ≤ K) ∧
      (∀ g, ‖fderiv ℝ (fderiv ℝ (fun u => L u y)) g‖ ≤ K))
    (hInt : ∀ g, Integrable (fun y => Real.exp (L g y)) μ)
    (hOne : ∀ g, (∫ y, Real.exp (L g y) ∂μ) = 1) :
    let H := fun g => ∫ y, Real.exp (L g y) * P y ∂μ
    ContDiff ℝ 2 H ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ 2, ∀ g, ‖iteratedFDeriv ℝ j H g‖ ≤ B := by
  let C := 1 + (K : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs (y : Ω) : ContDiff ℝ 2 (fun g => Real.exp (L g y) * P y) :=
    (hL y).1.exp.mul contDiff_const
  have hm : Measurable (fun p : Ω × EuclideanSpace ℝ I => Real.exp (L p.2 p.1) * P p.1) :=
    mL.exp.mul (mP.comp measurable_fst)
  have hK (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ 2) (g : EuclideanSpace ℝ I) (y : Ω) :
      ‖iteratedFDeriv ℝ j (fun u => L u y) g‖ ≤ C ^ j := by
    interval_cases j
    · rw [norm_iteratedFDeriv_one,pow_one]
      exact ((hL y).2.1 g).trans (by dsimp [C]; linarith)
    · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      exact ((hL y).2.2 g).trans (by dsimp [C]; nlinarith [K.coe_nonneg, sq_nonneg (K : ℝ)])
  have hV (j : ℕ) (hj : j ≤ 2) (g : EuclideanSpace ℝ I) (y : Ω) :
      ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ I => P y) g‖ ≤ A * C ^ j := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hP y
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  have hLip (y : Ω) : LipschitzWith K (fun g => L g y) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hL y).1.differentiable (by norm_num)) (hL y).2.1
  have hMeas (j : ℕ) (hj : j ≤ 2) (g : EuclideanSpace ℝ I) :
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ j (fun u => Real.exp (L u y) • P y) g) μ := by
    simpa only [smul_eq_mul,Function.comp_def,id_eq] using
      ((stronglyMeasurable_euclideanIteratedFDeriv_familyV4 _ hm (n := 2) hs j hj).comp_measurable
        (measurable_id.prodMk (measurable_const (a := g)))).aestronglyMeasurable
  have hMoment (g : EuclideanSpace ℝ I) : (∫ y, Real.exp (L g y) * A ∂μ) ≤ A := by
    rw [integral_mul_const,hOne,one_mul]
  obtain ⟨hsmooth,hbound⟩ := exponentialParameterizedExpectation_jets
    (E := EuclideanSpace ℝ I) (F := ℝ) (Ω := Ω) 2 μ L (fun _ y => P y) C A
    (fun _ => A) hC (fun _ => hA) (fun y => (hL y).1) (fun _ => contDiff_const) ⟨K,hLip⟩
    hK hV hMeas (fun g => (hInt g).mul_const A) hMoment
  let B := (∑ j ∈ Finset.range 3, exponentialObservableJetCoefficient j C) * A
  refine ⟨by simpa [smul_eq_mul] using hsmooth, B, by
    dsimp [B]; exact mul_nonneg (Finset.sum_nonneg fun j _ => exponentialObservableJetCoefficient_nonneg j C hC) hA, ?_⟩
  intro j hj g
  have hb := Finset.single_le_sum (fun i (_ : i ∈ Finset.range 3) => exponentialObservableJetCoefficient_nonneg i C hC)
    (Finset.mem_range.mpr (by omega : j < 3))
  simpa only [smul_eq_mul] using (hbound j hj g).trans (mul_le_mul_of_nonneg_right hb hA)

theorem continuation_integral_jetsV4 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    (P : RowRecords m T → ℝ) (hmP : Measurable P) (A : ℝ) (hA : 0 ≤ A) (hP : ∀ y, ‖P y‖ ≤ A)
    (hJets : ContinuationSpatialLogControlV4) :
    let H := fun g : EuclideanSpace ℝ (Edge m) => ∫ y, P y ∂treeContinuation R (WithLp.ofLp g) q T x
    ContDiff ℝ 2 H ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ 2, ∀ g, ‖iteratedFDeriv ℝ j H g‖ ≤ B := by
  let μ := referenceContinuation m T
  let L := fun (g : EuclideanSpace ℝ (Edge m)) y => continuationLogDensity R (WithLp.ofLp g) q T x y
  let ν := fun g : EuclideanSpace ℝ (Edge m) => treeContinuation R (WithLp.ofLp g) q T x
  let f := fun g y => ENNReal.ofReal (Real.exp (L g y))
  have hClock : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hMeas : Measurable (fun p : RowRecords m T × EuclideanSpace ℝ (Edge m) => L p.2 p.1) :=
    (measurable_continuationLogDensity R q T hClock).comp
      ((((WithLp.measurable_ofLp 2 (Couplings m)).comp measurable_snd).prodMk measurable_const).prodMk measurable_fst)
  have hf (g : EuclideanSpace ℝ (Edge m)) : Measurable (f g) :=
    (hMeas.comp (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal
  have hEq (g : EuclideanSpace ℝ (Edge m)) : ν g = μ.withDensity (f g) :=
    continuation_reference_density R q T hClock (WithLp.ofLp g) x
  let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR q hq T
  have hν (g : EuclideanSpace ℝ (Edge m)) : IsProbabilityMeasure (ν g) := by
    dsimp only [ν]
    rw [← SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR q hq T (WithLp.ofLp g,x)]
    infer_instance
  have hmass (g : EuclideanSpace ℝ (Edge m)) : (∫⁻ y, f g y ∂μ) = 1 := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hEq]
    let := hν g
    exact measure_univ
  have hInt (g : EuclideanSpace ℝ (Edge m)) : Integrable (fun y => Real.exp (L g y)) μ := by
    have h := integrable_toReal_of_lintegral_ne_top (hf g).aemeasurable (by rw [hmass]; exact ENNReal.one_ne_top)
    simpa only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have hOne (g : EuclideanSpace ℝ (Edge m)) : (∫ y, Real.exp (L g y) ∂μ) = 1 := by
    calc
      _ = (∫ y, (1 : ℝ) ∂ν g) := by
        rw [hEq,integral_withDensity_eq_integral_toReal_smul (hf g) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,mul_one]
      _ = 1 := by let := hν g; simp
  have he : (fun g => ∫ y, P y ∂ν g) = fun g => ∫ y, Real.exp (L g y) * P y ∂μ := by
    funext g
    rw [hEq,integral_withDensity_eq_integral_toReal_smul (hf g) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]
  obtain ⟨K,hK⟩ := hJets m R hR d q hq T
  change ContDiff ℝ 2 (fun g => ∫ y, P y ∂ν g) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ 2, ∀ g, ‖iteratedFDeriv ℝ j (fun u => ∫ y, P y ∂ν u) g‖ ≤ B
  rw [he]
  exact normalized_exponential_integral_jetsV4 μ L P hMeas hmP A hA hP K (hK x) hInt hOne

private theorem gaussianHeatBounds_mul_bounded_jets {I : Type} [Fintype I]
    (Z H : EuclideanSpace ℝ I → ℝ) (hZ : GaussianHeatBounds Z) (hH : ContDiff ℝ 2 H)
    (A : ℝ) (hA : 0 ≤ A) (hbH : ∀ j ≤ 2, ∀ g, ‖iteratedFDeriv ℝ j H g‖ ≤ A) :
    GaussianHeatBounds (fun g => Z g * H g) := by
  obtain ⟨hZ, B, K, hB, hK, h0, h1, h2⟩ := hZ
  have hbZ (j : ℕ) (hj : j ≤ 2) (g : EuclideanSpace ℝ I) :
      ‖iteratedFDeriv ℝ j Z g‖ ≤ B * Real.exp (K * ‖g‖) := by
    interval_cases j
    · simpa only [norm_iteratedFDeriv_zero] using h0 g
    · simpa only [norm_iteratedFDeriv_one] using h1 g
    · simpa only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using h2 g
  have hb (j : ℕ) (hj : j ≤ 2) (g : EuclideanSpace ℝ I) :
      ‖iteratedFDeriv ℝ j (fun u => Z u * H u) g‖ ≤ (4 * B * A) * Real.exp (K * ‖g‖) := by
    apply (norm_iteratedFDeriv_mul_le hZ hH g (by exact_mod_cast hj)).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ((B * Real.exp (K * ‖g‖)) * A) := by
        apply Finset.sum_le_sum
        intro i hi
        have hj' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hbZ i (hj'.trans hj) g) (hbH (j-i) ((Nat.sub_le _ _).trans hj) g)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
        have hh : (2 : ℝ)^j ≤ 4 := by interval_cases j <;> norm_num
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  refine ⟨hZ.mul hH, 4*B*A, K, by positivity, hK, ?_, ?_, ?_⟩
  · intro x; simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide) x
  · intro x; simpa only [norm_iteratedFDeriv_one] using hb 1 (by decide) x
  · intro x; simpa only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using hb 2 le_rfl x

theorem weightedNumeratorControl_of_continuationLogV4 (hJets : ContinuationSpatialLogControlV4) :
    WeightedNumeratorControlV4 := by
  intro D K tag domain ζ color X _
  let R := incidentOnlyRow D ζ color 1
  let G := X.history.original
  let P := readTreeTest D G X.test
  have hR : AdmissibleRow R := incident_axis_admissible D ζ color
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1) 1
  obtain ⟨A,hA⟩ := (Set.finite_range fun σ => ‖X.test σ‖).bddAbove
  have hP (y : RowRecords ((D.N-1)+2) G.tree) : ‖P y‖ ≤ A := hA ⟨_,rfl⟩
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA ⟨fun _ => fun _ => false,rfl⟩)
  obtain ⟨hs,B,hB,hb⟩ := continuation_integral_jetsV4 R hR G.level G.schedule.1 G.tree 0 P
    (measurable_readTreeTest D G X.test) A hA₀ hP hJets
  exact gaussianHeatBounds_mul_bounded_jets (rootWeight R) _
    (rootWeight_heatBounds R (fun i => (hR.2.2.2 i).2.1)) hs B hB hb

end SKUpper.Marked.IncidentSpatial
