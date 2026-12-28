module
public import SKUpper.Statements.III.MatchLabelledAncestorLevels
import FourPapersCommon.CanonicalBrownianFuture
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.WithDensity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace SKUpper
open FourPapersCommon QuantitativePaper

private abbrev FieldFn (m : ℕ) := Fin m → ℝ
private abbrev Entering (m : ℕ) := Couplings m × FieldFn m

private theorem measurable_rowEnergy {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Measurable (fun z : Entering m => rowEnergy R z.1 z.2 σ) := by
  unfold rowEnergy
  fun_prop

private theorem measurable_brownianEval :
    Measurable (fun z : ℝ≥0 × Paper.BrownianSample => Paper.canonicalBrownian z.1 z.2) :=
  measurable_uncurry_of_continuous_of_measurable Paper.continuous_canonicalBrownian
    Paper.measurable_canonicalBrownian

private theorem measurable_edgeField {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Continuous (R.clock i)) :
    Measurable (fun z : Level × FieldFn m × VectorBrownianSample m × Level =>
      edgeField R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_snd.fst).add
    (measurable_brownianEval.comp
      ((((hc i).measurable.comp measurable_snd.snd.snd).sub
        ((hc i).measurable.comp measurable_fst)).real_toNNReal.prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd.fst)))

private theorem continuous_edgeField {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Continuous (R.clock i)) (a : Level) (x : FieldFn m)
    (w : VectorBrownianSample m) : Continuous (edgeField R a x w) := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hc i).sub continuous_const)))

private def gridTime (a : Level) (k j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (k : ℝ))

private theorem gridTime_zero (a : Level) (k : ℕ) : gridTime a k 0 = 1 := by
  apply Subtype.ext
  simp [gridTime]

private theorem gridTime_step (a : Level) (k j : ℕ) : gridTime a k (j+1) ≤ gridTime a k j := by
  apply monotone_projIcc
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) (sub_nonneg.mpr a.property.2)

private theorem measurable_gridTime (k j : ℕ) : Measurable (fun a => gridTime a k j) := by
  unfold gridTime
  fun_prop

private theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Continuous (R.clock i)) (k j : ℕ) :
    Measurable (fun z : Couplings m × Level × FieldFn m => gridPotential R z.1 z.2.1 k j z.2.2) := by
  classical
  induction j with
  | zero =>
      unfold gridPotential
      exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp ((measurable_rowEnergy R σ).comp
          (measurable_fst.prodMk measurable_snd.snd)))
  | succ j ih =>
      let A := Couplings m × Level × FieldFn m
      let W := VectorBrownianSample m
      let mass : A → ℝ := fun z => Paper.parisiCDF R.μ (gridTime z.2.1 k (j+1))
      let u : A × W → ℝ := fun z => gridPotential R z.1.1 z.1.2.1 k j
        (edgeField R (gridTime z.1.2.1 k (j+1)) z.1.2.2 z.2 (gridTime z.1.2.1 k j))
      have hmass : Measurable mass := (Paper.parisiCDF_monotone R.μ).measurable.comp
        (measurable_subtype_coe.comp ((measurable_gridTime k (j+1)).comp measurable_snd.fst))
      have hU : Measurable u := ih.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk ((measurable_edgeField R hc).comp
          (((measurable_gridTime k (j+1)).comp measurable_fst.snd.fst).prodMk
            (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk
              ((measurable_gridTime k j).comp measurable_fst.snd.fst)))))))
      change Measurable (fun z : A => if mass z = 0 then ∫ w, u (z,w) ∂vectorBrownianMeasure m
        else Real.log (∫ w, Real.exp (mass z * u (z,w)) ∂vectorBrownianMeasure m) / mass z)
      exact (hU.stronglyMeasurable.integral_prod_right').measurable.ite
        (hmass (measurableSet_singleton 0))
        ((Real.measurable_log.comp ((Real.measurable_exp.comp
          ((hmass.comp measurable_fst).mul hU)).stronglyMeasurable.integral_prod_right').measurable).div
          hmass)

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Continuous (R.clock i)) :
    Measurable (fun z : Couplings m × Level × FieldFn m => rowPotential R z.1 z.2.1 z.2.2) :=
  (StronglyMeasurable.limUnder (l := atTop) fun k =>
    (measurable_gridPotential R hc (2^k) (2^k)).stronglyMeasurable).measurable

private theorem clock_continuous {m : ℕ} {R : CascadeRow m} (hR : AdmissibleRow R) :
    ∀ i, Continuous (R.clock i) := fun i => (hR.2.2.2 i).2.2.choose_spec.continuous

private theorem rowPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : FieldFn m) :
    0 < ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private def totalVariance {m : ℕ} (R : CascadeRow m) (a b : Level) : ℝ :=
  ∑ i, (R.clock i b - R.clock i a)

private theorem totalVariance_nonneg {m : ℕ} {R : CascadeRow m} (hm : ∀ i, Monotone (R.clock i))
    {a b : Level} (hab : a ≤ b) : 0 ≤ totalVariance R a b :=
  Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hm i hab))

private theorem totalVariance_add {m : ℕ} (R : CascadeRow m) (a b c : Level) :
    totalVariance R a b + totalVariance R b c = totalVariance R a c := by
  simp only [totalVariance, ← Finset.sum_add_distrib]
  congr 1
  funext i
  ring

private theorem scalar_expMoment (t : ℝ≥0) (s : ℝ) :
    Integrable (fun w => Real.exp (s * Paper.canonicalBrownian t w)) Paper.canonicalBrownianMeasure ∧
      (∫ w, Real.exp (s * Paper.canonicalBrownian t w) ∂Paper.canonicalBrownianMeasure) =
        Real.exp ((t : ℝ) * s^2 / 2) := by
  have h : HasLaw (Paper.canonicalBrownian t) (gaussianReal 0 t) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.hasLaw_eval t
  constructor
  · have hi : Integrable (fun z : ℝ => Real.exp (s * z))
        (Paper.canonicalBrownianMeasure.map (Paper.canonicalBrownian t)) :=
      h.map_eq.symm ▸ integrable_exp_mul_gaussianReal s
    exact hi.comp_measurable (Paper.measurable_canonicalBrownian t)
  · change mgf (Paper.canonicalBrownian t) Paper.canonicalBrownianMeasure s = _
    rw [mgf_gaussianReal h, zero_mul, zero_add]

set_option maxHeartbeats 500000 in
private theorem expEnergyMoment {m : ℕ} (R : CascadeRow m) (hm : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a ≤ b)
    (x : FieldFn m) (σ : Configuration m) (p : ℝ) :
    Integrable (fun w => Real.exp (p * rowEnergy R g (edgeField R a x w b) σ)) (vectorBrownianMeasure m) ∧
      (∫ w, Real.exp (p * rowEnergy R g (edgeField R a x w b) σ) ∂vectorBrownianMeasure m) =
        Real.exp (p * rowEnergy R g x σ + p^2 * totalVariance R a b / 2) := by
  let t (i : Fin m) := (R.clock i b - R.clock i a).toNNReal
  let s (i : Fin m) := p * Paper.spinSign (σ i)
  let F (i : Fin m) (w : Paper.BrownianSample) := Real.exp (s i * Paper.canonicalBrownian (t i) w)
  let C := Real.exp (p * rowEnergy R g x σ)
  have hfun : (fun w => Real.exp (p * rowEnergy R g (edgeField R a x w b) σ)) =
      (fun w => C * ∏ i, F i (w i)) := by
    funext w
    have hE : rowEnergy R g (edgeField R a x w b) σ =
        rowEnergy R g x σ + ∑ i, Paper.canonicalBrownian (t i) (w i) * Paper.spinSign (σ i) := by
      unfold rowEnergy
      simp only [edgeField, add_mul, Finset.sum_add_distrib, t]
      abel
    change _ = Real.exp (p * rowEnergy R g x σ) *
      ∏ i, Real.exp (s i * Paper.canonicalBrownian (t i) (w i))
    rw [← Real.exp_sum, ← Real.exp_add, hE, mul_add, Finset.mul_sum]
    apply congrArg (fun y => Real.exp (p * rowEnergy R g x σ + y))
    exact Finset.sum_congr rfl (fun i _ => by dsimp [s]; ring)
  rw [hfun]
  constructor
  · exact (Integrable.fintype_prod (fun i => (scalar_expMoment (t i) (s i)).1)).const_mul C
  · have hI (i : Fin m) : (∫ w, F i w ∂Paper.canonicalBrownianMeasure) =
        Real.exp ((t i : ℝ) * (s i)^2 / 2) := (scalar_expMoment (t i) (s i)).2
    have hP := integral_fintype_prod_eq_prod F (μ := fun _ => Paper.canonicalBrownianMeasure)
    change (∫ w, C * ∏ i, F i (w i) ∂vectorBrownianMeasure m) = _
    rw [integral_const_mul, vectorBrownianMeasure, hP]
    simp only [hI, ← Real.exp_sum]
    change Real.exp (p * rowEnergy R g x σ) * _ = _
    rw [← Real.exp_add]
    apply congrArg (fun y => Real.exp (p * rowEnergy R g x σ + y))
    rw [totalVariance, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht := Real.coe_toNNReal _ (sub_nonneg.mpr (hm i hab))
    have hs : Paper.spinSign (σ i) ^ 2 = 1 := by cases σ i <;> norm_num [Paper.spinSign]
    rw [show (t i : ℝ) = R.clock i b - R.clock i a from ht]
    dsimp only [s]
    rw [mul_pow, hs, mul_one]
    ring

private theorem gridPotential_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (k j : ℕ) (x : FieldFn m) (σ : Configuration m) :
    rowEnergy R g x σ ≤ gridPotential R g a k j x ∧
      gridPotential R g a k j x ≤
        Real.log (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) +
          totalVariance R (gridTime a k j) 1 / 2 := by
  classical
  induction j generalizing x with
  | zero =>
      simp only [gridPotential, gridTime_zero, totalVariance, sub_self, Finset.sum_const_zero,
        zero_div, add_zero, le_refl, and_true]
      rw [← Real.log_exp (rowEnergy R g x σ)]
      exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ σ))
  | succ j ih =>
      let L := gridTime a k (j+1)
      let T := gridTime a k j
      let p := Paper.parisiCDF R.μ L
      have hLT : L ≤ T := gridTime_step a k j
      have hm (i : Fin m) := (hR.2.2.2 i).2.1
      have hp : 0 < p := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 L.property.1)
      have hp1 : p ≤ 1 := Paper.parisiCDF_le_one R.μ L
      let y := fun w => edgeField R L x w T
      let U := fun w => gridPotential R g a k j (y w)
      let A := fun w => ∑ τ : Configuration m, Real.exp (rowEnergy R g (y w) τ + totalVariance R T 1 / 2)
      let E := fun w => Real.exp (p * rowEnergy R g (y w) σ)
      let P := vectorBrownianMeasure m
      have hU : Measurable U := (measurable_gridPotential R (clock_continuous hR) k j).comp
        (measurable_const.prodMk (measurable_const.prodMk ((measurable_edgeField R
          (clock_continuous hR)).comp (measurable_const.prodMk (measurable_const.prodMk
          (measurable_id.prodMk measurable_const))))))
      have hAp (w) : 0 < A w := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hAint : Integrable A P := by
        apply integrable_finsetSum
        intro τ _
        simp only [Real.exp_add]
        exact (by simpa only [one_mul] using (expEnergyMoment R hm g hLT x τ 1).1 :
          Integrable (fun w => Real.exp (rowEnergy R g (y w) τ)) P).mul_const _
      have hA : ∫ w, A w ∂P =
          (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) *
            Real.exp (totalVariance R L 1 / 2) := by
        have ha (τ : Configuration m) : Integrable (fun w => Real.exp (rowEnergy R g (y w) τ)) P := by
          simpa only [one_mul] using (expEnergyMoment R hm g hLT x τ 1).1
        have hb (τ : Configuration m) : (∫ w, Real.exp (rowEnergy R g (y w) τ) ∂P) =
            Real.exp (rowEnergy R g x τ + totalVariance R L T / 2) := by
          simpa only [one_mul, one_pow] using (expEnergyMoment R hm g hLT x τ 1).2
        simp only [A, Real.exp_add, ← Finset.sum_mul, integral_mul_const]
        rw [integral_finsetSum _ (fun τ _ => ha τ)]
        simp only [hb, Real.exp_add, ← Finset.sum_mul, mul_assoc]
        rw [← Real.exp_add, ← add_div, totalVariance_add]
      have hpow : Integrable (fun w => A w ^ p) P := by
        refine (hAint.add (integrable_const 1)).mono'
          ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hAint.aestronglyMeasurable) (.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hAp w).le p)]
        by_cases h : A w ≤ 1
        · have := Real.rpow_le_one (hAp w).le h hp.le
          dsimp only [Pi.add_apply]
          linarith [hAp w]
        · have := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp1
          rw [Real.rpow_one] at this
          simpa only [Pi.add_apply] using this.trans (le_add_of_nonneg_right zero_le_one)
      have hup (w) : Real.exp (p * U w) ≤ A w ^ p := by
        have he : Real.exp (U w) ≤ A w := by
          have hi := Real.exp_le_exp.mpr (ih (y w)).2
          rw [Real.exp_add, Real.exp_log (rowPartition_pos R g _)] at hi
          simpa only [A, Real.exp_add, ← Finset.sum_mul] using hi
        rw [mul_comm, Real.exp_mul]
        exact Real.rpow_le_rpow (Real.exp_nonneg _) he hp.le
      have hf : Integrable (fun w => Real.exp (p * U w)) P :=
        hpow.mono' (Real.measurable_exp.comp (hU.const_mul p)).aestronglyMeasurable
          (.of_forall fun w => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hup w)
      have hlo : Real.exp (p * rowEnergy R g x σ) ≤ ∫ w, Real.exp (p * U w) ∂P := by
        have he := expEnergyMoment R hm g hLT x σ p
        calc
          _ ≤ Real.exp (p * rowEnergy R g x σ + p^2 * totalVariance R L T / 2) :=
            Real.exp_le_exp.mpr (le_add_of_nonneg_right
              (div_nonneg (mul_nonneg (sq_nonneg _) (totalVariance_nonneg hm hLT)) (by norm_num)))
          _ = ∫ w, E w ∂P := he.2.symm
          _ ≤ _ := integral_mono he.1 hf (fun w => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (ih (y w)).1 hp.le))
      have hhi : (∫ w, Real.exp (p * U w) ∂P) ≤ (∫ w, A w ∂P)^p :=
        (integral_mono hf hpow hup).trans ((Real.concaveOn_rpow hp.le hp1).le_map_integral
          (Real.continuous_rpow_const hp.le).continuousOn isClosed_Ici
          (.of_forall fun w => (hAp w).le) hAint hpow)
      have hpos := (Real.exp_pos _).trans_le hlo
      have hApos : 0 < ∫ w, A w ∂P := by rw [hA]; exact mul_pos (rowPartition_pos R g x) (Real.exp_pos _)
      change rowEnergy R g x σ ≤ (if p = 0 then ∫ w, U w ∂P else
        Real.log (∫ w, Real.exp (p * U w) ∂P) / p) ∧
        (if p = 0 then ∫ w, U w ∂P else Real.log (∫ w, Real.exp (p * U w) ∂P) / p) ≤ _
      simp only [ite_eq_right hp.ne']
      constructor
      · rw [le_div_iff₀ hp, mul_comm]
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
      · rw [div_le_iff₀ hp]
        have hh := Real.log_le_log hpos hhi
        rw [Real.log_rpow hApos, hA, Real.log_mul (rowPartition_pos R g x).ne'
          (Real.exp_pos _).ne', Real.log_exp, mul_comm p] at hh
        exact hh

private theorem rowPotential_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (x : FieldFn m) (σ : Configuration m) :
    min (Classical.choice (inferInstance : Nonempty ℝ)) (rowEnergy R g x σ)
      ≤ rowPotential R g a x ∧
    rowPotential R g a x ≤ max (Classical.choice (inferInstance : Nonempty ℝ))
      (Real.log (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) + totalVariance R 0 1 / 2) := by
  let f := fun k : ℕ => gridPotential R g a (2^k) (2^k) x
  change _ ≤ limUnder atTop f ∧ limUnder atTop f ≤ _
  by_cases h : ∃ u, Tendsto f atTop (𝓝 u)
  · have ht := tendsto_nhds_limUnder h
    constructor
    · apply ge_of_tendsto ht
      exact .of_forall fun k => (min_le_right _ _).trans (gridPotential_bounds R hR g a _ _ x σ).1
    · apply le_of_tendsto' ht
      intro k
      refine (gridPotential_bounds R hR g a _ _ x σ).2.trans ((?_ : _ ≤
        Real.log (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) +
          totalVariance R 0 1 / 2).trans (le_max_right _ _))
      gcongr
      exact Finset.sum_le_sum (fun i _ => sub_le_sub_left
        ((hR.2.2.2 i).2.1 (show (0 : Level) ≤ gridTime a (2^k) (2^k) from
          (gridTime a (2^k) (2^k)).property.1)) _)
  · rw [limUnder_of_not_tendsto h]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

private theorem integrable_rowPotential_path {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (y : Level → FieldFn m) (hy : Continuous y) (μ : Measure Level)
    [IsFiniteMeasure μ] : Integrable (fun t => rowPotential R g t (y t)) μ := by
  let σ : Configuration m := Classical.choice inferInstance
  have hE (τ : Configuration m) : Continuous (fun t => rowEnergy R g (y t) τ) := by
    unfold rowEnergy
    fun_prop
  have hZ : Continuous (fun t => Real.log (∑ τ : Configuration m,
      Real.exp (rowEnergy R g (y t) τ)) + totalVariance R 0 1 / 2) := by
    apply Continuous.add_const
    exact (continuous_finsetSum _ fun τ _ => (hE τ).rexp).log
      (fun t => (rowPartition_pos R g (y t)).ne')
  obtain ⟨A, hA⟩ := (isCompact_range (hE σ)).bddBelow
  obtain ⟨B, hB⟩ := (isCompact_range hZ).bddAbove
  let d := Classical.choice (inferInstance : Nonempty ℝ)
  refine Integrable.of_bound
    ((measurable_rowPotential R (clock_continuous hR)).comp
      (measurable_const.prodMk (measurable_id.prodMk hy.measurable))).aestronglyMeasurable
    (max |d| (max |A| |B|)) (.of_forall fun t => ?_)
  have ht := rowPotential_bounds R hR g t (y t) σ
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · apply le_trans _ ht.1
    exact le_min (by dsimp [d]; linarith [le_max_left |d| (max |A| |B|), neg_abs_le d])
      (by linarith [le_max_right |d| (max |A| |B|), le_max_left |A| |B|, neg_abs_le A,
        hA (show _ ∈ Set.range _ from ⟨t,rfl⟩)])
  · apply ht.2.trans
    exact max_le (by dsimp [d]; linarith [le_max_left |d| (max |A| |B|), le_abs_self d])
      (by linarith [le_max_right |d| (max |A| |B|), le_max_right |A| |B|, le_abs_self B,
        hB (show _ ∈ Set.range _ from ⟨t,rfl⟩)])

private def spliceBrownian (d : ℝ≥0) (z : Paper.BrownianSample × Paper.BrownianSample) :
    Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian (min t d) z.1 + Paper.canonicalBrownian (t-d) z.2

private theorem measurable_spliceBrownian (d : ℝ≥0) : Measurable (spliceBrownian d) :=
  Measurable.of_eval fun _ => ((Paper.measurable_canonicalBrownian _).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp measurable_snd)

private theorem spliceBrownian_law (d : ℝ≥0) :
    (Paper.canonicalBrownianMeasure.prod Paper.canonicalBrownianMeasure).map (spliceBrownian d) =
      Paper.canonicalBrownianMeasure := by
  let P := Paper.canonicalBrownianMeasure
  let B : Paper.BrownianSample → Paper.BrownianSample := fun w t => Paper.canonicalBrownian t w
  let past : Paper.BrownianSample → Paper.BrownianSample := fun w t => B w (min t d)
  let future : Paper.BrownianSample → Paper.BrownianSample := fun w t => B w (d+t) - B w d
  let join : Paper.BrownianSample × Paper.BrownianSample → Paper.BrownianSample :=
    fun z t => z.1 t + z.2 (t-d)
  have hB : Measurable B := Measurable.of_eval Paper.measurable_canonicalBrownian
  have hp : Measurable past := Measurable.of_eval fun _ => Paper.measurable_canonicalBrownian _
  have hf : Measurable future := Measurable.of_eval fun _ =>
    (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)
  have hj : Measurable join := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  let restrict : (Iic d → ℝ) → Paper.BrownianSample := fun f t => f ⟨min t d, min_le_right _ _⟩
  have hind : IndepFun past future P := by
    exact ((Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.indepFun_shift d).comp
      measurable_id (Measurable.of_eval fun _ => measurable_pi_apply _ :
        Measurable restrict)).symm
  have hJ : (fun w => join (past w, future w)) = B := by
    funext w t
    change B w (min t d) + (B w (d + (t-d)) - B w d) = B w t
    rcases le_total t d with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
    · rw [min_eq_right h, add_comm d, tsub_add_cancel_of_le h]
      ring
  have hBm : P.map B = P :=
    (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_gaussianLimit
      hB.aemeasurable).map_eq
  change (P.prod P).map (join ∘ Prod.map past B) = P
  have hFmap : P.map future = P.map B := canonicalFutureBrownian_fullLaw d
  rw [← Measure.map_map hj (hp.prodMap hB), ← Measure.map_prod_map _ _ hp hB,
    ← hFmap, ← hind.map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable,
    Measure.map_map hj (hp.prodMk hf)]
  exact (congrArg (P.map) hJ).trans hBm

private def spliceVector {m : ℕ} (d : Fin m → ℝ≥0)
    (z : VectorBrownianSample m × VectorBrownianSample m) : VectorBrownianSample m :=
  fun i => spliceBrownian (d i) (z.1 i, z.2 i)

private theorem measurable_spliceVector {m : ℕ} (d : Fin m → ℝ≥0) :
    Measurable (spliceVector d) :=
  Measurable.of_eval fun i => (measurable_spliceBrownian (d i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

private theorem spliceVector_law {m : ℕ} (d : Fin m → ℝ≥0) :
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (spliceVector d) =
      vectorBrownianMeasure m := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Paper.BrownianSample Paper.BrownianSample (Fin m)
  let P := Paper.canonicalBrownianMeasure
  have he : ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map e.symm =
      Measure.pi (fun _ : Fin m => P.prod P) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin m => P) (fun _ : Fin m => P)).symm.map_eq
  let f := fun (z : Fin m → Paper.BrownianSample × Paper.BrownianSample) i => spliceBrownian (d i) (z i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_spliceBrownian (d i)).comp (measurable_pi_apply i)
  change ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (f ∘ e.symm) = _
  rw [← Measure.map_map hf e.symm.measurable, he]
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (measurable_spliceBrownian (d i)).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => spliceBrownian_law (d i))

private theorem spliceVector_canonical {m : ℕ} (d : Fin m → ℝ≥0) :
    ∀ᵐ z ∂(vectorBrownianMeasure m).prod (vectorBrownianMeasure m),
      ∀ i t, Paper.canonicalBrownian t (spliceVector d z i) = spliceVector d z i t := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hEval (i : Fin m) (j : ℕ) :
      ∀ᵐ z ∂(vectorBrownianMeasure m).prod (vectorBrownianMeasure m),
        Paper.canonicalBrownian (u j) (spliceVector d z i) = spliceVector d z i (u j) := by
    let f := fun z => spliceVector d z i
    have hf : Measurable f := (measurable_pi_apply i).comp (measurable_spliceVector d)
    have hmap : ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map f =
        Paper.canonicalBrownianMeasure := by
      change ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map
        ((fun v => v i) ∘ spliceVector d) = _
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_spliceVector d), spliceVector_law]
      exact (hasLaw_vectorBrownian_coordinate_sample i).map_eq
    have he : ∀ᵐ v ∂Paper.canonicalBrownianMeasure, Paper.canonicalBrownian (u j) v = v (u j) :=
      (Paper.canonicalBrownian_ae_eq _).trans (brownian_ae_eq_preBrownian _)
    rw [← hmap] at he
    exact ae_of_ae_map hf.aemeasurable he
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hEval i)] with z hz i t
  have hc : Continuous (spliceVector d z i) :=
    ((Paper.continuous_canonicalBrownian (z.1 i)).comp (continuous_id.min continuous_const)).add
      ((Paper.continuous_canonicalBrownian (z.2 i)).comp (continuous_id.sub continuous_const))
  have hh := (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
    (Paper.continuous_canonicalBrownian (spliceVector d z i)) hc (funext (hz i))
  exact congrFun hh t

private theorem splice_edgeFields {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b : Level} (hab : a ≤ b) (x : FieldFn m) :
    let d := fun i => (R.clock i b - R.clock i a).toNNReal
    ∀ᵐ z ∂(vectorBrownianMeasure m).prod (vectorBrownianMeasure m),
      (∀ t ≤ b, edgeField R a x (spliceVector d z) t = edgeField R a x z.1 t) ∧
      (∀ t ≥ b, edgeField R a x (spliceVector d z) t =
        edgeField R b (edgeField R a x z.1 b) z.2 t) := by
  intro d
  have hm (i : Fin m) := (hR.2.2.2 i).2.1
  filter_upwards [spliceVector_canonical d] with z hz
  constructor
  · intro t ht
    funext i
    let e := (R.clock i t - R.clock i a).toNNReal
    have hed : e ≤ d i := Real.toNNReal_mono (sub_le_sub_right (hm i ht) _)
    change x i + Paper.canonicalBrownian e (spliceVector d z i) = x i + Paper.canonicalBrownian e (z.1 i)
    rw [hz]
    simp [spliceVector, spliceBrownian, min_eq_left hed, tsub_eq_zero_of_le hed]
  · intro t ht
    funext i
    let e := (R.clock i t - R.clock i a).toNNReal
    have hde : d i ≤ e := Real.toNNReal_mono (sub_le_sub_right (hm i ht) _)
    have hsub : e - d i = (R.clock i t - R.clock i b).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hde, Real.coe_toNNReal _ (sub_nonneg.mpr (hm i (hab.trans ht))),
        Real.coe_toNNReal _ (sub_nonneg.mpr (hm i hab)), Real.coe_toNNReal _ (sub_nonneg.mpr (hm i ht))]
      ring
    change x i + Paper.canonicalBrownian e (spliceVector d z i) =
      (x i + Paper.canonicalBrownian (d i) (z.1 i)) +
        Paper.canonicalBrownian (R.clock i t - R.clock i b).toNNReal (z.2 i)
    rw [hz]
    simp [spliceVector, spliceBrownian, min_eq_right hde, hsub, add_assoc]

private def edgeAction {m : ℕ} (R : CascadeRow m) (a b : Level) (z : Entering m)
    (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R z.1 b (edgeField R a z.2 w b) -
      Paper.parisiCDF R.μ a * rowPotential R z.1 a z.2 -
      ∫ t in Ioo a b, rowPotential R z.1 t (edgeField R a z.2 w t)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private def edgeWeight {m : ℕ} (R : CascadeRow m) (a b : Level) (z : Entering m)
    (w : VectorBrownianSample m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (edgeAction R a b z w))

section

attribute [local irreducible] rowPotential

private theorem measurable_edgePotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) :
    Measurable (fun p : (Entering m × VectorBrownianSample m) × Level =>
      rowPotential R p.1.1.1 p.2 (edgeField R a p.1.1.2 p.1.2 p.2)) := by
  let X := (Entering m × VectorBrownianSample m) × Level
  have hg : Measurable (fun p : X => p.1.1.1) := measurable_fst.fst.fst
  have hx : Measurable (fun p : X => p.1.1.2) := measurable_fst.fst.snd
  have hw : Measurable (fun p : X => p.1.2) := measurable_fst.snd
  have ht : Measurable (fun p : X => p.2) := measurable_snd
  have ha : Measurable (fun _ : X => a) := measurable_const
  have hInputs : Measurable (fun p : X => (a, p.1.1.2, p.1.2, p.2)) :=
    ha.prodMk (hx.prodMk (hw.prodMk ht))
  have hfield := (measurable_edgeField R (clock_continuous hR)).comp hInputs
  have hArg : Measurable (fun p : X => (p.1.1.1, p.2, edgeField R a p.1.1.2 p.1.2 p.2)) :=
    hg.prodMk (ht.prodMk hfield)
  have h := (measurable_rowPotential R (clock_continuous hR)).comp hArg
  exact h

private theorem measurable_edgeWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level) :
    Measurable (Function.uncurry (edgeWeight R a b)) := by
  classical
  let X := Entering m × VectorBrownianSample m
  change Measurable (fun p : X => ENNReal.ofReal (Real.exp (edgeAction R a b p.1 p.2)))
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  by_cases hab : a = b
  · simpa only [edgeAction, ite_eq_left hab] using (measurable_const : Measurable (fun _ : X => (0 : ℝ)))
  · simp only [edgeAction, ite_eq_right hab]
    have hAtB : Measurable (fun p : X => (p,b)) := measurable_prodMk_right
    have hAtA : Measurable (fun p : Entering m => (p.1,a,p.2)) := by fun_prop
    have hL := (measurable_edgePotential R hR a).comp hAtB
    have ht := (measurable_rowPotential R (clock_continuous hR)).comp hAtA
    have hR' := ht.comp (measurable_fst : Measurable (Prod.fst : X → Entering m))
    let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
    have hI := ((measurable_edgePotential R hR a).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
    have h := ((hL.const_mul ((R.μ : Measure Level).real (Iio b))).sub
      (hR'.const_mul (Paper.parisiCDF R.μ a))).sub hI
    exact h

private theorem freshEdge_withDensity {m : ℕ} (R : CascadeRow m) (a b : Level) (z : Entering m) :
    freshEdge R z.1 a b z.2 = (vectorBrownianMeasure m).withDensity (edgeWeight R a b z) := rfl

private theorem cdf_left_atom {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {b : Level} (hb : 0 < b) :
    Paper.parisiCDF R.μ b = (R.μ : Measure Level).real (Iio b) +
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).real {b} := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hb0 : QuantitativePaper.zeroOverlap ≠ b := fun h =>
    hb.ne' (show b = (0 : Level) from h.symm)
  have hAtom : (R.μ : Measure Level) {b} = ν {b} := by
    rw [← QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s ⟨hR.1.1.le,hR.1.2.le⟩ hR.2.1,
      Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton b)]
    simp [hb0, ν]
  change (R.μ : Measure Level).real (Iic b) = _
  rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton b)]
  exact congrArg (_ + ·) (congrArg ENNReal.toReal hAtom)

private theorem integral_open_split {a b c : Level} (hab : a < b) (hbc : b < c)
    {ν : Measure Level} {f : Level → ℝ} (hf : Integrable f ν) :
    (∫ t in Ioo a c, f t ∂ν) =
      (∫ t in Ioo a b, f t ∂ν) + ν.real {b} * f b + (∫ t in Ioo b c, f t ∂ν) := by
  have hset : Ioo a c = (Ioo a b ∪ {b}) ∪ Ioo b c := by
    ext t
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro ht
      rcases lt_trichotomy t b with h | h | h
      · exact Or.inl (Or.inl ⟨ht.1,h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h,ht.2⟩
    · rintro ((h | rfl) | h)
      · exact ⟨h.1,h.2.trans hbc⟩
      · exact ⟨hab,hbc⟩
      · exact ⟨hab.trans h.1,h.2⟩
  have hdis : Disjoint (Ioo a b ∪ {b}) (Ioo b c) := by
    apply Set.disjoint_left.2
    rintro t (ht | rfl) ht'
    · exact ht.2.not_ge ht'.1.le
    · exact lt_irrefl _ ht'.1
  rw [hset, setIntegral_union hdis measurableSet_Ioo hf.integrableOn hf.integrableOn,
    setIntegral_union (by simp) (measurableSet_singleton b) hf.integrableOn hf.integrableOn,
    integral_singleton, smul_eq_mul]

private theorem edgeWeight_splice {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a < b) (hbc : b < c) (z : Entering m) :
    let d := fun i => (R.clock i b - R.clock i a).toNNReal
    ∀ᵐ w ∂(vectorBrownianMeasure m).prod (vectorBrownianMeasure m),
      edgeWeight R a c z (spliceVector d w) =
        edgeWeight R a b z w.1 *
          edgeWeight R b c (z.1, edgeField R a z.2 w.1 b) w.2 := by
  intro d
  filter_upwards [splice_edgeFields R hR hab.le z.2] with w hw
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let f := fun t => rowPotential R z.1 t (edgeField R a z.2 (spliceVector d w) t)
  have hf : Integrable f ν := integrable_rowPotential_path R hR z.1 _
    (continuous_edgeField R (clock_continuous hR) a z.2 _) ν
  have hl : (∫ t in Ioo a b, f t ∂ν) =
      ∫ t in Ioo a b, rowPotential R z.1 t (edgeField R a z.2 w.1 t) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => congrArg (rowPotential R z.1 t) (hw.1 t ht.2.le))
  have hr : (∫ t in Ioo b c, f t ∂ν) =
      ∫ t in Ioo b c, rowPotential R z.1 t
        (edgeField R b (edgeField R a z.2 w.1 b) w.2 t) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => congrArg (rowPotential R z.1 t) (hw.2 t ht.1.le))
  have h := integral_open_split hab hbc hf
  rw [hl,hr] at h
  have hb : 0 < b := lt_of_le_of_lt (show (0 : Level) ≤ a from a.property.1) hab
  have hAct : edgeAction R a c z (spliceVector d w) =
      edgeAction R a b z w.1 + edgeAction R b c (z.1, edgeField R a z.2 w.1 b) w.2 := by
    simp only [edgeAction, ite_eq_right hab.ne, ite_eq_right hbc.ne, ite_eq_right (hab.trans hbc).ne]
    change _ * f c - _ - (∫ t in Ioo a c, f t ∂ν) = _
    rw [h, show f b = _ from congrArg (rowPotential R z.1 b) (hw.1 b le_rfl),
      show f c = _ from congrArg (rowPotential R z.1 c) (hw.2 c hbc.le), cdf_left_atom R hR hb]
    ring
  rw [edgeWeight, hAct, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

private def transition {m : ℕ} (R : CascadeRow m) (a b : Level)
    (f : Entering m → ℝ≥0∞) (z : Entering m) : ℝ≥0∞ :=
  ∫⁻ w, f (z.1, edgeField R a z.2 w b) ∂freshEdge R z.1 a b z.2

private theorem measurable_afterEdge {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level) :
    Measurable (fun z : Entering m × VectorBrownianSample m =>
      (z.1.1, edgeField R a z.1.2 z.2 b)) :=
  measurable_fst.fst.prodMk ((measurable_edgeField R (clock_continuous hR)).comp
    (measurable_const.prodMk (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const))))

private theorem transition_density {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level)
    {f : Entering m → ℝ≥0∞} (hf : Measurable f) (z : Entering m) :
    transition R a b f z = ∫⁻ w, edgeWeight R a b z w * f (z.1, edgeField R a z.2 w b)
      ∂vectorBrownianMeasure m := by
  rw [transition, freshEdge_withDensity R a b z]
  have h : Measurable (fun w => f (z.1, edgeField R a z.2 w b)) :=
    (hf.comp (measurable_afterEdge R hR a b)).comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_edgeWeight R hR a b).of_uncurry_left h

private theorem measurable_transition {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level)
    {f : Entering m → ℝ≥0∞} (hf : Measurable f) : Measurable (transition R a b f) := by
  rw [show transition R a b f = _ from funext (transition_density R hR a b hf)]
  exact ((measurable_edgeWeight R hR a b).mul (hf.comp (measurable_afterEdge R hR a b))).lintegral_prod_right'

private theorem transition_same {m : ℕ} (R : CascadeRow m) (a : Level) (f : Entering m → ℝ≥0∞) :
    transition R a a f = f := by
  funext z
  have h (w : VectorBrownianSample m) : edgeField R a z.2 w a = z.2 := by
    funext i
    simp [edgeField]
  simp [transition, freshEdge, h]

private theorem measurable_weighted_endpoint {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) {f : Entering m → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : Entering m × VectorBrownianSample m => edgeWeight R a b p.1 p.2 *
      f (p.1.1, edgeField R a p.1.2 p.2 b)) :=
  (measurable_edgeWeight R hR a b).mul (hf.comp (measurable_afterEdge R hR a b))

section
attribute [local irreducible] edgeWeight transition

set_option maxHeartbeats 600000 in
private theorem transition_comp {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) {f : Entering m → ℝ≥0∞} (hf : Measurable f) :
    transition R a b (transition R b c f) = transition R a c f := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [transition_same]
  rcases hbc.eq_or_lt with rfl | hbc
  · rw [transition_same]
  funext z
  let W := VectorBrownianSample m
  let P := vectorBrownianMeasure m
  let d := fun i => (R.clock i b - R.clock i a).toNNReal
  let Y (u : W) : Entering m := (z.1, edgeField R a z.2 u b)
  let F (w : W) := edgeWeight R a c z w * f (z.1, edgeField R a z.2 w c)
  let J (u v : W) := edgeWeight R b c (Y u) v * f (z.1, edgeField R b (Y u).2 v c)
  let G (w : W × W) := edgeWeight R a b z w.1 * J w.1 w.2
  have hmz : Measurable (Prod.mk z : W → Entering m × W) := measurable_prodMk_left
  have hF₀ := (measurable_weighted_endpoint R hR a c hf).comp hmz
  have hF : Measurable F := hF₀
  have hY := (measurable_afterEdge R hR a b).comp hmz
  have hArgs : Measurable (fun w : W × W => (Y w.1,w.2)) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have hJ := (measurable_weighted_endpoint R hR b c hf).comp hArgs
  have hW := (measurable_edgeWeight R hR a b).comp
    (hmz.comp (measurable_fst : Measurable (Prod.fst : W × W → W)))
  have hG₀ := hW.mul hJ
  have hG : Measurable G := hG₀
  calc
    _ = ∫⁻ u, edgeWeight R a b z u * transition R b c f (Y u) ∂P :=
        transition_density R hR a b (measurable_transition R hR b c hf) z
    _ = ∫⁻ u, ∫⁻ v, G (u,v) ∂P ∂P := by
      apply lintegral_congr
      intro u
      rw [transition_density R hR b c hf (Y u)]
      have hu₀ := hJ.comp (measurable_prodMk_left (x := u))
      have hu : Measurable (J u) := hu₀
      exact (lintegral_const_mul _ hu).symm
    _ = ∫⁻ w, G w ∂P.prod P := (lintegral_prod G hG.aemeasurable).symm
    _ = ∫⁻ w, F (spliceVector d w) ∂P.prod P := by
      apply lintegral_congr_ae
      filter_upwards [edgeWeight_splice R hR hab hbc z, splice_edgeFields R hR hab.le z.2] with w hw he
      change G w = edgeWeight R a c z (spliceVector d w) * f (z.1, edgeField R a z.2 (spliceVector d w) c)
      rw [hw, he.2 c hbc.le]
      exact (mul_assoc _ _ _).symm
    _ = ∫⁻ w, F w ∂P := by
      rw [← lintegral_map hF (measurable_spliceVector d), spliceVector_law]
    _ = _ := (transition_density R hR a c hf z).symm

end
end

private def gibbsWeight {m : ℕ} (R : CascadeRow m) (z : Entering m) (σ : Configuration m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rowEnergy R z.1 z.2 σ) /
    ∑ τ : Configuration m, Real.exp (rowEnergy R z.1 z.2 τ))

private theorem measurable_gibbsWeight_at {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Measurable (fun z => gibbsWeight R z σ) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (measurable_rowEnergy R σ)).div
    (Finset.measurable_sum _ fun τ _ => Real.measurable_exp.comp (measurable_rowEnergy R τ)))

private inductive ForkTree
  | leaf
  | fork (level : Level) (left right : ForkTree)

namespace ForkTree

@[reducible] private def Leaf : ForkTree → Type
  | .leaf => Unit
  | .fork _ S T => S.Leaf ⊕ T.Leaf

private theorem leaf_nonempty (T : ForkTree) : Nonempty T.Leaf := by
  induction T with
  | leaf => exact ⟨()⟩
  | fork _ S _ ih _ => exact ⟨Sum.inl (Classical.choice ih)⟩

private def root : ForkTree → Level
  | .leaf => 1
  | .fork a _ _ => a

private def nodes : ForkTree → ℕ
  | .leaf => 1
  | .fork _ S T => S.nodes + T.nodes + 1

private def Valid : ForkTree → Prop
  | .leaf => True
  | .fork a S T => a ≤ S.root ∧ a ≤ T.root ∧ S.Valid ∧ T.Valid

private def meet : (T : ForkTree) → T.Leaf → T.Leaf → Level
  | .leaf, _, _ => 1
  | .fork _ S _, .inl i, .inl j => S.meet i j
  | .fork _ _ T, .inr i, .inr j => T.meet i j
  | .fork a _ _, .inl _, .inr _ => a
  | .fork a _ _, .inr _, .inl _ => a

private theorem root_le_meet (T : ForkTree) (hT : T.Valid) (i j : T.Leaf) :
    T.root ≤ T.meet i j := by
  induction T with
  | leaf => exact le_rfl
  | fork a S U ihS ihU =>
      rcases hT with ⟨hS,hU,hSv,hUv⟩
      rcases i with i|i <;> rcases j with j|j
      · exact hS.trans (ihS hSv i j)
      · exact le_rfl
      · exact le_rfl
      · exact hU.trans (ihU hUv i j)

private def likelihood {m : ℕ} (R : CascadeRow m) :
    (T : ForkTree) → (T.Leaf → Configuration m) → Level → Entering m → ℝ≥0∞
  | .leaf, σ, a => transition R a 1 (fun z => gibbsWeight R z (σ ()))
  | .fork b S T, σ, a => transition R a b (fun z =>
      S.likelihood R (σ ∘ Sum.inl) b z * T.likelihood R (σ ∘ Sum.inr) b z)

private theorem measurable_likelihood {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (T : ForkTree) (σ : T.Leaf → Configuration m) (a : Level) :
    Measurable (T.likelihood R σ a) := by
  induction T generalizing a with
  | leaf => exact measurable_transition R hR _ _ (measurable_gibbsWeight_at R _)
  | fork b S T ihS ihT =>
      exact measurable_transition R hR a b ((ihS (σ ∘ Sum.inl) b).mul (ihT (σ ∘ Sum.inr) b))

private theorem likelihood_transition {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (T : ForkTree) (σ : T.Leaf → Configuration m) {a b : Level}
    (hab : a ≤ b) (hb : b ≤ T.root) :
    transition R a b (T.likelihood R σ b) = T.likelihood R σ a := by
  cases T with
  | leaf => exact transition_comp R hR hab hb (measurable_gibbsWeight_at R _)
  | fork c S T =>
      exact transition_comp R hR hab hb
        ((S.measurable_likelihood R hR _ c).mul (T.measurable_likelihood R hR _ c))

private structure Pieces {m : ℕ} (R : CascadeRow m) (T : ForkTree) (a : Level) where
  Index : Type
  finite : Fintype Index
  child : Index → ForkTree
  labels : (Σ i, (child i).Leaf) ≃ T.Leaf
  valid : ∀ i, (child i).Valid
  above : ∀ i, a ≤ (child i).root
  size_le : ∀ i, (child i).nodes ≤ T.nodes
  smaller : (∃ S U, T = .fork a S U) → ∀ i, (child i).nodes < T.nodes
  meet_within : ∀ i p q, T.meet (labels ⟨i,p⟩) (labels ⟨i,q⟩) = (child i).meet p q
  classify : ∀ p q : (Σ i, (child i).Leaf),
    p.1 = q.1 ↔ labels p = labels q ∨ a < T.meet (labels p) (labels q)
  factor : ∀ σ z, T.likelihood R σ a z =
    ∏ i ∈ @Finset.univ Index finite, (child i).likelihood R (fun p => σ (labels ⟨i,p⟩)) a z

private def onePiece {m : ℕ} (R : CascadeRow m) (T : ForkTree) (hT : T.Valid)
    {a : Level} (ha : a ≤ T.root) (hn : ¬ ∃ S U, T = .fork a S U)
    (hclass : ∀ i j : T.Leaf, i = j ∨ a < T.meet i j) : Pieces R T a where
  Index := Unit
  finite := inferInstance
  child := fun _ => T
  labels := ⟨Sigma.snd, fun p => ⟨(),p⟩, by rintro ⟨⟨⟩,p⟩; rfl, fun _ => rfl⟩
  valid := fun _ => hT
  above := fun _ => ha
  size_le := fun _ => le_rfl
  smaller := fun h => (hn h).elim
  meet_within := fun _ _ _ => rfl
  classify := fun p q => ⟨fun _ => hclass p.2 q.2, fun _ => Subsingleton.elim _ _⟩
  factor := fun σ z => by simp

private def combinePieces {m : ℕ} (R : CascadeRow m) {a : Level} {S U : ForkTree}
    (p : Pieces R S a) (q : Pieces R U a) : Pieces R (.fork a S U) a := by
  letI := p.finite
  letI := q.finite
  let child : p.Index ⊕ q.Index → ForkTree := Sum.elim p.child q.child
  let e : (Σ i, (child i).Leaf) ≃ (.fork a S U : ForkTree).Leaf :=
    (Equiv.sumSigmaDistrib (fun i => (child i).Leaf)).trans (Equiv.sumCongr p.labels q.labels)
  refine { Index := p.Index ⊕ q.Index
           finite := inferInstance
           child := child
           labels := e
           valid := fun i => by cases i with | inl i => exact p.valid i | inr i => exact q.valid i
           above := fun i => by cases i with | inl i => exact p.above i | inr i => exact q.above i
           size_le := ?_
           smaller := ?_
           meet_within := ?_
           classify := ?_
           factor := ?_ }
  · rintro (i|i)
    · have h := p.size_le i
      change (p.child i).nodes ≤ S.nodes + U.nodes + 1
      omega
    · have h := q.size_le i
      change (q.child i).nodes ≤ S.nodes + U.nodes + 1
      omega
  · rintro _ (i|i)
    · have h := p.size_le i
      change (p.child i).nodes < S.nodes + U.nodes + 1
      omega
    · have h := q.size_le i
      change (q.child i).nodes < S.nodes + U.nodes + 1
      omega
  · rintro (i|i) u v
    · exact p.meet_within i u v
    · exact q.meet_within i u v
  · rintro ⟨i|i,u⟩ ⟨j|j,v⟩
    · change (Sum.inl i : p.Index ⊕ q.Index) = Sum.inl j ↔
        (Sum.inl (p.labels ⟨i,u⟩) : S.Leaf ⊕ U.Leaf) = Sum.inl (p.labels ⟨j,v⟩) ∨
          a < S.meet (p.labels ⟨i,u⟩) (p.labels ⟨j,v⟩)
      simpa only [Sum.inl.injEq] using (p.classify ⟨i,u⟩ ⟨j,v⟩)
    · change (Sum.inl i : p.Index ⊕ q.Index) = Sum.inr j ↔
        (Sum.inl (p.labels ⟨i,u⟩) : S.Leaf ⊕ U.Leaf) = Sum.inr (q.labels ⟨j,v⟩) ∨ a < a
      simp
    · change (Sum.inr i : p.Index ⊕ q.Index) = Sum.inl j ↔
        (Sum.inr (q.labels ⟨i,u⟩) : S.Leaf ⊕ U.Leaf) = Sum.inl (p.labels ⟨j,v⟩) ∨ a < a
      simp
    · change (Sum.inr i : p.Index ⊕ q.Index) = Sum.inr j ↔
        (Sum.inr (q.labels ⟨i,u⟩) : S.Leaf ⊕ U.Leaf) = Sum.inr (q.labels ⟨j,v⟩) ∨
          a < U.meet (q.labels ⟨i,u⟩) (q.labels ⟨j,v⟩)
      simpa only [Sum.inr.injEq] using (q.classify ⟨i,u⟩ ⟨j,v⟩)
  · intro σ z
    rw [likelihood, transition_same, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (p.factor _ z) (q.factor _ z)

private theorem pieces_exist {m : ℕ} (R : CascadeRow m) (T : ForkTree) (hT : T.Valid)
    (a : Level) (ha : a ≤ T.root) : Nonempty (Pieces R T a) := by
  induction T with
  | leaf =>
      exact ⟨onePiece R .leaf hT ha (by rintro ⟨S,U,h⟩; cases h)
        (fun i j => Or.inl (Subsingleton.elim i j))⟩
  | fork b S U ihS ihU =>
      change a ≤ b at ha
      rcases ha.eq_or_lt with rfl | hab
      · obtain ⟨p⟩ := ihS hT.2.2.1 hT.1
        obtain ⟨q⟩ := ihU hT.2.2.2 hT.2.1
        exact ⟨combinePieces R p q⟩
      · exact ⟨onePiece R (.fork b S U) hT hab.le
          (by rintro ⟨S',U',h⟩; cases h; exact lt_irrefl _ hab)
          (fun i j => Or.inr (hab.trans_le (root_le_meet (.fork b S U) hT i j)))⟩

private def Pieces.indexOf {m : ℕ} {R : CascadeRow m} {T : ForkTree} {a : Level}
    (p : Pieces R T a) (l : T.Leaf) : p.Index :=
  (p.labels.symm l).1

private theorem Pieces.indexOf_label {m : ℕ} {R : CascadeRow m} {T : ForkTree} {a : Level}
    (p : Pieces R T a) (i : p.Index) (l : (p.child i).Leaf) :
    p.indexOf (p.labels ⟨i,l⟩) = i := by simp [Pieces.indexOf]

private theorem Pieces.indexOf_surjective {m : ℕ} {R : CascadeRow m} {T : ForkTree} {a : Level}
    (p : Pieces R T a) : Function.Surjective p.indexOf :=
  fun i => ⟨p.labels ⟨i, Classical.choice (leaf_nonempty _)⟩, p.indexOf_label i _⟩

private theorem Pieces.indexOf_eq {m : ℕ} {R : CascadeRow m} {T : ForkTree} {a : Level}
    (p : Pieces R T a) (i j : T.Leaf) :
    p.indexOf i = p.indexOf j ↔ i = j ∨ a < T.meet i j := by
  simpa only [Pieces.indexOf, Equiv.apply_symm_apply] using
    p.classify (p.labels.symm i) (p.labels.symm j)

private def Pieces.fiber {m : ℕ} {R : CascadeRow m} {T : ForkTree} {a : Level}
    (p : Pieces R T a) (i : p.Index) : (p.child i).Leaf ≃ { l : T.Leaf // p.indexOf l = i } := by
  apply Equiv.ofBijective (fun l => ⟨p.labels ⟨i,l⟩, p.indexOf_label i l⟩)
  constructor
  · intro x y h
    exact eq_of_heq (Sigma.mk.inj (p.labels.injective (congrArg Subtype.val h))).2
  · rintro ⟨l,hl⟩
    obtain ⟨⟨j,v⟩,hj⟩ := p.labels.surjective l
    have hji : j = i := (p.indexOf_label j v).symm.trans ((congrArg p.indexOf hj).trans hl)
    subst j
    exact ⟨v, Subtype.ext hj⟩

private theorem same_fibers {L I J : Type} (f : L → I) (g : L → J)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ i j, f i = f j ↔ g i = g j) : ∃ e : I ≃ J, ∀ i, e (f i) = g i := by
  let u := g ∘ Function.surjInv hf
  have hu (i : L) : u (f i) = g i := (h _ _).mp (Function.surjInv_eq hf _)
  have hbij : Function.Bijective u := by
    constructor
    · intro i j hij
      obtain ⟨x,rfl⟩ := hf i
      obtain ⟨y,rfl⟩ := hf j
      rw [hu,hu] at hij
      exact (h _ _).mpr hij
    · intro j
      obtain ⟨x,rfl⟩ := hg j
      exact ⟨f x, hu x⟩
  exact ⟨Equiv.ofBijective u hbij, hu⟩

private theorem root_le_of_meet (T U : ForkTree) (hT : T.Valid) (e : T.Leaf ≃ U.Leaf)
    (h : ∀ i j, T.meet i j = U.meet (e i) (e j)) : T.root ≤ U.root := by
  cases U with
  | leaf => exact T.root.property.2
  | fork b S V =>
      let l : S.Leaf := Classical.choice (leaf_nonempty S)
      let r : V.Leaf := Classical.choice (leaf_nonempty V)
      have h' := (T.root_le_meet hT (e.symm (Sum.inl l)) (e.symm (Sum.inr r))).trans_eq (h _ _)
      simpa only [Equiv.apply_symm_apply, meet, root] using h'

private theorem root_eq_of_meet (T U : ForkTree) (hT : T.Valid) (hU : U.Valid) (e : T.Leaf ≃ U.Leaf)
    (h : ∀ i j, T.meet i j = U.meet (e i) (e j)) : T.root = U.root := by
  refine le_antisymm (root_le_of_meet T U hT e h) (root_le_of_meet U T hU e.symm ?_)
  intro i j
  simpa only [Equiv.apply_symm_apply] using (h (e.symm i) (e.symm j)).symm

private theorem likelihood_eq_by_nodes {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (n : ℕ) :
    ∀ (T : ForkTree), T.nodes = n → ∀ (U : ForkTree), T.Valid → U.Valid →
    ∀ (e : T.Leaf ≃ U.Leaf), (∀ i j, T.meet i j = U.meet (e i) (e j)) →
    ∀ (σ : T.Leaf → Configuration m) (τ : U.Leaf → Configuration m), (∀ i, σ i = τ (e i)) →
    ∀ (a : Level), a ≤ T.root → T.likelihood R σ a = U.likelihood R τ a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn U hT hU e hm σ τ hs a ha
    cases T with
    | leaf =>
      cases U with
      | leaf =>
        have h : σ () = τ () := (hs ()).trans (congrArg τ (Subsingleton.elim _ _))
        simp only [likelihood, h]
      | fork b S V =>
        let l : S.Leaf := Classical.choice (leaf_nonempty S)
        let r : V.Leaf := Classical.choice (leaf_nonempty V)
        have h := congrArg e (Subsingleton.elim (e.symm (Sum.inl l)) (e.symm (Sum.inr r)))
        exact False.elim (Sum.inl_ne_inr (by simpa only [Equiv.apply_symm_apply] using h))
    | fork b S V =>
      have hbU : b = U.root := root_eq_of_meet (.fork b S V) U hT hU e hm
      obtain ⟨p⟩ := pieces_exist R (.fork b S V) hT b le_rfl
      obtain ⟨q⟩ := pieces_exist R U hU b hbU.le
      letI := p.finite
      letI := q.finite
      obtain ⟨eI, hi⟩ := same_fibers p.indexOf (q.indexOf ∘ e)
        p.indexOf_surjective (q.indexOf_surjective.comp e.surjective) (by
          intro i j
          rw [Function.comp_apply, Function.comp_apply, p.indexOf_eq, q.indexOf_eq, ← hm]
          exact or_congr e.injective.eq_iff.symm Iff.rfl)
      let eL (i : p.Index) : (p.child i).Leaf ≃ (q.child (eI i)).Leaf :=
        (p.fiber i).trans ((e.subtypeEquiv (fun l => by
          have hi' : eI (p.indexOf l) = q.indexOf (e l) := hi l
          rw [← hi', eI.injective.eq_iff])).trans (q.fiber (eI i)).symm)
      have hl (i : p.Index) (l : (p.child i).Leaf) :
          q.labels ⟨eI i, eL i l⟩ = e (p.labels ⟨i,l⟩) := by
        change ((q.fiber (eI i)) (eL i l)).val = _
        dsimp only [eL, Equiv.trans_apply]
        rw [Equiv.apply_symm_apply]
        rfl
      have hpq (i : p.Index) :
          (p.child i).likelihood R (fun l => σ (p.labels ⟨i,l⟩)) b =
            (q.child (eI i)).likelihood R (fun l => τ (q.labels ⟨eI i,l⟩)) b := by
        apply ih (p.child i).nodes ((p.smaller ⟨S,V,rfl⟩ i).trans_eq hn)
          (p.child i) rfl (q.child (eI i)) (p.valid i) (q.valid (eI i)) (eL i)
        · intro x y
          rw [← p.meet_within, ← q.meet_within, hl, hl]
          exact hm _ _
        · intro l
          rw [hl]
          exact hs _
        · exact p.above i
      have hEq : (.fork b S V : ForkTree).likelihood R σ b = U.likelihood R τ b := by
        funext z
        rw [p.factor, q.factor]
        refine Eq.trans (Finset.prod_congr rfl (fun i _ => congrFun (hpq i) z)) ?_
        exact eI.prod_comp (fun i => (q.child i).likelihood R (fun l => τ (q.labels ⟨i,l⟩)) b z)
      calc
        _ = transition R a b ((.fork b S V : ForkTree).likelihood R σ b) :=
          (likelihood_transition R hR (.fork b S V) σ (show a ≤ b from ha) le_rfl).symm
        _ = transition R a b (U.likelihood R τ b) := congrArg (transition R a b) hEq
        _ = _ := likelihood_transition R hR U τ (show a ≤ b from ha) hbU.le

end ForkTree

private def collapse (q : ℕ → Level) : {j : ℕ} → FiniteTerminalGenealogy j → ForkTree
  | _, .leaf => .leaf
  | _, .advance T => collapse q T
  | j, .fork S T => .fork (q j) (collapse q S) (collapse q T)

private def collapseLeaves (q : ℕ → Level) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → SpinAddress T ≃ (collapse q T).Leaf
  | _, .leaf => Equiv.refl _
  | _, .advance T => collapseLeaves q T
  | _, .fork S T => Equiv.sumCongr (collapseLeaves q S) (collapseLeaves q T)

private theorem collapse_valid (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1)
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    (collapse q T).Valid ∧ q j ≤ (collapse q T).root := by
  induction T with
  | leaf => exact ⟨trivial, h0.le⟩
  | @advance d T ih => exact ⟨ih.1, (hq (Nat.le_succ d)).trans ih.2⟩
  | fork S T ihS ihT => exact ⟨⟨ihS.2,ihT.2,ihS.1,ihT.1⟩, le_rfl⟩

private theorem collapse_meet (q : ℕ → Level) (h0 : q 0 = 1)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (i l : SpinAddress T) :
    (collapse q T).meet (collapseLeaves q T i) (collapseLeaves q T l) = meetLevel q i l := by
  induction T with
  | leaf => exact h0.symm
  | advance T ih => exact ih i l
  | fork S T ihS ihT =>
      rcases i with i|i <;> rcases l with l|l
      · exact ihS i l
      · rfl
      · rfl
      · exact ihT i l

private def gibbsKernel {m : ℕ} (R : CascadeRow m) : Kernel (Entering m) (Configuration m) :=
  (Kernel.const _ Measure.count).withDensity (gibbsWeight R)

private theorem gibbsKernel_sfinite {m : ℕ} (R : CascadeRow m) : IsSFiniteKernel (gibbsKernel R) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

private theorem gibbsKernel_apply {m : ℕ} (R : CascadeRow m) (z : Entering m) :
    gibbsKernel R z = rowGibbs R z.1 z.2 := by
  have h : Measurable (Function.uncurry (gibbsWeight R)) :=
    measurable_from_prod_countable_left (measurable_gibbsWeight_at R)
  rw [gibbsKernel, Kernel.withDensity_apply _ h, Kernel.const_apply]
  rfl

private def freshKernel {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (Entering m) (VectorBrownianSample m) :=
  (Kernel.const _ (vectorBrownianMeasure m)).withDensity (edgeWeight R a b)

private theorem freshKernel_sfinite {m : ℕ} (R : CascadeRow m) (a b : Level) :
    IsSFiniteKernel (freshKernel R a b) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

private theorem freshKernel_apply {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (z : Entering m) :
    freshKernel R a b z = freshEdge R z.1 a b z.2 := by
  rw [freshKernel, Kernel.withDensity_apply _ (measurable_edgeWeight R hR a b), Kernel.const_apply]
  rfl

private abbrev TreeRecord (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T

private def recordKernel {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → Kernel (Entering m) (TreeRecord m T)
  | _, .leaf => gibbsKernel R
  | _, .fork S T => Kernel.prod (recordKernel R hR q S) (recordKernel R hR q T)
  | _, @FiniteTerminalGenealogy.advance d T =>
      Kernel.compProd (freshKernel R (q (d+1)) (q d))
        ((recordKernel R hR q T).comap _ (measurable_afterEdge R hR (q (d+1)) (q d)))

private theorem recordKernel_sfinite {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j) : IsSFiniteKernel (recordKernel R hR q T) := by
  induction T with
  | leaf => exact gibbsKernel_sfinite R
  | fork S T ihS ihT =>
      letI := ihS
      letI := ihT
      rw [recordKernel]
      infer_instance
  | @advance d T ih =>
      letI := ih
      letI := freshKernel_sfinite R (q (d+1)) (q d)
      rw [recordKernel]
      infer_instance

private theorem recordKernel_apply {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j) (z : Entering m) :
    recordKernel R hR q T z = treeContinuation R z.1 q T z.2 := by
  induction T generalizing z with
  | leaf => exact gibbsKernel_apply R z
  | fork S T ihS ihT =>
      letI := recordKernel_sfinite R hR q S
      letI := recordKernel_sfinite R hR q T
      rw [recordKernel, Kernel.prod_apply, treeContinuation, ihS, ihT]
  | @advance d T ih =>
      let a := q (d+1)
      let b := q d
      let κ := freshKernel R a b
      let η := (recordKernel R hR q T).comap _ (measurable_afterEdge R hR a b)
      letI : IsSFiniteKernel κ := freshKernel_sfinite R a b
      letI := recordKernel_sfinite R hR q T
      haveI : IsSFiniteKernel η := inferInstance
      let ηz := η.comap (Prod.mk z) (measurable_const.prodMk measurable_id)
      let ζ := Kernel.prod Kernel.id ηz
      have hζ (w : VectorBrownianSample m) :
          ζ w = (treeContinuation R z.1 q T (edgeField R a z.2 w b)).map (Prod.mk w) := by
        rw [show ζ = Kernel.prod Kernel.id ηz from rfl, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod]
        exact congrArg (Measure.map (Prod.mk w)) (ih _)
      refine Measure.ext fun s hs => ?_
      change Kernel.compProd κ η z s = _
      rw [Kernel.compProd_apply hs, show κ z = _ from freshKernel_apply R hR a b z, treeContinuation]
      have hFun : (fun w => (treeContinuation R z.1 q T (edgeField R a z.2 w b)).map
          (Prod.mk w)) = (fun w => ζ w) := funext fun w => (hζ w).symm
      change _ = (freshEdge R z.1 a b z.2).bind
        (fun w => (treeContinuation R z.1 q T (edgeField R a z.2 w b)).map (Prod.mk w)) s
      rw [hFun, Measure.bind_apply hs ζ.measurable.aemeasurable]
      apply lintegral_congr
      intro w
      exact (Kernel.id_prod_apply' ηz w hs).symm

private def spinEvent {m j : ℕ} (T : FiniteTerminalGenealogy j)
    (σ : SpinAddress T → Configuration m) : Set (TreeRecord m T) :=
  { v | ∀ i, spinAt (E := VectorBrownianSample m) i v = σ i }

private theorem spinEvent_leaf {m : ℕ} (σ : SpinAddress .leaf → Configuration m) :
    spinEvent .leaf σ = {σ ()} := by
  ext v
  change (∀ i : Unit, v = σ i) ↔ v = σ ()
  exact ⟨fun h => h (), fun h i => by cases i; exact h⟩

private theorem spinEvent_fork {m j : ℕ} (S T : FiniteTerminalGenealogy j)
    (σ : SpinAddress (.fork S T) → Configuration m) :
    spinEvent (.fork S T) σ = spinEvent S (σ ∘ Sum.inl) ×ˢ spinEvent T (σ ∘ Sum.inr) := by
  ext v
  constructor
  · intro h
    exact ⟨fun l => h (Sum.inl l), fun r => h (Sum.inr r)⟩
  · rintro ⟨hl,hr⟩ (i|i)
    · exact hl i
    · exact hr i

private theorem measurable_spinEvent {m j : ℕ} (T : FiniteTerminalGenealogy j)
    (σ : SpinAddress T → Configuration m) : MeasurableSet (spinEvent T σ) := by
  induction T with
  | leaf => rw [spinEvent_leaf]; exact measurableSet_singleton _
  | advance T ih => exact measurable_snd (ih σ)
  | fork S T ihS ihT => rw [spinEvent_fork]; exact (ihS _).prod (ihT _)

private theorem treeContinuation_spinEvent {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) {j : ℕ}
    (T : FiniteTerminalGenealogy j) (σ : SpinAddress T → Configuration m) (z : Entering m) :
    treeContinuation R z.1 q T z.2 (spinEvent T σ) =
      (collapse q T).likelihood R (σ ∘ (collapseLeaves q T).symm) (q j) z := by
  induction T generalizing z with
  | leaf =>
      rw [treeContinuation, spinEvent_leaf]
      change rowGibbs R z.1 z.2 {σ ()} = transition R (q 0) 1 (fun z => gibbsWeight R z (σ ())) z
      rw [h0, transition_same, rowGibbs, withDensity_apply _ (measurableSet_singleton _),
        lintegral_singleton]
      simp [gibbsWeight]
  | fork S T ihS ihT =>
      haveI : SFinite (treeContinuation R z.1 q S z.2) := by
        rw [← recordKernel_apply R hR q S z]
        letI := recordKernel_sfinite R hR q S
        infer_instance
      haveI : SFinite (treeContinuation R z.1 q T z.2) := by
        rw [← recordKernel_apply R hR q T z]
        letI := recordKernel_sfinite R hR q T
        infer_instance
      rw [treeContinuation, spinEvent_fork, Measure.prod_prod, ihS, ihT]
      change _ = transition R (q _) (q _) _ z
      rw [transition_same]
      rfl
  | @advance d T ih =>
      letI := recordKernel_sfinite R hR q T
      letI := freshKernel_sfinite R (q (d+1)) (q d)
      rw [← recordKernel_apply R hR q (.advance T) z, recordKernel,
        Kernel.compProd_apply (measurable_spinEvent (.advance T) σ), freshKernel_apply R hR]
      have h (w : VectorBrownianSample m) :
          (Prod.mk w ⁻¹' spinEvent (.advance T) σ) = spinEvent T σ := rfl
      simp only [h, Kernel.comap_apply]
      let f := (collapse q T).likelihood R (σ ∘ (collapseLeaves q T).symm) (q d)
      calc
        _ = transition R (q (d+1)) (q d) f z := by
          apply lintegral_congr
          intro w
          let y := (z.1, edgeField R (q (d+1)) z.2 w (q d))
          exact congrArg (fun μ => μ (spinEvent T σ)) (recordKernel_apply R hR q T y) |>.trans (ih σ y)
        _ = _ := congrFun (ForkTree.likelihood_transition R hR (collapse q T) _
          (hq (Nat.le_succ d)) (collapse_valid q hq h0 T).2) z

private theorem rawLaw_spin_singleton {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (s : Fin k → Configuration m) :
    (rawLaw R G.level G.tree).map (fun z i =>
      spinAt (E := VectorBrownianSample m) (G.labels i) z.2) {s} =
      ∫⁻ g, (collapse G.level G.tree).likelihood R
        (s ∘ (G.labels.trans (collapseLeaves G.level G.tree)).symm) 0 (g,0) ∂rowRoot R := by
  let T := G.tree
  let f := fun (z : Couplings m × TreeRecord m T) i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2
  have hf : Measurable f := Measurable.of_eval (fun i =>
    (measurable_observationLeafSpin (E := VectorBrownianSample m) (S := Configuration m)
      T (G.labels i)).comp measurable_snd)
  let κ := (recordKernel R hR G.level T).comap (fun g : Couplings m => (g, (0 : FieldFn m)))
    (measurable_id.prodMk measurable_const)
  let μ := Kernel.prod Kernel.id κ
  haveI : IsSFiniteKernel κ := by
    letI := recordKernel_sfinite R hR G.level T
    dsimp only [κ]
    infer_instance
  have hμ (g : Couplings m) : μ g = (treeContinuation R g G.level T 0).map (Prod.mk g) := by
    rw [show μ = Kernel.prod Kernel.id κ from rfl, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    exact congrArg (Measure.map (Prod.mk g)) (recordKernel_apply R hR G.level T (g,0))
  change ((rowRoot R).bind (fun g => (treeContinuation R g G.level T 0).map (Prod.mk g))).map f {s} = _
  simp_rw [← hμ]
  rw [Measure.map_apply hf (measurableSet_singleton _),
    Measure.bind_apply (hf (measurableSet_singleton _)) μ.measurable.aemeasurable]
  apply lintegral_congr
  intro g
  rw [hμ, Measure.map_apply (f := Prod.mk g) (measurable_const.prodMk measurable_id)
    (hf (measurableSet_singleton _))]
  have hset : Prod.mk g ⁻¹' (f ⁻¹' {s}) = spinEvent T (s ∘ G.labels.symm) := by
    ext v
    change (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) v) = s ↔
      ∀ l : SpinAddress T, spinAt (E := VectorBrownianSample m) l v = s (G.labels.symm l)
    constructor
    · intro h l
      simpa only [Equiv.apply_symm_apply] using congrFun h (G.labels.symm l)
    · intro h
      exact funext (fun i => by simpa only [Equiv.symm_apply_apply] using h (G.labels i))
  rw [hset]
  have h := treeContinuation_spinEvent R hR G.level G.schedule.1 G.schedule.2.1 T
    (s ∘ G.labels.symm) (g,0)
  rw [G.schedule.2.2] at h
  exact h

public theorem matchLabelledAncestorLevels_of_deps : MatchLabelledAncestorLevelsStatement := by
  intro m k R hR _ G H hm
  apply Measure.ext_of_singleton
  intro s
  rw [rawLaw_spin_singleton R hR G s, rawLaw_spin_singleton R hR H s]
  let T := collapse G.level G.tree
  let U := collapse H.level H.tree
  let eG : Fin k ≃ T.Leaf := G.labels.trans (collapseLeaves G.level G.tree)
  let eH : Fin k ≃ U.Leaf := H.labels.trans (collapseLeaves H.level H.tree)
  let e : T.Leaf ≃ U.Leaf := eG.symm.trans eH
  have hT := (collapse_valid G.level G.schedule.1 G.schedule.2.1 G.tree).1
  have hU := (collapse_valid H.level H.schedule.1 H.schedule.2.1 H.tree).1
  have hMeets (i j : T.Leaf) : T.meet i j = U.meet (e i) (e j) := by
    obtain ⟨l,rfl⟩ := eG.surjective i
    obtain ⟨r,rfl⟩ := eG.surjective j
    have he (a : Fin k) : e (eG a) = eH a := by simp [e]
    rw [he, he]
    exact (collapse_meet G.level G.schedule.2.1 G.tree _ _).trans
      ((hm l r).trans (collapse_meet H.level H.schedule.2.1 H.tree _ _).symm)
  have hS (i : T.Leaf) : (s ∘ eG.symm) i = (s ∘ eH.symm) (e i) := by simp [e]
  have hEq := ForkTree.likelihood_eq_by_nodes R hR T.nodes T rfl U hT hU e hMeets
    (s ∘ eG.symm) (s ∘ eH.symm) hS 0 T.root.property.1
  exact lintegral_congr (fun g => congrFun hEq (g,0))

end SKUpper
