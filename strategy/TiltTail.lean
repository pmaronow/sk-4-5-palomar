module
public import QuantitativePaper.VectorEuclideanCoordinates
public import QuantitativePaper.VectorMeasureMarkedConditionalLaw
public import ExactOrder
public import QuantitativePaper.VectorControlRepresentation
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped BigOperators InnerProductSpace NNReal
namespace SKSharp
noncomputable section

private abbrev CompletionSpace (n : ℕ) := EuclideanSpace ℝ (Option (Edge n))

private def completionCoordinates (n : ℕ) (z : CompletionSpace n) : Couplings n × ℝ :=
  flatCompletionCoordinates n z.ofLp

private theorem completionCoordinates_measurable (n : ℕ) : Measurable (completionCoordinates n) :=
  (measurable_flatCompletionCoordinates n).comp (by fun_prop)

private theorem completionCoordinates_map (n : ℕ) :
    (SYK.standardGaussianMeasureOnEuclidean (Option (Edge n))).map (completionCoordinates n) =
      completionLaw n := by
  rw [SYK.standardGaussianMeasureOnEuclidean, Measure.map_map (completionCoordinates_measurable n)
    (by fun_prop)]
  exact flatCompletionCoordinates_map n

private def disorderCoefficient (n : ℕ) (β : ℝ) (σ : Configuration n) : CompletionSpace n :=
  WithLp.toLp 2 fun i => match i with
    | none => Paper.physicalSKCoefficient n β σ none
    | some e => -Paper.physicalSKCoefficient n β σ (some e)

private theorem disorderCoefficient_norm_sq {n : ℕ} (hn : 0 < n) (β : ℝ) (σ : Configuration n) :
    ‖disorderCoefficient n β σ‖ ^ 2 = (n:ℝ)*β^2/2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ i, Paper.physicalSKCoefficient n β σ i * Paper.physicalSKCoefficient n β σ i := by
      apply Finset.sum_congr rfl
      intro i _
      cases i <;> simp [disorderCoefficient, pow_two]
    _ = _ := by
      rw [Paper.physicalSKCoefficient_covariance]
      have hspin (i : Fin n) : Paper.spinSign (σ i) * Paper.spinSign (σ i) = 1 := by
        rw [← pow_two, Paper.spinSign_sq]
      simp [hspin, one_div, hn']

private theorem terminalExponent_coordinates {n : ℕ} (hn : 0 < n) (β t : ℝ)
    (z : CompletionSpace n) (x : Field n) (σ : Configuration n) :
    vectorTerminalExponent n β t (completionCoordinates n z) x σ =
      Real.sqrt t * inner ℝ (disorderCoefficient n β σ) z + fieldDot x σ := by
  unfold vectorTerminalExponent energy Paper.skHamiltonian completionCoordinates flatCompletionCoordinates
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
  simp only [disorderCoefficient, star_trivial, Paper.physicalSKCoefficient, Paper.skCommonNoiseCoefficient,
    hn.ne', ite_false, neg_mul, neg_neg, zero_mul, add_zero]
  have hs : β * (Real.sqrt (1/2:ℝ) * z none) = β / Real.sqrt 2 * z none := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
    ring
  have he : (β * (1 / Real.sqrt (n:ℝ) * ∑ e : Edge n,
      z (some e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))) =
      ∑ e : Edge n, z (some e) * ((β / Real.sqrt (n:ℝ)) *
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) := by
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  change β * Real.sqrt t * ((1 / Real.sqrt (n:ℝ)) * ∑ e : Edge n,
      z (some e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) +
      Real.sqrt (1/2:ℝ) * z none) + fieldDot x σ = _
  calc
    _ = Real.sqrt t * (β * ((1/Real.sqrt (n:ℝ)) * ∑ e : Edge n,
          z (some e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) +
        β * (Real.sqrt (1/2:ℝ) * z none)) + fieldDot x σ := by ring
    _ = _ := by
      rw [he, hs]
      ac_rfl

private def disorderLip (n : ℕ) (β : ℝ) : ℝ :=
  (1 + |β|) * Real.sqrt (n:ℝ)

private theorem disorderLip_pos {n : ℕ} (hn : 0 < n) (β : ℝ) : 0 < disorderLip n β := by
  unfold disorderLip
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

private theorem terminalExponent_disorder_bound {n : ℕ} (hn : 0 < n) (β t : ℝ)
    (ht : t ≤ 1) (z w : CompletionSpace n) (x : Field n) (σ : Configuration n) :
    |vectorTerminalExponent n β t (completionCoordinates n z) x σ -
      vectorTerminalExponent n β t (completionCoordinates n w) x σ| ≤
        disorderLip n β * ‖z-w‖ := by
  simp only [terminalExponent_coordinates hn, add_sub_add_right_eq_sub, ← mul_sub,
    ← inner_sub_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
  have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht
  have hnorm : ‖disorderCoefficient n β σ‖ ≤ disorderLip n β := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have he : (disorderLip n β)^2 = (1 + |β|)^2 * (n:ℝ) := by
      rw [disorderLip, mul_pow, Real.sq_sqrt hn0]
    have hh : (β^2 / 2) ≤ (1+|β|)^2 := by
      nlinarith [sq_abs β, abs_nonneg β, sq_nonneg β]
    have hm := mul_le_mul_of_nonneg_right hh hn0
    rw [← he] at hm
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (disorderLip_pos hn β).le
    rw [disorderCoefficient_norm_sq hn]
    linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

private theorem measurePotential_disorder_lipschitz {n : ℕ} (hn : 0 < n)
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    LipschitzWith (disorderLip n β).toNNReal
      (fun z : CompletionSpace n => vectorMeasurePotential μ β t (completionCoordinates n z) 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (disorderLip_pos hn β).le]
  apply le_of_tendsto (((tendsto_vectorDyadicPotential μ β t ht (completionCoordinates n z) 0).sub
    (tendsto_vectorDyadicPotential μ β t ht (completionCoordinates n w) 0)).abs)
  apply Eventually.of_forall
  intro j
  have hRec (k : ℕ) (s : SpinGlass.Targets.RSBScheme k) (m : ℕ) (x : Field n) :
      |vectorRecursion s β t (completionCoordinates n z) m x -
       vectorRecursion s β t (completionCoordinates n w) m x| ≤ disorderLip n β * ‖z-w‖ := by
    induction m generalizing x with
    | zero =>
      exact abs_terminalPotential_sub_le _ _ _ (terminalExponent_disorder_bound hn β t ht z w x)
    | succ m ih =>
      exact abs_vectorColeHopfStep_sub_le _ _ _ (vectorRecursion_lipschitz s β t _ m)
        (vectorRecursion_lipschitz s β t _ m) _ _ _ (s.m_nonneg (Nat.sub_le _ _)) ih x
  exact hRec _ _ _ _

private theorem outerWeight_sq_integrable {n : ℕ} (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) : Integrable (fun p => (vectorMeasureOuterWeight μ β t a p)^2) (completionLaw n) := by
  have he := (integrable_exp_vectorMeasurePotential (n := n) μ β t ht (2*a) 0).div_const
    ((vectorMeasureOuterPartition (n := n) μ β t a)^2)
  convert he using 1
  ext p
  rw [vectorMeasureOuterWeight, div_pow, ← Real.exp_nat_mul]
  norm_num
  rw [mul_assoc]

theorem disorderTilt_secondMoment {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) :
    (∫ p, (vectorMeasureOuterWeight μ β t a p)^2 ∂completionLaw n) ≤
      Real.exp (2*(1+|β|)^2*n*a^2) := by
  let P := SYK.standardGaussianMeasureOnEuclidean (Option (Edge n))
  let V := fun p : Couplings n × ℝ => vectorMeasurePotential μ β t p 0
  let m := ∫ p, V p ∂completionLaw n
  let F := V ∘ completionCoordinates n
  have hmeas : Measurable V := measurable_vectorMeasurePotential_initial μ β t ht
  have hF : (∫ z, F z ∂P) = m := by
    unfold m
    rw [← completionCoordinates_map n, integral_map (completionCoordinates_measurable n).aemeasurable
      hmeas.aestronglyMeasurable]
    rfl
  have hJ : Real.exp (a*m) ≤ vectorMeasureOuterPartition (n := n) μ β t a := by
    have h := convexOn_exp.map_integral_le (μ := completionLaw n) Real.continuous_exp.continuousOn
      isClosed_univ (.of_forall fun _ => mem_univ _)
      ((integrable_vectorMeasurePotential (n := n) μ β t ht 0).const_mul a)
      (integrable_exp_vectorMeasurePotential (n := n) μ β t ht a 0)
    rwa [integral_const_mul] at h
  have hE : (∫ p, Real.exp ((2*a)*(V p-m)) ∂completionLaw n) ≤
      Real.exp (2*(1+|β|)^2*n*a^2) := by
    have h := SYK.product_standardGaussian_mgf_le F (disorderLip n β) (disorderLip_pos hn β)
      (measurePotential_disorder_lipschitz hn μ β t ht) (2*a)
    change (∫ z, Real.exp ((2*a)*(F z-(∫ y, F y ∂P))) ∂P) ≤ _ at h
    rw [hF, disorderLip, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h
    have hEq : (∫ z, Real.exp ((2*a)*(F z-m)) ∂P) =
        ∫ p, Real.exp ((2*a)*(V p-m)) ∂completionLaw n := by
      rw [← completionCoordinates_map n, integral_map (completionCoordinates_measurable n).aemeasurable
        (show Measurable (fun p => Real.exp ((2*a)*(V p-m))) by fun_prop).aestronglyMeasurable]
      rfl
    rw [hEq] at h
    exact h.trans_eq (congrArg Real.exp (by ring))
  have hIe : Integrable (fun p => Real.exp ((2*a)*(V p-m))) (completionLaw n) := by
    convert (integrable_exp_vectorMeasurePotential (n := n) μ β t ht (2*a) 0).const_mul
      (Real.exp (-(2*a)*m)) using 1
    ext p
    rw [← Real.exp_add]
    congr 1
    unfold V
    ring
  apply (integral_mono (outerWeight_sq_integrable μ β t a ht) hIe ?_).trans hE
  intro p
  have hh : Real.exp (a*V p) / vectorMeasureOuterPartition (n := n) μ β t a ≤
      Real.exp (a*V p) / Real.exp (a*m) := div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hJ
  change (Real.exp (a*V p) / vectorMeasureOuterPartition (n := n) μ β t a)^2 ≤ _
  rw [← Real.exp_sub] at hh
  refine (pow_le_pow_left₀ (div_nonneg (Real.exp_nonneg _)
    (vectorMeasureOuterPartition_pos μ β t a ht).le) hh 2).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem disorderTilt_event_le {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) {E : Set (VectorDisorderBrownianSample n)} (hE : MeasurableSet E) :
    (vectorMeasureDisorderTilt μ β t a).real E ≤
      Real.exp ((1+|β|)^2*n*a^2) * Real.sqrt ((vectorDisorderBrownianMeasure n).real E) := by
  let P := vectorDisorderBrownianMeasure n
  let W := fun p : Couplings n × ℝ => vectorMeasureOuterWeight μ β t a p
  let w := W ∘ (Prod.fst : VectorDisorderBrownianSample n → Couplings n × ℝ)
  let f := E.indicator (fun _ => (1:ℝ))
  have hW : Measurable W := measurable_vectorMeasureOuterWeight μ β t a ht
  have hw : Measurable w := hW.comp measurable_fst
  have hnw (p : VectorDisorderBrownianSample n) : 0 ≤ w p :=
    div_nonneg (Real.exp_nonneg _) (vectorMeasureOuterPartition_pos μ β t a ht).le
  have hf : Measurable f := measurable_const.indicator hE
  have hf0 (p : VectorDisorderBrownianSample n) : 0 ≤ f p := indicator_nonneg (fun _ _ => zero_le_one) _
  have hf2 (p : VectorDisorderBrownianSample n) : f p^2 = f p := by
    by_cases hp : p ∈ E <;> simp [f, hp]
  have hwi : Integrable (fun p => w p^2) P :=
    (hasLaw_initialVectorDisorder n).integrable_comp (outerWeight_sq_integrable μ β t a ht)
  have hfi : Integrable f P := (integrable_const (1:ℝ)).indicator hE
  have hfsq : Integrable (fun p => f p^2) P := by simpa only [hf2] using hfi
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hnw) (.of_forall hf0)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr hwi)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfsq)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hf2] at h
  have hEq : (∫ p, w p*f p ∂P) = (vectorMeasureDisorderTilt μ β t a).real E := by
    rw [← integral_indicator_one hE]
    change (∫ p, w p * f p ∂P) = ∫ p, f p ∂vectorMeasureDisorderTilt μ β t a
    change _ = ∫ p, f p ∂(P.withDensity fun p => ENNReal.ofReal (w p))
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hnw _), smul_eq_mul]
  have hwEq : (∫ p, w p^2 ∂P) = ∫ p, W p^2 ∂completionLaw n :=
    (hasLaw_initialVectorDisorder n).integral_comp (hW.pow_const (2:ℕ)).aestronglyMeasurable
  have hfEq : (∫ p, f p ∂P) = P.real E := integral_indicator_one hE
  rw [hEq, hwEq, hfEq] at h
  have hsq := Real.sqrt_le_sqrt (disorderTilt_secondMoment hn μ β t a ht)
  rw [← Real.exp_half, show (2*(1+|β|)^2*(n:ℝ)*a^2)/2 = (1+|β|)^2*n*a^2 by ring] at hsq
  exact h.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))

theorem lowerMarked_disorderEvent {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    {β t b : ℝ} (hβ : 0 < β) (ht : t ≤ 1) (hb : 1 ≤ b)
    {E : Set (VectorDisorderBrownianSample n)} (hE : MeasurableSet E) :
    (vectorMeasureSpinPathLaw μ β t ((radius n^4/b^10)/β) ht).real (Prod.fst ⁻¹' E) ≤
      Real.exp (((1+|β|)^2/β^2)*radius n^3) *
        Real.sqrt ((vectorDisorderBrownianMeasure n).real E) := by
  let a := (radius n^4/b^10)/β
  have hN : (n:ℝ)*radius n^5 = 1 := by
    unfold radius
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show -(1/5:ℝ) * ↑(5:ℕ) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hN8 : (n:ℝ)*radius n^8 = radius n^3 := by
    linear_combination radius n^3 * hN
  have hscale : (n:ℝ)*a^2 ≤ radius n^3/β^2 := by
    calc
      (n:ℝ)*a^2 = (n:ℝ)*radius n^8 / β^2 / b^20 := by
        unfold a
        ring
      _ = (radius n^3/β^2) / b^20 := by rw [hN8]
      _ ≤ radius n^3/β^2 := div_le_self
        (div_pos (pow_pos (radius_pos hn) _) (sq_pos_of_pos hβ)).le (one_le_pow₀ hb)
  have hm := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := n) μ β t a ht).map_eq
  change (vectorMeasureSpinPathLaw μ β t a ht).real (Prod.fst ⁻¹' E) ≤ _
  rw [measureReal_def, ← Measure.map_apply measurable_fst hE, hm, ← measureReal_def]
  refine (disorderTilt_event_le hn μ β t a ht hE).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  calc
    (1+|β|)^2*n*a^2 = (1+|β|)^2*((n:ℝ)*a^2) := by ring
    _ ≤ (1+|β|)^2*(radius n^3/β^2) := mul_le_mul_of_nonneg_left hscale (sq_nonneg _)
    _ = ((1+|β|)^2/β^2)*radius n^3 := by ring

end
end SKSharp
