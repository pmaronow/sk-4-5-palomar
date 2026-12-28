module
public import SKUpper.Marked.ContinuationDensityClock

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SKUpper

open QuantitativePaper

def meshClockField {m : ℕ} (T : ℕ → Fin m → ℝ≥0) (x : Fin m → ℝ)
    (j : ℕ) (w : VectorBrownianSample m) : Fin m → ℝ :=
  fun i => x i + Paper.canonicalBrownian (T j i) (w i)

@[fun_prop] theorem measurable_meshClockField {m : ℕ} (T : ℕ → Fin m → ℝ≥0)
    (x : Fin m → ℝ) (j : ℕ) : Measurable (meshClockField T x j) :=
  Measurable.of_eval fun i => measurable_const.add
    ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i))

def meshClockLogDensity {m : ℕ} (T : ℕ → Fin m → ℝ≥0) (mass : ℕ → ℝ)
    (U : ℕ → (Fin m → ℝ) → ℝ) (k : ℕ) (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  ∑ j ∈ Finset.range k, mass j * (U (j+1) (meshClockField T x (j+1) w) -
    U j (meshClockField T x j w))

@[fun_prop] theorem measurable_meshClockLogDensity {m : ℕ} (T : ℕ → Fin m → ℝ≥0)
    (mass : ℕ → ℝ) (U : ℕ → (Fin m → ℝ) → ℝ) (hU : ∀ j, Measurable (U j))
    (k : ℕ) (x : Fin m → ℝ) :
    Measurable (meshClockLogDensity T mass U k x) := by
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (((hU (j+1)).comp (measurable_meshClockField T x (j+1))).sub
      ((hU j).comp (measurable_meshClockField T x j)))

theorem lintegral_normalizedHeatStep {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (mass v : ℝ) (u : A → ℝ)
    (hI : Integrable (fun w => Real.exp (mass * u w)) P)
    (h : mass ≠ 0 → v = Real.log (∫ w, Real.exp (mass * u w) ∂P) / mass) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (mass * (u w-v))) ∂P) = 1 := by
  by_cases hm : mass = 0
  · simp [hm]
  · let C := ∫ w, Real.exp (mass * u w) ∂P
    have hC : 0 < C := integral_exp_pos hI
    have hv : mass*v = Real.log C := by
      rw [h hm]
      field_simp
      rfl
    have hExp (w : A) :
        Real.exp (mass * (u w-v)) = Real.exp (mass * u w) / C := by
      rw [mul_sub, hv, Real.exp_sub, Real.exp_log hC]
    simp_rw [hExp]
    rw [← ofReal_integral_eq_lintegral_ofReal (hI.div_const C)
      (.of_forall fun w => div_nonneg (Real.exp_pos _).le hC.le),
      integral_div, div_self hC.ne', ENNReal.ofReal_one]

set_option maxHeartbeats 800000 in

theorem lintegral_meshClockDensity_eq_one {m : ℕ} (T : ℕ → Fin m → ℝ≥0) (hT : Monotone T)
    (mass : ℕ → ℝ) (U : ℕ → (Fin m → ℝ) → ℝ) (hU : ∀ j, Measurable (U j))
    (k : ℕ) (x : Fin m → ℝ)
    (hn : ∀ j < k, ∀ y : Fin m → ℝ,
      (∫⁻ w, ENNReal.ofReal (Real.exp (mass j *
        (U (j+1) (y + retimedBrownianFresh (T j) (T (j+1)) w) - U j y)))
        ∂vectorBrownianMeasure m) = 1) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (meshClockLogDensity T mass U k x w))
      ∂vectorBrownianMeasure m) = 1 := by
  induction k with
  | zero => simp [meshClockLogDensity]
  | succ k ih =>
    let P := Fin m → ℝ≥0 → ℝ
    let X := Fin m → ℝ
    let v : ℕ → P → X := fun j p i => x i + p i (T j i)
    have hv (j : ℕ) : Measurable (v j) :=
      Measurable.of_eval fun i => measurable_const.add
        ((measurable_pi_apply (T j i)).comp (measurable_pi_apply i))
    let L : P → ℝ := fun p => ∑ j ∈ Finset.range k,
      mass j * (U (j+1) (v (j+1) p) - U j (v j p))
    have hL : Measurable L := Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (((hU (j+1)).comp (hv (j+1))).sub ((hU j).comp (hv j)))
    let F : P × X → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (L z.1)) *
      ENNReal.ofReal (Real.exp (mass k * (U (k+1) (v k z.1+z.2) - U k (v k z.1))))
    have hF : Measurable F := by
      exact (Real.measurable_exp.comp (hL.comp measurable_fst)).ennreal_ofReal.mul
        (Real.measurable_exp.comp (measurable_const.mul (((hU (k+1)).comp
          (((hv k).comp measurable_fst).add measurable_snd)).sub
          ((hU k).comp ((hv k).comp measurable_fst))))).ennreal_ofReal
    have hvpast (j : ℕ) (hj : j ≤ k) (w : VectorBrownianSample m) :
        v j (retimedBrownianPast (T k) w) = meshClockField T x j w := by
      ext i
      simp only [v, retimedBrownianPast, meshClockField, min_eq_left (hT hj i)]
    have hLpast (w : VectorBrownianSample m) :
        L (retimedBrownianPast (T k) w) = meshClockLogDensity T mass U k x w := by
      unfold L meshClockLogDensity
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j+1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      rw [hvpast (j+1) hj', hvpast j (Nat.le_of_succ_le hj')]
    have hvnext (w : VectorBrownianSample m) :
        v k (retimedBrownianPast (T k) w) +
          retimedBrownianIncrement (T k) (T (k+1)) w = meshClockField T x (k+1) w := by
      rw [hvpast k le_rfl]
      ext i
      change x i + Paper.canonicalBrownian (T k i) (w i) +
        (Paper.canonicalBrownian (T (k+1) i) (w i) - Paper.canonicalBrownian (T k i) (w i)) = _
      unfold meshClockField
      ring
    have hpoint (w : VectorBrownianSample m) :
        ENNReal.ofReal (Real.exp (meshClockLogDensity T mass U (k+1) x w)) =
          F (retimedBrownianPast (T k) w, retimedBrownianIncrement (T k) (T (k+1)) w) := by
      unfold F
      change _ = ENNReal.ofReal (Real.exp (L (retimedBrownianPast (T k) w))) *
        ENNReal.ofReal (Real.exp (mass k * (U (k+1) (v k (retimedBrownianPast (T k) w) +
          retimedBrownianIncrement (T k) (T (k+1)) w) - U k (v k (retimedBrownianPast (T k) w)))))
      rw [hLpast, hvnext, hvpast k le_rfl, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp only [meshClockLogDensity, Finset.sum_range_succ]
    rw [lintegral_congr hpoint,
      lintegral_retimedBrownian_step (T k) (T (k+1)) (hT (Nat.le_succ k)) F hF]
    have hinner (p : P) : (∫⁻ w, F (p,retimedBrownianFresh (T k) (T (k+1)) w)
        ∂vectorBrownianMeasure m) = ENNReal.ofReal (Real.exp (L p)) := by
      change (∫⁻ w, ENNReal.ofReal (Real.exp (L p)) *
        ENNReal.ofReal (Real.exp (mass k *
          (U (k+1) (v k p + retimedBrownianFresh (T k) (T (k+1)) w) - U k (v k p))))
        ∂vectorBrownianMeasure m) = _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hn k (Nat.lt_succ_self k), mul_one]
    simp_rw [hinner]
    have hmExp : Measurable (fun p : P => ENNReal.ofReal (Real.exp (L p))) :=
      (Real.measurable_exp.comp hL).ennreal_ofReal
    rw [lintegral_map hmExp (measurable_retimedBrownianPast (T k))]
    simp_rw [hLpast]
    exact ih (fun j hj => hn j (Nat.lt_trans hj (Nat.lt_succ_self k)))

theorem meshClockLogDensity_stieltjes (mass V : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), mass j * (V (j+1)-V j)) =
      mass k * V (k+1) - mass 0 * V 0 -
        ∑ j ∈ Finset.range k, (mass (j+1)-mass j) * V (j+1) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ (n := k+1), ih, Finset.sum_range_succ (n := k)]
    ring

end SKUpper
