module
public import SKUpper.Assemblies.II.RestartNativeCellMartingale
public import StochasticCalculus.ItoMaximal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup StochasticCalculus
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 800000

theorem elapsed_native_time_mono (a : Level) :
    Monotone (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) :=
  fun q r h => Real.toNNReal_le_toNNReal (sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from h) _)

def nativeElapsedFiltration (n : ℕ) (a : Level) :
    Filtration Level (inferInstance : MeasurableSpace (VectorDisorderBrownianSample n)) :=
  monotoneReindexFiltration (vectorBrownianFiltration n)
    (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) (elapsed_native_time_mono a)

theorem nativeGridSpinPrediction_martingale {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (v : Configuration n → ℝ) (B : ℝ) (hB : ∀ σ, ‖v σ‖ ≤ B) :
    let M (q : Level) := nativeGridSpinPrediction μ j β t ht.le a p x v (max a q)
    Martingale M (nativeElapsedFiltration n a) (vectorDisorderBrownianMeasure n) ∧
      ∀ q, MemLp (M q) 2 (vectorDisorderBrownianMeasure n) := by
  let F := nativeElapsedFiltration n a
  let P := vectorDisorderBrownianMeasure n
  let r (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
  let M (q : Level) := nativeGridSpinPrediction μ j β t ht.le a p x v (max a q)
  have htime (q : Level) : r (max a q) = r q := by
    rcases le_total a q with h | h
    · rw [max_eq_right h]
    · have h' : (q : ℝ) - (a : ℝ) ≤ 0 := sub_nonpos.mpr h
      simp [r, max_eq_left h, Real.toNNReal_eq_zero.mpr h']
  have hM_adapted (q : Level) : StronglyMeasurable[F q] (M q) := by
    have hX := (stronglyAdapted_vectorRestartState
      (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le a p x (r (max a q))).measurable
    change StronglyMeasurable[vectorBrownianFiltration n (r q)] (M q)
    rw [← htime q]
    have hV := (measurable_of_finite v).stronglyMeasurable.integral_kernel
      (κ := cavityVectorEndpointSpinKernel (Paper.parisiGridMeasure μ (vectorDyadicIndex j))
        β t ht.le (max a q))
    exact (hV.measurable.comp (measurable_const.prodMk hX)).stronglyMeasurable
  have hMb (q : Level) (w : VectorDisorderBrownianSample n) : ‖M q w‖ ≤ B := by
    unfold M nativeGridSpinPrediction
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := cavityVectorEndpointSpinKernel
        (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le (max a q)
          (p, vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j))
            β t ht.le a p x (r (max a q)) w)) (.of_forall hB)
  have hM₂ (q : Level) : MemLp (M q) 2 P :=
    (memLp_const B).mono' ((hM_adapted q).mono (F.le q)).aestronglyMeasurable
      (.of_forall (hMb q))
  have hInt (q : Level) : Integrable (M q) P := (hM₂ q).integrable (by norm_num)
  refine ⟨⟨hM_adapted, fun q s hqs => ?_⟩, hM₂⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le q) (hInt s)
    (fun _ _ _ => (hInt q).integrableOn) ?_ (hM_adapted q).aestronglyMeasurable
  intro A hA _
  let Z : VectorDisorderBrownianSample n → ℝ := A.indicator (fun _ => 1)
  have hZ : Measurable[F q] Z := measurable_const.indicator hA
  have hZ' : Measurable[vectorBrownianFiltration n (r (max a q))] Z := by
    rw [htime q]
    exact hZ
  have hZb (w : VectorDisorderBrownianSample n) : ‖Z w‖ ≤ (1 : ℝ≥0) := by
    by_cases hw : w ∈ A <;> simp [Z, hw]
  have h := nativeGridSpinPrediction_pair μ j β t hβ ht a p x v
    (le_max_left a q) (max_le_max_left a hqs) Z hZ' 1 hZb
  have hind (u : Level) : (fun w => Z w * M u w) = A.indicator (M u) := by
    funext w
    by_cases hw : w ∈ A <;> simp [Z, hw]
  change (∫ w, Z w * M q w ∂P) = (∫ w, Z w * M s w ∂P) at h
  rw [hind q, hind s, integral_indicator (F.le q A hA),
    integral_indicator (F.le q A hA)] at h
  exact h

theorem nativeElapsed_wiener_martingale {n : ℕ} (a : Level) (i : Fin n) :
    Martingale (fun (q : Level) w => disorderVectorBrownian (((q : ℝ) - (a : ℝ)).toNNReal) w i)
      (nativeElapsedFiltration n a) (vectorDisorderBrownianMeasure n) :=
  martingale_comp_monotone (martingale_disorderVectorBrownian_coordinate i) _
    (elapsed_native_time_mono a)

end SKUpper
