module
public import EnergyPosterior
public import QuantitativePaper.VectorFiniteScoreBudget

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def quadratic (H : Field n →L[ℝ] Field n) (v : Field n) : ℝ :=
  ⟪v,H v⟫_ℝ

theorem continuous_quadratic : Continuous (fun p : (Field n →L[ℝ] Field n) × Field n =>
    quadratic p.1 p.2) := continuous_snd.inner (continuous_fst.clm_apply continuous_snd)

theorem norm_quadratic (H : Field n →L[ℝ] Field n) (v : Field n) :
    ‖quadratic H v‖ ≤ ‖H‖ * ‖v‖^2 := by
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (H.le_opNorm v) (norm_nonneg _)).trans_eq (by ring))

private theorem quadratic_sum (H : Field n →L[ℝ] Field n) (v : Field n) :
    quadratic H v = ∑ l : Fin n, v l * (∑ j : Fin n, v j * H (EuclideanSpace.single j 1) l) := by
  have hv : (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v := by
    apply PiLp.ext
    intro l
    change (EuclideanSpace.proj l) (∑ j : Fin n, v j • EuclideanSpace.single j (1:ℝ)) = v l
    rw [map_sum]
    simp
  have he (l : Fin n) : H v l = ∑ j : Fin n, v j * H (EuclideanSpace.single j 1) l := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    change (EuclideanSpace.proj l) (∑ j : Fin n, H (v j • EuclideanSpace.single j 1)) = _
    rw [map_sum]
    simp
  simp only [quadratic,PiLp.inner_apply, RCLike.inner_apply, conj_trivial,he,mul_comm]

theorem measurable_quadratic_entries {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Field n →L[ℝ] Field n} {v : Ω → Field n}
    (hH : ∀ j l, Measurable (fun ω => H ω (EuclideanSpace.single j 1) l))
    (hv : Measurable v) :
    Measurable (fun ω => quadratic (H ω) (v ω)) := by
  simp_rw [quadratic_sum]
  have hv' (j : Fin n) : Measurable (fun ω => v ω j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp hv
  exact Finset.measurable_sum _ fun l _ => (hv' l).mul
    (Finset.measurable_sum _ fun j _ => (hv' j).mul (hH j l))

theorem markedIntegral_bound (μ : Paper.ParisiMeasure) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
    (f : Paper.Overlap → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ q, ‖f q‖ ≤ C) :
    ‖∫ q, f q ∂parisiFreeMeasure μ a‖ ≤ C := by
  have h := norm_integral_le_of_norm_le (integrable_const C : Integrable _ (parisiFreeMeasure μ a))
    (.of_forall hf)
  have h' : (∫ _ : Paper.Overlap, C ∂parisiFreeMeasure μ a) = (1-a)*C := by
    simp only [integral_const,Measure.real,parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2),smul_eq_mul]
  rw [h'] at h
  exact h.trans (by nlinarith only [mul_nonneg ha.1 hC])

theorem norm_quadratic_spin (H : Field n →L[ℝ] Field n) (v : Field n)
    (σ : Configuration n) (hH : ‖H‖ ≤ (n:ℝ)) (hv : ‖v‖ ≤ Real.sqrt (n:ℝ)) :
    ‖quadratic H (spinVector σ - v)‖ ≤ 4*(n:ℝ)^2 := by
  have hr : ‖spinVector σ - v‖ ≤ 2*Real.sqrt (n:ℝ) :=
    (norm_sub_le _ _).trans (by rw [norm_spinVector]; linarith only [hv])
  exact (norm_quadratic _ _).trans ((mul_le_mul hH
    (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (Nat.cast_nonneg _)).trans_eq (by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
      ring))

end
end SKSharp.Energy
