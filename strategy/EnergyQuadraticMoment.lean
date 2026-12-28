module
public import EnergyRootColumns
public import EnergyConditional

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem proj_weight_eq {n : ℕ} (u v : Field n) : ‖u‖^2*Exit.proj u v = ⟪u,v⟫_ℝ^2 := by
  by_cases h : u=0
  · simp [h,Exit.proj]
  unfold Exit.proj
  rw [div_pow,sq_abs]
  have he : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h
  field_simp

theorem proj_le_four {n : ℕ} (u v : Field n) (hv : ‖v‖ ≤ 2) : Exit.proj u v ≤ 4 := by
  by_cases h : u=0
  · simp [h,Exit.proj]
  have he : 0 < ‖u‖ := norm_pos_iff.mpr h
  have hD : |⟪u,v⟫_ℝ|/‖u‖ ≤ 2 := by
    rw [div_le_iff₀ he,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv he.le)
  exact (pow_le_pow_left₀ (by positivity) hD 2).trans_eq (by norm_num)

theorem rootImage_weighted_proj (D : Trial) (q u : Level) (ω : Sample D) :
    ‖rootImage D q u ω‖^2 =
      ∑ j : Fin D.N, ‖rootColumn D q j ω‖^2 * Exit.proj (rootColumn D q j ω) (Path.residual D u ω) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [proj_weight_eq,rootColumn_projection]
  rfl

theorem rootImage_projectedMoment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q u : Level) (hqu : q < u) (k : ℕ) (hk : 2 ≤ k) :
    (∫ ω : Path.Point D, ‖rootImage D q u ω‖^(2*k) ∂Path.law D) ≤ (4320*k / elapsedClock D q u)^k := by
  let Q := Path.law D
  let V := fun j : Fin D.N => fun ω : Path.Point D => rootColumn D q j ω
  let W := fun j ω => ‖V j ω‖^2
  let P := fun j ω => Exit.proj (V j ω) (Path.residual D u ω)
  let C := (4320*k / elapsedClock D q u)^k
  have hC : 0 ≤ C := by unfold C; positivity [Path.positive hρ hqu]
  have hm := Path.pastLe hN hρ q
  have hWm (j : Fin D.N) : Measurable[Path.past D q] (W j) := by
    let f := fun x : Field D.N => ‖x‖^2
    have hf : Measurable f := (continuous_norm.pow 2).measurable
    exact hf.comp (rootColumn_past D hN hρ q j)
  have hWb (j : Fin D.N) (ω : Path.Point D) : 0 ≤ W j ω ∧ W j ω ≤ 1 :=
    ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) (rootColumn_norm D q j ω) 2).trans_eq (by norm_num)⟩
  have hPn (j : Fin D.N) (ω : Path.Point D) : 0 ≤ P j ω := sq_nonneg _
  have hPb (j : Fin D.N) (ω : Path.Point D) : P j ω ≤ 4 := proj_le_four _ _ (Path.residualNorm D u ω)
  have hiP (j : Fin D.N) : Integrable (fun ω => (P j ω)^k) Q :=
    Path.projIntegrable hN hρ (rootColumn_past D hN hρ q j) u k
  have hiW (j : Fin D.N) : Integrable (W j) Q :=
    Integrable.of_bound ((hWm j).mono hm le_rfl).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hWb j ω).1]
      exact (hWb j ω).2)
  have hiWP (j : Fin D.N) : Integrable (fun ω => W j ω*(P j ω)^k) Q := by
    refine Integrable.of_bound ((hiW j).aestronglyMeasurable.mul (hiP j).aestronglyMeasurable) (4^k)
      (.of_forall fun ω => ?_)
    change ‖W j ω*(P j ω)^k‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hWb j ω).1 (pow_nonneg (hPn j ω) _))]
    exact (mul_le_mul (hWb j ω).2 (pow_le_pow_left₀ (hPn j ω) (hPb j ω) _) (pow_nonneg (hPn j ω) _) zero_le_one).trans_eq
      (one_mul _)
  have hPW (j : Fin D.N) : (∫ ω,W j ω*(P j ω)^k ∂Q) ≤ C*∫ ω,W j ω ∂Q := by
    refine integral_past_mul_le_of_tested hm (hiP j) (hWm j).stronglyMeasurable (fun ω => (hWb j ω).1)
      (hiWP j) (hiW j) C ?_
    intro E hE
    exact (Path.projectedMoment hN hρ hqu (rootColumn_past D hN hρ q j) hE k).trans
      (mul_le_mul_of_nonneg_right (Path.testPrice (Path.positive hρ hqu) hk) (measureReal_nonneg))
  have hSum : ∀ᵐ ω ∂Q, ∑ j : Fin D.N,W j ω ≤ 1 := by
    filter_upwards [hessianMatrix_trace D hρ q] with ω hω
    change ∑ j : Fin D.N,‖rootColumn D q j ω‖^2 ≤ 1
    rwa [rootColumn_trace]
  have hiR : Integrable (fun ω : Path.Point D => ‖rootImage D q u ω‖^(2*k)) Q := by
    refine Integrable.of_bound ((measurable_rootImage_at D q u).norm.pow_const (2*k)).aestronglyMeasurable
      (2^(2*k)) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (rootImage_norm D q u ω) _
  have hR : (∫ ω : Path.Point D, ‖rootImage D q u ω‖^(2*k) ∂Q) ≤ ∫ ω,∑ j : Fin D.N,W j ω*(P j ω)^k ∂Q := by
    apply integral_mono_ae hiR (integrable_finsetSum _ (fun j _ => hiWP j))
    filter_upwards [hSum] with ω hw
    change ‖rootImage D q u ω‖^(2*k) ≤ ∑ j : Fin D.N,W j ω*(P j ω)^k
    rw [pow_mul,rootImage_weighted_proj]
    exact subprob_pow_sum_le k (by omega) (fun j => W j ω) (fun j => P j ω)
      (fun j => (hWb j ω).1) hw (fun j => hPn j ω)
  refine hR.trans ?_
  rw [integral_finsetSum _ (fun j _ => hiWP j)]
  calc
    _ ≤ ∑ j : Fin D.N,C*∫ ω,W j ω ∂Q := Finset.sum_le_sum fun j _ => hPW j
    _ = C*(∫ ω,∑ j : Fin D.N,W j ω ∂Q) := by rw [← Finset.mul_sum,integral_finsetSum _ (fun j _ => hiW j)]
    _ ≤ C * (∫ _ : Path.Point D, (1:ℝ) ∂Q) := by
      exact mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum _ (fun j _ => hiW j))
        (integrable_const 1) hSum) hC
    _ = _ := by simp [Q,C]

end
end SKSharp.Energy
