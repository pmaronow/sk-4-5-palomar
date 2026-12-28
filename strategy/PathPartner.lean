module
public import PathRead

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {a b : Level} {k : ℕ}

def unitSpin (D : Trial) (σ : Configuration D.N) : Field D.N :=
  (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ

lemma unitSpin_norm (D : Trial) (σ : Configuration D.N) : ‖unitSpin D σ‖ = 1 := by
  have hn : 0 < Real.sqrt (D.N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.positiveSize)
  rw [unitSpin,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),norm_spinVector,
    inv_mul_cancel₀ hn.ne']

lemma spin_overlap (D : Trial) (σ τ : Configuration D.N) :
    ⟪unitSpin D σ,unitSpin D τ⟫_ℝ = overlap D.N σ τ := by
  have h : ⟪spinVector σ,spinVector τ⟫_ℝ =
      ∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
    simp [spinVector,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  rw [unitSpin,unitSpin,real_inner_smul_left,real_inner_smul_right,h,← mul_assoc,← sq,
    inv_pow,Real.sq_sqrt (by positivity),overlap,one_div]

def partner (D : Trial) (b : Level) (z : Branch D) :=
  ⟪unitSpin D z.2,residual D b z.1⟫_ℝ

theorem partnerMoment (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b) (hk : 2 ≤ k) :
    MomentBound (branchLaw D a) (2*k) (partner D b) (riskRadius D a b k) := by
  have hm : Measurable (partner D b) :=
    ((measurable_of_finite (unitSpin D)).comp measurable_snd).inner
      ((residualMeas hN ht b).comp measurable_fst)
  have hb : MemLp (partner D b) ⊤ (branchLaw D a) := by
    refine MemLp.of_bound hm.aestronglyMeasurable 2 (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [unitSpin_norm,one_mul]; exact residualNorm D b z.1)
  refine ⟨hb,riskRadius_nonneg,?_⟩
  let F := fun z : Branch D => |partner D b z|^(2*k)
  have hi : Integrable F (branchLaw D a) := (Power.boundedPow hb.abs _).integrable le_top
  rw [Measure.integral_compProd hi]
  change (∫ ω, read D a F ω ∂law D) ≤ _
  have hV (σ) : Measurable[past D a] (fun _ : Point D => unitSpin D σ) := measurable_const
  have hv (σ) : ∀ _ : Point D, ‖unitSpin D σ‖ ≤ 1 := fun _ => (unitSpin_norm D σ).le
  have hj (σ) : Integrable (fun ω => weight D a σ ω * F (ω,σ)) (law D) :=
    (Delay.bounded_mul (weight_bound D a σ)
      (Power.boundedPow (projBounded hN ht (hV σ) (hv σ) b).abs _)).integrable le_top
  simp_rw [read_sum]
  rw [integral_finsetSum _ (fun σ _ => hj σ)]
  refine (Finset.sum_le_sum fun σ _ => projWeighted hN ht hab (hV σ) (hv σ) hk
    (weight_known hN ht a σ) (weight_bound D a σ) (weight_nonneg D a σ)).trans ?_
  rw [← Finset.sum_mul,← integral_finsetSum _ (fun σ _ => (weight_bound D a σ).integrable le_top)]
  simp [weight_sum]

end
end SKSharp.Path
