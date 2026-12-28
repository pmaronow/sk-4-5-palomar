module
public import EnergyBranchReceipt
public import PathSpine

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def branchSecondKernel (D : Trial) (r : Level) : Kernel (MomentBranch D) (Configuration D.N) :=
  (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) r).comap Prod.fst measurable_fst

instance branchSecondKernel_markov (D : Trial) (r : Level) : IsMarkovKernel (branchSecondKernel D r) := by
  unfold branchSecondKernel
  infer_instance

def branchPairLaw (D : Trial) (t r : Level) (ω : Sample D) : Measure (MomentBranch D × Configuration D.N) :=
  momentBranchKernel D t r ω ⊗ₘ branchSecondKernel D r

theorem branchPairLaw_probability (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {t r : Level}
    (htr : t ≤ r) (ω : Sample D) : IsProbabilityMeasure (branchPairLaw D t r ω) := by
  have : IsMarkovKernel (momentBranchKernel D t r) := (Path.forkEntrance D hN hρ t r htr).1
  unfold branchPairLaw
  infer_instance

def branchPairWeight (D : Trial) (r : Level) (w : ℝ) (j : ℕ) (z : MomentBranch D × Configuration D.N) : ℝ :=
  |(QuantitativePaper.overlap D.N z.1.2 z.2 - expectedSelfOverlap D r)/w|^j

theorem branchPairWeight_measurable (D : Trial) (r : Level) (w : ℝ) (j : ℕ) :
    Measurable (branchPairWeight D r w j) := by
  let F := fun p : Configuration D.N × Configuration D.N =>
    |(QuantitativePaper.overlap D.N p.1 p.2 - expectedSelfOverlap D r)/w|^j
  let T := fun z : MomentBranch D × Configuration D.N => (z.1.2,z.2)
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable T := measurable_fst.snd.prodMk measurable_snd
  have h : Measurable (F ∘ T) := hF.comp hT
  exact h

theorem branchPairWeight_bound (D : Trial) (r : Level) (w : ℝ) (j : ℕ)
    (z : MomentBranch D × Configuration D.N) : ‖branchPairWeight D r w j z‖ ≤ (2/|w|)^j := by
  rw [branchPairWeight,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_div]
  have h : |QuantitativePaper.overlap D.N z.1.2 z.2 - expectedSelfOverlap D r| ≤ 2 :=
    (abs_sub (QuantitativePaper.overlap D.N z.1.2 z.2) (expectedSelfOverlap D r)).trans
    ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
      ((abs_of_nonneg (Path.mean01 D r).1).trans_le (Path.mean01 D r).2)).trans_eq (by norm_num))
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h (abs_nonneg _)) j

theorem branchPair_integral_condExp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r : Level} (htr : t ≤ r) (w : ℝ) (j : ℕ) :
    (fun ω : Path.Point D => ∫ z, branchPairWeight D r w j z ∂branchPairLaw D t r ω) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D r w j | Path.past D t] := by
  let F (z : MomentBranch D) := ∫ σ, branchPairWeight D r w j (z,σ) ∂branchSecondKernel D r z
  have hF := (branchPairWeight_measurable D r w j).stronglyMeasurable.integral_kernel_prod_right'
    (κ := branchSecondKernel D r)
  have hB (z : MomentBranch D) : ‖F z‖ ≤ (2/|w|)^j := by
    simpa only [F,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=branchSecondKernel D r z) (.of_forall fun σ =>
        branchPairWeight_bound D r w j (z,σ)))
  have hE := branchIntegral_eq_condExp D hN hρ htr (f:=F) hF hB
  have hEq (ω : Path.Point D) :
      (∫ z, branchPairWeight D r w j z ∂branchPairLaw D t r ω) =
        ∫ z, F z ∂momentBranchKernel D t r (show Sample D from ω) := by
    let : IsProbabilityMeasure (branchPairLaw D t r ω) := branchPairLaw_probability D hN hρ htr ω
    let : IsMarkovKernel (momentBranchKernel D t r) := (Path.forkEntrance D hN hρ t r htr).1
    have hi := Integrable.of_bound (μ:=branchPairLaw D t r ω)
      (branchPairWeight_measurable D r w j).aestronglyMeasurable ((2/|w|)^j) (.of_forall (branchPairWeight_bound D r w j))
    exact Measure.integral_compProd hi
  have hF' : (fun ω : Path.Point D => F (physicalBranchRecord D r ω)) = Path.oneLeaf D r w j := rfl
  rw [hF'] at hE
  have hEq' : (fun ω : Path.Point D => ∫ z, branchPairWeight D r w j z ∂branchPairLaw D t r ω) =ᵐ[Path.law D]
      fun ω => ∫ z, F z ∂momentBranchKernel D t r (show Sample D from ω) := .of_forall hEq
  refine (hEq'.trans hE).trans ?_
  refine (condExp_condExp_of_le (Path.pastMono D htr) (Path.pastLe hN hρ r)).symm.trans ?_
  exact condExp_congr_ae (Path.sidePair_cond hN hρ r w j).symm

theorem branchPair_square_condExp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r : Level} (htr : t ≤ r) (w : ℝ) (j : ℕ) :
    (fun ω : Path.Point D => ∫ z, (branchPairWeight D r w j z)^2 ∂branchPairLaw D t r ω) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D r w (2*j) | Path.past D t] := by
  have h (z : MomentBranch D × Configuration D.N) : (branchPairWeight D r w j z)^2 = branchPairWeight D r w (2*j) z := by
    simp only [branchPairWeight,← pow_mul,mul_comm j 2]
  simpa only [h] using branchPair_integral_condExp D hN hρ htr w (2*j)

end
end SKSharp.Energy
