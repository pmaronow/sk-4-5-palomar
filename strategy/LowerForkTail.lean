module
public import LowerBranchTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal InnerProductSpace

namespace SKSharp.Path
noncomputable section

theorem siblingProjectionTail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a b : Level} (hab : a < b) {U : ℝ} (hU : 0 < U) (k : ℕ) (v : MomentBranch D → Field D.N)
    (hv : Measurable v) (hvB : ∀ p, ‖v p‖ ≤ 1) :
    let C := ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k)
    momentForkLaw D a b {ω | 2*U < |⟪v ω.2.2,branchResidual D b ω.2.1⟫_ℝ|} ≤ C ∧
    momentForkLaw D a b {ω | 2*U < |⟪v ω.2.1,branchResidual D b ω.2.2⟫_ℝ|} ≤ C := by
  let C := ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k)
  let K := momentBranchKernel D a b
  let S : Set (MomentBranch D × MomentBranch D) := {p | 2*U < |⟪v p.2,branchResidual D b p.1⟫_ℝ|}
  let T : Set (MomentBranch D × MomentBranch D) := {p | 2*U < |⟪v p.1,branchResidual D b p.2⟫_ℝ|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((hv.comp measurable_snd).inner ((branchResidual_measurable D b).comp measurable_fst)).abs
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    ((hv.comp measurable_fst).inner ((branchResidual_measurable D b).comp measurable_snd)).abs
  have : IsMarkovKernel K := (forkEntrance D hN hρ a b hab.le).1
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hbound : ∀ᵐ ω ∂physicalLaw D, ∀ p : MomentBranch D,
      (K ω) {w | 2*U < |⟪v p,branchResidual D b w⟫_ℝ|} ≤ C := by
    filter_upwards [branchUniformTail hN hρ hab hU k] with ω hω p
    exact (ENNReal.ofReal_toReal (measure_ne_top (K ω) _)).ge.trans
      (ENNReal.ofReal_le_ofReal (hω (v p) (hvB p)))
  have hlift {A : Set (MomentBranch D × MomentBranch D)} (hA : MeasurableSet A)
      (h : ∀ᵐ ω ∂physicalLaw D, (K ω).prod (K ω) A ≤ C) :
      momentForkLaw D a b (Prod.snd ⁻¹' A) ≤ C := by
    change (physicalLaw D ⊗ₘ (K ×ₖ K)) (Prod.snd ⁻¹' A) ≤ C
    rw [Measure.compProd_apply (measurable_snd hA)]
    calc
      _ = ∫⁻ ω, (K ω).prod (K ω) A ∂physicalLaw D := by
        refine lintegral_congr fun ω => ?_
        rw [Kernel.prod_apply]
        rfl
      _ ≤ ∫⁻ _ : Sample D, C ∂physicalLaw D := lintegral_mono_ae h
      _ = _ := by simp
  constructor
  · apply hlift hS
    filter_upwards [hbound] with ω hω
    rw [Measure.prod_apply_symm hS]
    exact (lintegral_mono (fun p => hω p)).trans_eq (by simp)
  · apply hlift hT
    filter_upwards [hbound] with ω hω
    rw [Measure.prod_apply hT]
    exact (lintegral_mono (fun p => hω p)).trans_eq (by simp)

end
end SKSharp.Path
