module
public import PathRead

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {a : Level}

abbrev PairSpin (D : Trial) := Configuration D.N × Configuration D.N

lemma finiteObservable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Ω → S} (hs : Measurable s) (F : S → ℝ) :
    MemLp (fun ω => F (s ω)) ⊤ P := by
  obtain ⟨C,hC⟩ := Finite.exists_le (fun σ => ‖F σ‖)
  exact MemLp.of_bound ((measurable_of_finite F).comp hs).aestronglyMeasurable C
    (.of_forall fun ω => hC (s ω))

lemma branch_pair (D : Trial) : Measurable (fun z : Branch D => (z.1.2,z.2)) :=
  ((measurable_sample D).snd.comp measurable_fst).prodMk measurable_snd

theorem branch_replica (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (F : PairSpin D → ℝ) :
    (∫ z, F (z.1.2,z.2) ∂branchLaw D a) = ∫ z, F z.2 ∂replicaLaw D a := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsMarkovKernel (terminalKernel D a) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  have : IsProbabilityMeasure (replicaLaw D a) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let G := fun z : Branch D => ∫ σ, F (z.2,σ) ∂draw D a z.1
  have hm (τ) : StronglyMeasurable[past D a] (fun ω => G (ω,τ)) :=
    read_known hN ht (le_rfl (a := a)) (F := fun z => F (τ,z.2)) (fun σ => by
      change Measurable[past D a] (fun _ : Point D => F (τ,σ))
      exact measurable_const)
  have hb (τ) : MemLp (fun ω => G (ω,τ)) ⊤ (law D) :=
    MomentBound.boundedKernel (K := draw D a)
      (finiteObservable measurable_snd (fun σ => F (τ,σ)))
  let K := terminalKernel D a ×ₖ terminalKernel D a
  let H := fun ω : Sample D => ∫ z, F z ∂K ω
  have hH : Measurable H :=
    ((measurable_of_finite F).stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hi := (finiteObservable (P := branchLaw D a) (branch_pair D) F).integrable le_top
  have hj := (finiteObservable (P := replicaLaw D a) measurable_snd F).integrable le_top
  rw [show replicaLaw D a = physicalLaw D ⊗ₘ K from rfl] at hj ⊢
  rw [Measure.integral_compProd hi,Measure.integral_compProd hj]
  change (∫ ω, G (ω,ω.2) ∂law D) = ∫ ω, H ω ∂physicalLaw D
  rw [← integral_condExp (pastLe hN ht a),← Thermal.integralCompletion _ hH]
  refine (integral_congr_ae (redraw hN ht hm hb).symm).trans ?_
  apply integral_congr_ae
  have he : ∀ᵐ ω ∂law D, draw D a ω = terminalKernel D a ω := draw_native D a
  filter_upwards [he] with ω hω
  unfold read G H K
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite,hω]
  simp only [hω]

lemma branchBound {p : ℕ} {B : ℝ} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {F : PairSpin D → ℝ} (hb : 0 ≤ B)
    (hf : (∫ z, |F z.2|^p ∂replicaLaw D a) ≤ B^p) :
    MomentBound (branchLaw D a) p (fun z => F (z.1.2,z.2)) B :=
  ⟨finiteObservable (branch_pair D) F,hb,
    (branch_replica hN ht a (fun s => |F s|^p)).trans_le hf⟩

end
end SKSharp.Path
