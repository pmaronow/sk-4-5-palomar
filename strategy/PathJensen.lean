module
public import PathApprox

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace SKSharp.MomentBound
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  [IsProbabilityMeasure P] {K : Kernel Ω S} [IsMarkovKernel K]
  {F : Ω × S → ℝ} {p : ℕ} {B : ℝ}

lemma integrateKernel (hf : Integrable F (P ⊗ₘ K)) :
    Integrable (fun ω => ∫ σ, F (ω,σ) ∂K ω) P := by
  unfold Measure.compProd at hf
  simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply] using hf.integral_compProd

lemma boundedKernel (hf : MemLp F ⊤ (P ⊗ₘ K)) :
    MemLp (fun ω => ∫ σ, F (ω,σ) ∂K ω) ⊤ P := by
  have ht := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  refine MemLp.of_bound (integrateKernel (hf.integrable le_top)).aestronglyMeasurable (C:ℝ) ?_
  have he : ∀ᵐ z ∂P ⊗ₘ K, ‖F z‖₊ ≤ C := hC
  filter_upwards [Measure.ae_ae_of_ae_compProd he] with ω hw
  have he' : ∀ᵐ σ ∂K ω, ‖F (ω,σ)‖ ≤ (C:ℝ) := hw
  simpa only [integral_const,probReal_univ,one_smul] using
    norm_integral_le_of_norm_le (integrable_const (μ := K ω) (C:ℝ)) he'

theorem kernel (hf : MomentBound (P ⊗ₘ K) p F B) :
    MomentBound P p (fun ω => ∫ σ, F (ω,σ) ∂K ω) B := by
  have hb := boundedKernel hf.bounded
  refine ⟨hb,hf.nonneg,le_trans ?_ hf.bound⟩
  have hi : Integrable (fun z => |F z|^p) (P ⊗ₘ K) :=
    (Power.boundedPow hf.bounded.abs p).integrable le_top
  rw [Measure.integral_compProd hi]
  refine integral_mono_ae ((Power.boundedPow hb.abs _).integrable le_top)
    (integrateKernel hi) ?_
  have ha := hf.bounded.integrable le_top
  filter_upwards [((Measure.integrable_compProd_iff ha.aestronglyMeasurable).mp ha).1,
    ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1] with ω hw hp
  refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs p).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) p).map_integral_le (by fun_prop) isClosed_Ici
    (.of_forall fun _ => abs_nonneg _) hw.abs hp

end
end SKSharp.MomentBound
