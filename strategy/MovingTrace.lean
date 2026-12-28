module
public import MovingEntry

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

open Thermal Energy
variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private lemma entries_integral {I Ω : Type*} [Fintype I] [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : MeasurableSpace Ω}
    (hl : l ≤ m)
    {f g : I → I → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) μ)
    (h : ∀ i j, μ[f i j|l] =ᵐ[μ] g i j) :
    (∫ z, ∑ i, ∑ j, f i j z ∂μ) = ∫ z, ∑ i, ∑ j, g i j z ∂μ := by
  have hg (i j) : Integrable (g i j) μ := integrable_condExp.congr (h i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hg i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j),integral_finsetSum _ (fun j _ => hg i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_condExp hl]
  exact integral_congr_ae (h i j)

lemma raw_meas (q : Level) : Measurable (markedCross D q q) := by
  have hm' : Measurable (fun z : Sample D => (q,q,z)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h := (measurable_markedCross D).comp hm'
  simp only [Function.comp_def] at h
  exact h

lemma energy_raw (q : Level) :
    meanEnergy D q = ∫ z, markedCross D q q z ∂physicalLaw D := by
  have he : innovation D q = fun z : Point D => markedCross D q q z :=
    funext fun z => (markedCross_diag D q z).symm
  unfold meanEnergy
  rw [he]
  exact integralCompletion (Ω := Sample D) (physicalLaw D) (f := markedCross D q q) (raw_meas D q)

theorem energy_eq_trace (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    meanEnergy D q = meanHessianCovariance D q := by
  let f := entry D q
  let g (i j : Fin D.N) (z : Sample D) :=
    spinHessian D q z.1 i j * spinCovariance D q z.1 j i
  calc
    meanEnergy D q = ∫ z, markedCross D q q z ∂physicalLaw D := energy_raw D q
    _ = (∫ z, ∑ i, ∑ j, f i j z ∂physicalLaw D) / (D.N:ℝ)^2 := by
      simp_rw [as_sum, integral_div]
      rfl
    _ = (∫ z, ∑ i, ∑ j, g i j z ∂physicalLaw D) / (D.N:ℝ)^2 := by
      have hm' : brownianPast D q ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
      exact congrArg (fun x => x / (D.N:ℝ)^2)
        (entries_integral hm' (f := f) (g := g) (entry_int D q) (entry_projection D hN ht q))
    _ = meanHessianCovariance D q := by
      simp only [meanHessianCovariance,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,g]

theorem energy_le_score (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    meanEnergy D q ≤ scoreEnergy D q :=
  (energy_eq_trace D hN ht q).trans_le (traceChain D hN ht q).2.2.1

end
end SKSharp.Moving
