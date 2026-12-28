module
public import PathScoreNear
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import all SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open private jointTerminal jointTerminal_apply jointTerminal_markov entranceState measurable_entranceState from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
open private projection_eq_raw brownianPast_le_augmented from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main

def drawInput (D : Trial) (a : Level) (ω : Point D) : VectorState D.N :=
  vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (a:ℝ).toNNReal ω.1

lemma drawInput_meas (D : Trial) (a : Level) : Measurable (drawInput D a) :=
  (measurable_entranceState D).comp (measurable_const.prodMk (measurable_sample D))

def draw (D : Trial) (a : Level) : Kernel (Point D) (Configuration D.N) :=
  (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) a).comap
    (drawInput D a) (drawInput_meas D a)

instance drawMarkov (D : Trial) (a : Level) : IsMarkovKernel (draw D a) := by
  have := jointTerminal_markov D
  constructor
  intro ω
  change IsProbabilityMeasure
    (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) a
      (entranceState D a ω))
  rw [← jointTerminal_apply]
  infer_instance

def weight (D : Trial) (a : Level) (σ : Configuration D.N) (ω : Point D) :=
  (draw D a ω).real {σ}

lemma draw_eq (D : Trial) (a : Level) (ω : Point D) :
    draw D a ω = cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) a
      (vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (a:ℝ).toNNReal ω.1) :=
  rfl

lemma draw_native (D : Trial) (a : Level) :
    ∀ᵐ ω ∂physicalLaw D, draw D a ω = terminalKernel D a ω := by
  filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) a] with ω hω
  exact (draw_eq D a ω).trans hω.symm

lemma weight_meas (D : Trial) (σ : Configuration D.N) :
    Measurable (fun z : Level × Point D => weight D z.1 σ z.2) := by
  have h := ((jointTerminal D).measurable_coe (measurableSet_singleton σ)).ennreal_toReal
  have he (z : Level × Point D) : weight D z.1 σ z.2 =
      ((jointTerminal D (z.1,z.2)) {σ}).toReal := by
    rw [jointTerminal_apply]
    rfl
  simp_rw [he]
  exact h.comp (measurable_fst.prodMk ((measurable_sample D).comp measurable_snd))

lemma weight_nonneg (D : Trial) (a : Level) (σ : Configuration D.N) (ω : Point D) :
    0 ≤ weight D a σ ω := measureReal_nonneg

lemma weight_bound (D : Trial) (a : Level) (σ : Configuration D.N) : MemLp (weight D a σ) ⊤ (law D) :=
  MemLp.of_bound ((draw D a).measurable_coe
    (measurableSet_singleton σ)).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg D a σ ω)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)

lemma weight_sum (D : Trial) (a : Level) (ω : Point D) : ∑ σ, weight D a σ ω = 1 := by
  simp [weight]

variable {D : Trial} {a : Level}

lemma state_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) :
    Measurable[past D a] (fun ω : Point D =>
      vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (a:ℝ).toNNReal ω.1) := by
  have hp : observedPast D a ≤ past D a := by
    have he := (native.spin.1 D hN ht).1
    unfold past
    rw [show observedPast D = brownianPast D from funext he]
    exact brownianPast_le_augmented D a
  refine Measurable.mono ?_ hp le_rfl
  refine Measurable.prodMk ?_ ?_
  · exact measurable_iff_comap_le.mpr le_sup_left
  exact measurable_iff_comap_le.mpr (le_sup_of_le_right
    (le_iSup (fun r : {r : Level // r ≤ a} => MeasurableSpace.comap
      (fun z : Sample D => vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (r.val:ℝ).toNNReal z.1) inferInstance) ⟨a,le_rfl⟩))

lemma weight_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (σ : Configuration D.N) :
    StronglyMeasurable[past D a] (weight D a σ) := by
  let _ : MeasurableSpace (Point D) := past D a
  have h := ((cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
    (oldTimeBound D) a).measurable_coe (measurableSet_singleton σ)).ennreal_toReal
  unfold weight
  simp_rw [draw_eq]
  exact (h.comp (state_known hN ht a)).stronglyMeasurable

lemma draw_cond (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level) (f : Configuration D.N → ℝ) :
    (fun ω => ∫ σ, f σ ∂draw D a ω) =ᵐ[law D]
      (law D)[fun ω => f ω.2|past D a] := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hf := measurable_of_finite f
  have hi : Integrable (fun ω : Sample D => f ω.2) (physicalLaw D) := by
    obtain ⟨C,hC⟩ := (finite_range (fun σ => ‖f σ‖)).bddAbove
    exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
      (.of_forall fun ω => hC (mem_range_self ω.2))
  have he := projection_eq_raw D a (native.spin.1 D hN ht).1 (hf.comp measurable_snd) hi
  have h := vectorConditionalTerminalSpinKernel_condExp
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) a f
  change (fun ω : Sample D => ∫ σ, f σ ∂draw D a ω) =ᵐ[physicalLaw D]
    physicalProjection D a (fun ω => f ω.2)
  filter_upwards [h,he,draw_native D a] with ω hω heω hk
  exact (congrArg (fun μ => ∫ σ, f σ ∂μ) hk).trans (hω.symm.trans heω)

end
end SKSharp.Path
