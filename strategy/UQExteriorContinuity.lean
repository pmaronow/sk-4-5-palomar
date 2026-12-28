module
public import UQExteriorRaw
public import HeatCompactMomentLimit
import all UQCutoffKernel
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape
open scoped Classical InnerProductSpace Topology

namespace SKSharp.UpperFlank
noncomputable section

open private completedState_surj from UQCutoffKernel

variable {X : Type}

theorem physical_tree_clip_mass_continuous (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (T : CompactShape X) (x : VectorState D.N) (σ : Outcome (Configuration D.N) T) :
    Continuous (fun t : clocks T => atomMass (trialTreeKernel D q T (CompactShape.clip q T t)) σ x) := by
  let _ := clockSecondCountable T
  obtain ⟨z,rfl⟩ := completedState_surj D hρ x
  have h (t : clocks T) :
      atomMass (trialTreeKernel D q T (CompactShape.clip q T t)) σ (completedState D.β (oldTime D) z) =
        atomMass (kernel (trialCompleted D hρ) D.profile.val q T (CompactShape.clip q T t)) σ z := by
    rw [trialTreeKernel_completed D hρ q T (CompactShape.clip q T t) (clip_ordered q T t),atomMass,atomMass,Kernel.comap_apply]
  simp_rw [h]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : Continuous (fun t : clocks T => CompactShape.clip q T t) :=
    (continuous_clip T).comp (continuous_const.prodMk continuous_id)
  exact kernel_mass_tendsto (trialCompleted D hρ) tendsto_const_nhds z.1 tendsto_const_nhds T
    ((clockTendsto_iff T _ _).mpr (hc.continuousAt.tendsto (x := t)))
    (clip_ordered q T) (clip_ordered q T t) (y := z.2) tendsto_const_nhds σ

theorem rawExteriorPayoff_clip_continuous (D : Trial) (hρ : 0 < D.ρ) (q p : Level)
    (T : CompactShape X) (old x y : X)
    {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ} (hL : 0 ≤ L)
    (hGb : ∀ z, |G z| ≤ L) :
    Continuous (fun t : clocks T => rawExteriorPayoff D q p T (CompactShape.clip q T t) old x y G) := by
  let _ := clockSecondCountable T
  let _ := outcomeSingleton (S := Configuration D.N) T
  let _ := Fintype.ofFinite (Outcome (Configuration D.N) T)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let W := continuingIncrement D q p
  let f (z : Sample D × Outcome (Configuration D.N) T) :=
    G (z.1,readName T z.2 old)*⟪W z.1,Path.unitSpin D (readName T z.2 x)⟫_ℝ *
      ⟪W z.1,Path.unitSpin D (readName T z.2 y)⟫_ℝ
  let F (t : clocks T) (z : Sample D) := ∫ σ, f (z,σ) ∂exteriorTreeKernel D q T (CompactShape.clip q T t) z
  have hF (j : X) : Measurable (fun z : Sample D × Outcome (Configuration D.N) T =>
      (z.1,readName T z.2 j)) := measurable_fst.prodMk ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => readName T s j)).comp measurable_snd)
  have hW : Measurable W := (raw_mean_measurable D p).sub (raw_mean_measurable D q)
  have hInner (j : X) : Measurable (fun z : Sample D × Outcome (Configuration D.N) T =>
      ⟪W z.1,Path.unitSpin D (readName T z.2 j)⟫_ℝ) :=
    (hW.comp measurable_fst).inner ((measurable_of_finite (Path.unitSpin D)).comp ((hF j).snd))
  have hf : Measurable f := ((hG.comp (hF old)).mul (hInner x)).mul (hInner y)
  have hB (z : Sample D × Outcome (Configuration D.N) T) : ‖f z‖ ≤ 4*L := by
    have hU (j : X) : |⟪W z.1,Path.unitSpin D (readName T z.2 j)⟫_ℝ| ≤ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [Path.unitSpin_norm,mul_one]
        exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p z.1)
          (Path.meanNorm D q z.1)).trans_eq (by norm_num)))
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (hGb _) (hU x) (abs_nonneg _) hL) (hU y)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hExp (t : clocks T) : rawExteriorPayoff D q p T (CompactShape.clip q T t) old x y G =
      ∫ z, F t z ∂physicalLaw D := by
    have hI : Integrable f (exteriorTreeLaw D q T (CompactShape.clip q T t)) :=
      Integrable.of_bound hf.aestronglyMeasurable (4*L) (.of_forall hB)
    exact Measure.integral_compProd hI
  simp_rw [hExp]
  apply continuous_of_dominated (bound := fun _ => 4*L)
  · exact fun _ => hf.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
  · intro t
    exact .of_forall fun z => (norm_integral_le_of_norm_le_const (.of_forall fun σ => hB (z,σ))).trans_eq
      (by rw [probReal_univ,mul_one])
  · exact integrable_const _
  · refine .of_forall fun z => ?_
    have he (t : clocks T) : F t z =
        ∑ σ, atomMass (exteriorTreeKernel D q T (CompactShape.clip q T t)) σ z * f (z,σ) := by
      unfold F
      rw [integral_fintype Integrable.of_finite]
      rfl
    simp_rw [he]
    apply continuous_finsetSum
    intro σ _
    refine (show Continuous (fun t : clocks T => atomMass (exteriorTreeKernel D q T (CompactShape.clip q T t)) σ z) from ?_).mul
      continuous_const
    simpa only [atomMass,exteriorTreeKernel,Kernel.comap_apply,Function.comp_apply] using
      physical_tree_clip_mass_continuous D hρ q T (vectorTrialObservation D q z.1) σ

end
end SKSharp.UpperFlank
