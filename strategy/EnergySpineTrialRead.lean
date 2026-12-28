module
public import EnergySpineTrial
public import EnergySpineAdapted
public import SKTest

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}
variable (D : Trial)

private theorem vectorTrialObservation_observed (q u : Level) (hqu : q ≤ u) :
    Measurable[observedPast D u] (vectorTrialObservation D q ∘ Prod.fst : Sample D → VectorState D.N) := by
  have hD : Measurable[observedPast D u] (fun z : Sample D => z.1.1) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hF : Measurable[observedPast D u] (fun z : Sample D =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z.1) := by
    apply measurable_iff_comap_le.mpr
    exact (le_iSup (fun (r : {r : Level // r ≤ u}) => MeasurableSpace.comap
      (fun z : Sample D => vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (r.val:ℝ).toNNReal z.1)
      inferInstance) ⟨q,hqu⟩).trans le_sup_right
  exact hD.prodMk hF

private theorem observedPast_le_past (q : Level) : observedPast D q ≤ Path.past D q := by
  have hm (a b : Level) (hab : a ≤ b) : observedPast D a ≤ observedPast D b := by
    unfold observedPast
    refine sup_le_sup_left (iSup_le fun r' => ?_) _
    exact le_iSup_of_le (ι := {r : Level // r ≤ b}) ⟨r'.1, r'.2.trans hab⟩ le_rfl
  unfold Path.past augmentedPast
  split_ifs
  · exact le_sup_left
  · exact le_iInf fun r => le_sup_of_le_left (hm q r.1 r.2.le)

theorem trialSideKernel_singleton_observed (u : Level) (S : Spine X) (a : ClockLevel)
    (hS : S.ordered a) (hu : S.cut a ≤ u) (z : SideOutcome D.N S) :
    Measurable[observedPast D u] (fun ω => S.trialSideKernel D ω {z}) := by
  induction S generalizing a with
  | hole => exact measurable_const
  | fork q l s r hs =>
    let L := trialForestKernel D q (forestShapeOf l).1 (forestShapeOf l).2
    let R := trialForestKernel D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := trialForestKernel_markov D q _ _
    let _ : IsMarkovKernel R := trialForestKernel_markov D q _ _
    let _ := s.trialSideKernel_markov D
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf l).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf r).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) s.sideShape
    let Xq := vectorTrialObservation D q ∘ (Prod.fst : Sample D → VectorDisorderBrownianSample D.N)
    have hXq : Measurable Xq := (vectorTrialObservation_measurable D q).comp
      (measurable_fst (α := VectorDisorderBrownianSample D.N) (β := Configuration D.N))
    have hX : Measurable[observedPast D u] Xq :=
      vectorTrialObservation_observed D q u ((s.le_cut hS.2).trans hu)
    have hL : Measurable[observedPast D u] (fun ω => L (Xq ω) {z.1}) :=
      (L.measurable_coe (measurableSet_singleton _)).comp hX
    have hR : Measurable[observedPast D u] (fun ω => R (Xq ω) {z.2.1}) :=
      (R.measurable_coe (measurableSet_singleton _)).comp hX
    have he (ω : Sample D) :
        (.fork q l s r : Spine X).trialSideKernel D ω {z} =
          L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.trialSideKernel D ω {z.2.2}) := by
      change (L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.trialSideKernel D)) ω {z} = _
      rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
        ← show {z.1} ×ˢ {z.2} = {z} from Set.singleton_prod_singleton, Measure.prod_prod,
        ← show {z.2.1} ×ˢ {z.2.2} = {z.2} from Set.singleton_prod_singleton, Measure.prod_prod]
    have hP : Measurable[observedPast D u]
        (fun ω => L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.trialSideKernel D ω {z.2.2})) :=
      hL.mul (hR.mul (hs q hS.2 hu z.2.2))
    simpa only [he] using hP

theorem trialSideRead_adapted (u : Level) (S : Spine X) (a : ClockLevel)
    (hS : S.ordered a) (hu : S.cut a ≤ u) (F : SideOutcome D.N S → ℝ) :
    Measurable[Path.past D u] (fun ω : Path.Point D => ∫ z, F z ∂S.trialSideKernel D ω) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  have he (ω : Sample D) :
      (∫ z, F z ∂S.trialSideKernel D ω) = ∑ z, (S.trialSideKernel D ω {z}).toReal * F z :=
    integral_fintype Integrable.of_finite
  have hm : Measurable[observedPast D u] (fun ω => ∫ z, F z ∂S.trialSideKernel D ω) := by
    rw [show (fun ω => ∫ z, F z ∂S.trialSideKernel D ω) =
      fun ω => ∑ z, (S.trialSideKernel D ω {z}).toReal * F z from funext he]
    exact Finset.measurable_sum _ fun z _ =>
      (S.trialSideKernel_singleton_observed D u a hS hu z).ennreal_toReal.mul measurable_const
  exact hm.mono (observedPast_le_past D u) le_rfl

theorem trialSideRead_sq_le (S : Spine X) (F : SideOutcome D.N S → ℝ) (ω : Sample D) :
    (∫ z, F z ∂S.trialSideKernel D ω)^2 ≤ ∫ z, F z^2 ∂S.trialSideKernel D ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2:ℕ) from ⟨1, rfl⟩)).map_integral_le
    (by fun_prop) isClosed_univ (.of_forall fun _ => Set.mem_univ _)
      Integrable.of_finite Integrable.of_finite

end
end SKSharp.Heat.Spine
