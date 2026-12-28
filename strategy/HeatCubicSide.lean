module
public import HeatCubicNativeArm
public import ShortThermalPrefixWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal CompactShape

variable {X : Type} (D : Trial)

def trialSideMass (S : Spine X) (ζ : SideOutcome D.N S) (ω : Sample D) :=
  (S.trialSideKernel D ω).real {ζ}

set_option maxHeartbeats 800000 in
theorem trialSideKernel_singleton_adapted (u : Level) (S : Spine X) (a : Level)
    (hS : S.ordered a) (hu : S.cut a≤u) (ζ : SideOutcome D.N S) :
    Measurable[brownianPast D u] (fun ω => S.trialSideKernel D ω {ζ}) := by
  induction S generalizing a with
  | hole => exact measurable_const
  | fork q l s r hs =>
    let L := trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2
    let R := trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel R := trialPathForest_markov D q _ _
    let _ := s.trialSideKernel_markov D
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf l).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf r).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) s.sideShape
    have hq : q≤u := (s.le_cut hS.2).trans hu
    have hX : Measurable[brownianPast D u] (fun ω : Sample D => vectorTrialObservation D q ω.1) :=
      ((vectorTrialObservation_adapted D q).mono ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono hq)) le_rfl).comp
        (comap_measurable Prod.fst)
    have hL : Measurable[brownianPast D u] (fun ω => L ω {ζ.1}) := by
      simp only [L,trialPathForest,Kernel.comap_apply]
      exact ((trialForestKernel D q (forestShapeOf l).1 (forestShapeOf l).2).measurable_coe
        (measurableSet_singleton ζ.1)).comp hX
    have hR : Measurable[brownianPast D u] (fun ω => R ω {ζ.2.1}) := by
      simp only [R,trialPathForest,Kernel.comap_apply]
      exact ((trialForestKernel D q (forestShapeOf r).1 (forestShapeOf r).2).measurable_coe
        (measurableSet_singleton ζ.2.1)).comp hX
    have he (ω : Sample D) : (.fork q l s r : Spine X).trialSideKernel D ω {ζ} =
        L ω {ζ.1}*(R ω {ζ.2.1}*s.trialSideKernel D ω {ζ.2.2}) := by
      change (L ×ₖ (R ×ₖ s.trialSideKernel D)) ω {ζ} = _
      rw [Kernel.prod_apply,Kernel.prod_apply,← show {ζ.1}×ˢ{ζ.2}={ζ} from Set.singleton_prod_singleton,
        Measure.prod_prod,← show {ζ.2.1}×ˢ{ζ.2.2}={ζ.2} from Set.singleton_prod_singleton,Measure.prod_prod]
    simp_rw [he]
    exact hL.mul (hR.mul (hs q hS.2 hu ζ.2.2))

theorem trialSideMass_adapted (u : Level) (S : Spine X) (a : Level)
    (hS : S.ordered a) (hu : S.cut a≤u) (ζ : SideOutcome D.N S) :
    Measurable[brownianPast D u] (trialSideMass D S ζ) :=
  (trialSideKernel_singleton_adapted D u S a hS hu ζ).ennreal_toReal

theorem trialSideMass_nonneg (S : Spine X) (ζ : SideOutcome D.N S) (ω : Sample D) : 0≤trialSideMass D S ζ ω :=
  measureReal_nonneg

theorem trialSideMass_le_one (S : Spine X) (ζ : SideOutcome D.N S) (ω : Sample D) : trialSideMass D S ζ ω≤1 := by
  let _ := S.trialSideKernel_markov D
  exact measureReal_le_one

end
end SKSharp.Heat.Spine
