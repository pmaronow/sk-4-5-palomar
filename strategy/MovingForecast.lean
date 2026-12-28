module
public import MovingPhysical
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial}

variable (hN : 2 ≤ D.N) (ht : 0 < D.ρ)

abbrev Trajectory := C(Level,ℝ)

def atTime (q : Level) (f : Trajectory) : ℝ := max (-4) (min 4 (f q))

theorem atTime_bound (q : Level) (f : Trajectory) : |atTime q f| ≤ 4 :=
  abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

theorem atTime_meas : Measurable (Function.uncurry atTime) := by
  have he : Continuous (fun z : Level × Trajectory => z.2 z.1) :=
    continuous_snd.eval continuous_fst
  exact measurable_const.max (measurable_const.min he.measurable)

def trajectory (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (ω : Point D) : Trajectory :=
  ⟨fun z => Y D z ω, by
    have he : (fun z => Y D z ω) = fun z => fluctuation D z ω + 2 * xi D z ω := by
      funext z
      rw [fluctuation_eq,sub_add_cancel]
    rw [he]
    exact (centeredSelf_cont D hN ht ω).add (continuous_const.mul (xi_cont D hN ht ω))⟩

private theorem slice_meas {Ω : Type} [MeasurableSpace Ω] (Y : Level → Ω → ℝ)
    (h : Measurable (Function.uncurry Y)) (z : Level) : Measurable (Y z) :=
  h.comp (measurable_prodMk_left (x:=z))

set_option maxHeartbeats 110000 in
theorem trajectory_meas : Measurable (trajectory hN ht) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  exact slice_meas (Y D) (Y_meas D)

theorem atTime_trajectory (q : Level) (ω : Point D) :
    atTime q (trajectory hN ht ω) = Y D q ω := by
  have h : |Y D q ω| ≤ 4 := Y_bound D q ω
  exact (congrArg (max (-4)) (min_eq_right (abs_le.mp h).2)).trans (max_eq_right (abs_le.mp h).1)

def trajectoryLaw (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) : Kernel (Point D) Trajectory := by
  let K : @Kernel (Point D) Trajectory (past D p) _ :=
    @condDistrib (Point D) (Point D) Trajectory inferInstance inferInstance inferInstance
      inferInstance (past D p) (trajectory hN ht) id (law D) inferInstance
  exact @Kernel.comap (Point D) Trajectory (past D p) _ (Point D) _ K id
    (measurable_id'' (pastLe hN ht p))

instance trajectoryLaw_markov (p : Level) : IsMarkovKernel (trajectoryLaw hN ht p) := by
  unfold trajectoryLaw
  infer_instance

theorem trajectoryLaw_condExp (p : Level) (F : Trajectory → ℝ)
    (hm : Measurable F) (hi : Integrable (fun ω => F (trajectory hN ht ω)) (law D)) :
    (fun ω => ∫ f, F f ∂trajectoryLaw hN ht p ω) =ᵐ[law D]
      (law D)[fun ω => F (trajectory hN ht ω) | past D p] := by
  have h := condExp_ae_eq_integral_condDistrib (μ:=law D) (measurable_id'' (pastLe hN ht p))
    (trajectory_meas hN ht).aemeasurable hm.stronglyMeasurable hi
  simpa only [MeasurableSpace.comap_id,id_eq,trajectoryLaw,Kernel.comap_apply] using! h.symm

end
end SKSharp.Moving
