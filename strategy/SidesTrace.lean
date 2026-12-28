module
public import SidesReserve
public import MovingApplication
public import EnergyCovarianceOperator
public import EnergyTailClock

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

omit [IsFiniteMeasure χ] in
lemma window_density (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hp : ∀ᵐ z ∂χ, p z ∈ Icc l r) :
    χ.map (fun z => (p z:ℝ)) ≤ ENNReal.ofReal L • volume.restrict (Ioc (l:ℝ) r) := by
  have ha : ∀ᵐ x ∂χ.map (fun z => (p z:ℝ)), x ∈ Icc (l:ℝ) r :=
    (ae_map_iff hm.measurable measurableSet_Icc).mpr hp
  have he := Measure.restrict_mono_measure hm.dominates (Icc (l:ℝ) r)
  rw [Measure.restrict_eq_self_of_ae_mem ha,Measure.restrict_smul] at he
  rw [restrict_Ioc_eq_restrict_Icc]
  exact he.trans (fun s => by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right ((Measure.restrict_mono_measure
      (Measure.restrict_le_self (μ := volume) (s := Ioc (0:ℝ) 1)) _) s) _)

lemma bracket_size (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hlr : l ≤ r)
    (hd : MomentBound (law D) 2 (disp D l r) C) :
    MomentBound (law D) 2 (traceIntegral D l r) (8*C) := by
  have hi : MemLp (traceIntegral D l r) ⊤ (law D) := by
    refine MemLp.of_bound (traceIntegral_meas D l r).aestronglyMeasurable
      (rateBound D * ((r:ℝ)-l)) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (traceIntegral_bounds D hlr ω).1]
    exact (traceIntegral_bounds D hlr ω).2
  refine (MomentBound.iff_norm (by norm_num : 0 < 2) hi
    (mul_nonneg (by norm_num) hd.nonneg)).mpr ?_
  have h := traceMoment D hN ht hlr 0
  norm_num only [Nat.cast_zero,zero_add,show (4:ℝ)*2 = 8 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hd.norm (by norm_num)) (by norm_num))

lemma joint_rate (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hu : MemLp U ⊤ (law D)) :
    MemLp (Function.uncurry (fun x ω => U ω * traceRate D (level x) ω)) ⊤ (μ.prod (law D)) := by
  have hf (x : ℝ) : Measurable (traceRate D (level x)) :=
    (traceRate_past D hN ht _).mono (pastLe hN ht _) le_rfl
  have hc (ω : Point D) : Continuous (fun x => traceRate D (level x) ω) :=
    (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc (h := zero_le_one))
  have hm : Measurable (Function.uncurry fun x ω => traceRate D (level x) ω) :=
    measurable_uncurry_of_continuous_of_measurable hc hf
  refine Delay.bounded_mul (hu.comp_snd μ)
    (MemLp.of_bound hm.aestronglyMeasurable (rateBound D) (.of_forall fun x => ?_))
  exact (Real.norm_of_nonneg (traceRate_bounds D (level x.1) x.2).1).trans_le
    (traceRate_bounds D (level x.1) x.2).2

end
end SKSharp.Sides
