module
public import SKUpper.Assemblies.II.RestartStoppedWienerLaw
public import QuantitativePaper.VectorNoisePathTrajectoryStability

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

private theorem vectorContinuousNoise_stop_eq {n : ℕ} (V : VectorWienerPath n)
    (h : Level) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (h : ℝ)) :
    vectorContinuousNoise (stopRestartWienerPath h V) r = vectorContinuousNoise V r := by
  have hp : projIcc (0 : ℝ) 1 zero_le_one r ≤ h := by
    change (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) ≤ h
    rw [projIcc_of_mem _ ⟨hr0, hr.trans h.property.2⟩]
    exact hr
  have h0 : (0 : Level) ≤ h := h.property.1
  ext i
  simp only [vectorContinuousNoise, PiLp.toLp_apply, stopRestartWienerPath,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, min_eq_left hp, min_eq_left h0]

theorem vectorNoiseStatePath_stop_of_le {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ)
    (T : ℝ≥0) (p : Couplings n × ℝ) (x : Field n) (V : VectorWienerPath n)
    (h : Level) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) (hrh : r ≤ (h : ℝ)) :
    vectorNoiseStatePath d σ T ((p, x), stopRestartWienerPath h V) r =
      vectorNoiseStatePath d σ T ((p, x), V) r := by
  let R := r.toNNReal
  have hR : (R : ℝ) = r := Real.coe_toNNReal _ hr.1
  have hRT : R ≤ T := by
    exact NNReal.coe_le_coe.mp (hR ▸ hr.2)
  have hrR : r ∈ Icc (0 : ℝ) (R : ℝ) := ⟨hr.1, hR.ge⟩
  have he : vectorNoiseStatePath d σ T ((p, x), V) r =
      vectorNoiseStatePath d σ R ((p, x), stopRestartWienerPath h V) r := by
    refine vectorNoiseStatePath_unique d σ R ((p, x), stopRestartWienerPath h V)
      (vectorNoiseStatePath d σ T ((p, x), V)) (continuous_vectorNoiseStatePath _ _ _ _) ?_ r hrR
    intro u hu
    have huT : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1, hu.2.trans hRT⟩
    have huh : u ≤ (h : ℝ) := hu.2.trans (hR ▸ hrh)
    rw [vectorContinuousNoise_stop_eq V h hu.1 huh]
    exact vectorNoiseStatePath_equation d σ T ((p, x), V) u huT
  exact (vectorNoiseStatePath_horizon_eq d σ R T hRT
    ((p, x), stopRestartWienerPath h V) r hrR).symm.trans he.symm

theorem pinRestartField_eq_with_stoppedWiener (G : Trial)
    (p : Couplings G.N × ℝ) (x : Field G.N) (w : VectorBrownianSample G.N)
    (a q : Level) (haq : a ≤ q) :
    pinRestartField G p a q x w =
      vectorNoiseRestartStatePath
        (vectorMeasureDriftData G.profile.val G.β (oldTime G) (oldTimeBound G))
        (Real.sqrt (fieldSpeed G.β G.ρ)) a
        ((p, x), stopRestartWienerPath (elapsedWienerHorizon a)
          (vectorFutureBrownianPath (a : ℝ).toNNReal (p, w))) ((q : ℝ) - a) := by
  by_cases hqa : q ≤ a
  · have heq := le_antisymm hqa haq
    subst q
    rw [pinRestartField, ite_eq_left le_rfl, sub_self, vectorNoiseRestartStatePath,
      vectorNoiseStatePath_equation _ _ _ _ 0 ⟨le_rfl, (vectorRestartHorizon a).coe_nonneg⟩]
    simp
  · rw [pinRestartField, ite_eq_right hqa]
    unfold vectorNoiseRestartStatePath
    have hh : ((vectorRestartHorizon a : ℝ≥0) : ℝ) = 1 - (a : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)
    have h₁ : (q : ℝ) - a ≤ 1 - (a : ℝ) := sub_le_sub_right q.property.2 _
    exact (vectorNoiseStatePath_stop_of_le _ _ _ p x _ (elapsedWienerHorizon a)
      ⟨sub_nonneg.mpr haq, by rw [hh]; exact h₁⟩ h₁).symm

end SKUpper
