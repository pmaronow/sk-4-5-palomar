module
public import PathIntegrated

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Density {T Q : Type*} [MeasurableSpace T] [MeasurableSpace Q]
    (χ : Measure T) (t : T → Q) (ν : Measure Q) (f : Q → ℝ) (K : ℝ) : Prop where
  level : Measurable t
  measurable : Measurable f
  nonneg : 0 ≤ K
  bounds : ∀ q, f q ∈ Icc (0:ℝ) K
  move : ∀ g : Q → ℝ, Measurable g → (∫ z, g (t z) ∂χ) = ∫ q, f q * g q ∂ν

namespace Density

variable {T Q : Type*} [MeasurableSpace T] [MeasurableSpace Q] {χ : Measure T}
  [IsFiniteMeasure χ] {t : T → Q} {ν : Measure Q} [IsFiniteMeasure ν] {K : ℝ}

theorem of_map (hm : Measurable t) (hk : 0 ≤ K)
    (h : χ.map t ≤ ENNReal.ofReal K • ν) :
    ∃ f, Density χ t ν f K := by
  let μ := χ.map t
  let η := ENNReal.ofReal K • ν
  have : IsFiniteMeasure η := Measure.smul_finite ν ENNReal.ofReal_ne_top
  have hμη : μ ≤ η := h
  let u := fun q => (μ.rnDeriv η q).toReal
  let f := fun q => K * min (u q) 1
  have hu : Measurable u := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨f,hm,measurable_const.mul (hu.min measurable_const),hk,fun q => ?_,?_⟩
  · exact ⟨mul_nonneg hk (le_min ENNReal.toReal_nonneg zero_le_one),
      mul_le_of_le_one_right hk (min_le_right _ _)⟩
  intro g hg
  have he : (∫ q, u q * g q ∂η) = ∫ q, min (u q) 1 * g q ∂η := by
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_le_one_of_le hμη] with q hq
    have hb : u q ≤ 1 := (ENNReal.toReal_mono (by simp : (1:ENNReal) ≠ ⊤) hq).trans_eq
      ENNReal.toReal_one
    rw [min_eq_left hb]
  calc
    _ = ∫ q, g q ∂μ := (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ q, u q * g q ∂η := (integral_toReal_rnDeriv_mul
      (Measure.absolutelyContinuous_of_le hμη)).symm
    _ = ∫ q, min (u q) 1 * g q ∂η := he
    _ = _ := by
      rw [show η = ENNReal.ofReal K • ν from rfl,integral_smul_measure,ENNReal.toReal_ofReal hk,
        smul_eq_mul,← integral_const_mul]
      simp only [f,mul_assoc]

end Density

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T}
  {t : T → Level} {f : Level → ℝ} {K : ℝ}

lemma score_meas_fixed (D : Trial) (ω : Point D) :
    Measurable (fun q => Y D q ω) := by
  have h : Measurable (fun q : Level => (q,ω)) := measurable_id.prodMk measurable_const
  simpa only [Function.comp_def,Function.uncurry] using (Y_meas D).comp h

lemma innovation_meas_fixed (D : Trial) (ω : Point D) :
    Measurable (fun q => innovation D q ω) := by
  have h : Measurable (fun q : Level => (q,ω)) := measurable_id.prodMk measurable_const
  simpa only [Function.comp_def,Function.uncurry] using (innovation_meas D).comp h

lemma Density.score (d : Density χ t (freeMeasure D) f K) (w : ℝ) {j : ℕ}
    (hj : Even (j+1)) :
    collect χ t (fun q => absScore D q w (j+1)) = powerAverage D f w j := by
  ext ω
  unfold collect absScore powerAverage
  simp_rw [hj.pow_abs]
  exact d.move _ (((score_meas_fixed D ω).div_const w).pow_const _)

lemma Density.energy (d : Density χ t (freeMeasure D) f K) (w : ℝ) (j : ℕ) (ω : Point D) :
    powerEnergy D f w j ω = (2*((j:ℝ)+1)/w)^2 *
      ∫ z, f (t z) * (Y D (t z) ω/w)^(2*j) * innovation D (t z) ω ∂χ := by
  have hm : Measurable (fun q => f q * (Y D q ω/w)^(2*j) * innovation D q ω) :=
    (d.measurable.mul (((score_meas_fixed D ω).div_const w).pow_const (2*j))).mul
    (innovation_meas_fixed D ω)
  rw [d.move _ hm,powerEnergy]
  simp only [sq (f _),mul_assoc]

end
end SKSharp.Path
