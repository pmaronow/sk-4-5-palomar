module
public import FlankCenter

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

variable {H E K : ℝ} {f : Level → ℝ}

def mass (D : Trial) (a b : Level) (ω : Point D) :=
  ∫ z in (a:ℝ)..(b:ℝ), innovation D (projIcc 0 1 zero_le_one z) ω

structure DensityPair (D : Trial) (a b : Level) (π : ProbabilityMeasure Level)
    (K H : ℝ) : Prop where
  ordered : a ≤ b
  nonneg : 0 ≤ K
  pos : 0 ≤ H
  free : (π : Measure Level) ≤ ENNReal.ofReal K • freeMeasure D
  length : (π : Measure Level).map (fun q : Level => (q:ℝ)) ≤
    ENNReal.ofReal H • volume.restrict (Icc (a:ℝ) (b:ℝ))

theorem DensityPair.energy (d : DensityPair D a b π K H) (ω : Point D) :
    (∫ q, innovation D q ω ∂(π : Measure Level)) ≤ H * mass D a b ω := by
  let t : ℝ → Level := projIcc 0 1 zero_le_one
  have hm : Measurable t := Continuous.measurable continuous_projIcc
  have hg : Measurable (fun z : ℝ => innovation D (t z) ω) :=
    (innovation_meas_fixed D ω).comp hm
  let μ := volume.restrict (Icc (a:ℝ) (b:ℝ))
  have hi := innovation_fixed μ hm D ω
  have hh := integral_mono_measure d.length
    (.of_forall fun z => innovation_nonneg D (t z) ω)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map continuous_subtype_val.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal d.pos,smul_eq_mul] at hh
  unfold mass
  rw [intervalIntegral.integral_of_le (show (a:ℝ) ≤ (b:ℝ) from d.ordered),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  simpa only [t,Function.comp_def,projIcc_val] using hh

theorem DensityPair.weighted (d : DensityPair D a b π K H)
    (h : Density (π : Measure Level) id (freeMeasure D) f K)
    (he : MomentBound (law D) p (mass D a b) E) :
    MomentBound (law D) p (powerEnergy D f 1 0) (4*(K*(H*E))) := by
  let G := fun ω => ∫ q, f q * innovation D q ω ∂(π : Measure Level)
  have hg : Measurable (fun z : Level × Point D => f z.1 * innovation D z.1 z.2) :=
    (h.measurable.comp measurable_fst).mul (innovation_meas D)
  have hg' : AEStronglyMeasurable G (law D) :=
    (hg.stronglyMeasurable.integral_prod_left' (μ := (π : Measure Level))).aestronglyMeasurable
  have hx : MomentBound (law D) p G (K*(H*E)) := by
    have h₁ := (he.scale H).scale K
    rw [abs_of_nonneg d.pos,abs_of_nonneg d.nonneg] at h₁
    refine h₁.mono hg' (.of_forall fun ω => ?_)
    have hn (q) := mul_nonneg (h.bounds q).1 (innovation_nonneg D q ω)
    rw [abs_of_nonneg (show 0 ≤ G ω from integral_nonneg hn)]
    have hi := innovation_fixed (π : Measure Level) measurable_id D ω
    have hu : (∫ q, f q * innovation D q ω ∂(π : Measure Level)) ≤
        ∫ q, K * innovation D q ω ∂(π : Measure Level) :=
      integral_mono_of_nonneg (.of_forall hn) (hi.const_mul K)
        (.of_forall fun q => mul_le_mul_of_nonneg_right (h.bounds q).2 (innovation_nonneg D q ω))
    rw [integral_const_mul] at hu
    exact (hu.trans (mul_le_mul_of_nonneg_left (d.energy ω) d.nonneg)).trans (le_abs_self _)
  have hh := hx.scale 4
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at hh
  refine hh.ae (.of_forall fun ω => ?_)
  rw [h.energy]
  norm_num [G]

theorem DensityPair.average (d : DensityPair D a b π K H) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (he : MomentBound (law D) (n+1) (mass D a b) E) :
    MomentBound (law D) (2*(n+1)) (average D π) (deviation (4*(K*(H*E))) n) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  obtain ⟨f,hf⟩ := Density.of_map (χ := (π : Measure Level)) (ν := freeMeasure D)
    measurable_id d.nonneg (by rw [Measure.map_id]; exact d.free)
  exact average_bound hN ht hf (d.weighted hf he)

end
end SKSharp.Flank
