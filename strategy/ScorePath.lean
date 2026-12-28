module
public import EnergyOscillation
public import EnergyMarkedLevel

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def Y (D : Trial) (q : Level) (ω : Point D) :=
  Energy.scoreStar D q ω - expectedSelfOverlap D q

def innovation (D : Trial) (q : Level) (ω : Point D) :=
  Energy.measureMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (show Sample D from ω) / (D.N:ℝ)^2

lemma measurable_sample (D : Trial) : Measurable (fun ω : Point D => (show Sample D from ω)) :=
  fun _ h => h.nullMeasurableSet

lemma scoreStar_eq (D : Trial) (q : Level) (ω : Point D) :
    Energy.scoreStar D q ω = 2 * spinScore D q ω := by
  let u := spinMean D q ω.1
  have hu : ⟪u,spinVector ω.2⟫_ℝ = fieldDot u ω.2 := by
    simp [spinVector,fieldDot,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  have hs : 0 < Real.sqrt (D.N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.positiveSize)
  have he := Real.sq_sqrt (show 0 ≤ (D.N:ℝ) by positivity)
  let r := (Real.sqrt (D.N:ℝ))⁻¹
  change 2*⟪r • u,r • spinVector ω.2⟫_ℝ - ‖r • u‖^2 =
    2*((fieldDot u ω.2-‖u‖^2/2)/(D.N:ℝ))
  rw [real_inner_smul_left,real_inner_smul_right,hu,norm_smul,mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have h : r^2 = (D.N:ℝ)⁻¹ := by unfold r; rw [inv_pow,he]
  rw [show r * (r * fieldDot u ω.2) = r^2 * fieldDot u ω.2 by ring,h]
  ring

lemma Y_eq (D : Trial) (q : Level) (ω : Point D) :
    Y D q ω = 2 * spinScore D q ω - expectedSelfOverlap D q := by
  rw [Y,scoreStar_eq]

lemma mean01 (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

lemma Y_bound (D : Trial) (q : Level) (ω : Point D) : |Y D q ω| ≤ 4 := by
  have hm : |spinScore D q ω| ≤ 3/2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q ω
  rw [Y_eq,abs_le]
  constructor <;> linarith [mean01 D q,abs_le.mp hm]

lemma Y_meas (D : Trial) : Measurable (Function.uncurry (Y D)) := by
  have hm : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let G : Level × Point D → Level × Sample D := fun z => (z.1,z.2)
  have hg : Measurable G := measurable_fst.prodMk ((measurable_sample D).comp measurable_snd)
  let F := fun z : Level × Sample D => spinScore D z.1 z.2
  have hf : Measurable F :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  have h : Measurable (F ∘ G) := hf.comp hg
  change Measurable (fun z : Level × Point D => Y D z.1 z.2)
  simp_rw [Y_eq]
  exact (measurable_const.mul h).sub (hm.measurable.comp measurable_fst)

lemma innovation_meas (D : Trial) : Measurable (Function.uncurry (innovation D)) := by
  let G : Level × Point D → Level × Sample D := fun z => (z.1,z.2)
  have hg : Measurable G := measurable_fst.prodMk ((measurable_sample D).comp measurable_snd)
  let F := fun z : Level × Sample D =>
    Energy.measureMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) z.1 z.2
  have hf : Measurable F :=
    Energy.measurable_uncurry_measureMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D)
  have h : Measurable (F ∘ G) := hf.comp hg
  exact h.div_const _

lemma innovation_nonneg (D : Trial) (q : Level) (ω : Point D) : 0 ≤ innovation D q ω :=
  div_nonneg (Energy.measureMarkedEnergy_nonneg _ _ _ _ q ω) (sq_nonneg _)

lemma innovation_le (D : Trial) (q : Level) (ω : Point D) : innovation D q ω ≤ 4 := by
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  apply (div_le_iff₀ (pow_pos hn 2)).mpr
  exact (le_abs_self _).trans (Energy.measureMarkedEnergy_bound D.profile.val D.β (oldTime D)
    (oldTimeBound D) q ω)

end
end SKSharp.Path
