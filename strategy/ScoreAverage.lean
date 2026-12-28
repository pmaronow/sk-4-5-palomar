module
public import ScorePath
public import ScoreMoment
public import ShortThermalPath

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def powerAverage (D : Trial) (f : Level → ℝ) (w : ℝ) (j : ℕ) (ω : Point D) :=
  ∫ q, f q * (Y D q ω / w)^(j+1) ∂freeMeasure D

def powerEnergy (D : Trial) (f : Level → ℝ) (w : ℝ) (j : ℕ) (ω : Point D) :=
  (2*((j:ℝ)+1)/w)^2 *
    ∫ q, f q ^ 2 * (Y D q ω / w)^(2*j) * innovation D q ω ∂freeMeasure D

def powerTest (D : Trial) (f : Level → ℝ) (w : ℝ) (j : ℕ) : Planted.Test where
  κ q := f q * (2/w)^(j+1)
  b q := expectedSelfOverlap D q / 2
  j := j

variable (D : Trial) (f : Level → ℝ) (w : ℝ) (j : ℕ)

lemma powerRegular (hf : Measurable f) {K : ℝ} (hk : 0 ≤ K) (hb : ∀ q, |f q| ≤ K) :
    (powerTest D f w j).Regular (K * |2/w|^(j+1)) 1 := by
  have hm : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  refine ⟨hf.mul_const _,hm.measurable.div_const _,by positivity,zero_le_one,fun q => ?_, fun q => ?_⟩
  · simp only [powerTest,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (hb q) (by positivity)
  simp only [powerTest,abs_le]
  constructor <;> linarith [mean01 D q]

lemma rescale (q : Level) (ω : Point D) :
    Y D q ω / w = 2/w * (spinScore D q ω - expectedSelfOverlap D q / 2) := by
  rw [Y_eq]
  ring

lemma average_eq (ω : Point D) :
    powerAverage D f w j ω =
      (powerTest D f w j).average D.profile.val D.s D.β (oldTime D) (oldTimeBound D) ω := by
  unfold powerAverage Planted.Test.average
  apply integral_congr_ae
  filter_upwards with q
  rw [rescale,mul_pow,← mul_assoc]
  rfl

lemma energy_eq (ω : Point D) :
    powerEnergy D f w j ω =
      (powerTest D f w j).energy D.profile.val D.s D.β (oldTime D) (oldTimeBound D) ω := by
  rw [powerEnergy,Planted.Test.energy,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with q
  rw [rescale, Nat.mul_comm 2 j,pow_mul,mul_pow _ _ j, Planted.Test.slope, innovation]
  simp only [powerTest,spinScore,pow_succ _ j,div_eq_mul_inv]
  ring

theorem powerMoment (ht : 0 < D.ρ) (hf : Measurable f)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ q, |f q| ≤ K) (m : ℕ) :
    let F := powerAverage D f w j
    let G := powerEnergy D f w j
    (∫ ω, ((F ω - (∫ z, F z ∂law D))^2)^(m+1) ∂law D) ≤
      (1+((m:ℝ)+1)^2)^(m+1) * ∫ ω, G ω^(m+1) ∂law D := by
  let T := powerTest D f w j
  have hr := powerRegular D f w j hf hk hb
  let F : Sample D → ℝ := T.average D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  let G : Sample D → ℝ := T.energy D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hF : Measurable F := T.average_meas hr _ _ _ _ _
  have hG : Measurable G := T.energy_meas hr _ _ _ _ _
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have h := T.moment hr D.positiveSize D.profile.val D.s D.β (oldTime D)
    D.positiveBeta.ne' ht' hs D.profile.property m
  dsimp only
  simp_rw [average_eq,energy_eq]
  change (∫ ω : Point D, ((F ω - ∫ z : Point D, F z ∂law D)^2)^(m+1) ∂law D) ≤
    (1+((m:ℝ)+1)^2)^(m+1) * ∫ ω : Point D, G ω^(m+1) ∂law D
  rw [Thermal.integralCompletion _ hF, Thermal.integralCompletion _ (hG.pow_const (m+1)),
    Thermal.integralCompletion _ (((hF.sub_const _).pow_const 2).pow_const (m+1))]
  exact h

end
end SKSharp.Path
