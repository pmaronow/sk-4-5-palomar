module
public import SidesStage
public import LowerLocalMoments
public import EnergyThermalSideInput

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Path SKSharp.Sides SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false

theorem replicaMoment_scale (D : Trial) (p : Level) {w : ℝ} (hw : 0 < w) (k : ℕ) :
    replicaMoment D p 1 k = w^k*replicaMoment D p w k := by
  unfold replicaMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [div_one,abs_div,abs_of_pos hw,← mul_pow,mul_div_cancel₀ _ hw.ne']

theorem replicaMoment_nonneg' (D : Trial) (p : Level) (w : ℝ) (k : ℕ) :
    0 ≤ replicaMoment D p w k := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem replicaMoment_jensen (D : Trial) (p : Level) (w : ℝ) (k : ℕ) :
    replicaMoment D p w k ≤ √(replicaMoment D p w (2*k)) := by
  let Z := VectorMarkedSample D.N × (Configuration D.N × Configuration D.N)
  let f (m : ℕ) (z : Z) := |(overlap D.N z.2.1 z.2.2-expectedSelfOverlap D p)/w|^m
  have _ : IsProbabilityMeasure (replicaLaw D p) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have hF (m : ℕ) : Integrable (f m) (replicaLaw D p) := by
    let g (a : Configuration D.N × Configuration D.N) :=
      |(overlap D.N a.1 a.2-expectedSelfOverlap D p)/w|^m
    have hg : Measurable (f m) := (measurable_of_finite g).comp measurable_snd
    refine Integrable.of_bound hg.aestronglyMeasurable ((2/|w|)^m) (.of_forall fun z => ?_)
    unfold f
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),abs_div]
    have hB := (abs_sub (overlap D.N z.2.1 z.2.2) (expectedSelfOverlap D p)).trans
      ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
        ((abs_of_nonneg (Path.mean01 D p).1).trans_le (Path.mean01 D p).2)).trans_eq (by norm_num : (1:ℝ)+1=2))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB (abs_nonneg _)) _
  have hF₂ : Integrable (fun z => |f k z|^2) (replicaLaw D p) := by
    simpa only [sq_abs,f,← pow_mul,mul_comm k 2] using hF (2*k)
  have h := MomentBound.jensen (show (replicaLaw D p).real univ ≤ 1 by rw [probReal_univ])
    (hF k) hF₂ (by norm_num : 0 < 2)
  simp only [sq_abs,f,← pow_mul,mul_comm k 2] at h
  exact (Real.le_sqrt (replicaMoment_nonneg' D p w k) (replicaMoment_nonneg' D p w (2*k))).mpr h

theorem signedStageMoments_eventually {β η : ℝ} (hβ : 1 < β) (J : Core β) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ {d : ℕ}, Fits (radius n) d η →
        ∀ {x : ℝ}, x ∈ retainedRegion D J l L (radius n) η →
        ∀ {u W : ℝ}, Stage (radius n) d u W →
        ∀ k : ℕ, 2 ≤ k →
          replicaMoment D (translatedMark u x) W k ≤ (H*(k:ℝ)^7)^k ∧
          replicaMoment D (translatedMark u x) 1 k ≤
            (H*(k:ℝ)^7*Sides.price d 16)^k*radius n^k := by
  obtain ⟨H,hH,h⟩ := LowerChain.signed_local_moments hβ J hη
  refine ⟨H,hH,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  intro b hb D ι l B M L δ R dsg s hf hN hρ hFloor d hFit x hx u W hStage k hk
  have hr := radius_pos hn₀
  obtain ⟨i,hi,hxi⟩ := retainedRegion_witness hx
  obtain ⟨hW,hu,hWu,hWq⟩ := hStage.admissible hr hFit
  let q := translatedMark u x
  have hq : (q:ℝ) = x+u := translatedMark_val (Ioc_subset_Icc_self (hStage.support hr hη hFit hx))
  have hQ : |(q:ℝ)-x| = u := by rw [hq,add_sub_cancel_left,abs_of_nonneg hu]
  have hLocal := (hn b hb dsg hf hN hρ hFloor q hi hxi hW
    (by rwa [hQ]) (by rwa [hQ]) k hk).2
  refine ⟨hLocal,?_⟩
  rw [replicaMoment_scale D q (hr.trans_le hW) k]
  have hBig := pow_le_pow_left₀ (hr.le.trans hW) (hStage.top hr) k
  refine (mul_le_mul hBig hLocal (replicaMoment_nonneg' D q W k) (pow_nonneg (mul_nonneg hr.le (Sides.price_pos d 16).le) _)).trans_eq ?_
  simp only [mul_pow]
  ring

end
end SKSharp.Energy
