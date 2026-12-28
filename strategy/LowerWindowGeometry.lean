module
public import LowerFlankControl
public import LowerSignedWindow

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

structure WindowGeometry (D : Trial) (v h κ C K : ℝ) : Prop where
  cdf_lower : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z
  window : ∀ d : ℝ, h ≤ d → d+h ≤ v-h →
    ∃ _mass : 0 < LowerDensity.tentMass (freeMeasure D) d h,
      let π := LowerDensity.windowLaw (freeMeasure D) d h
      (π.map (Subtype.val : Level → ℝ)) ≤ ENNReal.ofReal (C/h) • volume.restrict (Ioc d (d+h)) ∧
      π ≤ ENNReal.ofReal (K/h) • freeMeasure D ∧
      ∀ q, LowerDensity.tentWeight (freeMeasure D) d h q ≤ K/h

theorem signed_windowGeometry {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ κ C K : ℝ, 0 < κ ∧ 0 < C ∧ 0 < K ∧
      ∀ {n : ℕ} {l : Fin n → ℝ} {D : Trial} {B M L δ R : ℝ},
      Design D J l B M L δ R → ∀ {v : Fin n → Bool},
      Formula D.profile (J.spreadCDF D.s R) l L δ v →
      ∀ {h : ℝ}, 0 < h → D.s/(2*κ) ≤ h → R ≤ h →
        WindowGeometry D J.q h κ C K := by
  obtain ⟨k,K,hk,hK,H⟩ := LowerDensity.signed_windows hβ J
  refine ⟨k/2,8*K/k,8/k,half_pos hk,by positivity,by positivity,?_⟩
  intro n l D B M L δ R d v hv h hh hs hr
  have hb := H d v hv
  refine ⟨hb.1,?_⟩
  intro a ha hj
  have hκ : 2*(k/2) = k := by ring
  rw [hκ] at hs
  obtain ⟨hm,_,_,h₁,h₂,h₃⟩ := hb.2 (hh.trans_le ha) hh (hs.trans ha) (by linarith only [hj,hr])
  exact ⟨hm,h₁,h₂,h₃⟩

theorem flankControl_from_scores {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {v h κ C K α E : ℝ} {p : ℕ} (hh : 0 < h) (hK : 0 ≤ K)
    (hD : K*defect D ≤ h^3) (hα : 0 < α) (hp : 0 < p)
    (F : WindowGeometry D v h κ C K)
    (hscore : ∀ d : ℝ, h ≤ d → d+h ≤ v-h →
      (∫ ω : Point D, |windowScore D (LowerDensity.windowLaw (freeMeasure D) d h) ω|^p ∂law D) ≤
        E*α^p) :
    FlankControl D v h α (ENNReal.ofReal E) := by
  refine ⟨?_⟩
  intro d hd hdl
  obtain ⟨hm,_hLeb,hDom,_hκ⟩ := F.window d hd hdl
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let π := LowerDensity.windowProb (freeMeasure D) hh hm
  have hs : ∀ q ∈ (π : Measure Level).support, (q:ℝ) ∈ Icc d (d+h) :=
    fun _ hq => LowerDensity.windowLaw_support _ hq
  have he : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+h) :=
    (show ∀ᵐ q ∂(π : Measure Level), q ∈ (π : Measure Level).support from Measure.support_mem_ae).mono hs
  have hMean := window_expected_mean D hρ π (div_nonneg hK hh.le) hDom he
  have hE : Real.sqrt (K/h*defect D) ≤ h := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hh.le,?_⟩
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hh).mpr
    exact hD.trans_eq (by ring)
  refine ⟨π,hs,⟨by linarith only [hMean.1,hE],by linarith only [hMean.2,hE]⟩,?_⟩
  intro q
  have hmom := windowScore_projection_tail D hN hρ π q hα p hp (hscore d hd hdl)
  exact LowerTruncation.ofReal_event _ (hmom.trans_eq (mul_div_cancel_right₀ _ (pow_ne_zero _ hα.ne')))

end
end SKSharp.Path
