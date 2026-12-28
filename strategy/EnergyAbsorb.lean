module
public import EnergyWindowCharge

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem norm_moment_of_bounded {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {F : Ω → ℝ} (hF : Measurable F) {p : ℕ} (hp : 0 < p) (B : ℝ) (hB : ∀ ω, ‖F ω‖ ≤ B) :
    MomentBound Q p F (lpNorm F (p:ENNReal) Q) :=
  (MomentBound.iff_norm hp (MemLp.of_bound hF.aestronglyMeasurable B (.of_forall hB)) lpNorm_nonneg).mpr le_rfl

theorem windowEnergy_norm (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v P : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hP : 0 ≤ P) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : (D.profile.val : Measure Level).real (nearSupport η a b) ≤ v/(20*((n:ℝ)+2)))
    (hTail : ∀ q ∈ Icc a b, tailClock D η q ≤ P) :
    lpNorm (energyIntegral D a b) ((n+2:ℕ):ENNReal) (Path.law D) ≤
      (((n:ℝ)+2)/v)*(lpNorm (scoreOscillation D a b) ((n+2:ℕ):ENNReal) (Path.law D)+
        lpNorm (traceIntegral D a b) ((n+2:ℕ):ENNReal) (Path.law D)+
        8640*((n:ℝ)+2)^2*P^2*((b:ℝ)-a)/v) := by
  let μ := Path.law D
  let k := (n:ℝ)+2
  let c := v/(2*k)
  let m := v/(20*k)
  let p := n+2
  let Δ := (b:ℝ)-a
  let J := energyIntegral D a b
  let Q := lpNorm J (p:ENNReal) μ
  let O := lpNorm (scoreOscillation D a b) (p:ENNReal) μ
  let T := lpNorm (traceIntegral D a b) (p:ENNReal) μ
  let F := 4320*k*P^2*Δ
  have hp : 0 < p := by unfold p; omega
  have h2 : 2 ≤ p := by unfold p; omega
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := div_pos hv (mul_pos (by norm_num) hk)
  have hm : 0 ≤ m := by unfold m; positivity
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hab
  have hQ : 0 ≤ Q := lpNorm_nonneg
  have hF : 0 ≤ F := by unfold F; positivity
  have hOsc : MomentBound μ p (scoreOscillation D a b) O :=
    norm_moment_of_bounded (measurable_scoreOscillation D hN hρ hab) hp 6 fun ω =>
      (Real.norm_of_nonneg (scoreOscillation_bounds D hab ω).1).trans_le (scoreOscillation_bounds D hab ω).2
  have hTrace : MomentBound μ p (traceIntegral D a b) T :=
    norm_moment_of_bounded (traceIntegral_meas D a b) hp (rateBound D*Δ) fun ω =>
      (Real.norm_of_nonneg (traceIntegral_bounds D (show (a:ℝ)≤b from hab) ω).1).trans_le
        (traceIntegral_bounds D (show (a:ℝ)≤b from hab) ω).2
  have hNearM : MomentBound μ p (nearMajorant D η a b) (5*m*Q) := by
    have hn := norm_moment_of_bounded (Q:=μ) (nearMajorant_meas D η a b) hp
      (8*clockMass D.N D.β D.ρ*Δ) (fun ω =>
        (Real.norm_of_nonneg (nearMajorant_bounds D η a b hab ω).1).trans_le (nearMajorant_bounds D η a b hab ω).2)
    exact hn.enlarge (nearMajorant_moment D hN hρ η a b hab p h2 hNear)
  have hEnergy : MomentBound μ p J Q :=
    (MomentBound.iff_norm hp (energyIntegral_bounded D (show (a:ℝ)≤b from hab)) hQ).mpr le_rfl
  have hFarM : MomentBound μ p (farMajorant D η a b) F := by
    have hf := norm_moment_of_bounded (Q:=μ) (farMajorant_meas D η a b) hp
      (4*clockMass D.N D.β D.ρ*Δ) (fun ω =>
        (Real.norm_of_nonneg (farMajorant_bounds D η a b hab ω).1).trans_le (farMajorant_bounds D η a b hab ω).2)
    refine hf.enlarge ?_
    have h := farMajorant_moment D hN hρ hη a b hab p h2 hP hTail
    simpa only [F,k,p,Δ,Nat.cast_add,Nat.cast_ofNat] using h
  have hErr : MomentBound μ p (windowError D η c a b)
      (O+T+5*m*Q+|c| * Q+|c⁻¹| * F) :=
    (((hOsc.add hTrace hp).add hNearM hp).add (hEnergy.scale c) hp).add (hFarM.scale c⁻¹) hp
  have hNorm := mul_le_mul_of_nonneg_left (hErr.norm hp) hk.le
  have hTest : 2*v*Q ≤ k*lpNorm (windowError D η c a b) (p:ENNReal) μ :=
    windowEnergy_tested D hN hρ hη hv hc a b hab hCDF n
  have hTotal := hTest.trans hNorm
  rw [abs_of_nonneg hc.le,abs_of_nonneg (inv_nonneg.mpr hc.le)] at hTotal
  have he : k*(5*m*Q+c*Q) = (3/4)*v*Q := by
    unfold m c
    field_simp [hk.ne']
    ring
  have hf : c⁻¹*F = 8640*k^2*P^2*Δ/v := by
    unfold c F
    field_simp [hk.ne',hv.ne']
    ring
  have h : 2*v*Q ≤ k*(O+T+8640*k^2*P^2*Δ/v)+(3/4)*v*Q := calc
    2*v*Q ≤ k*(O+T+5*m*Q+c*Q+c⁻¹*F) := hTotal
    _ = k*(O+T+c⁻¹*F)+k*(5*m*Q+c*Q) := by ring
    _ = _ := by rw [he,hf]
  change Q ≤ k/v*(O+T+8640*k^2*P^2*Δ/v)
  apply le_of_mul_le_mul_left _ hv
  calc
    v*Q ≤ k*(O+T+8640*k^2*P^2*Δ/v) := by linarith only [h,mul_nonneg hv.le hQ]
    _ = v*(k/v*(O+T+8640*k^2*P^2*Δ/v)) := by field_simp

theorem windowInnovation_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v P : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hP : 0 ≤ P) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ)
    (hNear : (D.profile.val : Measure Level).real (nearSupport η a b) ≤ v/(20*((n:ℝ)+2)))
    (hTail : ∀ q ∈ Icc a b, tailClock D η q ≤ P) :
    MomentBound (Path.law D) (n+2) (fun ω => ∫ x in (a:ℝ)..(b:ℝ),Path.innovation D (realLevel x) ω)
      (((n:ℝ)+2)/(v*clockMass D.N D.β D.ρ)*(lpNorm (scoreOscillation D a b) ((n+2:ℕ):ENNReal) (Path.law D)+
        lpNorm (traceIntegral D a b) ((n+2:ℕ):ENNReal) (Path.law D)+
        8640*((n:ℝ)+2)^2*P^2*((b:ℝ)-a)/v)) := by
  let M := clockMass D.N D.β D.ρ
  let k := (n:ℝ)+2
  let C := lpNorm (scoreOscillation D a b) ((n+2:ℕ):ENNReal) (Path.law D)+
    lpNorm (traceIntegral D a b) ((n+2:ℕ):ENNReal) (Path.law D)+8640*k^2*P^2*((b:ℝ)-a)/v
  have hM : 0 < M := clockMass_pos D hρ
  have hΔ : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr hab
  have hC : 0 ≤ C := add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)
  have hp : 0 < n+2 := by omega
  have h₀ := windowEnergy_norm D hN hρ hη hv hP a b hab hCDF n hNear hTail
  have h₁ : MomentBound (Path.law D) (n+2) (energyIntegral D a b) (k/v*C) :=
    (MomentBound.iff_norm hp (energyIntegral_bounded D (show (a:ℝ)≤b from hab))
      (mul_nonneg (div_nonneg (by positivity) hv.le) hC)).mpr h₀
  have h₂ := h₁.scale M⁻¹
  have he : (fun ω => M⁻¹*energyIntegral D a b ω) =
      (fun ω => ∫ x in (a:ℝ)..(b:ℝ),Path.innovation D (realLevel x) ω) := by
    funext ω
    rw [energyIntegral_scale,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
  rw [he,abs_of_nonneg (inv_nonneg.mpr hM.le)] at h₂
  refine h₂.enlarge (le_of_eq ?_)
  change M⁻¹*(k/v*C) = k/(v*M)*C
  field_simp

end
end SKSharp.Energy
