module
public import EnergyStemBudget
public import LowerSignedChain

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

theorem signedStemBudget {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ δ v K : ℝ, 0 < δ ∧ 0 < v ∧ 0 < K ∧
      ∀ {n : ℕ} {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L a R : ℝ},
      Design D J l B M L a R → ∀ {s : Fin ι → Bool},
      Formula D.profile (J.spreadCDF D.s R) l L a s →
      D.N = n → 2 ≤ n → D.ρ = radius n^2 → D.s ≤ δ*J.a →
      ∀ p q : Level, (p:ℝ) ∈ Icc J.a J.c → ∀ w : ℝ, ∀ j : ℕ, ∀ B₀ : ℝ, 0 ≤ B₀ →
      (∫ ω, Path.sidePair D q w (2*j) ω ∂Path.law D) ≤ B₀^2 →
      let t := min p q
      let H := (Path.law D)[Path.sidePair D q w j|Path.past D t]
      let Jp := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
      let R₀ := ∫ ω, Path.sidePair D q w j ω ∂Path.law D
      StemBudget D p q w j
        (Real.sqrt Jp/Real.sqrt (clockMass D.N D.β D.ρ) *
          (K*Real.sqrt (4+4*R₀)+(2*K)*Real.sqrt (4320*B₀/v^2))) := by
  obtain ⟨κ,_,_,δ₀,_,hκ,_,_,hδ₀,_,hSupply⟩ := LowerChain.signed_chain_inputs hβ J
  obtain ⟨k,K₀,hk,hK₀,hDen⟩ := LowerChain.signed_free_density hβ J
  let δ := min δ₀ (k/2)
  let K := max (2*K₀) (4/J.a)
  let v := κ*(J.a/2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hk)
  have hv : 0 < v := mul_pos hκ (half_pos J.start)
  have hK : 0 < K := (mul_pos (by norm_num) hK₀).trans_le (le_max_left _ _)
  refine ⟨δ,v,K,hδ,hv,hK,?_⟩
  intro n D ι l B M L a R hD s hs hN hn hρ hFloor p q hp w j B₀ hB₀ hB₂
  dsimp only
  have hn₀ : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos (radius_pos hn₀) 2
  let Z := clockMass D.N D.β D.ρ
  have hZ : 0 < Z := clockMass_pos D hρ'
  let η := (Real.sqrt Z)⁻¹
  have hη : 0 < η := inv_pos.mpr (Real.sqrt_pos.mpr hZ)
  have hFloor₀ : D.s ≤ δ₀*J.a := hFloor.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) J.start.le)
  have hFloor₁ : D.s/k ≤ J.a/2 := (div_le_iff₀ hk).mpr (by
    have hh := hFloor.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) J.start.le)
    linarith only [hh])
  obtain ⟨hCDF,_,_⟩ := hSupply hD hs hN hn hρ hFloor₀
  have hCp : v ≤ cdf D ((p:ℝ)/2) := calc
    _ ≤ κ*((p:ℝ)/2) := mul_le_mul_of_nonneg_left (by linarith only [hp.1]) hκ.le
    _ ≤ _ := hCDF _ (levelMidpoint p).property
  have hd := hDen hD hs (half_pos J.start) (by linarith only [J.start,hp.1]) hFloor₁ (hp.2.trans hD.top)
  have hFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hMass (a : ℝ) (ha : 0 ≤ a) (h : ℝ) (hh : 0 < h) :
      (freeMeasure D).real (earlierShell p a h) ≤ K*h := by
    by_cases hNear : h ≤ J.a/4
    · have hSub : earlierShell p a h ⊆ {z : Level | (z:ℝ) ∈ Ioc ((p:ℝ)-2*h) (p:ℝ)} := by
        intro z hz
        exact ⟨by linarith only [hh,hz.2],by linarith only [ha,hz.1]⟩
      have hLeft : J.a/2 ≤ (p:ℝ)-2*h := by linarith only [hp.1,hNear]
      calc
        _ ≤ (freeMeasure D).real {z : Level | (z:ℝ) ∈ Ioc ((p:ℝ)-2*h) (p:ℝ)} := measureReal_mono hSub
        _ ≤ K₀*((p:ℝ)-((p:ℝ)-2*h)) := LowerChain.interval_mass_of_density hK₀.le hd hLeft le_rfl (by linarith only [hh])
        _ = (2*K₀)*h := by ring
        _ ≤ K*h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
    · calc
        _ ≤ (freeMeasure D).real univ := measureReal_mono (subset_univ _)
        _ ≤ 1 := Moving.subprob (D:=D) le_rfl
        _ ≤ (4/J.a)*h := by
          calc
            _ = (4/J.a)*(J.a/4) := by field_simp [J.start.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hNear) (div_nonneg (by norm_num) J.start.le)
        _ ≤ K*h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hG₂ (z : Level) (_ : z < p) : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ (1:ℝ)^2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) _) (integrable_const 1) ?_).trans_eq ?_
    · exact .of_forall (fun ω => by simpa using pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D z ω) 4)
    · rw [integral_const,probReal_univ,smul_eq_mul,one_mul,one_pow]
  have hJ₀ : ∀ᵐ z ∂(freeMeasure D).restrict (earlierShell p 0 η), Thermal.residualVariance D z z ≤ 4 :=
    .of_forall fun z => by rw [Thermal.longitudinal_eq_native D]; exact Thermal.native_longitudinal_le_four D z
  have h := stemMean_integrable_majorant D hN' hρ' (freeMeasure D) (min p q) q p (min_le_left _ _) w j
    (k:=1) le_rfl hη hv hK.le hB₀ (zero_le_one : 0 ≤ (1:ℝ)) one_pos hCp
    (hMass 0 le_rfl η hη) (fun a ha => hMass η hη.le a (hη.trans_le ha.1)) hB₂ hG₂ hJ₀
  let H := (Path.law D)[Path.sidePair D q w j|Path.past D (min p q)]
  let Jp := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
  let R₀ := ∫ ω, Path.sidePair D q w j ω ∂Path.law D
  have he : Real.sqrt Jp * (K*η*Real.sqrt ((1:ℝ)*4+4*R₀) +
      (2*K)*Real.sqrt (4320*B₀*(1:ℝ)/(Z*v^2))) =
      Real.sqrt Jp/Real.sqrt Z * (K*Real.sqrt (4+4*R₀)+(2*K)*Real.sqrt (4320*B₀/v^2)) := by
    rw [one_mul,mul_one,show 4320*B₀/(Z*v^2) = (4320*B₀/v^2)/Z by ring,
      Real.sqrt_div (by positivity : 0 ≤ 4320*B₀/v^2)]
    unfold η
    ring
  apply stemBudget_of_majorant
  obtain ⟨C,hi,hC₀,hC,hCost⟩ := h
  simp only [Nat.sub_self,Nat.one_mul,pow_zero,div_one] at hCost
  exact ⟨C,hi,hC₀,hC,hCost.trans_eq he⟩

end
end SKSharp.Energy
