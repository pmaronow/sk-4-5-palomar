module
public import EnergyTailClock
public import ShortThermalAbsorption
public import ShortThermalScalarGap
public import ShortThermalCoefficients
public import ShortThermalResponseData

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem thermalSpeed_bounds {β : ℝ} (D : Trial) (hDβ : D.β = β)
    (hN : 2 ≤ D.N) (hρ : D.ρ ≤ 1/2) : β^2/4 ≤ incidentVariance D ∧
      scalarSpeed D ∈ Icc (β^2/4) (β^2) ∧ incidentVariance D ≤ scalarSpeed D := by
  let n : ℝ := D.N
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hN' : (2:ℝ) ≤ n := by
    change (2:ℝ) ≤ (D.N:ℝ)
    exact_mod_cast hN
  have hFrac : 1/2 ≤ (n-1)/n := (le_div_iff₀ hn).mpr (by linarith)
  have hFrac' : (n-1)/n ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have hOld : 1/2 ≤ oldTime D := by unfold oldTime; linarith only [hρ]
  have hOld₀ : 0 ≤ oldTime D := (by norm_num : 0 ≤ (1/2:ℝ)).trans hOld
  have hα : incidentVariance D = β^2*oldTime D*((n-1)/n) := by unfold incidentVariance n; rw [hDβ]; ring
  have hα₀ : β^2/4 ≤ incidentVariance D := by
    rw [hα]
    have hh := mul_le_mul hOld hFrac (by norm_num : 0 ≤ (1/2:ℝ)) hOld₀
    calc
      _ = β^2*((1/2:ℝ)*(1/2:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  have hd : scalarSpeed D = β^2*D.ρ+incidentVariance D := by unfold scalarSpeed fieldSpeed; rw [hDβ]
  have hαd : incidentVariance D ≤ scalarSpeed D := by
    rw [hd]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hα' : incidentVariance D ≤ β^2*oldTime D := by
    rw [hα]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hOld₀) hFrac'
  refine ⟨hα₀,⟨hα₀.trans hαd,?_⟩,hαd⟩
  rw [hd]
  exact (add_le_add le_rfl hα').trans_eq (by unfold oldTime; ring)

theorem thermalCutoff_gap_of_multiplier {β κ c : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Trial, D.β = β → 2 ≤ D.N → D.ρ ≤ 1/2 →
    ∀ v : ℝ, 0 < v → ∀ p : Level, v ≤ (p:ℝ) → κ*(p:ℝ) ≤ cdf D p →
    c*(p:ℝ) ≤ (varianceMap D p:ℝ) → imageMultiplier D (varianceMap D p) ≤ 1+δ*v^2 →
    δ*(p:ℝ)^2 ≤ 1-incidentVariance D * Thermal.scalarDiagonalCoefficient
      (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D p) (cdf D p) := by
  have hb : 0 < β^2/4 := by positivity
  obtain ⟨δ,hδ,hGap⟩ := Thermal.scalarDiagonal_gap (d₁:=β^2) hb hb hκ hc
  refine ⟨δ,hδ,?_⟩
  intro D hD hN hρ v hv p hp hpC hpφ hk
  obtain ⟨hα,hd,hαd⟩ := thermalSpeed_bounds D hD hN hρ
  have hd₀ := hb.trans_le hd.1
  have hα₀ := hb.trans_le hα
  have hR : incidentVariance D/scalarSpeed D ≤ 1 := (div_le_one hd₀).mpr hαd
  have hKD : incidentVariance D/(Real.sqrt (scalarSpeed D))^2 * FRSB.GammaPrime (Real.sqrt (scalarSpeed D))
      (imageProfile D) (varianceMap D p) ≤ 1+δ*(p:ℝ)^2 := by
    rw [Real.sq_sqrt hd₀.le,← HexagonPaper.scalarVarianceK_eq_GammaPrime _ hd₀]
    calc
      _ ≤ (incidentVariance D/scalarSpeed D)*(1+δ*v^2) :=
        mul_le_mul_of_nonneg_left hk (div_nonneg hα₀.le hd₀.le)
      _ ≤ 1+δ*v^2 := mul_le_of_le_one_left (by positivity) hR
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hp 2) hδ.le)
  have hds : (Real.sqrt (scalarSpeed D))^2 ∈ Icc (β^2/4) (β^2) := by rwa [Real.sq_sqrt hd₀.le]
  exact hGap _ hds (imageProfile D) (incidentVariance D) (cdf D p) p (varianceMap D p)
    p.property.1 (varianceMap D p).property hα hpC hpφ hKD

theorem thermalClock_upper (D : Trial) (h : VarianceClockGeometry D) (p : Level) :
    (varianceMap D p:ℝ) ≤ 4*(p:ℝ) := by
  obtain ⟨_,_,_,_,_,hz,_,hLip,_,_,_,_⟩ := h
  have h0 : ((0:Level):ℝ) = 0 := rfl
  by_cases he : p = 0
  · subst p
    simp only [hz,h0,mul_zero,le_rfl]
  · have hp : (0:Level) < p := lt_of_le_of_ne p.property.1 (Ne.symm he)
    have hs := (hLip 0 p hp).2
    rw [hz] at hs
    simpa only [h0,sub_zero] using hs

theorem thermalClock_lower_of_contact (D : Trial) (h : VarianceClockGeometry D)
    {p : Level} (hp : p ∈ freeSupport D) {v : ℝ} (hv : v ≤ (p:ℝ))
    (hContact : |expectedSelfOverlap D p-(p:ℝ)| ≤ v/2) :
    (p:ℝ)/2 ≤ (varianceMap D p:ℝ) := by
  obtain ⟨hDom,hα,hd,_,_,_,_,_,_,_,hAnch,_⟩ := h
  have hf : 0 ≤ fieldSpeed D.β D.ρ := by unfold fieldSpeed; positivity [D.timeRange.1]
  have hRatio : incidentVariance D/scalarSpeed D ≤ 1 := (div_le_one hd).mpr (by
    unfold scalarSpeed
    exact le_add_of_nonneg_left hf)
  have hs := (hAnch p hp).2.2
  have hB : |(varianceMap D p:ℝ)-(p:ℝ)| ≤ v/2 := by
    rw [hs,abs_mul,abs_of_nonneg (div_nonneg hα.le hd.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hRatio).trans hContact
  linarith only [(abs_le.mp hB).1,hv]

theorem cutoffMassBound_of_CDF (D : Trial) {v Δ C : ℝ} (hC : 0 ≤ C) (hΔ : Δ ≤ v)
    (h : ∀ x ∈ Icc v (1:ℝ), cdf D x ≤ C*(x+Δ)) :
    Thermal.CutoffMassBound (freeMeasure D) v (2*C) := by
  have hFull : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure D.profile.val D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ D.profile.property]
    exact Measure.le_add_left le_rfl
  intro x hx
  have hD : x+Δ ≤ 2*x := by linarith only [hΔ.trans hx.1]
  calc
    _ ≤ cdf D x := ENNReal.toReal_mono (measure_ne_top _ _) (hFull _)
    _ ≤ C*(x+Δ) := h x hx
    _ ≤ (2*C)*x := (mul_le_mul_of_nonneg_left hD hC).trans_eq (by ring)

theorem thermalCutoff_of_rootWidth (D : Trial) {Δ C v : ℝ} (hC : 1 ≤ C) (hv : 0 < v)
    (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ v/(4*C^2)) (hRoot : RootWidthComparison D Δ C)
    (hTransport : VarianceClockMassTransport D) :
    Thermal.CutoffMassBound (freeMeasure D) v (2*C) ∧
      (∀ x ∈ Icc (v/2) 1, (1/(2*C))*x ≤ cdf D x) ∧
      ∀ p : Level, v ≤ (p:ℝ) → (1/(2*C^2))*(p:ℝ) ≤ (varianceMap D p:ℝ) := by
  have hC₀ := zero_lt_one.trans_le hC
  have hC₂ : 1 ≤ C^2 := one_le_pow₀ hC
  have hΔ' : 4*C^2*Δ ≤ v := by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 4*C^2)).mp hΔ
  have hCD : C*Δ ≤ C^2*Δ := mul_le_mul_of_nonneg_right
    (by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hC hC₀.le) hΔ₀
  have hDD : Δ ≤ v := by nlinarith only [hΔ',mul_nonneg (sub_nonneg.mpr hC₂) hΔ₀,hΔ₀]
  refine ⟨cutoffMassBound_of_CDF D hC₀.le hDD (fun x hx => (hRoot.1 x ⟨hv.le.trans hx.1,hx.2⟩).1),?_,?_⟩
  · intro x hx
    have hx₀ : 0 ≤ x := (half_pos hv).le.trans hx.1
    have hB := (hRoot.1 x ⟨hx₀,hx.2⟩).2
    have hz : x/(2*C) ≤ cdf D x := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by
      nlinarith only [hB,hΔ',hCD,hx.1])
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hz
  · intro p hp
    have hB := (hRoot.1 p p.property).2
    have hP := (hRoot.2.1 (varianceMap D p) (varianceMap D p).property).1
    rw [hTransport.1 p |>.1] at hP
    have hQ : C*cdf D p ≤ C*(C*((varianceMap D p:ℝ)+Δ)) := mul_le_mul_of_nonneg_left hP hC₀.le
    have hz : (p:ℝ)/(2*C^2) ≤ (varianceMap D p:ℝ) := (div_le_iff₀ (by positivity : 0 < 2*C^2)).mpr (by
      nlinarith only [hB,hQ,hΔ',hCD,hp])
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hz

end
end SKSharp.Energy
