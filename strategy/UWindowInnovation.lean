module
public import UWindowPrices
public import EnergyCollect

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

theorem band_collect_innovation {T : Type*} [MeasurableSpace T] {D : Trial}
    {C A v top Δ : ℝ} {a b : Level} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : CDFControls D top C Δ) (B : BandCell D top A v a b)
    (hA : 1 ≤ A) (hv : 0 < v) (hv₁ : v ≤ 1) (hab : a ≤ b) (n : ℕ)
    (hΔ : Δ ≤ cutoff C A v ((n:ℝ)+2))
    {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level} (hf : Measurable f) {L : ℝ}
    (hL : 0 ≤ L) (hDom : χ.map (fun z => (f z:ℝ)) ≤
      ENNReal.ofReal L • volume.restrict (Ioc (a:ℝ) (b:ℝ))) :
    MomentBound (law D) (n+2) (collect χ f (innovation D))
      (L*(clockMass D.N D.β D.ρ)⁻¹*
        Energy.globalEnergyPrice (cutoff C A v ((n:ℝ)+2)) v n) := by
  let M := clockMass D.N D.β D.ρ
  let k := (n:ℝ)+2
  let η := cutoff C A v k
  have hM := Energy.clockMass_pos D hρ
  have hk : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hη := cutoff_pos (zero_lt_one.trans_le F.constant) (zero_lt_one.trans_le hA) hv
    (zero_lt_one.trans_le hk)
  have hNear (x : Level) (_hx : x ∈ Icc a b) (y : Level) (hy : y ∈ Icc a b) (hxy : x ≤ y)
      (hDist : (y:ℝ)-x ≤ η) :
      (D.profile.val : Measure Level).real (Energy.nearSupport η x y) ≤ v/(20*k) := by
    have he : (y:ℝ)+A^(-(13/25:ℝ)) ≤ top :=
      (add_le_add_left (show (y:ℝ) ≤ b from hy.2) _).trans B.belowTop
    exact cutoff_near hxy F.constant hA hv hv₁ hk hDist hΔ he F.increment
  have h := (Energy.globalEnergy_moment D hN hρ hη hv a b hab B.floor n hNear).scale M⁻¹
  have he : (fun ω => M⁻¹*Energy.energyIntegral D a b ω) =
      (fun ω => ∫ x in (a:ℝ)..(b:ℝ),innovation D (Energy.realLevel x) ω) := by
    funext ω
    rw [Energy.energyIntegral_scale,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
  rw [abs_of_nonneg (inv_nonneg.mpr hM.le),he] at h
  exact (Energy.collectInnovation_moment D χ f hf a b hab hL hDom h).enlarge (by rw [mul_assoc])

theorem globalPrice_le {η v Z : ℝ} (hη : 0 < η) (hv : 0 < v) (hZ : 1 ≤ Z)
    (hη' : η⁻¹ ≤ Z) (hv' : v⁻¹ ≤ Z) (n : ℕ) (hn : (n:ℝ)+2 ≤ Z) :
    Energy.globalEnergyPrice η v n ≤ 17324*Z^9 := by
  let k := (n:ℝ)+2
  have hk : 0 ≤ k := by unfold k; positivity
  have hZ₀ := zero_le_one.trans hZ
  have hv₀ := inv_nonneg.mpr hv.le
  have hη₀ := inv_nonneg.mpr hη.le
  have hK : k/v ≤ Z^2 := by
    rw [div_eq_mul_inv,sq]
    exact mul_le_mul hn hv' hv₀ hZ₀
  have hT : k^2/(v^3*η) ≤ Z^6 := by
    have he : k^2/(v^3*η) = k^2*(v⁻¹)^3*η⁻¹ := by rw [div_eq_mul_inv,mul_inv,inv_pow]; ring
    rw [he]
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hk hn 2)
      (pow_le_pow_left₀ hv₀ hv' 3) (pow_nonneg hv₀ _) (pow_nonneg hZ₀ _))
      hη' hη₀ (by positivity)).trans_eq ?_
    ring
  have hCost : 6+16*k+8640*k^2/(v^3*η) ≤ 8662*Z^6 := by
    have hZ₁ : Z ≤ Z^6 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hZ (by decide : (1:ℕ) ≤ 6))
    have hZ₂ : 1 ≤ Z^6 := one_le_pow₀ hZ
    have hT' : 8640*k^2/(v^3*η) ≤ 8640*Z^6 := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 8640)
    linarith only [hn,hZ₁,hZ₂,hT']
  unfold Energy.globalEnergyPrice Energy.smallWindowEnergyPrice
  change (1/η+1)*(k/v*(6+16*k+8640*k^2/(v^3*η))) ≤ _
  rw [one_div]
  refine (mul_le_mul (show η⁻¹+1 ≤ 2*Z by linarith only [hη',hZ])
    (mul_le_mul hK hCost (by positivity) (pow_nonneg hZ₀ _)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem length_dom_Ioc {T : Type*} [MeasurableSpace T] {χ : Measure T} {f : T → Level}
    {a b : Level} {L : ℝ} (hf : Measurable f)
    (h : χ.map f ≤ ENNReal.ofReal L • levelLength) (hs : ∀ᵐ z ∂χ, f z ∈ Icc a b) :
    χ.map (fun z => (f z:ℝ)) ≤ ENNReal.ofReal L • volume.restrict (Ioc (a:ℝ) (b:ℝ)) := by
  have hh := Measure.map_mono h measurable_subtype_coe
  rw [Measure.map_map measurable_subtype_coe hf,Measure.map_smul _
    measurable_subtype_coe.aemeasurable,levelLength_map] at hh
  have hGlob := hh.trans (smul_le_smul_left _ Measure.restrict_le_self)
  let π := χ.map (fun z => (f z:ℝ))
  have hπ : ∀ᵐ x ∂π, x ∈ Icc (a:ℝ) (b:ℝ) :=
    (ae_map_iff (measurable_subtype_coe.comp hf).aemeasurable measurableSet_Icc).mpr hs
  have he : π {(a:ℝ)} = 0 := by
    have hz := hGlob {(a:ℝ)}
    rw [Measure.smul_apply,show volume {(a:ℝ)} = 0 from measure_singleton _,smul_zero] at hz
    exact nonpos_iff_eq_zero.mp hz
  have he' : ∀ᵐ x : ℝ ∂π, x ∉ ({(a:ℝ)} : Set ℝ) := by
    apply ae_iff.mpr
    simpa only [not_not,ofPred_mem_eq] using he
  have hIoc : ∀ᵐ x ∂π, x ∈ Ioc (a:ℝ) (b:ℝ) := by
    filter_upwards [hπ,he'] with x hx he
    exact ⟨lt_of_le_of_ne hx.1 (fun e => he (mem_singleton_iff.mpr e.symm)),hx.2⟩
  change π ≤ ENNReal.ofReal L • volume at hGlob
  have hD := Measure.restrict_mono (Subset.rfl : Ioc (a:ℝ) (b:ℝ) ⊆ Ioc (a:ℝ) (b:ℝ)) hGlob
  rwa [Measure.restrict_eq_self_of_ae_mem hIoc,Measure.restrict_smul] at hD

end
end SKSharp.UpperFlank
