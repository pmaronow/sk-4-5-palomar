module
public import UWindowBudgetEnvelope
public import UWindowListDensity
public import UWindowLocal
public import EnergyThermalUpperChainAt

@[expose] public section

open MeasureTheory Set SKUpper Filter QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

set_option maxHeartbeats 2600000 in
theorem trial_list_budget_at {T : Type*} [MeasurableSpace T] {β S D₀ E₀ top C Q : ℝ}
    (hβ : 1 < β) (hTop : top ∈ Ioo (0:ℝ) 1) (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hS : 1 ≤ S) (hD₀ : 0 ≤ D₀) (B p J : ℕ) :
    ∃ P : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        ∀ j d : ℕ, j+1 ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
        Even (j+1) →
        ∀ {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level} {a b : Level} {U : ℝ},
          Measurable f → χ.real univ ≤ 1 → 0 ≤ U → U ≤ S*(ell n)^p → a ≤ b →
          BandCell D top A v a b → χ.map f ≤ ENNReal.ofReal U • fineMeasure O D v →
          (∀ᵐ z ∂χ, f z ∈ Icc a b) →
          (∀ᵐ z ∂χ, ∃ (ζ : Measure Level) (a' b' : Level),
            ζ ≤ fineMeasure O D v ∧ (∀ᵐ y ∂ζ, y ∈ Icc a' b') ∧
            (b':ℝ)-a' ≤ W ∧ BandCell D top A v a' b' ∧
            2*(W/flankFactor A v) < ζ.real univ ∧ f z ∈ trimmedCore ζ (W/flankFactor A v)) →
          ∃ e : Budget, e.Valid D χ f ∧ e.h = Real.sqrt (radius n) ∧ e.w = W ∧
            e.j = j ∧ e.R = (momentConstant top C*((j:ℝ)+1)^7)^(j+1) ∧
            Moving.primary e (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
            Moving.secondary e (threshold n) ≤ (radius n)^(E₀*((d:ℝ)+1)) := by
  have hChains := trial_chain_windows_at hβ hTop hC hQ B
  let H := momentConstant top C
  have hH := momentConstant_pos top C
  let Z₀ := listEnvelope C S
  let p₀ := listExponent B p
  let C₀ := 17324*Z₀^10
  have hZ₀ := listEnvelope_ge_one hC hS
  have hC₀Z : Z₀ ≤ C₀ := by
    exact ((by simpa only [pow_one] using
      (pow_le_pow_right₀ hZ₀ (by decide : (1:ℕ) ≤ 10))) : Z₀ ≤ Z₀^10).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hZ₀) _) (by norm_num))
  have hC₀ := hZ₀.trans hC₀Z
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨P,hBudget⟩ := budget_of_local_moments (T:=T) (A:=E₀) hH hD₀ hC₀
    (sq_pos_of_pos hβ₀) J (10*p₀)
  refine ⟨P,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hChains,hBudget,list_order_eventually,
    trial_window_scales hC hQ hTop B] with n hn hnChain hnBudget hnOrder hnScales
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro Δ F hΔ hA' v hv hv₁ j d hj hd hEven χ hχ f a b U hf hMass hU hU' hab hBand hDom hSupp hAdmit
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let K := fineDensity A v
  let L := U*K
  let o := 2*order n
  let k : ℝ := (o:ℝ)+2
  let η := cutoff C A v k
  let M := clockMass D.N D.β D.ρ
  let Z := Z₀*(ell n)^p₀
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hAD : D.ρ/hardStart n = A := congrArg (fun t => t/hardStart n) hO.2.2.1
  have hk : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) o]
  have hη := cutoff_pos (zero_lt_one.trans_le hC) hA₀ hv₀ (zero_lt_one.trans_le hk)
  have hĶ : 0 < K := by unfold K fineDensity; positivity
  have hL₀ : 0 ≤ L := mul_nonneg hU hĶ.le
  have hF₀ : 0 < flankFactor A v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  obtain ⟨hW,_,hHead,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ hA' v hv hv₁
  obtain ⟨_,_,hRank,hEarly,_,_,_⟩ := hnScales A v hA hA' hv hv₁
  have hD := fineMeasure_density (D:=D) hn hO hρ hEarly hv hRank hPen
  obtain ⟨hDomF,hDomL,hMarginal⟩ := list_marginal hf hMass hU hĶ.le hD hDom hSupp
  have hM : β^2/(radius n)^3 ≤ M := by
    dsimp [M]
    rw [physical_clockMass hn₀ hN,hβD,hAD]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hA) (pow_nonneg hr.le _)
  have hM' : M⁻¹ ≤ (radius n)^3 := by
    have hu : 1/(radius n)^3 ≤ M :=
      (div_le_div_of_nonneg_right (one_le_pow₀ hβ.le) (pow_nonneg hr.le _)).trans hM
    exact (inv_anti₀ (one_div_pos.mpr (pow_pos hr _)) hu).trans_eq (by rw [one_div,inv_inv])
  have hLocal : ∀ᵐ z ∂χ, ∀ s : ℕ, 2 ≤ s →
      MomentBound (law D) s (fun ω => Y D (f z) ω/W) (H*(s:ℝ)^7) ∧
        replicaMoment D (f z) W s ≤ (H*(s:ℝ)^7)^s := by
    filter_upwards [hAdmit] with z hz
    obtain ⟨ζ,a',b',hζ,hs,hLen,hBand',hTrim,hCore⟩ := hz
    have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
    have : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ (hζ.trans (fineMeasure_free O D v))
    obtain ⟨d',hc,hClock,hPrice⟩ := hChain hζ hs hLen hBand' hTrim
    exact hc.normalized_moments hn₀ hW hĶ hF₀ hClock hPrice hCore
  have hHead' : ∀ᵐ z ∂χ, (f z:ℝ)+Real.sqrt (radius n) ≤ 1 := by
    filter_upwards [hSupp] with z hz
    have hQ' := hBand.belowTop
    have hB : (f z:ℝ) ≤ b := hz.2
    have hPositive : 0 ≤ A^(-(13/25:ℝ)) := Real.rpow_nonneg hA₀.le _
    linarith only [hHead,hB,hQ',hPositive]
  have hCDF : ∀ᵐ z ∂χ, v ≤ cdf D (f z) :=
    hSupp.mono fun _ hz => hBand.floor.trans (Paper.parisiCDF_monotone _ hz.1)
  obtain ⟨hZ,hZK,hZU,hZL,hZV,hZη⟩ := listEnvelope_bounds hn₀ hC hS hA hA' hv hv₁ hU hU'
  let E := L*M⁻¹*Energy.globalEnergyPrice η v o
  have hI : MomentBound (law D) (2*order n+2) (collect χ f (innovation D)) E :=
    band_collect_innovation (hN.symm ▸ hn) hPen.1 F hBand hA hv₀ hv₁ hab o
      (hCut k hk hnOrder).2 hf hL₀ hDomL
  have hEnergy : E ≤ C₀*(ell n)^(10*p₀)*(radius n)^3 := by
    have hGlobal := globalPrice_le hη hv₀ hZ hZη hZV o hZK
    calc
      E ≤ Z*(radius n)^3*(17324*Z^9) := by
        unfold E
        exact mul_le_mul (mul_le_mul hZL hM' (inv_nonneg.mpr (Energy.clockMass_pos D hPen.1).le)
          (zero_le_one.trans hZ)) hGlobal (by
          unfold Energy.globalEnergyPrice Energy.smallWindowEnergyPrice
          positivity) (by positivity)
      _ = C₀*(ell n)^(10*p₀)*(radius n)^3 := by
        unfold C₀ Z
        rw [Nat.mul_comm 10 p₀,pow_mul]
        ring
  have hℓ := ell_ge_one hn₀
  have hBig : Z ≤ C₀*(ell n)^(10*p₀) := mul_le_mul hC₀Z
    (pow_le_pow_right₀ hℓ (by omega)) (pow_nonneg (zero_le_one.trans hℓ) _)
    (zero_le_one.trans hC₀)
  exact hnBudget j d hj hd (hN.symm ▸ hn) hPen.1 hf hW hv₀ hU hM hHead' hCDF hEven
    hMarginal hDomF (hZL.trans hBig) (hZV.trans hBig) (hZU.trans hBig) hEnergy hI hLocal

end
end SKSharp.UpperFlank
