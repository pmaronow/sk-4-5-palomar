module
public import ULongWindowEventual
public import UWindowPrepared

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

set_option maxHeartbeats 1700000 in
theorem long_trial_chain_windows {β top C Q : ℝ} (hβ : 1 < β)
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        radius n ≤ W ∧ W ≤ 1 ∧ Real.sqrt (radius n) ≤ 1-top ∧
        (∀ k : ℝ, 1 ≤ k → k ≤ (root n)⁻¹ →
          W ≤ longWindowCutoff C A v k ∧ Δ ≤ longWindowCutoff C A v k) ∧
        ∀ {ζ : Measure Level} [IsFiniteMeasure ζ] {a b : Level},
          ζ ≤ fineMeasure O D v → (∀ᵐ z ∂ζ, z ∈ Icc a b) →
          (b:ℝ)-a ≤ W → BandCell D top A v a b → 2*(W/flankFactor A v) < ζ.real univ →
          ∃ d : Flank.Chain D W 4,
            ChainCell d ζ a b (W/flankFactor A v) (fineDensity A v) ∧
            (∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2) ∧
            ∀ o : ℕ, (o:ℝ)+2 ≤ (root n)⁻¹ →
              d.Prices o ((1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),long_trial_window_scales hC hQ hTop] with n hn hnS
  intro ρ hρ _hρ' O hO _hOrd μ hPen
  dsimp only
  intro Δ F hΔ hA' v hv hv₁
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let H := flankFactor A v
  let K := fineDensity A v
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hH : 0 < H := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  have hK : 0 < K := by
    unfold K fineDensity
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA₀ _)) (Real.sqrt_pos.mpr hv₀)
  obtain ⟨hW,hW₁,hR,hTopΔ,hHead,hCut⟩ := hnS A v hA hA' hv hv₁
  have hCut' (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ (root n)⁻¹) :
      W ≤ longWindowCutoff C A v k ∧ Δ ≤ longWindowCutoff C A v k :=
    ⟨(hCut k hk hk').1,hΔ.trans (hCut k hk hk').2⟩
  refine ⟨hW,hW₁,hHead,hCut',?_⟩
  intro ζ hζFin a b hζ hSupport hLen hBand hMass
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hAD : D.ρ/hardStart n = A := congrArg (fun x => x/hardStart n) hO.2.2.1
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hEarly' : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)) := by
    simpa only [hO.1,hO.2.2.1] using hA'
  have hRankCut : rankCut (O.ρ/hardStart O.N) ≤ v := by
    simpa only [hO.1,hO.2.2.1,rankCut,A] using hv
  have hRankWidth : rankWidth (radius O.N) (O.ρ/hardStart O.N) ≤ v := by
    simpa only [hO.1,hO.2.2.1] using hR
  have hζD : ζ ≤ ENNReal.ofReal K • levelLength := hζ.trans (by
    simpa only [hO.1,hO.2.2.1,K,fineMeasure,fineDensity,A] using
      fineLineDensity_all O D (hO.1.symm ▸ hn) hρO hEarly' hRankCut hRankWidth hPen)
  have hζF : ζ ≤ freeMeasure D := hζ.trans (fineMeasure_free O D v)
  have hm : 0 < W/H := div_pos (hr.trans_le hW) hH
  have hM : 0 < ζ.real univ := by linarith only [hMass,hm]
  obtain ⟨d,hd⟩ := trimmed_chain (hN.symm ▸ hn) (hβD.symm ▸ hβ) hPen.1 (hr.trans_le hW)
    hLen (cell_mean_oscillation hPen hM hζF hSupport hLen) hK hζF hζD hSupport hm hMass
  have hMV := clock_width_cube hn₀ hN (hAD.symm ▸ hA₀)
  rw [hAD,hβD] at hMV
  have hV : A^(367/100:ℝ) ≤ clockMass D.N D.β D.ρ*W^3 := by
    change _ ≤ clockMass D.N D.β D.ρ*(width (radius n) A)^3
    rw [hβD,hMV]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hA₀.le _) (one_le_pow₀ hβ.le)
  have hPrice : 2*K*H*(1/8:ℝ) ≤ clockMass D.N D.β D.ρ*W^3*v^2 := by
    have he := (scale_products hA hv hv₁).2.trans (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ) ≤ 4))
    have hh : K*H ≤ (4*(clockMass D.N D.β D.ρ*W^3))*v^2 :=
      (div_le_iff₀ (sq_pos_of_pos hv₀)).mp he
    linarith only [hh]
  refine ⟨d,hd,hd.clock_gap hK hH hv₀ hBand.floor hPrice,?_⟩
  intro o ho
  have hk : 1 ≤ (o:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) o]
  obtain ⟨hWcut,hΔcut⟩ := hCut' _ hk ho
  exact (hd.long_upper_prices F hBand hA hv hv₁ hW₁ hV o hWcut hΔcut (hΔ.trans hTopΔ)).1

end
end SKSharp.UpperFlank
