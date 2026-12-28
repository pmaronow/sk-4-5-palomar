module
public import UWindowEventual
public import UFineDensity

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup Filter
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

def fineMeasure (O D : Trial) (v : ℝ) : Measure Level :=
  rankImage D (⋃ j : ℕ, fineLineRanks O v j)

theorem fineMeasure_free (O D : Trial) (v : ℝ) : fineMeasure O D v ≤ freeMeasure D := by
  unfold fineMeasure rankImage
  exact (Measure.map_mono (Measure.restrict_le_self : (freeRanks D.s).restrict _ ≤ freeRanks D.s)
    (parisiFreeQuantile_measurable D.profile.val D.s)).trans (by
      unfold freeRanks
      exact (parisiFreeQuantile_printed_open_map D.profile.val D.s).le)

theorem cell_mean_oscillation {O D : Trial} (hp : Penalized D (trialCenter O))
    {ζ : Measure Level} [IsFiniteMeasure ζ] {a b : Level} {W : ℝ}
    (hM : 0 < ζ.real univ) (hζ : ζ ≤ freeMeasure D)
    (hS : ∀ᵐ z ∂ζ, z ∈ Icc a b) (hW : (b:ℝ)-a ≤ W) :
    expectedSelfOverlap D b-expectedSelfOverlap D a ≤ 4*W := by
  have hz₀ : ζ ≠ 0 := by intro h; simp [h,measureReal_def] at hM
  obtain ⟨z,hz⟩ := Measure.nonempty_support hz₀
  have hzc := Measure.support_subset_of_isClosed isClosed_Icc hS hz
  have hzf : z ∈ freeSupport D := Measure.support_mono hζ hz
  have hlip := (native.slope.1 D (trialCenter O) hp).2 z hzf
  have hA : (a:ℝ) ≤ z := hzc.1
  have hB : (z:ℝ) ≤ b := hzc.2
  have h₁ := hlip a
  have h₂ := hlip b
  rw [abs_of_nonpos (sub_nonpos.mpr hA)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hB)] at h₂
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,hW]

set_option maxHeartbeats 1700000 in
theorem trial_chain_windows {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ top C Cw Q : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 1 ≤ Cw ∧ 1 ≤ Q ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        radius n ≤ W ∧ W ≤ 1 ∧ Real.sqrt (radius n) ≤ 1-top ∧
        CDFControls D top C (Cw*pressureWidth D) ∧
        (∀ k : ℝ, 1 ≤ k → k ≤ ((root n)⁻¹)^16 →
          W ≤ cutoff C A v k ∧ Cw*pressureWidth D ≤ cutoff C A v k) ∧
        ∀ {ζ : Measure Level} [IsFiniteMeasure ζ] {a b : Level},
          ζ ≤ fineMeasure O D v → (∀ᵐ z ∂ζ, z ∈ Icc a b) →
          (b:ℝ)-a ≤ W → BandCell D top A v a b → 2*(W/flankFactor A v) < ζ.real univ →
          ∃ d : Flank.Chain D W 4,
            ChainCell d ζ a b (W/flankFactor A v) (fineDensity A v) ∧
            (∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2) ∧
            ∀ o : ℕ, (o:ℝ)+2 ≤ ((root n)⁻¹)^16 →
              d.Prices o ((1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7) := by
  obtain ⟨top,C,Cw,Q,hTop,hC,hCw,hQ,hControl⟩ := trial_controls hβ
  have hs := trial_window_scales hC hQ hTop B
  refine ⟨top,C,Cw,Q,hTop,hC,hCw,hQ,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hControl,hs] with n hn hnC hnS
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hA' v hv hv₁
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
  obtain ⟨hW,hW₁,hR,hEarly,hTopΔ,hHead,hCut⟩ := hnS A v hA hA' hv hv₁
  obtain ⟨F,hΔ⟩ := hnC ρ hρ hρ' O hO hOrd μ hPen
  have hCut' (k : ℝ) (hk : 1 ≤ k) (hk' : k ≤ ((root n)⁻¹)^16) :
      W ≤ cutoff C A v k ∧ Cw*pressureWidth D ≤ cutoff C A v k :=
    ⟨(hCut k hk hk').1,hΔ.trans (hCut k hk hk').2⟩
  refine ⟨hW,hW₁,hHead,F,hCut',?_⟩
  intro ζ hζFin a b hζ hSupport hLen hBand hMass
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hAD : D.ρ/hardStart n = A := congrArg (fun x => x/hardStart n) hO.2.2.1
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hEarly' : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)) := by
    simpa only [hO.1,hO.2.2.1] using hEarly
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
  exact (hd.upper_prices F hBand hA hv hv₁ hW₁ hV o hWcut hΔcut (hΔ.trans hTopΔ)).1

end
end SKSharp.UpperFlank
