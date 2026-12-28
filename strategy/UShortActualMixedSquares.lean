module
public import UShortFixedEnergy
public import UShortProductScale
public import UShortSquarePartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale

set_option maxHeartbeats 1700000 in
theorem trial_fixed_mixed_budget {T : Type*} [MeasurableSpace T] {β top C Q : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        MomentTrial D →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} [IsFiniteMeasure χ] {x : T → ℝ} {q : T → Level} {w : ℝ},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            (∀ᵐ z ∂χ, q z ∈ pinCarrier D v) → χ.real univ ≤ 2*v →
            weightedMixedMoment D χ q (rankMark ζ w ∘ x) W 2 ≤
              sharpMixedPrice 8 (linkedHighCoefficient β top C 2048)*A^(1/200:ℝ)/M := by
  have hSmall : ∀ᶠ n : ℕ in atTop, ((8*2048:ℕ):ℝ) ≤ (root n)⁻¹ := by
    simpa only [pow_zero,mul_one] using
      (polylog_to_root (by norm_num : (1:ℝ) ≤ ((8*2048:ℕ):ℝ)) 0)
  filter_upwards [eventually_ge_atTop (2:ℕ),hSmall,
    trial_linked_high_energy_fixed (T:=T) hβ hC hQ hTop] with n hn hs hFixed
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro Δ F hΔ hEarly v hv hv₁ hD ν ζ hνI hζI hν hBand hζ χ hχI x q w hx hq hχ hqζ h₀ hw hLinked hCar hMass
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let M := clockMass D.N D.β D.ρ
  let t := rankMark ζ w ∘ x
  let c := linkedHighCoefficient β top C 2048
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hv₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _).trans_le hv
  have hW : 0 < W := by unfold W width; positivity
  have hM : 0 < M := Energy.clockMass_pos D hD.2.2.1
  have ht : Measurable t := (rankMark_measurable ζ w).comp hx
  have hHigh : weightedMixedMoment D χ q t W (2*2048) ≤ c*A^6/M :=
    hFixed ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ hEarly v hv hv₁ hD 2048 (by decide) hs
      hν hBand hζ hx hq hχ hqζ h₀ hw hLinked false true
  have hZero : weightedMixedMoment D χ q t W 0 ≤ 8/M := by
    refine (pair_innovation_mass D hD χ hq ht hv₀ hCar).trans ?_
    change (4/(M*v))*χ.real univ ≤ 8/M
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by
      field_simp [hM.ne',hv₀.ne']
      norm_num)
  have hc : 0 ≤ c := linkedHighCoefficient_nonneg β top C hC 2048
  exact weighted_mixed_sharp D χ hq ht hA hM hW (by norm_num) hc hZero hHigh

end
end SKSharp.UpperFlank
