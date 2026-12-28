module
public import UShortFixedEnergy
public import UShortRankFamilyEnergy
public import UShortNormalizedSlots
public import UShortNormalizedScale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale

set_option maxHeartbeats 2300000 in
theorem trial_rank_history_square {T : Type*} [MeasurableSpace T] {β top C Q : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let H := rankWidth (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        MomentTrial D → ∀ {J : Type*} [Fintype J] [DecidableEq J],
        let m := Fintype.card J
        1 ≤ m → ((8*m:ℕ):ℝ) ≤ (root n)⁻¹ →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} [IsFiniteMeasure χ] {x : T → ℝ} {q : T → Level},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            ∀ u : J → Option ℝ, (∀ j, rankHistoryActive ζ x χ (u j)) →
              let q₀ (j : J) := rankHistoryMark ζ x q (u j)
              (∀ j, ∀ᵐ z ∂χ, q₀ j z ∈ pinCarrier D v) → χ.real univ ≤ 2*v →
              ∀ {I : Type*} [Fintype I], ∀ η : I → Measure T,
              (∀ i, IsFiniteMeasure (η i)) → (∑ i,η i) ≤ χ →
              ∀ flags : J → Bool, ∀ w : I → T → ℝ, (∀ i, Measurable (w i)) → (∀ i z, |w i z| ≤ 1) →
                (∑ i,variance (fun p =>
                  ∫ z,markedProductTest D q₀ (w i) (fun j => normalizedSlot H W (flags j))
                    (rawPlanted D) (z,p) ∂η i) (physicalLaw D)) ≤
                  (2:ℝ)^(K*(m+1)^2)*A^8/(M*W^2) := by
  obtain ⟨K,hK⟩ := linkedHighCoefficient_exp β top C hC
  refine ⟨K+6,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    trial_linked_high_energy_fixed (T:=T) hβ hC hQ hTop] with n hn hFixed
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro Δ F hΔ hEarly v hv hv₁ hD J hJF hJE hm hs ν ζ hνI hζI hν hBand hζ χ hχI
    x q hx hq hχ hqζ h₀ hLinked u hActive hCar hMass I hI η hηI hη flags w hw hWgt
  let _ : ∀ i, IsFiniteMeasure (η i) := hηI
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let H := rankWidth (radius n) A
  let M := clockMass D.N D.β D.ρ
  let m := Fintype.card J
  let c := linkedHighCoefficient β top C m
  let q₀ (j : J) := rankHistoryMark ζ x q (u j)
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hv₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _).trans_le hv
  have hW : 0 < W := by unfold W width; positivity
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hHW : H ≤ W := by
    unfold H W rankWidth width
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  have hM : 0 < M := Energy.clockMass_pos D hD.2.2.1
  have hmQ (j : J) : Measurable (q₀ j) := by
    rcases hEq : u j with _ | l
    · simpa only [q₀,hEq,rankHistoryMark] using hq
    · simpa only [q₀,hEq,rankHistoryMark] using (rankMark_measurable ζ l).comp hx
  have hQfree (j : J) : χ.map (q₀ j) ≤ freeMeasure D :=
    (rankHistory_marginal hx hχ hqζ (hActive j)).trans
      (hζ.trans (Measure.restrict_le_self.trans (hν.trans (fineMeasure_free O D v))))
  have hEach (j k : J) : weightedMixedMoment D χ (q₀ j) (q₀ k) W (2*m) ≤ c*A^6/M :=
    rank_family_high_of_linked D χ hx hq hχ hqζ h₀ m hLinked
      (hFixed ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ hEarly v hv hv₁ hD m hm hs hν hBand hζ)
      (hActive j) (hActive k)
  have hZero (j : J) : weightedMixedMoment D χ (q₀ j) (q₀ j) W 0 ≤ 8/M := by
    refine (pair_innovation_mass D hD χ (hmQ j) (hmQ j) hv₀ (hCar j)).trans ?_
    change (4/(M*v))*χ.real univ ≤ 8/M
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by
      field_simp [hM.ne',hv₀.ne']
      norm_num)
  have hc₀ : 0 ≤ c := linkedHighCoefficient_nonneg β top C hC m
  have hBudget := normalizedProductBudget_scale D χ q₀ hA hM (by norm_num : (0:ℝ) ≤ 8) hZero hEach
  have hVar := normalized_product_partition_variance D hD χ η hη q₀ hmQ hQfree
    (fun j => normalizedSlot_lipschitz hH hW (flags j)) (fun j => normalizedSlot_range hH hW (flags j))
    hW (fun j => normalizedSlot_rate hH hHW (flags j)) (fun j x hx => normalizedSlot_factor hH hW (flags j) hx)
    hw hWgt
  exact hVar.trans ((mul_le_mul_of_nonneg_left hBudget (by positivity)).trans
    (normalized_history_scale hr hA hM hc₀ (hK m)))

end
end SKSharp.UpperFlank
