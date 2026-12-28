module
public import UShortEnergyAggregate
public import UShortLocalEnergy
public import ULinkedRankCover

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

theorem measure_le_cover_restrictions {T I : Type*} [MeasurableSpace T] [Fintype I]
    (χ : Measure T) {S : I → Set T}
    (hCover : ∀ᵐ z ∂χ, ∃ i, z ∈ S i) : χ ≤ ∑ i, χ.restrict (S i) := by
  classical
  have hAe : ∀ᵐ z ∂χ, z ∈ ⋃ i,S i := hCover.mono fun z hz => mem_iUnion.mpr hz
  have hEq := Measure.restrict_eq_self_of_ae_mem hAe
  apply Measure.le_iff.mpr
  intro U hU
  have hh : χ U = χ (U ∩ ⋃ i,S i) := by
    rw [← Measure.restrict_apply hU,hEq]
  rw [hh,inter_iUnion,← Measure.sum_fintype,Measure.sum_apply _ hU]
  simpa only [Measure.restrict_apply hU] using measure_iUnion_le (μ:=χ) (fun i => U∩S i)

private theorem fine_scale_bounds {A v : ℝ} (hA : 1 ≤ A) (hv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1) :
    1 ≤ flankFactor A v ∧ 1 ≤ fineDensity A v ∧ fineDensity A v ≤ 4*A^2 := by
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hF : 1 ≤ flankFactor A v := by
    unfold flankFactor
    have h := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hA₀.le (51/50:ℝ))
    rw [← Real.rpow_add hA₀] at h
    exact (Real.one_le_rpow hA (by norm_num)).trans h
  have hS : v ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by nlinarith only [hv₀.le,hv₁,mul_nonneg hv₀.le (sub_nonneg.mpr hv₁)])
  have hK₀ : 4*flankFactor A v ≤ fineDensity A v := by
    unfold flankFactor fineDensity
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 4*A^(51/50:ℝ))
  have hK : 1 ≤ fineDensity A v :=
    (show (1:ℝ) ≤ 4*flankFactor A v by linarith only [hF]).trans hK₀
  have hK' : fineDensity A v ≤ 4*A^2 := by
    unfold fineDensity
    have hS₁ : Real.sqrt v ≤ 1 := (Real.sqrt_le_sqrt hv₁).trans_eq Real.sqrt_one
    have hE : A^(51/50:ℝ) ≤ A^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    exact ((mul_le_of_le_one_right (by positivity) hS₁).trans (mul_le_mul_of_nonneg_left hE (by norm_num)))
  exact ⟨hF,hK,hK'⟩

def linkedEnergyCoefficient (β top C : ℝ) : ℝ :=
  let Q := (1024*energyConstant (tailConstant top C))*(2:ℝ)^7
  let L := rawEnvelopeCoefficient top C*((4*2048:ℕ):ℝ)^7
  8*(1+6*C)*(localEnergyCoefficient Q*L^(2*2048)*β^2)

private theorem linkedEnvelope_nonneg (top C : ℝ) : 0 ≤ rawEnvelopeCoefficient top C := by
  unfold rawEnvelopeCoefficient
  positivity [momentConstant_pos top C,energyConstant_pos (tailConstant top C)]

private theorem linkedLocalCost_nonneg {Q : ℝ} (hQ : 0 ≤ Q) : 0 ≤ localEnergyCoefficient Q := by
  unfold localEnergyCoefficient Flank.Chain.factor
  positivity

set_option maxHeartbeats 2300000 in
theorem trial_linked_mixed_energy {T : Type*} [MeasurableSpace T] {β : ℝ} (hβ : 1 < β) (B : ℕ) :
    ∃ top C L : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 0 ≤ L ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let M := clockMass D.N D.β D.ρ
      A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        MomentTrial D → ((4*2048:ℕ):ℝ) ≤ ((root n)⁻¹)^16 →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} [IsFiniteMeasure χ] {x : T → ℝ} {q : T → Level} {w : ℝ},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            (∀ᵐ z ∂χ, q z ∈ pinCarrier D v) → χ.real univ ≤ 2*v →
            weightedMixedMoment D χ q (rankMark ζ w ∘ x) W 2 ≤ L*A^(1/200:ℝ)/M := by
  obtain ⟨top,C,Cw,Q,hTop,hC,_hCw,hQ,hChains⟩ := trial_chain_windows hβ B
  let price := linkedEnergyCoefficient β top C
  have hPrice₀ : 0 ≤ price := by
    unfold price linkedEnergyCoefficient
    positivity [hC,linkedLocalCost_nonneg (by positivity [energyConstant_pos (tailConstant top C)] :
      0 ≤ (1024*energyConstant (tailConstant top C))*(2:ℝ)^7),linkedEnvelope_nonneg top C]
  refine ⟨top,C,sharpMixedPrice 8 price,hTop,hC,by unfold sharpMixedPrice; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hChains,trial_window_scales hC hQ hTop B] with n hn hnChain hnScale
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hScale v hv hv₁ hD hs ν ζ hνFin hζFin hν hνBand hζ χ hχFin x q w hx hq hχ hqζ h₀ hw hLinked hCar hMass
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let M := clockMass D.N D.β D.ρ
  let F₀ := flankFactor A v
  let K := fineDensity A v
  let m := W/F₀
  let t := rankMark ζ w ∘ x
  let P₀ := (1024*energyConstant (tailConstant top C))*(2:ℝ)^7
  let C₀ := rawEnvelopeCoefficient top C*((4*2048:ℕ):ℝ)^7
  let C₁ := localEnergyCoefficient P₀*C₀^(2*2048)*β^2
  have hn₀ : 0 < n := by omega
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hv₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _).trans_le hv
  obtain ⟨hFl,hK,hK'⟩ := fine_scale_bounds hA hv hv₁
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hFl₀ : 0 < F₀ := zero_lt_one.trans_le hFl
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hρD : 0 < D.ρ := hD.2.2.1
  have hM : 0 < M := Energy.clockMass_pos D hρD
  have hA' : D.ρ/hardStart n = A := congrArg (fun x => x/hardStart n) hO.2.2.1
  have hMW : M*W^3 ≤ β^2*A^4 := by
    have hh := clock_width_cube hn₀ hN (hA'.symm ▸ (zero_lt_one.trans_le hA))
    rw [hA'] at hh
    change M*W^3 = D.β^2*A^(367/100:ℝ) at hh
    rw [hh,hβD]
    have hPow : A^(367/100:ℝ) ≤ A^4 := by
      rw [show A^4 = A^(4:ℝ) by rw [show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    exact mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hρD' : D.ρ ≤ 1/2 := hO.2.2.1.symm ▸ hρ'
  have hCDF := (trialCenterClock O D hρO (hN.symm ▸ hn) hρD' hPen).2.2.2.2.1
  obtain ⟨hW,hW₁,_,F,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen hScale v hv hv₁
  have hW₀ := hr.trans_le hW
  have hSmall : (2:ℝ) ≤ ((root n)⁻¹)^16 := (by norm_num : (2:ℝ) ≤ ((4*2048:ℕ):ℝ)).trans hs
  have hΔ := (hCut _ (by norm_num : (1:ℝ)≤2) hSmall).2.trans (cutoff_bounds hC hA hv₀.le hv₁ (by norm_num : (1:ℝ)≤2)).2.2
  have ht : Measurable t := (rankMark_measurable ζ w).comp hx
  obtain ⟨N,E,hCount,hE,hCover,hCells⟩ := linked_rank_cover hx hq hχ h₀ hw hLinked hW₀
    (div_pos hW₀ hFl₀) hv₀ hΔ F hCDF hνBand hζ hqζ
  obtain ⟨_,_,hRankWidth,hEarly,_,_,_⟩ := hnScale A v hA hScale hv hv₁
  let χi (i : Fin N) := χ.restrict (E i)
  let _ : ∀ i, IsFiniteMeasure (χi i) := fun _ => inferInstance
  have hDom : χ.map q ≤ ENNReal.ofReal K • levelLength := by
    have hf := hν.trans (by
      have hA₁ : O.ρ/hardStart O.N = A := by simp only [hO.1,hO.2.2.1,A]
      simpa only [hA₁,K,fineMeasure,fineDensity] using
        fineLineDensity_all O D (hO.1.symm ▸ hn) hρO (by
          rw [hA₁,hO.1]
          exact hEarly) (hA₁.symm ▸ hv)
          (by rw [hO.1,hO.2.2.1]; exact hRankWidth) hPen)
    exact hqζ.trans ((hζ.trans Measure.restrict_le_self).trans hf)
  have hMom (i : Fin N) : weightedMixedMoment D (χi i) q t W (2*2048) ≤ C₁*K*A^4*W/M := by
    obtain ⟨sq,st,hIn⟩ := hCells i
    let _ : IsFiniteMeasure (cellLaw ν W sq.index) := isFiniteMeasure_of_le ν (cellLaw_le ν W sq.index)
    let _ : IsFiniteMeasure (cellLaw ν W st.index) := isFiniteMeasure_of_le ν (cellLaw_le ν W st.index)
    obtain ⟨d,hd,_,hDP⟩ := hChain ((cellLaw_le ν W sq.index).trans hν)
      sq.support sq.length sq.band sq.mass
    obtain ⟨e,he,hClock,hEP⟩ := hChain ((cellLaw_le ν W st.index).trans hν)
      st.support st.length st.band st.mass
    have hQs : ∀ᵐ z ∂χi i, q z ∈ trimmedCore (cellLaw ν W sq.index) m :=
      (ae_restrict_mem (hE i)).mono fun z hz => (hIn z hz).1
    have hTs : ∀ᵐ z ∂χi i, t z ∈ trimmedCore (cellLaw ν W st.index) m :=
      (ae_restrict_mem (hE i)).mono fun z hz => (hIn z hz).2
    have hDp : d.Prices 0 P₀ := by
      simpa only [P₀,Nat.cast_zero,zero_add] using hDP 0 (by simpa only [Nat.cast_zero,zero_add] using hSmall)
    have hEPrice := hd.local_innovation hK hFl hDp (χi i) hq
      ((Measure.map_mono Measure.restrict_le_self hq).trans hDom) hQs
    obtain ⟨U,hU,hUP⟩ := he.raw_envelope hn₀ hW hW₁ hK₀ hFl₀ hClock hEP
      (4*2048) (by decide)
    have h := weighted_mixed_high D (χi i) hq ht hW₀ 2048 hEPrice hU
      (hTs.mono fun z hz => hUP _ hz)
    have hC : 0 ≤ localEnergyCoefficient P₀*C₀^(2*2048) := by
      exact mul_nonneg (linkedLocalCost_nonneg hDp.nonneg) (pow_nonneg hU.nonneg _)
    refine h.trans ?_
    rw [show K*localEnergyCoefficient P₀*W^4*C₀^(2*2048) =
      K*(localEnergyCoefficient P₀*C₀^(2*2048))*W^4 by ac_rfl]
    exact (local_innovation_clock_price hM hW₀.le hK₀.le hC hMW).trans_eq (by
      unfold C₁
      change K*(localEnergyCoefficient P₀*C₀^(2*2048))*β^2*A^4*W/M =
        localEnergyCoefficient P₀*C₀^(2*2048)*β^2*K*A^4*W/M
      congr 1
      ac_rfl)
  have hHigh := weighted_mixed_high_scale (C₀:=1+6*C) D χ χi (measure_le_cover_restrictions χ hCover)
    hq ht hA hW₀ hW₁ hv₀.le hv₁ hK₀.le hK' (by positivity [hC]) (by
      unfold C₁
      exact mul_nonneg (mul_nonneg (linkedLocalCost_nonneg (by
        unfold P₀
        positivity [energyConstant_pos (tailConstant top C)])) (pow_nonneg (by
        unfold C₀
        positivity [linkedEnvelope_nonneg top C]) _)) (sq_nonneg _)) hM (by simpa only [Fintype.card_fin] using hCount) 2048 hMom
  have hZero : weightedMixedMoment D χ q t W 0 ≤ 8/M := by
    refine (pair_innovation_mass D hD χ hq ht hv₀ hCar).trans ?_
    change (4/(M*v))*χ.real univ ≤ 8/M
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by
      field_simp [hM.ne',hv₀.ne']
      norm_num)
  exact weighted_mixed_sharp D χ hq ht hA hM hW₀ (by norm_num) hPrice₀ hZero hHigh

end
end SKSharp.UpperFlank
