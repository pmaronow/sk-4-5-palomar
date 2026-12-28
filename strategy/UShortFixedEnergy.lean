module
public import UShortLinkedOrientation
public import ULongWindowPrepared
public import UWindowEnvelopeOrder
import all UShortLinkedEnergy
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

open private fine_scale_bounds linkedEnvelope_nonneg linkedLocalCost_nonneg from UShortLinkedEnergy

set_option maxHeartbeats 2300000 in
theorem trial_linked_high_energy_fixed {T : Type*} [MeasurableSpace T]
    {β top C Q : ℝ} (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
        MomentTrial D → ∀ J : ℕ, 1 ≤ J → ((8*J:ℕ):ℝ) ≤ (root n)⁻¹ →
        ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
          ν ≤ fineMeasure O D v → (∀ᵐ t ∂ν, t ∈ closedBand D top A v) →
          ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
          ∀ {χ : Measure T} [IsFiniteMeasure χ] {x : T → ℝ} {q : T → Level} {w : ℝ},
            Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
            (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, x z+w ∈ Ioo 0 (ζ.real univ)) →
            (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
            ∀ d e : Bool,
              weightedMixedMoment D χ (if d then rankMark ζ w ∘ x else q) (if e then rankMark ζ w ∘ x else q)
                W (2*J) ≤ linkedHighCoefficient β top C J*A^6/M := by
  have hChains := long_trial_chain_windows hβ hC hQ hTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hChains,long_trial_window_scales hC hQ hTop] with n hn hnChain hnScale
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro Δ F hΔ₀ hEarly v hv hv₁ hD J hJ hs ν ζ hνFin hζFin hν hνBand hζ χ hχFin x q w hx hq hχ hqζ h₀ hw hLinked a b
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := width (radius n) A
  let M := clockMass D.N D.β D.ρ
  let F₀ := flankFactor A v
  let K := fineDensity A v
  let m := W/F₀
  let t := rankMark ζ w ∘ x
  let P₀ := (1024*energyConstant (tailConstant top C))*(2:ℝ)^7
  let C₀ := rawEnvelopeCoefficient top C*((4*J:ℕ):ℝ)^7
  let C₁ := localEnergyCoefficient P₀*C₀^(2*J)*β^2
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
  obtain ⟨hW,hW₁,_,hCut,hChain⟩ := hnChain ρ hρ hρ' O hO hOrd μ hPen Δ F hΔ₀ hEarly v hv hv₁
  have hW₀ := hr.trans_le hW
  have hJ₂ : 2 ≤ 4*J := by omega
  have hJ₈ : 2 ≤ 8*J := by omega
  have hSmall : (2:ℝ) ≤ (root n)⁻¹ := (by exact_mod_cast hJ₈ : (2:ℝ) ≤ ((8*J:ℕ):ℝ)).trans hs
  have hΔ := (hCut _ (by norm_num : (1:ℝ)≤2) hSmall).2.trans
    (longWindowCutoff_bounds hC hA hv₀.le hv₁ (by norm_num : (1:ℝ)≤2)).2.2.2
  have ht : Measurable t := (rankMark_measurable ζ w).comp hx
  obtain ⟨N,E,hCount,hE,hCover,hCells⟩ := linked_rank_cover hx hq hχ h₀ hw hLinked hW₀
    (div_pos hW₀ hFl₀) hv₀ hΔ F hCDF hνBand hζ hqζ
  obtain ⟨_,_,hRankWidth,_,_,_⟩ := hnScale A v hA hEarly hv hv₁
  let χi (i : Fin N) := χ.restrict (E i)
  let _ : ∀ i, IsFiniteMeasure (χi i) := fun _ => inferInstance
  have hDom (u : T → Level) (hu : χ.map u ≤ ζ) : χ.map u ≤ ENNReal.ofReal K • levelLength := by
    have hf := hν.trans (by
      have hA₁ : O.ρ/hardStart O.N = A := by simp only [hO.1,hO.2.2.1,A]
      simpa only [hA₁,K,fineMeasure,fineDensity] using
        fineLineDensity_all O D (hO.1.symm ▸ hn) hρO (by
          rw [hA₁,hO.1]
          exact hEarly) (hA₁.symm ▸ hv)
          (by rw [hO.1,hO.2.2.1]; exact hRankWidth) hPen)
    exact hu.trans ((hζ.trans Measure.restrict_le_self).trans hf)

  let pick (d : Bool) := if d then t else q
  have hPick (d : Bool) : Measurable (pick d) := by cases d <;> first | exact hq | exact ht
  have htζ : χ.map t ≤ ζ := rankMark_list_marginal hx hχ hw
  have hPickDom (d : Bool) : χ.map (pick d) ≤ ENNReal.ofReal K • levelLength := by
    cases d
    · exact hDom q hqζ
    · exact hDom t htζ
  have hMom (i : Fin N) : weightedMixedMoment D (χi i) (pick a) (pick b) W (2*J) ≤ C₁*K*A^4*W/M := by
    obtain ⟨sq,st,hIn⟩ := hCells i
    let cell (d : Bool) := if d then st else sq
    have hIn' (d : Bool) (z : T) (hz : z ∈ E i) :
        pick d z ∈ trimmedCore (cellLaw ν W (cell d).index) m := by
      cases d
      · exact (hIn z hz).1
      · exact (hIn z hz).2
    let sa := cell a
    let sb := cell b
    let _ : IsFiniteMeasure (cellLaw ν W sa.index) := isFiniteMeasure_of_le ν (cellLaw_le ν W sa.index)
    let _ : IsFiniteMeasure (cellLaw ν W sb.index) := isFiniteMeasure_of_le ν (cellLaw_le ν W sb.index)
    obtain ⟨d,hd,_,hDP⟩ := hChain ((cellLaw_le ν W sa.index).trans hν)
      sa.support sa.length sa.band sa.mass
    obtain ⟨e,he,hClock,hEP⟩ := hChain ((cellLaw_le ν W sb.index).trans hν)
      sb.support sb.length sb.band sb.mass
    have hQs : ∀ᵐ z ∂χi i, pick a z ∈ trimmedCore (cellLaw ν W sa.index) m :=
      (ae_restrict_mem (hE i)).mono fun z hz => hIn' a z hz
    have hTs : ∀ᵐ z ∂χi i, pick b z ∈ trimmedCore (cellLaw ν W sb.index) m :=
      (ae_restrict_mem (hE i)).mono fun z hz => hIn' b z hz
    have hDp : d.Prices 0 P₀ := by
      simpa only [P₀,Nat.cast_zero,zero_add] using hDP 0 (by simpa only [Nat.cast_zero,zero_add] using hSmall)
    have hEPrice := hd.local_innovation hK hFl hDp (χi i) (hPick a)
      ((Measure.map_mono Measure.restrict_le_self (hPick a)).trans (hPickDom a)) hQs
    have hOrder : ((2*(4*J)-2:ℕ):ℝ)+2 ≤ (root n)⁻¹ := by
      have hNat : 2*(4*J)-2+2 = 8*J := by omega
      have hReal : ((2*(4*J)-2:ℕ):ℝ)+2 = ((8*J:ℕ):ℝ) := by exact_mod_cast hNat
      exact hReal.le.trans hs
    obtain ⟨U,hU,hUP⟩ := he.raw_envelope_at_order hW₁ hK₀ hFl₀ hClock
      (4*J) hJ₂ (hEP (2*(4*J)-2) hOrder)
    have h := weighted_mixed_high D (χi i) (hPick a) (hPick b) hW₀ J hEPrice hU
      (hTs.mono fun z hz => hUP _ hz)
    have hC : 0 ≤ localEnergyCoefficient P₀*C₀^(2*J) := by
      exact mul_nonneg (linkedLocalCost_nonneg hDp.nonneg) (pow_nonneg hU.nonneg _)
    refine h.trans ?_
    rw [show K*localEnergyCoefficient P₀*W^4*C₀^(2*J) =
      K*(localEnergyCoefficient P₀*C₀^(2*J))*W^4 by ac_rfl]
    exact (local_innovation_clock_price hM hW₀.le hK₀.le hC hMW).trans_eq (by
      unfold C₁
      change K*(localEnergyCoefficient P₀*C₀^(2*J))*β^2*A^4*W/M =
        localEnergyCoefficient P₀*C₀^(2*J)*β^2*K*A^4*W/M
      congr 1
      ac_rfl)
  have hHigh := weighted_mixed_high_scale (C₀:=1+6*C) D χ χi (measure_le_cover_restrictions χ hCover)
    (hPick a) (hPick b) hA hW₀ hW₁ hv₀.le hv₁ hK₀.le hK' (by positivity [hC]) (by
      unfold C₁
      exact mul_nonneg (mul_nonneg (linkedLocalCost_nonneg (by
        unfold P₀
        positivity [energyConstant_pos (tailConstant top C)])) (pow_nonneg (by
        unfold C₀
        positivity [linkedEnvelope_nonneg top C]) _)) (sq_nonneg _)) hM (by simpa only [Fintype.card_fin] using hCount) J hMom
  exact hHigh

end
end SKSharp.UpperFlank
