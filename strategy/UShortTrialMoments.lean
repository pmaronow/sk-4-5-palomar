module
public import ULongWindowLocal
public import UShortActualWeightedHistory

@[expose] public section

open MeasureTheory Set SKUpper Filter QuantitativePaper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

theorem rawPlanted_normalized_moment (D : Trial) (q : Level) (W : ℝ) (k : ℕ) {B : ℝ}
    (h : MomentBound (law D) k (fun p => Y D q p/W) B) :
    MomentBound (physicalLaw D) k (fun p => rawPlanted D q p/W) B := by
  have hf : Measurable (fun p => rawPlanted D q p/W) :=
    ((rawPlanted_joint D).comp (measurable_const.prodMk measurable_id)).div_const W
  have hB : MemLp (fun p => rawPlanted D q p/W) ⊤ (physicalLaw D) :=
    MemLp.of_bound hf.aestronglyMeasurable (4/|W|) (.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_div]
      exact div_le_div_of_nonneg_right (rawPlanted_bound D q p) (abs_nonneg _))
  refine ⟨hB,h.nonneg,?_⟩
  rw [← Thermal.integralCompletion (physicalLaw D) (hf.abs.pow_const k)]
  exact (integral_congr_ae (.of_forall fun p =>
    congrArg (fun x : ℝ => |x/W|^k) (Path.Y_eq D q p).symm)).trans_le h.bound

set_option maxHeartbeats 2100000 in
theorem trial_trimmed_raw_moments {β top C Q : ℝ} (hβ : 1 < β)
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
        ν ≤ fineMeasure O D v → (∀ᵐ q ∂ν, q ∈ closedBand D top A v) →
        ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
        ∀ᵐ q ∂ζ, ∀ k : ℕ, 2 ≤ k → ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ →
          MomentBound (physicalLaw D) k (fun p => rawPlanted D q p/W) (momentConstant top C*(k:ℝ)^7) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),long_trial_chain_windows hβ hC hQ hTop]
    with n hn get
  intro ρ hρ ht O hO ho μ hp D A W Δ F hΔ hSpan v hv hv₁ ν ζ hνI hζI hν hB hζ
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos (radius_pos (show 0 < n by omega)))).2 hρ
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hW : 0 < W := by unfold W width; positivity [radius_pos (show 0 < n by omega)]
  have hFl : 0 < flankFactor A v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  have hFD : 0 < fineDensity A v := by unfold fineDensity; positivity
  let m := W/flankFactor A v
  have hm : 0 < m := div_pos hW hFl
  have hρO : hardStart O.N ≤ O.ρ := by rw [hO.1,hO.2.2.1]; exact hρ
  have htD : D.ρ ≤ 1/2 := hO.2.2.1.symm ▸ ht
  obtain ⟨_,mass⟩ := trialCenterClock O D hρO (hO.1.symm ▸ hn) htD hp
  have hCDF := mass.2.2.2.2.1
  have hCDF' : Continuous (fun q : Level => cdf D q) := by
    obtain ⟨clock,_⟩ := trialCenterClock O D hρO (hO.1.symm ▸ hn) htD hp
    have he : (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D :=
      funext fun q => (mass.1 q).1.symm
    rw [he]
    exact hCDF.comp (varianceMap_continuous clock)
  obtain ⟨_,_,_,_,hChain⟩ := get ρ hρ ht O hO ho μ hp Δ F hΔ hSpan v hv hv₁
  filter_upwards [ae_mono hζ (trimmedMeasure_kept ν W m)] with q hq
  obtain ⟨s,_,hCore⟩ := trimCell_of_kept hW hm hCDF' hB hq
  let : IsFiniteMeasure (cellLaw ν W s.index) := isFiniteMeasure_of_le _ (cellLaw_le ν W s.index)
  obtain ⟨d,hd,hClock,hPrice⟩ := hChain ((cellLaw_le ν W s.index).trans hν) s.support s.length s.band s.mass
  intro k hk hk₀
  exact rawPlanted_normalized_moment D q W k
    (hd.long_normalized_moments hFD hFl hClock hPrice hCore k hk hk₀).1

end
end SKSharp.UpperFlank
