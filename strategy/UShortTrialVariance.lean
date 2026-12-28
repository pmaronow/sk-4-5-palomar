module
public import UShortTrialMoments
public import ULongConeMoments

@[expose] public section

open MeasureTheory Set SKUpper Filter QuantitativePaper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

theorem physical_variance_second_le_replica (D : Trial) (hρ : 0 < D.ρ)
    (q : Level) {W B : ℝ} (hW : 0 < W) (hReplica : replicaMoment D q W 2 ≤ B^2) :
    (∫ p,centeredSelf D q p^2 ∂physicalLaw D) ≤ B^2*W^2 := by
  have h := (centeredSelf_moment_le_replica D hρ q hW 2).trans hReplica
  have he (p : Sample D) : W^2*|centeredSelf D q p/W|^2 = centeredSelf D q p^2 := by
    rw [sq_abs]
    field_simp
  have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg W)
  rw [← integral_const_mul] at h₂
  simp only [he] at h₂
  exact h₂.trans_eq (mul_comm _ _)

set_option maxHeartbeats 2100000 in
theorem trial_trimmed_replica_moments {β top C Q : ℝ} (hβ : 1 < β)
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
          replicaMoment D q W k ≤ (momentConstant top C*(k:ℝ)^7)^k := by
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
  exact (hd.long_normalized_moments hFD hFl hClock hPrice hCore k hk hk₀).2

end
end SKSharp.UpperFlank
