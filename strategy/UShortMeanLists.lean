module
public import UEarlyShortSummableRows
public import URankDiscardPrice
public import ULongConeMoments

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def shortMeanSelected (ζ : Measure Level) (r A : ℝ) (d j : ℕ) : Measure Level :=
  ζ.restrict (retainedRank ζ ⁻¹' scheduledRanks ζ r A d j)

theorem shortMeanSelected_dom (ζ : Measure Level) (r A : ℝ) (d j : ℕ) :
    shortMeanSelected ζ r A d j ≤ ζ := Measure.restrict_le_self

theorem shortMeanSelected_rank {ζ : Measure Level} [IsFiniteMeasure ζ] {K : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) (r A : ℝ) (d j : ℕ) :
    let χ := shortMeanSelected ζ r A d j
    Measurable (retainedRank ζ) ∧ χ.map (retainedRank ζ) ≤ scheduledRankLaw ζ r A d j ∧
      (∀ᵐ q ∂χ, rankMark ζ 0 (retainedRank ζ q) = q) := by
  intro χ
  let x := retainedRank ζ
  let S := scheduledRanks ζ r A d j
  have hx := retainedRank_measurable hK hζ
  have hS := scheduledRanks_measurable (ζ:=ζ) r A d j
  refine ⟨hx,?_,(rankMark_retainedRank hK hζ).mono (fun _ h => h.2) |>.filter_mono
    (ae_mono (shortMeanSelected_dom ζ r A d j))⟩
  change (ζ.restrict (x ⁻¹' S)).map x ≤ volume.restrict S
  rw [← Measure.restrict_map hx hS,retainedRank_push hK hζ]
  exact Measure.restrict_mono le_rfl Measure.restrict_le_self

theorem finite_inverse_square_sum (J : Finset ℕ) :
    (∑ j ∈ J,1/((j:ℝ)+1)^2) ≤ 2 := by
  have hRange (n : ℕ) : (∑ j ∈ Finset.range n,1/((j:ℝ)+1)^2) ≤ 2-2/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have h₁ : (0:ℝ) < (n:ℝ)+1 := by positivity
      have h₂ : (0:ℝ) < (n:ℝ)+1+1 := by positivity
      have hTerm : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
        field_simp
        linarith only [Nat.cast_nonneg (α:=ℝ) n]
      linarith only [ih,hTerm]
  by_cases hJ : J.Nonempty
  · have hs : J ⊆ Finset.range (J.max' hJ+1) := fun j hj => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_max' J j hj))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      ((hRange _).trans (sub_le_self _ (by positivity)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

set_option maxHeartbeats 1650000 in
theorem short_mean_rank_loss (D : Trial) {ζ : Measure Level} [IsFiniteMeasure ζ]
    {r A v K B top C Δ : ℝ} {d j : ℕ}
    (F : CDFControls D top C Δ) (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hΔ : Δ ≤ v) (hBand : ∀ᵐ q ∂ζ, q ∈ closedBand D top A v)
    (hEnd : 2*upperRankShift r A d ≤ v/upperGrowth A j) (hρ : D.ρ = r^2*A)
    (hB : 0 ≤ B)
    (hVar : ∀ᵐ q ∂ζ, (∫ z,centeredSelf D q z^2 ∂physicalLaw D) ≤ B*(width r A)^2) :
    D.ρ*integratedVariance D (ζ-shortMeanSelected ζ r A d j) ≤
      B*(1+6*C)*r^4*A^(-(1/2000:ℝ))/((j:ℝ)+1)^2 := by
  let x := retainedRank ζ
  let R := scheduledRanks ζ r A d j
  let S := x ⁻¹' R
  let θ := shortMeanSelected ζ r A d j
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  have hx := retainedRank_measurable hK hζ
  have hR := scheduledRanks_measurable (ζ:=ζ) r A d j
  have hS : MeasurableSet S := hx hR
  have hSC : Sᶜ = x ⁻¹' Rᶜ := rfl
  have hLemma : ζ-θ = ζ.restrict Sᶜ := by
    change ζ-ζ.restrict S = ζ.restrict Sᶜ
    have hAdd : ζ.restrict Sᶜ+ζ.restrict S = ζ := Measure.restrict_compl_add_restrict hS
    exact (congrArg (fun μ => μ-ζ.restrict S) hAdd.symm).trans Measure.add_sub_cancel
  have hMass : ζ.real Sᶜ ≤ (1+6*C)*(v/upperGrowth A j) := by
    rw [hSC,← map_measureReal_apply hx hR.compl,retainedRank_push hK hζ]
    exact scheduled_rank_discard F hr hA hv hΔ hBand hEnd
  have hρ₀ : 0 ≤ D.ρ := by rw [hρ]; positivity
  have hvC := (zero_le_one.trans F.constant)
  have hc : 0 ≤ B*(width r A)^2 := by positivity
  have hF : (∫ q,(∫ z,centeredSelf D q z^2 ∂physicalLaw D) ∂ζ.restrict Sᶜ) ≤
      ∫ _q : Level,B*(width r A)^2 ∂ζ.restrict Sᶜ := integral_mono_of_nonneg
      (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (integrable_const _)
      (hVar.filter_mono (ae_mono Measure.restrict_le_self))
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm (ζ.real Sᶜ)] at hF
  rw [hLemma]
  refine (mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_left hMass hc)) hρ₀).trans ?_
  have hA₀ := zero_lt_one.trans_le hA
  have hx₁ : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hW : (width r A)^2 ≤ (r*A)^2 :=
    pow_le_pow_left₀ (by unfold width; positivity) (width_le_radius_mul hr.le hA) _
  have hG : 0 ≤ upperGrowth A j := by unfold upperGrowth; positivity
  rw [hρ]
  calc
    _ ≤ r^2*A*(B*(r*A)^2*((1+6*C)*(v/upperGrowth A j))) := by gcongr
    _ ≤ r^2*A*(B*(r*A)^2*((1+6*C)*(1/upperGrowth A j))) := by gcongr
    _ = (B*(1+6*C)*r^4)*(A^3/A^50)/((j:ℝ)+1)^6 := by
      unfold upperGrowth
      field_simp
    _ ≤ (B*(1+6*C)*r^4)*A^(-(1/2000:ℝ))/((j:ℝ)+1)^6 := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left _ (by positivity)) (by positivity)
      rw [← Real.rpow_natCast A 3,← Real.rpow_natCast A 50,← Real.rpow_sub hA₀]
      exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hx₁) _)
      (pow_le_pow_right₀ hx₁ (by decide))

end
end SKSharp.UpperFlank
