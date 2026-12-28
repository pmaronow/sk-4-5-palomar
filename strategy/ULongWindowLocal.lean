module
public import ULongWindowPrepared
public import URankRetained

@[expose] public section

open MeasureTheory Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

set_option maxHeartbeats 1000000 in
theorem ChainCell.long_normalized_moments {n : ℕ}
    {D : Trial} {ζ : Measure Level} {a b q : Level} {W K F top C : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hK : 0 < K) (hF : 0 < F)
    (hClock : ∀ i, (1/8:ℝ)/(2:ℝ)^i ≤ elapsedClock D (d.r i) (d.r (i+1))*W^2)
    (hPrice : ∀ o : ℕ, (o:ℝ)+2 ≤ (root n)⁻¹ →
      d.Prices o ((1024*energyConstant (tailConstant top C))*((o:ℝ)+2)^7))
    (hq : q ∈ trimmedCore ζ (W/F)) (k : ℕ) (hk : 2 ≤ k) (hk₀ : ((2*k:ℕ):ℝ) ≤ (root n)⁻¹) :
    MomentBound (law D) k (fun ω => Y D q ω/W) (momentConstant top C*(k:ℝ)^7) ∧
      replicaMoment D q W k ≤ (momentConstant top C*(k:ℝ)^7)^k := by
  let Q := 1024*energyConstant (tailConstant top C)
  let H := momentConstant top C
  let o := 2*k-2
  have ho : o+2 = 2*k := by dsimp [o]; omega
  have ho' : (o:ℝ)+2 = 2*(k:ℝ) := by exact_mod_cast ho
  have ha : q ∈ Icc (d.l 0) (d.r 0) := by
    rw [g.left,g.right,show trim (W/F) 0 = W/F by simp [trim]]
    exact hq
  have hq' := g.center hK hF ha
  have hClock₀ : (1/16:ℝ)/W^2 ≤ elapsedClock D (d.r 0) (d.r 1) := by
    apply (div_le_iff₀ (pow_pos d.active 2)).mpr
    exact (by norm_num : (1/16:ℝ) ≤ (1/8)/(2:ℝ)^0).trans (hClock 0)
  have hClock' := hClock₀.trans (Energy.elapsedClock_left_le D ha.2
    (g.right_gap (div_pos d.active hF) hK 0).le)
  have hCost : Q*((o:ℝ)+2)^7 ≤ (128*Q)*(k:ℝ)^7 := by apply le_of_eq; rw [ho']; ring
  have hoSmall : (o:ℝ)+2 ≤ (root n)⁻¹ := by rw [ho']; exact_mod_cast hk₀
  obtain ⟨hS,hX⟩ := center_endpoint (hPrice o hoSmall) (by norm_num)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (energyConstant_pos _).le))
    (by norm_num) hq'.1 hq'.2 hClock' hk ho.ge hCost
  have hC : 8*LowerChain.endpointCoefficient 4 (128*Q) (1/16) ≤ H := by
    unfold H momentConstant Q
    rw [← mul_assoc,show (128:ℝ)*1024 = 131072 by norm_num]
    exact le_max_right _ _
  have hC' := mul_le_mul_of_nonneg_right hC (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 7)
  exact ⟨hS.enlarge hC',hX.trans (pow_le_pow_left₀ hS.nonneg hC' _)⟩

set_option maxHeartbeats 2100000 in
theorem long_trial_trimmed_moments {β top C Q : ℝ} (hβ : 1 < β)
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1) :
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ i : ℕ,
        A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
        let v := bandValue D.s i
        let ν := baseBand O D top A i
        let m := W/flankFactor A v
        ∀ η : Measure Level, η ≤ trimmedMeasure ν W m →
        ∀ᵐ q ∂η, ∀ k : ℕ, 2 ≤ k → ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ →
          MomentBound (law D) k (fun ω => Y D q ω/W) (momentConstant top C*(k:ℝ)^7) ∧
            replicaMoment D q W k ≤ (momentConstant top C*(k:ℝ)^7)^k := by
  filter_upwards [eventually_ge_atTop (2:ℕ),long_trial_chain_windows hβ hC hQ hTop]
    with n hn get
  intro ρ hρ ht O hO ho μ hp D A W Δ F hΔ hSpan i hv hv₁ v ν m η hη
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos (radius_pos (show 0 < n by omega)))).2 hρ
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hW : 0 < W := by unfold W width; positivity [radius_pos (show 0 < n by omega)]
  have hFl : 0 < flankFactor A v := mul_pos (Real.rpow_pos_of_pos hA₀ _) hv₀
  have hFD : 0 < fineDensity A v := by unfold fineDensity; positivity
  have hm : 0 < m := div_pos hW hFl
  have hνF := (baseBand_le O D top A i).1
  have hνDom := (baseBand_le O D top A i).2.trans Measure.restrict_le_self
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνDom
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
  have hB := baseBand_ae O D top A i hCDF'
  obtain ⟨_,_,_,_,hChain⟩ := get ρ hρ ht O hO ho μ hp Δ F hΔ hSpan v hv hv₁
  filter_upwards [ae_mono hη (trimmedMeasure_kept ν W m)] with q hq
  obtain ⟨s,_,hCore⟩ := trimCell_of_kept hW hm hCDF' hB hq
  let : IsFiniteMeasure (cellLaw ν W s.index) := isFiniteMeasure_of_le _ (cellLaw_le ν W s.index)
  obtain ⟨d,hd,hClock,hPrice⟩ := hChain ((cellLaw_le ν W s.index).trans hνF) s.support s.length s.band s.mass
  intro k hk hk₀
  exact hd.long_normalized_moments hFD hFl hClock hPrice hCore k hk hk₀

end
end SKSharp.UpperFlank
