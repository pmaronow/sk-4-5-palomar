module
public import ULongConeEarlyScale
public import UEarlyBasePaid

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale

set_option maxHeartbeats 1800000 in
theorem early_trial_cone {β top C Q : ℝ} (hβ : 1 < β)
    (hTop : top ∈ Ioo (0:ℝ) 1) (hC : 1 ≤ C) (hQ : 1 ≤ Q) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := width (radius n) A
      let H := rankWidth (radius n) A
      let b := radius n*A^(49/50:ℝ)
      let M := clockMass D.N D.β D.ρ
      ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      logSize n^(100:ℝ) ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) →
      ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
        let v := bandValue D.s i
        let ν := baseBand O D top A i
        let m := W/flankFactor A v
        ∀ {η : Measure Level}, η ≤ trimmedMeasure ν W m →
        ∀ {π : Measure (Level×Level)}, π.map Prod.fst ≤ (2:ℝ≥0∞) • η →
          b/M+H*Real.sqrt (v*actualCone D b π/M) ≤
            (1+Real.sqrt 2)*(pressureBudget n*A^(-(1/100:ℝ))) := by
  let T := momentConstant top C
  have hT := momentConstant_pos top C
  filter_upwards [eventually_ge_atTop (2:ℕ),long_trial_trimmed_moments hβ hC hQ hTop,
    early_cone_cutoff_ready hT] with n hn get getCut
  intro ρ hρ ht O hO ho μ hp D A W H b M Δ F hΔ hLarge hSpan i hv hv₁ v ν m η hη π hπ
  have hN : D.N = n := hO.1
  have hβD : D.β = β := hO.2.1
  have hρD : D.ρ = ρ := hO.2.2.1
  have hD : MomentTrial D := ⟨hN.symm ▸ hn,hβD.symm ▸ hβ,hp.1,(native.slope.1 D (trialCenter O) hp).2⟩
  have hStart : hardStart D.N ≤ D.ρ := by rw [hN,hρD]; exact hρ
  have hηF : η ≤ freeMeasure D := (hη.trans Measure.restrict_le_self).trans
    ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hηF
  have hMass : η.real univ ≤ 1 := by
    have hTot : freeMeasure D univ ≤ 1 := by
      rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((hηF univ).trans hTot)
  obtain ⟨hk,hk',hWidth⟩ := getCut A hLarge
  have hMom := (get ρ hρ ht O hO ho μ hp Δ F hΔ hSpan i hv hv₁ η hη).mono
    fun q hq => (hq (SKSharp.BudgetScale.cutoff n) hk hk').2
  have h := early_actualCone_price D hD hStart hT.le hv₁ hMass hπ
  simp only [hN,hρD] at h
  simpa only [b,M,H,v,hN,hρD] using h hMom hWidth

end
end SKSharp.UpperFlank
