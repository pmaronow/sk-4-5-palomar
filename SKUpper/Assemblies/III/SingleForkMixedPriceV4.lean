module
public import SKUpper.Assemblies.III.SingleForkMixedPartsV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace SKUpper

private theorem abs_integral_of_sign_tests {η : Measure Level} {f : Level → ℝ}
    (hf : Integrable f η) {C : ℝ}
    (h : ∀ a : Level → ℝ, Measurable a → (∀ q, |a q| ≤ 1) →
      (∫ q, a q * f q ∂η) ≤ C) : (∫ q, |f q| ∂η) ≤ C := by
  let hm := hf.aestronglyMeasurable
  let a : Level → ℝ := fun q => if 0 ≤ hm.mk f q then 1 else -1
  have ha : Measurable a := measurable_const.ite
    (measurableSet_le measurable_const hm.measurable_mk) measurable_const
  have hb : ∀ q, |a q| ≤ 1 := fun q => by dsimp [a]; split <;> norm_num
  calc
    _ = ∫ q, a q * f q ∂η := by
      apply integral_congr_ae
      filter_upwards [hm.ae_eq_mk] with q hq
      rw [hq]
      dsimp only [a]
      split
      · simp [abs_of_nonneg (by assumption)]
      · simp [abs_of_neg (lt_of_not_ge (by assumption))]
    _ ≤ C := h a ha hb

theorem singleForkMixedPriceV4_of_parts
    (sections : SingleForkMixedRankedSectionsV4Statement)
    (prefixes : SingleForkMixedPrefixesV4Statement)
    (oneThermal : SingleForkMixedOneThermalV4Statement)
    (twoThermals : SingleForkMixedTwoThermalsV4Statement) : SingleForkMixedPriceV4Statement := by
  intro β hβ
  obtain ⟨C₀, k₀, hC₀, hk₀, N₀, hp⟩ := prefixes β hβ
  obtain ⟨C₁, k₁, hC₁, _, N₁, ht₁⟩ := oneThermal β hβ
  obtain ⟨C₂, k₂, hC₂, _, N₂, ht₂⟩ := twoThermals β hβ
  let k := max k₀ (max k₁ k₂)
  let N := max N₀ (max N₁ N₂)
  refine ⟨C₀ + C₁ + C₂, k, by positivity, hk₀.trans (le_max_left _ _), N, ?_⟩
  intro D K tag hβD hN htag hD S j J hJ hband
  obtain ⟨hP, hPriceP⟩ := hp D K tag hβD ((le_max_left _ _).trans hN) htag hD S j J hJ hband
  obtain ⟨hT₁, hPriceT₁⟩ := ht₁ D K tag hβD
    ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) htag hD S j J hJ hband
  obtain ⟨hT₂, hPriceT₂⟩ := ht₂ D K tag hβD
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) htag hD S j J hJ hband
  let η := (freeMeasure D).restrict J
  let p := S.mixedPart .bothPrefixes
  let t₁ := S.mixedPart .oneThermal
  let t₂ := S.mixedPart .bothThermal
  have heq : (fun q => p q + t₁ q + t₂ q) =ᵐ[η] S.mixed := by
    filter_upwards [ae_restrict_mem hJ] with q hq
    exact (S.mixed_eq_add_parts htag hD sections (hband hq).2).symm
  have hlog : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hmass : 0 ≤ clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have scale {c e : ℝ} (hc : 0 ≤ c) (he : e ≤ k) :
      c * logSize D.N ^ e / clockMass D.N D.β D.ρ ≤
        c * logSize D.N ^ k / clockMass D.N D.β D.ρ :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog he) hc) hmass
  refine ⟨((hP.add hT₁).add hT₂).congr heq, ?_⟩
  have hmono : (∫ q, |p q + t₁ q + t₂ q| ∂η) ≤
      ∫ q, |p q| + |t₁ q| + |t₂ q| ∂η :=
    integral_mono ((hP.add hT₁).add hT₂).abs ((hP.abs.add hT₁.abs).add hT₂.abs)
      (fun _ => (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  calc
    (∫ q, |S.mixed q| ∂η) = ∫ q, |p q + t₁ q + t₂ q| ∂η :=
      integral_congr_ae (heq.symm.mono fun _ h => congrArg abs h)
    _ ≤ ∫ q, |p q| + |t₁ q| + |t₂ q| ∂η := hmono
    _ = (∫ q, |p q| ∂η) + (∫ q, |t₁ q| ∂η) + (∫ q, |t₂ q| ∂η) := by
      have h₁ := integral_add (hP.abs.add hT₁.abs) hT₂.abs
      have h₂ := integral_add hP.abs hT₁.abs
      simp only [Pi.add_apply] at h₁ h₂
      exact h₁.trans (congrArg (· + _) h₂)
    _ ≤ (C₀ + C₁ + C₂) * logSize D.N ^ k / clockMass D.N D.β D.ρ := by
      rw [add_mul, add_mul, add_div, add_div]
      exact add_le_add (add_le_add
        ((abs_integral_of_sign_tests hP hPriceP).trans (scale hC₀.le (le_max_left _ _)))
        ((abs_integral_of_sign_tests hT₁ hPriceT₁).trans
          (scale hC₁.le ((le_max_left _ _).trans (le_max_right _ _)))))
        ((abs_integral_of_sign_tests hT₂ hPriceT₂).trans
          (scale hC₂.le ((le_max_right _ _).trans (le_max_right _ _))))

theorem SingleForkRealizedSourceV4.nearRemainder_eq {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (q : Level) : S.nearRemainder q = S.mixed q + (S.bothOriginal q - S.taggedPrefix q) := by
  unfold SingleForkRealizedSourceV4.nearRemainder SingleForkRealizedSourceV4.mixed
  ring

end SKUpper
