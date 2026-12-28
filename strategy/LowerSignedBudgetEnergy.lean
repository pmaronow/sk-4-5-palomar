module
public import LowerBudgetEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.BudgetScale
noncomputable section

theorem signed_compact_innovation {T : Type*} [MeasurableSpace T] {β η : ℝ}
    (hβ : 1 < β) (J : Core β) (hη : 0 < η) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ (χ : Measure T) [IsFiniteMeasure χ] (t : T → Level),
          Measurable t → ∀ {a c : Level} {K : ℝ}, 0 ≤ K → a ≤ c →
          J.a+η ≤ (a:ℝ) → (c:ℝ)+η ≤ J.c →
          χ.map (fun z => (t z:ℝ)) ≤ ENNReal.ofReal K • volume.restrict (Ioc (a:ℝ) (c:ℝ)) →
          ∀ p : ℕ, 2 ≤ p →
          MomentBound (Path.law D) p (Path.collect χ t (Path.innovation D))
            (Q*K*(p:ℝ)^5*radius n^3) := by
  obtain ⟨κ,C,K,σ,K₀,hκ,_hC,_hK,hσ,hK₀,H⟩ := LowerChain.signed_chain_inputs hβ J
  let v := κ*J.a
  let C₀ := max K₀ (1/η)
  let Q := max (1:ℝ) (compactEnergyCoefficient v C₀/β^2)
  have hv : 0 < v := mul_pos hκ J.start
  have hC₀ : 0 < C₀ := hK₀.trans_le (le_max_left _ _)
  have hβ₀ := zero_lt_one.trans hβ
  refine ⟨Q,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),LowerChain.scheduled_floor_eventually hβ hσ J.start]
    with n hn hnFloor
  intro b hb D ι l B M L δ R d s hs hN hρ hsFloor χ hχ t ht a c F hF hac ha hc hDom p hp
  have hn₀ : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos (radius_pos hn₀) 2
  have hfloor : D.s ≤ σ*J.a := hsFloor.symm ▸ hnFloor b hb
  obtain ⟨hCDF,hDensity,_⟩ := H d hs hN hn hρ hfloor
  have ha₀ : J.a ≤ (a:ℝ) := by linarith only [ha,hη]
  have hv₀ : v ≤ cdf D a :=
    (mul_le_mul_of_nonneg_left ha₀ hκ.le).trans (hCDF _ a.prop)
  have hNear := LowerChain.near_mass_compact_extend hK₀.le hη ha₀ hc hDensity
  have h := compactCollect_innovation hN' hρ' χ t ht a c hac hv hC₀ hF hv₀ hDom hNear p hp
  have hMass := LowerTruncation.parameter_mass hn₀ hN hρ
  have he : (LowerTruncation.parameter n)^192 = radius n^3 := by
    rw [show (192:ℕ)=64*3 by decide,pow_mul,LowerTruncation.parameter_pow]
  rw [he] at hMass
  refine h.enlarge ?_
  rw [hMass,d.beta]
  calc
    _ = (compactEnergyCoefficient v C₀/β^2)*F*(p:ℝ)^5*radius n^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hF) (by positivity))
      (pow_nonneg (radius_pos hn₀).le _)

end
end SKSharp.BudgetScale
