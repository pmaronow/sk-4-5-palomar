module
public import SidesStage

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open LowerFork BudgetScale LowerChain
variable {D : Trial} {ι d n j k : ℕ} {r u W v C η β L : ℝ} {J : Core β}
  {l : Fin ι → ℝ} {χ : Measure ℝ} [IsFiniteMeasure χ] {f : ℝ → Point D → ℝ}

structure Family (D : Trial) (S : Set ℝ) (r : ℝ) (d k : ℕ) (C v : ℝ) : Prop where
  positive : 0 < r
  small : r ≤ 1
  cdf : 0 < v
  cost : 0 < C
  inside : S ⊆ Icc (0:ℝ) 1
  mass : clockMass D.N D.β D.ρ = D.β^2/r^3
  valid : ∀ u W, Stage r d u W →
    r ≤ W ∧ Local D S id r (translatedMark u) (2*k) C W v
  marginal : ∀ {μ : Measure ℝ}, μ ≤ volume → (∀ᵐ x ∂μ, x ∈ S) →
    ∀ u W, Stage r d u W → Delay.Marginal μ (fun z => (translatedMark u z:ℝ)) 1

theorem signed_windows {β η : ℝ} (hβ : 1 < β) (J : Core β) (hη : 0 < η) :
    ∃ H v : ℝ, 0 < H ∧ 0 < v ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ d k : ℕ, 2 ≤ k → (∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) →
          Family D (retainedRegion D J l L (radius n) η)
            (radius n) d k (windowPrice k H) v := by
  obtain ⟨Q,ξ,v,hQ,hξ,hv,hu⟩ := signed_local_supply hβ J hη
  let H := endpointCoefficient 264 Q ξ
  have hH : 0 < H := endpointCoefficient_pos (by norm_num) hQ hξ
  refine ⟨H,v,hH,hv,?_⟩
  filter_upwards [hu,fits_eventually hη,eventually_gt_atTop (0:ℕ),
    smallRadius.eventually_lt_const (show (0:ℝ) < 1 from zero_lt_one)] with n h hηn hn hr₁
  intro b hb D ι l B M L δ R f s hs hN hρ hfloor d k hk hp
  have hr := radius_pos hn
  have hd := hηn d hp
  have hC : 0 < windowPrice k H := by unfold windowPrice;positivity
  refine ⟨hr,hr₁.le,hv,hC,retainedRegion_unit hη.le,?_,?_,
    fun hχ hS _ _ hst => hst.marginal hr hη hd hχ hS⟩
  · rw [LowerTruncation.parameter_mass hn hN hρ,
      show (192:ℕ) = 64*3 by decide,pow_mul,LowerTruncation.parameter_pow]
  intro u W hst
  obtain ⟨hW,hu₀,h₁,h₂⟩ := hst.admissible hr hd
  refine ⟨hW,?_⟩
  intro y hy
  obtain ⟨i,hi,hiy⟩ := retainedRegion_witness hy
  have he (z) (hz : z ∈ retainedRegion D J l L (radius n) η) :
      (translatedMark u z:ℝ) = z+u :=
    translatedMark_val (Ioc_subset_Icc_self (hst.support hr hη hd hz))
  have hh := h b hb f hs hN hρ hfloor (translatedMark u y) hi hiy hW
    (by rw [he y hy,add_sub_cancel_left,abs_of_nonneg hu₀];exact h₁)
    (by rw [he y hy,add_sub_cancel_left,abs_of_nonneg hu₀];exact h₂)
  refine ⟨_,band_of_supply hh hQ hξ hk,?_⟩
  intro z hz hz'
  change |(translatedMark u z:ℝ) - translatedMark u y| ≤ W
  rw [he z hz,he y hy,add_sub_add_right_eq_sub]
  exact hz'.trans hW

end
end SKSharp.Sides
