module
public import SidesPrice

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

open Moving Energy
variable {τ : Type*} {s : Finset τ} {B : ℝ} {a w : τ → ℝ}
  {Y : τ → ℝ → Point D → ℝ} {S : Set ℝ}

theorem signed_trace (hβ : 1 < β) (J : Core β) (hη : 0 < η) (J₀ K : ℕ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ d k : ℕ, 2 ≤ k → 2*k ≤ J₀*(d+1) →
        (∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) →
        ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J l L (radius n) η) →
        ∀ {u W}, Stage (radius n) d u W →
        ∀ {τ : Type} {t : Finset τ} {a w : τ → ℝ} {Y : τ → ℝ → Point D → ℝ}
          {f : ℝ → Point D → ℝ} {c : ℝ},
        t.card ≤ J₀*(d+1) → (∀ i ∈ t, Stage (radius n) d (a i) (w i)) →
        (∀ i ∈ t, ∀ᵐ z ∂χ, projected D (translatedMark (a i) z) (w i) (2*k) (Y i z)) →
        Small d K c → (∀ᵐ z ∂χ, 0 ≤ᵐ[law D] f z) →
        (∀ᵐ z ∂χ, ∀ᵐ ω ∂law D, f z ω ≤ c * (1 + ∑ i ∈ t, Y i z ω)) →
          Majorant χ (fun z => ∫ ω, f z ω * V D (translatedMark u z) ω ∂law D)
            (2^(P*(d+1)^2)*radius n^3) := by
  obtain ⟨H,v,hH,_,hw⟩ := signed_windows hβ J hη
  obtain ⟨P,hP⟩ := uniform_price hH β v J₀ K
  refine ⟨P,?_⟩
  filter_upwards [hw] with n hn
  intro b hb D ι l B M L δ R h s hs hN hρ hfloor d k hk hj hd χ _ hχ hS u W hu
    τ t a w Y f c hm ha hy hc hf hh
  have h₁ := hn b hb h hs hN hρ hfloor d k hk hd
  refine (h₁.trace hχ hS hu ha hy hc.1 hf hh).enlarge ?_
  rw [h.beta]
  exact hP hk hj hm h₁.positive hc

end
end SKSharp.Sides
