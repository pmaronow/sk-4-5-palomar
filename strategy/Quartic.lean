module
public import OldTail
public import SchemeApprox
public import SchemeResponse

@[expose] public section

open Set MeasureTheory SpinGlass SpinGlass.Targets Filter
open scoped Topology
namespace SKSharp.TwoCopy
noncomputable section

open SchemeApprox

theorem pressure_le_response {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Icc 0 1) (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    pressure n β u ≤ 2*SKMeanBias.parisiLimit β -
      (FRSB.Gamma β (FRSB.parisiMinimizer β 0) u - u)^2/2 := by
  have hb := zero_lt_one.trans hβ
  have hi := (scheme_pressure hβ hn).const_mul 2
  have hg := (((scheme_gamma hb hn hu).sub_const u).pow 2).div_const 2
  apply ge_of_tendsto (hi.sub hg)
  filter_upwards with j
  obtain ⟨r,hr₀,hr,hru,hru'⟩ := scheme_level β hn hu hatt j
  have h := pressure_le_scheme hn (scheme β n j) β hr₀ hr ⟨hru',hru.ge⟩ hatt
  rw [schemeResponse _ hb hr₀ hr hru] at h
  exact h

theorem quartic {β : ℝ} (hβ : 1 < β) (J : Core β) : QuarticGap β J.q := by
  apply quartic_of_response hβ J
  intro n hn u hu hqu
  have hatt := mem_attainableOverlaps.mp hu
  refine pressure_le_response hβ hn ⟨J.top.1.le.trans hqu,?_⟩ hatt
  obtain ⟨σ,τ,rfl⟩ := hatt
  exact (le_abs_self _).trans (abs_overlap_le_one hn σ τ)

theorem originalGibbsTail {β : ℝ} (hβ : 1 < β) (J : Core β) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∃ E : Set (SKMeanBias.Couplings n),
      MeasurableSet E ∧ (SKMeanBias.couplingLaw n).real E ≤
        ((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2)) ∧
      ∀ g ∉ E, tailMass β g (J.q+K*Real.sqrt (radius n)) ≤
        ((n:ℝ)+1)*Real.exp (-L*n*radius n^2) :=
  tail_of_quartic hβ (quartic hβ J) L

end
end SKSharp.TwoCopy
