module
public import Quartic
public import Transfer
public import TailPowers
public import PosteriorCost

@[expose] public section

open MeasureTheory QuantitativePaper SpinGlass Filter Set
open scoped Classical
namespace SKSharp.TwoCopy
noncomputable section

variable {n : ℕ} {β t : ℝ}

def splitMass (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (u : ℝ) (ω : VectorDisorderBrownianSample n) :=
  ∑ σ, ∑ τ, if u ≤ SpinGlass.overlap n σ τ then
    posterior μ β t a ht q σ ω * posterior μ β t a ht q τ ω else 0

theorem splitMass_bounds (n : ℕ) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (u : ℝ) :
    ∀ᵐ ω ∂vectorMeasureDisorderTilt (n := n) μ β t a, splitMass μ β t a ht q u ω ∈ Icc (0:ℝ) 1 := by
  have hpos := ae_all_iff.mpr (fun σ : Config n => posterior_nonneg μ β t a ht q σ)
  filter_upwards [hpos,posterior_sum (n := n) μ β t a ht q] with ω hω hsum
  let f := fun σ => posterior μ β t a ht q σ ω
  have hprod (σ τ : Config n) : 0 ≤ f σ * f τ := mul_nonneg (hω σ) (hω τ)
  constructor
  · exact Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ =>
      ite_nonneg (hprod σ τ) le_rfl
  · have hs : (∑ σ, f σ) = 1 := hsum
    have h1 : (∑ σ, ∑ τ, f σ * f τ) = 1 := by
      simp only [← Finset.mul_sum,hs,mul_one]
    refine le_trans ?_ h1.le
    unfold splitMass
    refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
    split
    · exact le_rfl
    · exact hprod σ τ

theorem splitMass_integrable (n : ℕ) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (u : ℝ) :
    Integrable (splitMass (n := n) μ β t a ht q u) (vectorMeasureDisorderTilt μ β t a) := by
  let : IsProbabilityMeasure (vectorMeasureDisorderTilt (n := n) μ β t a) :=
    vectorMeasureDisorderTilt_probability μ β t a ht
  have hm : Measurable (splitMass (n := n) μ β t a ht q u) := by
    refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
    by_cases h : u ≤ SpinGlass.overlap n σ τ
    · simp only [ite_eq_left h]
      exact (posterior_measurable μ β t a ht q σ).mul (posterior_measurable μ β t a ht q τ)
    · simp only [ite_eq_right h]
      exact measurable_const
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [splitMass_bounds n μ β t a ht q u] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

theorem splitMass_integral (μ : Paper.ParisiMeasure) (β a : ℝ) (ht : t ≤ 1) (ht₀ : 0 ≤ t)
    (q : Paper.Overlap) (u : ℝ) {E : Set (Couplings n)} (hE : MeasurableSet E)
    {B : ℝ} (hB : 0 ≤ B) (hgood : ∀ g ∉ E, (tailMass β g u)^(Real.sqrt t/2) ≤ B) :
    let P := vectorMeasureDisorderTilt (n := n) μ β t a
    (∫ ω, splitMass μ β t a ht q u ω ∂P) ≤
      P.real {ω | ω.1.1 ∈ E} +
        (Real.exp ((n:ℝ)*(1-t))*B)*Real.exp (16*β^2*n*(1-t)) := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a ht
  let S := {ω : VectorDisorderBrownianSample n | ω.1.1 ∈ E}
  let F := S.indicator (fun _ => (1:ℝ))
  let v := Real.exp ((n:ℝ)*(1-t))*B
  let Z := posteriorCost (n := n) μ β t a ht q
  have hv : 0 ≤ v := mul_nonneg (Real.exp_pos _).le hB
  have hs : MeasurableSet S := hE.preimage measurable_fst.fst
  have hi : Integrable F P := (integrable_const _).indicator hs
  obtain ⟨hz,hz'⟩ := posteriorCost_bound n μ β t a ht q
  have he : (∫ ω, splitMass μ β t a ht q u ω ∂P) ≤ ∫ ω, F ω + v*Z ω ∂P := by
    apply integral_mono_ae (splitMass_integrable n μ β t a ht q u) (hi.add (hz.const_mul v))
    filter_upwards [splitMass_bounds n μ β t a ht q u] with ω hω
    have hZ : 0 ≤ Z ω := posteriorCost_nonneg _ _ _ _ _ _ _
    change splitMass μ β t a ht q u ω ≤ F ω + v*Z ω
    by_cases h : ω ∈ S
    · rw [show F ω = 1 from indicator_of_mem h _]
      exact hω.2.trans (le_add_of_nonneg_right (mul_nonneg hv hZ))
    rw [show F ω = 0 from indicator_of_notMem h _, zero_add]
    exact (weighted_tail_le β t u ω.1.1 ht₀ ht
      (fun σ => posterior μ β t a ht q σ ω)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgood ω.1.1 h)
        (Real.exp_pos _).le) hZ)
  rw [integral_add hi (hz.const_mul v),integral_const_mul,show (∫ ω, F ω ∂P) = P.real S from
    integral_indicator_one hs] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' hv))

theorem splitTail {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → radius n ≤ 1/2 →
      ∀ b : ℝ, 1 ≤ b → ∀ (μ : Paper.ParisiMeasure) (q : Paper.Overlap),
        let r := radius n
        let a := (r^4/b^10)/β
        let t : ℝ := 1-r^2
        let ht : t ≤ 1 := sub_le_self _ (sq_nonneg _)
        (∫ ω, splitMass μ β t a ht q (J.q+K*Real.sqrt r) ω
          ∂vectorMeasureDisorderTilt (n := n) μ β t a) ≤
          Real.exp (((1+|β|)^2/β^2)*r^3) *
            Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*r^4)/(64*(1+|β|)^2))) +
          ((n:ℝ)+1)*Real.exp (-(n:ℝ)*r^2) := by
  obtain ⟨K,hK,h⟩ := originalGibbsTail hβ J (4*(16*β^2+2))
  refine ⟨K,hK,?_⟩
  intro n hn hs b hb μ q
  let r := radius n
  let t : ℝ := 1-r^2
  let a := (r^4/b^10)/β
  let u := J.q+K*Real.sqrt r
  have hn' : 0 < n := by omega
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hr := radius_pos hn'
  have ht : t ≤ 1 := sub_le_self _ (sq_nonneg _)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (pow_le_one₀ hr.le (by linarith))
  obtain ⟨E,hE,hp,hG⟩ := h n hn
  let B := ((n:ℝ)+1)*Real.exp (-(4*(16*β^2+2))*n*r^2/4)
  have hgood (g : Couplings n) (hg : g ∉ E) : (tailMass β g u)^(Real.sqrt t/2) ≤ B := by
    have hmass : 0 ≤ tailMass β g u := by
      rw [tailMass_eq_oldWeight]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ite_nonneg (mul_nonneg (oldWeight_pos _ _ _).le (oldWeight_pos _ _ _).le) le_rfl
    exact reduceTail hn₀ hr hs hmass (hG _ hg)
  refine (splitMass_integral μ β a ht ht₀ q u hE (by unfold B; positivity) hgood).trans ?_
  apply add_le_add _ (fieldBudget (β := β) hn₀ hr).le
  let A := {ω : VectorDisorderBrownianSample n | ω.1.1 ∈ E}
  have hA : MeasurableSet A := hE.preimage measurable_fst.fst
  have hm : (vectorMeasureDisorderTilt μ β t a).real A =
      (vectorMeasureSpinPathLaw μ β t a ht).real (Prod.fst ⁻¹' A) := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply measurable_fst hA,
      (measurePreserving_vectorMeasureSpinPathLaw_fst μ β t a ht).map_eq]
  exact hm.le.trans ((exceptional_tilt hn' (zero_lt_one.trans hβ) ht hb μ hE).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (Real.exp_pos _).le))

end
end SKSharp.TwoCopy
