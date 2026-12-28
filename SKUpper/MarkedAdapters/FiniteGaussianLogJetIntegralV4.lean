module
public import QuantitativePaper.LocalSmoothIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

set_option maxHeartbeats 1800000

namespace SKUpper.Marked

theorem contDiffOn_expLogJetIntegral_of_expBoundsV4 {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set ℝ) (hU : IsOpen U) (L : ℝ → Ω → ℝ) (P : Ω → ℝ)
    (hL : ∀ p, ContDiffOn ℝ 2 (fun t => L t p) U)
    (hm : ∀ j ≤ 2, ∀ t ∈ U, Measurable (fun p => iteratedDeriv j (fun u => L u p) t))
    (hP : Measurable P) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hPayoff : ∀ p, |P p| ≤ C) (n : Ω → ℝ) (hn : ∀ p, 0 ≤ n p)
    (R : ℝ) (hR : 0 ≤ R)
    (hMoment : Integrable (fun p => Real.exp ((K+2*R)*n p)) μ)
    (hVal : ∀ t ∈ U, ∀ p, |L t p| ≤ K*(1+n p))
    (hLbound : ∀ j, 1 ≤ j → j ≤ 2 → ∀ t ∈ U, ∀ p,
      |iteratedDeriv j (fun u => L u p) t| ≤ K*Real.exp (R*n p)) :
    ContDiffOn ℝ 2 (fun t => ∫ p, Real.exp (L t p) * P p ∂μ) U := by
  let F := fun t p => Real.exp (L t p) * P p
  let L₁ := fun t p => deriv (fun u => L u p) t
  let L₂ := fun t p => deriv (fun u => L₁ u p) t
  let F₁ := fun t p => Real.exp (L t p) * L₁ t p * P p
  let F₂ := fun t p => (Real.exp (L t p) * L₁ t p ^ 2 + Real.exp (L t p) * L₂ t p) * P p
  have h₁ (t : ℝ) (ht : t ∈ U) (p : Ω) : HasDerivAt (fun u => F u p) (F₁ t p) t := by
    have h := ((hL p).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    exact h.hasDerivAt.exp.mul_const _
  have h₂ (t : ℝ) (ht : t ∈ U) (p : Ω) : HasDerivAt (fun u => F₁ u p) (F₂ t p) t := by
    have h := (hL p).contDiffAt (hU.mem_nhds ht)
    have h' : ContDiffAt ℝ 1 (fun u => L₁ u p) t := h.derivWithin (by norm_num)
    have hh := (((h.differentiableAt (by norm_num)).hasDerivAt.exp).mul
      (h'.differentiableAt (by norm_num)).hasDerivAt).mul_const (P p)
    convert hh using 1
    dsimp [F₂, L₂, L₁]
    ring
  have hN (t : ℝ) (ht : t ∈ U) (p : Ω) :
      iteratedDeriv 2 (fun u => F u p) t = F₂ t p := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    have hEv : deriv (fun u => F u p) =ᶠ[𝓝 t] (fun u => F₁ u p) := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact (h₁ u hu p).deriv
    exact hEv.deriv_eq.trans (h₂ t ht p).deriv
  have hM (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ U) :
      Measurable (fun p => iteratedDeriv j (fun u => F u p) t) := by
    have h0 : Measurable (L t) := by simpa using hm 0 (by norm_num) t ht
    have h1 : Measurable (L₁ t) := by simpa [L₁] using hm 1 (by norm_num) t ht
    have h2 : Measurable (L₂ t) := by
      simpa [L₂,L₁,iteratedDeriv_succ] using hm 2 (by norm_num) t ht
    interval_cases j
    · exact h0.exp.mul hP
    · simp only [iteratedDeriv_one, funext fun p => (h₁ t ht p).deriv]
      exact (h0.exp.mul h1).mul hP
    · simp_rw [hN t ht]
      exact ((h0.exp.mul (h1.pow_const 2)).add (h0.exp.mul h2)).mul hP
  let B := fun p => C * Real.exp K * (1+K+K^2) * Real.exp ((K+2*R)*n p)
  have hBint : Integrable B μ := hMoment.const_mul _
  have hB (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ U) (p : Ω) :
      |iteratedDeriv j (fun u => F u p) t| ≤ B p := by
    let E := Real.exp (R*n p)
    let W := Real.exp K * Real.exp (K*n p)
    have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hR (hn p))
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have h0 : Real.exp (L t p) ≤ W := by
      have hh := (le_abs_self (L t p)).trans (hVal t ht p)
      dsimp [W]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have h1 : |L₁ t p| ≤ K*E := by
      simpa [E,L₁] using hLbound 1 le_rfl (by norm_num) t ht p
    have h2 : |L₂ t p| ≤ K*E := by
      simpa [E,L₂,L₁,iteratedDeriv_succ] using hLbound 2 (by norm_num) le_rfl t ht p
    have hE2 : E ≤ E^2 := by nlinarith
    have hBE : B p = C * W * ((1+K+K^2)*E^2) := by
      dsimp [B,W,E]
      rw [show (K+2*R)*n p = K*n p + (R*n p+R*n p) by ring,Real.exp_add,Real.exp_add]
      ring
    rw [hBE]
    interval_cases j
    · change |Real.exp (L t p) * P p| ≤ _
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ W*C := mul_le_mul h0 (hPayoff p) (abs_nonneg _) hW
        _ ≤ _ := by
          have hf : 1 ≤ (1+K+K^2)*E^2 := by nlinarith [sq_nonneg K]
          nlinarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hC hW)]
    · simp only [iteratedDeriv_one,(h₁ t ht p).deriv,F₁,abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ W*(K*E)*C := mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) hW) (hPayoff p) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          have hf : K*E ≤ (1+K+K^2)*E^2 := by
            refine (mul_le_mul_of_nonneg_left hE2 hK).trans ?_
            gcongr
            linarith [sq_nonneg K]
          nlinarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hC hW)]
    · rw [hN t ht]
      change |((Real.exp (L t p) * L₁ t p ^ 2 + Real.exp (L t p) * L₂ t p) * P p)| ≤ _
      rw [abs_mul]
      have hA : |Real.exp (L t p) * L₁ t p ^ 2 + Real.exp (L t p) * L₂ t p| ≤
          W*((K*E)^2+K*E) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
        calc
          _ ≤ W*(K*E)^2 + W*(K*E) := add_le_add
            (mul_le_mul h0 (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity) hW)
            (mul_le_mul h0 h2 (abs_nonneg _) hW)
          _ = _ := by ring
      calc
        _ ≤ W*((K*E)^2+K*E)*C := mul_le_mul hA (hPayoff p) (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          have hf₁ : K*E ≤ K*E^2 := mul_le_mul_of_nonneg_left hE2 hK
          have hf : (K*E)^2 + K*E ≤ (1+K+K^2)*E^2 := by nlinarith [sq_nonneg E]
          nlinarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hC hW)]
  apply QuantitativePaper.contDiffOn_integral_of_dominated_derivatives 2 μ F U hU
  · intro p
    exact (Real.contDiff_exp.comp_contDiffOn (hL p)).mul contDiffOn_const
  · intro j hj t ht
    let T := ContinuousMultilinearMap.piFieldEquiv (𝕜:=ℝ) (ι:=Fin j) (G:=ℝ)
    have h : AEStronglyMeasurable (fun p => T (iteratedDeriv j (fun u => F u p) t)) μ :=
      T.continuous.comp_aestronglyMeasurable (hM j hj t ht).aestronglyMeasurable
    convert h using 1
    funext p
    apply ContinuousMultilinearMap.ext
    intro z
    exact iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod
  · intro t ht
    refine ⟨U,hU.mem_nhds ht,Subset.rfl,fun _ => B,fun _ _ => hBint,fun j hj y hy p => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact hB j hj y hy p

theorem contDiffOn_expLogJetIntegralV4 {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Set ℝ) (hU : IsOpen U) (L : ℝ → Ω → ℝ) (P : Ω → ℝ)
    (hL : ∀ p, ContDiffOn ℝ 2 (fun t => L t p) U)
    (hm : ∀ j ≤ 2, ∀ t ∈ U, Measurable (fun p => iteratedDeriv j (fun u => L u p) t))
    (hP : Measurable P) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hPayoff : ∀ p, |P p| ≤ C) (n : Ω → ℝ) (hn : ∀ p, 0 ≤ n p)
    (hMoment : Integrable (fun p => Real.exp ((K+2)*n p)) μ)
    (hLbound : ∀ j ≤ 2, ∀ t ∈ U, ∀ p, |iteratedDeriv j (fun u => L u p) t| ≤ K*(1+n p)) :
    ContDiffOn ℝ 2 (fun t => ∫ p, Real.exp (L t p) * P p ∂μ) U := by
  apply contDiffOn_expLogJetIntegral_of_expBoundsV4 μ U hU L P hL hm hP C K hC hK hPayoff n hn
    1 zero_le_one (by simpa using hMoment)
  · intro t ht p
    simpa only [iteratedDeriv_zero] using hLbound 0 (by norm_num) t ht p
  · intro j _ hj t ht p
    refine (hLbound j hj t ht p).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa only [one_mul,add_comm] using Real.add_one_le_exp (n p)

end SKUpper.Marked
