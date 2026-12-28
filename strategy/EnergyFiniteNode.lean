module
public import EnergySpatial
public import QuantitativePaper.VectorFiniteObservableConditionalExpectation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def nodeObservable (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) (d : Configuration n → ℝ)
    (i : ℕ) (sample : VectorDisorderBrownianSample n) : ℝ :=
  vectorBackwardMean s β t d i (vectorFiniteJointState s β t ht (s.q i).toNNReal sample)

theorem adapted_nodeObservable (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (i : ℕ) :
    Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (nodeObservable s β t ht d i) :=
  adapted_vectorFiniteBackwardObservable s β t ht d i

theorem nodeObservable_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) {C : ℝ} (hd : ∀ σ, ‖d σ‖ ≤ C)
    (i : ℕ) (sample : VectorDisorderBrownianSample n) :
    ‖nodeObservable s β t ht d i sample‖ ≤ C :=
  abs_vectorBackwardMean_le s β t d C hd i (vectorFiniteJointState s β t ht (s.q i).toNNReal sample)

theorem conditional_nodeObservable (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (d : Configuration n → ℝ) (i u : ℕ)
    (hi : i ≤ u) (hu : u ≤ k+2) :
    (vectorFiniteDisorderTilt s β t a)[nodeObservable s β t ht.le d u |
      vectorBrownianFiltration n (s.q i).toNNReal] =ᵐ[vectorFiniteDisorderTilt s β t a]
        nodeObservable s β t ht.le d i := by
  let P := vectorFiniteDisorderTilt (n := n) s β t a
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let F := vectorBrownianFiltration n
  let ri := (s.q i).toNNReal
  let ru := (s.q u).toNNReal
  let E := fun sample : VectorDisorderBrownianSample n => terminalMean
    (vectorTerminalExponent n β t sample.1 (vectorFiniteState s β t ht.le 1 sample)) d
  have hru : ri ≤ ru := Real.toNNReal_mono (s.q_mono' u hu i hi)
  have h0 : P[E | F ri] =ᵐ[P] nodeObservable s β t ht.le d i :=
    vectorFinite_terminal_observable_condExp s β t a hβ ht d i (hi.trans hu)
  have h1 : P[E | F ru] =ᵐ[P] nodeObservable s β t ht.le d u :=
    vectorFinite_terminal_observable_condExp s β t a hβ ht d u hu
  have h2 : P[P[E | F ru] | F ri] =ᵐ[P] P[E | F ri] :=
    condExp_condExp_of_le (F.mono hru) (F.le ru)
  exact (condExp_congr_ae h1.symm).trans (h2.trans h0)

def nodeDerivative (s : RSBScheme k) (β t : ℝ) (d : Configuration n → ℝ)
    (i : ℕ) (x : VectorState n) : Field n →L[ℝ] ℝ :=
  fderiv ℝ (fun y => vectorBackwardMean s β t d i (x.1,y)) x.2

theorem nodeObservable_spatial_jets (s : RSBScheme k) (β t : ℝ) (d : Configuration n → ℝ)
    (C : ℝ) (hd : ∀ σ, |d σ| ≤ C) (i : ℕ) (p : Couplings n × ℝ) :
    let f := fun y => vectorBackwardMean s β t d i (p,y)
    ContDiff ℝ 2 f ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ C*(2*Real.sqrt (n:ℝ))) ∧
      LipschitzWith (2*C*(2*Real.sqrt (n:ℝ))^2).toNNReal (fderiv ℝ f) := by
  let f := fun y => vectorBackwardMean s β t d i (p,y)
  let K := 2*Real.sqrt (n:ℝ)
  have h : ContDiff ℝ 2 f ∧ ∀ r : ℕ, r ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ r f x‖ ≤ C*(r.factorial : ℝ)*K^r :=
    terminalObservable_spatial_jets s β t p (k+2-i) (by omega) d C hd
  have hC : 0 ≤ C := (abs_nonneg _).trans (hd default)
  have hK : 0 ≤ 2*C*K^2 := by positivity
  refine ⟨h.1,?_,?_⟩
  · intro x
    rw [← norm_iteratedFDeriv_one]
    simpa only [Nat.factorial_one,Nat.cast_one,mul_one,pow_one] using h.2 1 (by decide) x
  · change LipschitzWith (2*C*K^2).toNNReal (fderiv ℝ f)
    apply lipschitzWith_of_nnnorm_fderiv_le
      ((h.1.fderiv_right (m := 1) (by norm_num)).differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,Real.coe_toNNReal _ hK,
      ← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    have hh := h.2 2 (by decide) x
    norm_num [Nat.factorial] at hh
    simpa only [mul_comm C 2] using hh

theorem adapted_nodeDerivative_apply (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) {C : ℝ} (hd : ∀ σ, |d σ| ≤ C)
    (i : ℕ) (r : ℝ≥0) (v : Field n) :
    Measurable[vectorBrownianFiltration n r] (fun sample =>
      nodeDerivative s β t d i (vectorFiniteJointState s β t ht r sample) v) := by
  let f := fun x : VectorState n => nodeDerivative s β t d i x v
  have hf : Measurable f := measurable_spatial_fderiv_apply (vectorBackwardMean s β t d i)
    (measurable_vectorBackwardMean s β t d i)
    (fun p => (nodeObservable_spatial_jets s β t d C hd i p).1) v
  have hX : Measurable[vectorBrownianFiltration n r] (vectorFiniteJointState (n := n) s β t ht r) :=
    adapted_vectorFiniteJointState s β t ht r
  have h : Measurable[vectorBrownianFiltration n r] (f ∘ vectorFiniteJointState s β t ht r) :=
    hf.comp hX
  exact h

end
end SKSharp.Energy
