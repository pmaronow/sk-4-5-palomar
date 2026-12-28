module
public import EnergyTailLaw
public import QuantitativePaper.VectorFiniteFutureTiltPairing
public import QuantitativePaper.VectorFiniteObservableConditionalExpectation
public import QuantitativePaper.VectorMarkedTiltConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

private theorem integral_history_terminal_step {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : ℕ → Kernel E E) (hκ : ∀ j, IsMarkovKernel (κ j))
    (j : ℕ) (F : E → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
    (∫ h, F (h (Fin.last (j+1))) ∂finiteHistoryLaw ν κ (j+1)) =
      ∫ h, (∫ y, F y ∂κ j (h (Fin.last j))) ∂finiteHistoryLaw ν κ j := by
  simpa only [one_mul] using integral_history_observation_step ν κ hκ j 0 (Nat.zero_le _)
    (fun _ => 1) F measurable_const hF 1 B (by simp) hB

private theorem integral_history_at_node {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : ℕ → Kernel E E) (hκ : ∀ j, IsMarkovKernel (κ j))
    (j l : ℕ) (hl : l ≤ j) (F : E → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x| ≤ B) :
    (∫ h, F (historyObservation j l h) ∂finiteHistoryLaw ν κ j) =
      ∫ h, F (h (Fin.last l)) ∂finiteHistoryLaw ν κ l := by
  induction j with
  | zero =>
    have : l = 0 := by omega
    subst l
    simp only [historyObservation_last]
  | succ j ih =>
    by_cases he : l = j+1
    · subst l
      simp only [historyObservation_last]
    · have hlj : l ≤ j := by omega
      rw [integral_history_observation_prefix ν κ hκ j l hlj F hF B hB,ih hlj]

theorem integral_tailField_observation (s : RSBScheme k) (β t : ℝ) (i u : ℕ)
    (hi : i ≤ u) (hu : u ≤ k+2) (x : VectorState n)
    (F : VectorState n → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ y, |F y| ≤ B) :
    (∫ h, F (historyObservation (k+2-i) (u-i) h)
      ∂vectorTailFieldLaw s β t x.1 x.2 (k+2-i)) =
        vectorFiniteFutureExpectation s β t i u F x := by
  let K := fun j => vectorProfileKernel (n := n) s β t (i+j)
  have hK (j : ℕ) : IsMarkovKernel (K j) := vectorProfileKernel_markov s β t _
  have hdepth : k+2-(k+2-i)=i := by omega
  have hLaw : vectorTailFieldLaw s β t x.1 x.2 (k+2-i) =
      finiteHistoryLaw (Measure.dirac x) K (k+2-i) := by
    unfold vectorTailFieldLaw K
    rw [hdepth,Prod.eta]
  rw [hLaw,integral_history_at_node (Measure.dirac x) K hK _ _ (by omega) F hF B hB]
  clear hLaw
  have hzero (F : VectorState n → ℝ) (hF : Measurable F) (hB : ∀ y, |F y| ≤ B) :
      (∫ h, F (h (Fin.last 0)) ∂finiteHistoryLaw (Measure.dirac x) K 0) = F x := by
    have h := integral_history_initial (Measure.dirac x) K hK 0 F hF B hB
    rw [integral_dirac] at h
    simpa only [historyObservation_last] using h
  induction u generalizing F with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simpa only [Nat.sub_self,vectorFiniteFutureExpectation,OverlapPaper.sourceKernelExpectation] using hzero F hF hB
  | succ u ih =>
    by_cases he : i=u+1
    · subst i
      let m := u+1-(u+1)
      have hm : m = 0 := Nat.sub_self _
      change (∫ h, F (h (Fin.last m)) ∂finiteHistoryLaw (Measure.dirac x) K m) =
        OverlapPaper.sourceKernelExpectation (fun j => vectorDepthKernel s β t (k+2-(u+1)+j)) m F x
      rw [hm,OverlapPaper.sourceKernelExpectation]
      exact hzero F hF hB
    · have hi' : i ≤ u := by omega
      have hu' : u ≤ k+1 := by omega
      have he' : u+1-i=(u-i)+1 := by omega
      let G := fun x : VectorState n => ∫ z, F z ∂vectorProfileKernel s β t u x
      let : IsMarkovKernel (vectorProfileKernel (n := n) s β t u) :=
        vectorProfileKernel_markov s β t u
      have hG : Measurable G := hF.stronglyMeasurable.integral_kernel.measurable
      have hGb (y : VectorState n) : |G y| ≤ B := by
        simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
          norm_integral_le_of_norm_le_const (μ := vectorProfileKernel s β t u y) (f := F)
            (.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB w)
      rw [he',integral_history_terminal_step (Measure.dirac x) K hK _ F hF B hB]
      have hk : K (u-i) = vectorProfileKernel s β t u := by
        unfold K
        rw [show i+(u-i)=u by omega]
      rw [hk]
      change (∫ h, G (h (Fin.last (u-i))) ∂finiteHistoryLaw (Measure.dirac x) K (u-i)) = _
      rw [ih hi' (by omega) G hG hGb,
        vectorFiniteFutureExpectation_step s β t i u hi' hu' F x]

theorem integral_tailPosterior_node_spin (s : RSBScheme k) (β t : ℝ) (i u : ℕ)
    (hi : i ≤ u) (hu : u ≤ k+2) (x : VectorState n)
    (F : VectorState n → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ y, |F y| ≤ B)
    (d : Configuration n → ℝ) (C : ℝ) (hC : ∀ σ, |d σ| ≤ C) :
    (∫ z, F (historyObservation (k+2-i) (u-i) z.1) * d z.2
      ∂vectorTailPosteriorLaw s β t x.1 x.2 (k+2-i)) =
        vectorFiniteFutureExpectation s β t i u
          (fun y => F y * vectorBackwardMean s β t d u y) x := by
  let J := k+2-i
  let T := u-i
  let P := vectorTailPosteriorLaw s β t x.1 x.2 J
  let f := fun j : ℕ => vectorBackwardMean s β t d (i+j)
  have hj : i+J=k+2 := by dsimp [J]; omega
  have ht : i+T=u := by dsimp [T]; omega
  have hT : T ≤ J := by dsimp [T,J]; omega
  have hf (j : ℕ) : Measurable (f j) := measurable_vectorBackwardMean s β t d _
  have hfb (j : ℕ) (y : VectorState n) : |f j y| ≤ C :=
    abs_vectorBackwardMean_le s β t d C hC _ y
  have hfg (y : VectorState n) : |F y*f T y| ≤ B*C := by
    rw [abs_mul]
    exact mul_le_mul (hB y) (hfb T y) (abs_nonneg _) ((abs_nonneg _).trans (hB y))
  let G := fun z : FiniteHistory (VectorState n) J × Configuration n =>
    F (historyObservation J T z.1)*d z.2
  have hGm : Measurable G := (hF.comp ((measurable_historyObservation J T).comp measurable_fst)).mul
    ((measurable_of_finite d).comp measurable_snd)
  have hGi : Integrable G P := Integrable.of_bound hGm.aestronglyMeasurable (B*C) <|
    .of_forall fun z => by
      simp only [G,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hB _) (hC _) (abs_nonneg _)
        ((abs_nonneg (F (historyObservation J T z.1))).trans (hB _))
  have he : (∫ z, G z ∂P) =
      ∫ h, F (historyObservation J T h)*f J (h (Fin.last J))
        ∂vectorTailFieldLaw s β t x.1 x.2 J := by
    unfold P vectorTailPosteriorLaw
    rw [Measure.integral_compProd hGi]
    apply integral_congr_ae
    exact .of_forall fun h => by
      let r := h (Fin.last J)
      change (∫ σ, F (historyObservation J T h)*d σ
        ∂terminalLaw (vectorTerminalExponent n β t r.1 r.2)) = F (historyObservation J T h)*f J r
      rw [integral_const_mul,integral_terminalLaw]
      unfold f
      rw [hj,vectorBackwardMean_terminal]
  change (∫ z, G z ∂P) = _
  rw [he]
  let K := fun j => vectorProfileKernel (n := n) s β t (i+j)
  have hK (j : ℕ) : IsMarkovKernel (K j) := vectorProfileKernel_markov s β t _
  have hLaw : vectorTailFieldLaw s β t x.1 x.2 J =
      finiteHistoryLaw (Measure.dirac x) K J := by
    unfold vectorTailFieldLaw K
    have hi' : k+2-J=i := by omega
    rw [hi',Prod.eta]
  have hBack (j : ℕ) (y : VectorState n) : f j y = ∫ z, f (j+1) z ∂K j y := by
    simpa only [f,K,Nat.add_assoc] using vectorBackwardMean_kernel s β t d (i+j) y
  rw [hLaw,integral_history_backward_pairing (Measure.dirac x) K hK f hf C hfb
      hBack J T hT F hF B hB,← hLaw]
  let Q : VectorState n → ℝ := fun y => F y * f T y
  have hQ : Measurable Q := hF.mul (hf T)
  have he' := integral_tailField_observation s β t i u hi hu x Q hQ (B*C) hfg
  have hQ' : Q = fun y => F y * vectorBackwardMean s β t d u y := by
    funext y
    simp only [Q,f,ht]
  rw [hQ'] at he'
  change _ = vectorFiniteFutureExpectation s β t i u
    (fun y => F y * vectorBackwardMean s β t d u y) x
  simp only [f,ht]
  exact he'

theorem finiteMarked_future_pairing (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (i u : ℕ) (hi : i ≤ u) (hu : u ≤ k+2)
    (F : VectorState n → ℝ) (hF : Measurable F) (B : ℝ≥0) (hB : ∀ y, ‖F y‖ ≤ B)
    (d : Configuration n → ℝ) (C : ℝ≥0) (hC : ∀ σ, ‖d σ‖ ≤ C)
    (H : VectorDisorderBrownianSample n → ℝ) (A : ℝ≥0) (hA : ∀ ω, ‖H ω‖ ≤ A)
    (hH : Measurable[vectorBrownianFiltration n (s.q i).toNNReal] H) :
    let X := fun j (ω : VectorDisorderBrownianSample n) => vectorFiniteJointState s β t ht.le (s.q j).toNNReal ω
    (∫ z, H z.1 * F (X u z.1) * d z.2 ∂vectorFiniteSpinPathLaw s β t a ht.le) =
      ∫ ω, H ω * (∫ z, F (historyObservation (k+2-i) (u-i) z.1) * d z.2
        ∂vectorTailPosteriorLaw s β t (X i ω).1 (X i ω).2 (k+2-i))
      ∂vectorFiniteDisorderTilt s β t a := by
  let X := fun j (ω : VectorDisorderBrownianSample n) => vectorFiniteJointState s β t ht.le (s.q j).toNNReal ω
  let W := fun ω => H ω * F (X u ω)
  let Q := fun y => F y * vectorBackwardMean s β t d u y
  have hXu : Measurable[vectorBrownianFiltration n (s.q u).toNNReal] (X u) :=
    adapted_vectorFiniteJointState s β t ht.le _
  have hHu := hH.mono ((vectorBrownianFiltration n).mono
    (Real.toNNReal_mono (s.q_mono' u hu i hi))) le_rfl
  have hW : Measurable[vectorBrownianFiltration n (s.q u).toNNReal] W :=
    hHu.mul (hF.comp hXu)
  have hWb (ω : VectorDisorderBrownianSample n) : ‖W ω‖ ≤ ((A*B : ℝ≥0):ℝ) := by
    unfold W
    rw [NNReal.coe_mul,norm_mul]
    exact mul_le_mul (hA ω) (hB _) (norm_nonneg _) A.coe_nonneg
  have hQ : Measurable Q := hF.mul (measurable_vectorBackwardMean s β t d u)
  have hCb (σ : Configuration n) : |d σ| ≤ (C:ℝ) := hC σ
  have hBb (y : VectorState n) : |F y| ≤ (B:ℝ) := hB y
  have hQb (y : VectorState n) : ‖Q y‖ ≤ ((B*C : ℝ≥0):ℝ) := by
    unfold Q
    rw [NNReal.coe_mul,norm_mul,Real.norm_eq_abs (vectorBackwardMean s β t d u y)]
    exact mul_le_mul (hB y) (abs_vectorBackwardMean_le s β t d C hCb u y) (abs_nonneg _) B.coe_nonneg
  let L := fun z : VectorDisorderBrownianSample n × Configuration n => W z.1*d z.2
  have hL : Measurable L :=
    ((hW.mono ((vectorBrownianFiltration n).le _) le_rfl).comp measurable_fst).mul
      ((measurable_of_finite d).comp measurable_snd)
  have hLb (z : VectorDisorderBrownianSample n × Configuration n) :
      ‖L z‖ ≤ ((A*B*C:ℝ≥0):ℝ) := by
    unfold L
    rw [NNReal.coe_mul,norm_mul]
    exact mul_le_mul (hWb z.1) (hC z.2) (norm_nonneg _) (by positivity)
  have hMean (ω : VectorDisorderBrownianSample n) :
      terminalMean (vectorTerminalExponent n β t ω.1 (vectorFiniteState s β t ht.le 1 ω))
        (fun σ => L (ω,σ)) =
          W ω*terminalMean (vectorTerminalExponent n β t ω.1
            (vectorFiniteState s β t ht.le 1 ω)) d := by
    simp only [L,terminalMean,Finset.mul_sum,mul_left_comm]
  change (∫ z, L z ∂vectorFiniteSpinPathLaw s β t a ht.le) = _
  rw [integral_vectorFiniteSpinPathLaw_bounded s β t a ht.le L hL _ hLb]
  simp only [hMean]
  rw [vectorFinite_terminal_mean_pairing_past s β t a hβ ht d u hu W hW _ hWb]
  have e := vectorFinite_future_weighted_pairing_tilt s β t a hβ ht i u hi hu
    Q hQ _ hQb H hH A hA
  have e' : (fun ω => W ω*vectorBackwardMean s β t d u (X u ω)) =
      fun ω => H ω*Q (X u ω) := by funext ω; dsimp only [W,Q]; ring
  change (∫ ω, W ω*vectorBackwardMean s β t d u (X u ω) ∂vectorFiniteDisorderTilt s β t a) = _
  rw [e',e]
  apply integral_congr_ae
  exact .of_forall fun ω => congrArg (fun r : ℝ => H ω*r)
      (integral_tailPosterior_node_spin s β t i u hi hu (X i ω) F hF B hBb d C hCb).symm

end
end SKSharp.Energy
