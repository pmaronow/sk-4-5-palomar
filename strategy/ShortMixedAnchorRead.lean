module
public import ShortMixedAnchorTensor
public import HeatSpineTerminal

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape MarkedNames
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def CompactTree.anchoredNamed (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (x : X) (T : CompactTree X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) : ℝ :=
  (T.focus x).elim 0 (fun P => P.stem.anchoredNamed D μ s P.terminal M F W)

theorem CompactTree.anchoredNamed_onTrim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (x : X) (T U : CompactTree X) (hT : T.forward 0) (hn : T.labels.Nodup) (hx : x∈T.labels)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ)
    (keep : X → Prop) (hkeep : keep x) (hM : ∀ z∈M,keep z) (hU : T.trimKeep keep=some U) :
    T.anchoredNamed D μ s x M F W=U.anchoredNamed D μ s x M F W := by
  obtain ⟨P,hP,hEqu,hA,hS⟩ := T.focus_of_nodup x hn hx
  have hSides : P.stem.sideOrdered := by
    rw [hEqu] at hT
    exact ((P.stem.clockOrdered_plug 0 (.leaf P.terminal)).mp hT).2.1
  rw [hEqu] at hU
  have hU' := CompactTree.focus_trim keep x hkeep P.stem P.terminal hA hS U hU
  rw [CompactTree.anchoredNamed,hP,CompactTree.anchoredNamed,hU']
  exact P.stem.anchoredNamed_trimSide D μ s hSides P.terminal M F W keep hM

theorem CompactTree.anchoredNamed_one (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (x : X) (T : CompactTree X) (hT : T.forward 0) (hn : T.labels.Nodup) (hx : x∈T.labels)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hc : ∀ z∈M, T.labels.count z=1) :
    T.anchoredNamed D μ s x M F (fun _ => 1) =
      ∫ σ, F (readNames M (shapeOf T).1 σ) ∂spinLaw D μ s (shapeOf T).1 (shapeOf T).2 := by
  obtain ⟨P,hP,hEqu,_,_⟩ := T.focus_of_nodup x hn hx
  have hClk : P.stem.ordered 0 := (P.stem.clockOrdered_plug 0 (.leaf P.terminal)).mp (hEqu ▸ hT) |>.1
  have hC : ∀ z∈M, (P.stem.plug (.leaf P.terminal)).labels.count z=1 := hEqu ▸ hc
  rw [CompactTree.anchoredNamed,hP,Option.elim_some,P.stem.anchoredNamed_sideLaw D μ s P.terminal M F (fun _ => 1)
    measurable_const (fun _ => norm_one.le) hC]
  simp only [one_mul]
  rw [hEqu]
  exact (P.stem.namedSideSpin_integral D μ s hClk P.terminal M F hC).symm

theorem Spine.anchoredNamed_bound (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W)
    {C B : ℝ} (hC : ∀ a,‖F a‖≤C) (hB : ∀ z,‖W z‖≤B)
    (hc : ∀ z∈M, (S.plug (.leaf A)).labels.count z=1) :
    ‖S.anchoredNamed D μ s A M F W‖≤B*C := by
  rw [S.anchoredNamed_sideLaw D μ s A M F W hW hB hc]
  let _ := S.sideKernel_markov D μ
  let _ : IsProbabilityMeasure (S.sideSpinLaw D μ s) := by unfold Spine.sideSpinLaw; infer_instance
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := S.sideSpinLaw D μ s)
    (.of_forall fun z => (norm_mul _ _).trans_le (mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1.1))))

end
end SKSharp.Heat
