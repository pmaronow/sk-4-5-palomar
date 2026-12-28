module
public import ShortThermalTensor
public import ShortThermalFinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativeFollowup QuantitativePaper
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat
noncomputable section

variable {X S : Type} {Z : Type*} {n : ℕ}

def indexedForestShape : {k : ℕ} → (Fin k → CompactShape X) → CompactForestShape X
  | 0, _ => .nil
  | _+1, T => .cons (T 0) (indexedForestShape (fun i => T i.succ))

def indexedForestClocks : {k : ℕ} → (T : Fin k → CompactShape X) →
    (∀ i, clocks (T i)) → forestClocks (indexedForestShape T)
  | 0, _, _ => ()
  | _+1, T, q => (q 0,indexedForestClocks (fun i => T i.succ) (fun i => q i.succ))

def readForestIndices : {k : ℕ} → (T : Fin k → CompactShape X) →
    (∀ i, Outcome S (T i) → Z) → ForestOutcome S (indexedForestShape T) → Fin k → Z
  | 0, _, _, _, i => i.elim0
  | _+1, T, f, x, i => Fin.cases (f 0 x.1)
      (readForestIndices (fun j => T j.succ) (fun j => f j.succ) x.2) i

theorem readForestIndices_measurable [MeasurableSpace S] [MeasurableSpace Z] {k : ℕ}
    (T : Fin k → CompactShape X) (f : ∀ i, Outcome S (T i) → Z) (hf : ∀ i, Measurable (f i)) :
    Measurable (readForestIndices T f) := by
  induction k with
  | zero => exact Measurable.of_eval fun i : Fin 0 => i.elim0
  | succ k ih =>
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hf 0).comp measurable_fst
    · exact ((measurable_pi_apply j).comp (ih _ _ (fun z => hf z.succ))).comp measurable_snd

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
theorem indexedForest_map (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Finite Z] {k : ℕ}
    (T : Fin k → CompactShape X) (q : ∀ i, clocks (T i))
    (f : ∀ i, Outcome (Configuration n) (T i) → Z) (hf : ∀ i, Measurable (f i))
    (z : AnisotropicObservationState n) :
    (forestKernel D μ a (indexedForestShape T) (indexedForestClocks T q) z).map (readForestIndices T f) =
      Measure.pi (fun i => (kernel D μ a (T i) (q i) z).map (f i)) := by
  induction k with
  | zero =>
    have hMP (i : Fin 0) : IsProbabilityMeasure ((kernel D μ a (T i) (q i) z).map (f i)) := i.elim0
    symm
    apply Measure.pi_eq
    intro A hA
    have e : Set.pi univ A = univ := by ext x; simp
    rw [e]
    simp only [indexedForestShape, indexedForestClocks, forestKernel, Kernel.const_apply,
      Measure.map_apply (readForestIndices_measurable T f hf) MeasurableSet.univ, preimage_univ,
      measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    let U := fun i : Fin k => T i.succ
    let v : ∀ i, clocks (U i) := fun i => q i.succ
    let g : ∀ i, Outcome (Configuration n) (U i) → Z := fun i => f i.succ
    let Q := forestKernel D μ a (indexedForestShape U) (indexedForestClocks U v)
    let A := kernel D μ a (T 0) (q 0)
    let H := readForestIndices U g
    let _ : IsMarkovKernel Q := forestKernel_markov _ _ _ _ _
    let _ : IsMarkovKernel A := kernel_markov _ _ _ _ _
    have hi (i : Fin (k+1)) : IsProbabilityMeasure ((kernel D μ a (T i) (q i) z).map (f i)) := by
      let _ := kernel_markov D μ a (T i) (q i)
      exact (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
    symm
    apply Measure.pi_eq
    intro E hE
    have hR : Measurable (readForestIndices T f) := readForestIndices_measurable T f hf
    have hH : Measurable H := readForestIndices_measurable U g (fun i => hf i.succ)
    have he : (readForestIndices T f) ⁻¹' (Set.pi univ E) =
        (f 0 ⁻¹' E 0) ×ˢ (H ⁻¹' (Set.pi univ fun i => E i.succ)) := by
      ext x
      change _ ↔ f 0 x.1 ∈ E 0 ∧ H x.2 ∈ Set.pi univ (fun i => E i.succ)
      simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_succ, readForestIndices,
        Fin.cases_zero, Fin.cases_succ]
      rfl
    change ((A ×ₖ Q) z).map (readForestIndices T f) (Set.pi univ E) = _
    rw [Measure.map_apply hR (MeasurableSet.univ_pi hE), he, Kernel.prod_apply]
    change ((A z).prod (Q z)) ((f 0 ⁻¹' E 0) ×ˢ (H ⁻¹' (Set.pi univ (fun i => E i.succ)))) = _
    rw [Measure.prod_prod, Fin.prod_univ_succ, ← Measure.map_apply (hf 0) (hE 0),
      ← Measure.map_apply hH (MeasurableSet.univ_pi (fun i => hE i.succ))]
    have hTail : (Q z).map H = Measure.pi (fun i => (kernel D μ a (T i.succ) (q i.succ) z).map (f i.succ)) :=
      ih U v g (fun i => hf i.succ)
    rw [hTail, Measure.pi_pi]

end
end SKSharp.Heat
