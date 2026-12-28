module
public import EnergyTrimNamed
public import ShortThermalNamedLaw
public import SitesClipped
public import KCompactRetimingTrim

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

open ProbabilityTheory QuantitativePaper QuantitativeFollowup CompactShape

variable {n : ℕ} {M : Finset X}

lemma CompactTree.eval_root (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (T : CompactTree X) (F : (X → Configuration n) → ℝ) :
    T.namedEval D μ s F = ∫ z, ∫ σ, F (readName (shapeOf T).1 σ)
      ∂kernel D μ 0 (shapeOf T).1 (shapeOf T).2 z ∂anisotropicObservationInitialLaw D μ s := by
  let _ := outcomeSingleton (S := Configuration n) (shapeOf T).1
  let _ : IsMarkovKernel (kernel D μ 0 (shapeOf T).1 (shapeOf T).2) := kernel_markov D μ 0 _ _
  simp only [namedEval,spinLaw]
  rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp Integrable.of_finite,Kernel.const_apply]

lemma CompactTree.uniq_count (hn : T.labels.Nodup) (hx : x ∈ T.labels) :
    (shapeLabels (shapeOf T).1).count x = 1 := by
  rw [← labels_realize (shapeOf T).1 (shapeOf T).2,realize_shapeOf]
  exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hn x) (Multiset.count_pos.mpr hx)

lemma CompactTree.trim_preserves (P : X → Prop) (hn : T.labels.Nodup)
    (hU : T.trimKeep P = some U) : U.labels.Nodup ∧ (∀ x ∈ T.labels, P x → x ∈ U.labels) := by
  have hu := CompactTree.trimKeep_labels P T
  rw [hU,Option.elim_some] at hu
  rw [hu]
  exact ⟨hn.filter _,fun _ hx hp => Multiset.mem_filter.mpr ⟨hx,hp⟩⟩

theorem CompactTree.eval_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hT : T.forward 0) (hn : T.labels.Nodup)
    (hM : ∀ x ∈ M, x ∈ T.labels) (hU : T.trimKeep (fun x => x ∈ M) = some U)
    (F : (X → Configuration n) → ℝ)
    (hF : ∀ z z', (∀ x ∈ M, z x = z' x) → F z = F z') :
    T.namedEval D μ s F = U.namedEval D μ s F := by
  obtain ⟨hun,hu⟩ := trim_preserves _ hn hU
  have hum : ∀ x ∈ M, x ∈ U.labels := fun x hx => hu x (hM x hx) hx
  let G (w : Assignment (Configuration n) M) := F (readAssignment w)
  have e (t : CompactShape X) (σ : Outcome (Configuration n) t) : F (readName t σ) = G (readNames M t σ) := by
    apply hF
    intro x hx
    rw [read_mem _ hx]
  rw [eval_root,eval_root]
  apply integral_congr_ae
  filter_upwards with z
  simp only [e]
  exact kernel_named_trim D μ 0 T U hT M G hU (fun _ hx => uniq_count hn (hM _ hx))
    (fun _ hx => uniq_count hun (hum _ hx)) z

end
end SKSharp.Heat
