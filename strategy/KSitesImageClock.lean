module
public import WeakClock
public import KSitesProjection
public import KCompactTrialClock
public import KClockKnot

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

def trialClockEquiv (D : Trial) (clock : WeakClock D) : ClockLevel ≃ₜ ClockLevel :=
  Classical.choose clock.2.2.2.1

theorem trialClockEquiv_eq (D : Trial) (clock : WeakClock D) :
    (trialClockEquiv D clock : ClockLevel → ClockLevel) = varianceMap D :=
  funext (Classical.choose_spec clock.2.2.2.1)

theorem trialClockEquiv_strictMono (D : Trial) (clock : WeakClock D) :
    StrictMono (trialClockEquiv D clock) :=
  trialClockEquiv_eq D clock ▸ clock.2.2.2.2.1

theorem trialClockEquiv_symm_strictMono (D : Trial) (clock : WeakClock D) :
    StrictMono (trialClockEquiv D clock).symm := by
  intro p q hpq
  have h := (trialClockEquiv_strictMono D clock).lt_iff_lt (a := (trialClockEquiv D clock).symm p)
    (b := (trialClockEquiv D clock).symm q)
  exact h.mp (by simpa only [Homeomorph.apply_symm_apply] using hpq)

mutual
  theorem CompactTree.retime_comp (g h : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).retimeClocks h = T.retimeClocks (h ∘ g) := by
    cases T with
    | leaf A => rfl
    | fork p cs => simp only [CompactTree.retimeClocks,Function.comp_apply,CompactForest.retime_comp]
  termination_by structural T

  theorem CompactForest.retime_comp (g h : ClockLevel → ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks g).retimeClocks h = cs.retimeClocks (h ∘ g) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks,CompactTree.retime_comp,CompactForest.retime_comp]
  termination_by structural cs
end

theorem CompactTree.retime_unwarp (D : Trial) (clock : WeakClock D) (T : CompactTree X) :
    (T.retimeClocks (varianceMap D)).retimeClocks (trialClockEquiv D clock).symm = T := by
  rw [CompactTree.retime_comp]
  apply T.retime_eq_of_fixed
  intro q _
  rw [← trialClockEquiv_eq D clock,Function.comp_apply,Homeomorph.symm_apply_apply]

theorem CompactTree.retime_warp (D : Trial) (clock : WeakClock D) (T : CompactTree X) :
    (T.retimeClocks (trialClockEquiv D clock).symm).retimeClocks (varianceMap D) = T := by
  rw [CompactTree.retime_comp]
  apply T.retime_eq_of_fixed
  intro q _
  rw [← trialClockEquiv_eq D clock,Function.comp_apply,Homeomorph.apply_symm_apply]

mutual
  theorem Rearranged.retime (g : ClockLevel → ClockLevel) {T U : CompactTree X} (h : Rearranged T U) :
      Rearranged (T.retimeClocks g) (U.retimeClocks g) := by
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | inside p l r _ ih =>
      simpa only [CompactTree.retimeClocks,CompactForest.retime_append,CompactForest.retimeClocks] using
        (Rearranged.inside (g p) (l.retimeClocks g) (r.retimeClocks g) ih)
    | swap p l a b r =>
      simpa only [CompactTree.retimeClocks,CompactForest.retime_append] using
        (Rearranged.swap (g p) (l.retimeClocks g) (a.retimeClocks g) (b.retimeClocks g) (r.retimeClocks g))
    | flat p l b r =>
      simpa only [CompactTree.retimeClocks,CompactForest.retime_append,CompactForest.retimeClocks] using
        (Rearranged.flat (g p) (l.retimeClocks g) (b.retimeClocks g) (r.retimeClocks g))
end

end
end SKSharp.Heat

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames
variable {O : Type} [Fintype O]

def scalarClockResponse (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) : ℝ :=
  if T.labels.Nodup ∧ ¬T.shareLeaf (mark i false) (mark i true) then
    clipped D ht G i (T.retimeClocks (trialClockEquiv D clock).symm)
  else 0

omit [Fintype O] in
theorem scalarClockResponse_on_physical (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O))
    (ho : T.orderedForks) (hn : T.labels.Nodup) :
    scalarClockResponse D clock ht G i (T.retimeClocks (varianceMap D)) =
      if T.shareLeaf (mark i false) (mark i true) then 0 else response D ht G i T := by
  unfold scalarClockResponse
  rw [CompactTree.retime_labels,CompactTree.retime_shareLeaf,CompactTree.retime_unwarp]
  by_cases h : T.shareLeaf (mark i false) (mark i true)
  · simp only [h,not_true_eq_false,and_false,ite_false,ite_true]
  · simp only [h,not_false_eq_true,and_true,hn,ite_true,ite_false,
       clipped_ordered D ht G i T (Deletion.from_strict ho)]

omit [Fintype O] in
theorem scalarClockResponse_continuous_shape (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactShape (Name O)) :
    Continuous (fun p : clocks T => scalarClockResponse D clock ht G i (CompactShape.realize T p)) := by
  unfold scalarClockResponse
  simp only [CompactShape.labels_realize,CompactShape.shareLeaf_realize]
  split_ifs
  · have h := (continuous_clipped_shape D ht G i T).comp
      (continuous_mapClocks (trialClockEquiv D clock).symm.continuous T)
    simpa only [Function.comp_def,realize_mapClocks_retime] using h
  · exact continuous_const

theorem scalarClockResponse_ready (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    Deletion.Ready (scalarClockResponse D clock ht G i) where
  stable := by
    intro T U h
    unfold scalarClockResponse
    rw [←h.labels,←h.share (mark i false) (mark i true)]
    split_ifs with hcond
    · exact clipped_rearranged D ht G i _ _ (h.retime _) (by simpa only [CompactTree.retime_labels] using hcond.1)
    · rfl
  meas := by
    intro T
    let _ : BorelSpace (clocks T) := clockBorel T
    exact (scalarClockResponse_continuous_shape D clock ht G i T).measurable.comp measurable_snd
  bound := by
    obtain ⟨K,hK,hB⟩ := (clipped_admissible D ht G i).bdd
    intro _
    refine ⟨K,hK,fun T _ => ?_⟩
    unfold scalarClockResponse
    split_ifs with h
    · exact hB _
    · simpa only [norm_zero] using hK

theorem scalarClockResponse_same_trim (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (T U : CompactTree (Name O)) (hTo : T.orderedForks) (hUo : U.orderedForks)
    (hT : T.labels.Nodup) (hU : U.labels.Nodup)
    (hTM : ∀ z ∈ movingObserved a b i, z∈T.labels) (hUM : ∀ z ∈ movingObserved a b i, z∈U.labels)
    (he : T.trimKeep (fun z => z∈movingObserved a b i) = U.trimKeep (fun z => z∈movingObserved a b i))
    (hShare : T.shareLeaf (mark i false) (mark i true) ↔ U.shareLeaf (mark i false) (mark i true)) :
    scalarClockResponse D clock ht G i T = scalarClockResponse D clock ht G i U := by
  unfold scalarClockResponse
  simp only [hT,hU,true_and,←hShare]
  split_ifs
  · rfl
  · apply moving_clipped_eq_of_same_trim D ht G a b hG i
    · exact T.ordered_retime (trialClockEquiv_symm_strictMono D clock) hTo
    · exact U.ordered_retime (trialClockEquiv_symm_strictMono D clock) hUo
    · rwa [CompactTree.retime_labels]
    · rwa [CompactTree.retime_labels]
    · intro z hz
      rw [CompactTree.retime_labels]
      exact hTM z hz
    · intro z hz
      rw [CompactTree.retime_labels]
      exact hUM z hz
    · rw [CompactTree.retime_trim,CompactTree.retime_trim,he]

end
end SKSharp.Heat.Sites
