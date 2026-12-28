module
public import SKUpper.W.K_III_1_5_a2dec2ffd4a6.Main
import all SKUpper.W.K_III_1_5_a2dec2ffd4a6.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory QuantitativePaper Set SKUpper
open scoped ENNReal BigOperators

namespace SKSharp
noncomputable section

open private independentPairHistory_exists pairLevels pairOriginal graftValue_retime_measurable_bounded
  integrable_of_measurable_bounded realizeRows oldPairAppend oldPairAppend_geometry rankedSourceIntegrable_of_measurable_bounded
  rankMark rankMark_choice rankMark_none rankMark_some choiceRank from SKUpper.W.K_III_1_5_a2dec2ffd4a6.Main

private theorem independent_attachment_at_time {D : Trial} (hρ : 0 < D.ρ) :
    ∃ I : ℝ → HistoryTree 2,
      (∀ w, let J := I w
        ∃ z, J.skeleton.level z = freeQuantile D w ∧
          addressMeet J.skeleton (J.skeleton.terminal 0, 1) (J.skeleton.terminal 1, 1) = freeQuantile D w ∧
          (∀ i, i = 0 ∨ i = z ∨ i = J.skeleton.terminal 0 ∨ i = J.skeleton.terminal 1) ∧
          J.nextMark = 1 ∧ J.marks = [⟨0, some w, z⟩]) ∧
      ∀ (k : ℕ) (H : HistoryTree k) ζ color (P : SourceTest D k),
        Integrable (fun w => originalTestValue D ζ H.original P *
          graftValue D ζ color (pairGraft (I w).original) (fun _ => 1)) (freeRanks D.s) := by
  let h := fun w : ℝ => independentPairHistory_exists (freeQuantile D w) w
  let I := fun w => (h w).choose
  have horig (w) : (I w).original = pairOriginal (freeQuantile D w) := (h w).choose_spec.choose_spec.1
  refine ⟨I, fun w => ⟨_, (h w).choose_spec.choose_spec.2⟩, ?_⟩
  intro k H ζ color P
  simp_rw [horig]
  apply Integrable.const_mul
  let q (w : ℝ) := pairLevels (freeQuantile D w)
  have hq (j) : Measurable (q · j) := by
    rcases j with _ | _ | j
    · exact measurable_const
    · exact QuantitativeFollowup.parisiFreeQuantile_measurable _ _
    · exact measurable_const
  let A := pairGraft (pairOriginal 0)
  have h := graftValue_retime_measurable_bounded D hρ ζ color A
    (fun _ => 1) q hq (fun w => (pairOriginal (freeQuantile D w)).schedule)
  let _ : IsFiniteMeasure (freeRanks D.s) := Real.isFiniteMeasure_restrict_Ioo _ _
  exact integrable_of_measurable_bounded _ h.1 h.2

theorem realizeTrialRows (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} (H : HistoryTree k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A ∧
      ∀ ζ color P, RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) := by
  classical
  let old (i : Fin k) := realizeRows D hρ H (.old i) id (fun _ => .inl 0) (fun _ => 0)
    measurable_id measurable_const measurable_const
  let sep := realizeRows D hρ H .separate Prod.fst Prod.snd (fun _ => 0)
    measurable_fst measurable_snd measurable_const
  let same := realizeRows D hρ H .same id (fun _ => .inl 0) (fun _ => 0)
    measurable_id measurable_const measurable_const
  let branch := realizeRows D hρ H .branch Prod.fst (fun _ => .inl 0) Prod.snd
    measurable_fst measurable_const measurable_snd
  obtain ⟨I,hI,hItest⟩ := independent_attachment_at_time hρ
  let A : AddressedSource D H := {
    oldPair := oldPairAppend H
    oldFresh := fun i => (old i).choose
    separate := fun b c => sep.choose (b,c)
    same := same.choose
    branch := fun b r => branch.choose (b,r)
    independent := I }
  refine ⟨A,?_,?_⟩
  · refine ⟨oldPairAppend_geometry H,?_,?_,?_,?_,fun w _ => hI w⟩
    · intro i b hb
      obtain ⟨v,w,h,hm⟩ := (old i).choose_spec.1 b ⟨hb,trivial⟩
      refine ⟨v,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
      change AppendMarks ((old i).choose b) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) none) at hm
      rw [rankMark_choice,rankMark_none,List.append_nil] at hm
      exact hm
    · intro b c hb hc
      obtain ⟨v,w,h,hm⟩ := sep.choose_spec.1 (b,c) ⟨hb,hc⟩
      obtain ⟨hh,hc',hf,hs,hd,ho⟩ := h
      refine ⟨v,w,hh,hc',hf,hs,hd,ho,?_⟩
      change AppendMarks (sep.choose (b,c)) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) (choiceRank w c)) at hm
      rw [rankMark_choice,rankMark_choice] at hm
      exact hm
    · intro b hb
      obtain ⟨v,w,h,hm⟩ := same.choose_spec.1 b ⟨hb,trivial⟩
      obtain ⟨hh,hf,hs,hd,ho⟩ := h
      refine ⟨v,hh,hf,hs,hd,ho,?_⟩
      change AppendMarks (same.choose b) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) none) at hm
      rw [rankMark_choice,rankMark_none,List.append_nil] at hm
      exact hm
    · intro b r hb _ hr
      obtain ⟨v,w,h,hm⟩ := branch.choose_spec.1 (b,r) ⟨hb,hr⟩
      obtain ⟨hh,hx,hl,hz,hp,hf,hs,hd,ho⟩ := h
      refine ⟨v,w,hh,hx,hl,hz,hp,hf,hs,hd,ho,?_⟩
      change AppendMarks (branch.choose (b,r)) (rankMark H.nextMark (choiceRank v b) ++
        rankMark (H.nextMark+1) (some (r,w))) at hm
      rw [rankMark_choice,rankMark_some] at hm
      exact hm
  · intro ζ color P
    let F := rankedSourceTests D A ζ color P
    let G := { F with independent := fun _ => 0 }
    have h := rankedSourceIntegrable_of_measurable_bounded D H.skeleton G
      (fun i => (old i).choose_spec.2 ζ color P) (sep.choose_spec.2 ζ color P)
      (same.choose_spec.2 ζ color P) (branch.choose_spec.2 ζ color P)
      ⟨measurable_const,0,fun _ => (abs_zero).le⟩
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hItest k H ζ color P⟩

theorem sourceRealization_at_time (D : Trial) (hρ : 0 < D.ρ) :
    ∃ A : SourceChoices D, RealizedSourceChoices D A := by
  let h := fun k (H : HistoryTree k) => realizeTrialRows D hρ H
  exact ⟨fun k H => (h k H).choose,fun k H _ => (h k H).choose_spec⟩

end
end SKSharp
