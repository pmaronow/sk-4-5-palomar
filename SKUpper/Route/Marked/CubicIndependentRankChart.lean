module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.Marked.GenealogyIndependent
public import SKUpper.Route.SplitIndependentRankKernel

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace SKUpper.Route.MarkedHeat

open SKUpper.Marked.NativeSchedule (HistoryFamily interpolateLevels SameTopology timeOne timeZero)

structure IndependentRankCertificate (H : HistoryTree 2) (q : Level) (w : ℝ) where
  split : Fin (H.vertices+1)
  level : H.skeleton.level split = q
  meet : addressMeet H.skeleton (H.skeleton.terminal 0, 1) (H.skeleton.terminal 1, 1) = q
  vertices : ∀ i, i = 0 ∨ i = split ∨ i = H.skeleton.terminal 0 ∨ i = H.skeleton.terminal 1
  nextMark : H.nextMark = 1
  marks : H.marks = [⟨0, some w, split⟩]

def independentRankCertificate_of_source {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (w : ℝ)
    (hw : w ∈ Ioo 0 (1-D.s)) :
    IndependentRankCertificate (A.independent w) (freeQuantile D w) w := by
  let h := geo.2.2.2.2.2 w hw
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2⟩

private def levels (q : Level) : Fin 3 → Level := ![0,q,1]

private theorem level_order (a b : Level) (h₀ : a = 0 ↔ b = 0) (h₁ : a = 1 ↔ b = 1)
    (i j : Fin 3) : levels a i ≤ levels a j ↔ levels b i ≤ levels b j := by
  have hzero (q : Level) : q ≤ 0 ↔ q = 0 :=
    ⟨fun h => le_antisymm h q.property.1, fun h => h.le⟩
  have hone (q : Level) : 1 ≤ q ↔ q = 1 :=
    ⟨fun h => le_antisymm q.property.2 h, fun h => h.ge⟩
  fin_cases i <;> fin_cases j <;>
    simp [levels, hzero, hone, h₀, h₁]
  exact iff_of_true a.property.2 b.property.2

theorem independentRankChart_exists (D : Trial) (q₀ : Level) (s : Set ℝ)
    (sameStratum : ∀ w : s,
      (q₀ = 0 ↔ freeQuantile D w = 0) ∧ (q₀ = 1 ↔ freeQuantile D w = 1)) :
    ∃ F : HistoryFamily s 2, ∀ w : s,
      Nonempty (IndependentRankCertificate (F.history w) (freeQuantile D w) w) := by
  let P := IndependentGenealogy.pair q₀ 0
  let q (w : s) := freeQuantile D w
  have hq : Measurable q :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_subtype_coe
  have hm (i : Fin 3) : Measurable (fun w : s => levels (q w) i) := by
    fin_cases i
    · exact measurable_const
    · exact hq
    · exact measurable_const
  obtain ⟨e, he, hme⟩ := interpolateLevels (levels q₀) (fun w : s => levels (q w)) hm
    (fun w => level_order q₀ (q w) (sameStratum w).1 (sameStratum w).2)
    0 2 rfl rfl (fun _ => rfl) (fun _ => rfl)
  let rank (w : s) (n : ℕ) := if n=0 then (w:ℝ) else 0
  let F : HistoryFamily s 2 := ⟨P.history, e, hme, rank, fun n => by
    by_cases hn : n=0
    · simpa only [rank, hn, ite_true] using (measurable_subtype_coe : Measurable (Subtype.val : s → ℝ))
    · simp only [rank, hn, ite_false]
      exact measurable_const⟩
  refine ⟨F, fun w => ⟨?_⟩⟩
  have heq : e w q₀ = q w := he w 1
  let T := P.history.skeleton
  let U := (F.history w).skeleton
  have htop : SameTopology (e w) T U := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨P.split, (congrArg (e w) P.level).trans heq, ?_, P.vertices, P.nextMark, ?_⟩
  · have h := htop.meet (T.terminal 0, 1) (T.terminal 1, 1)
    calc
      _ = e w (addressMeet T (T.terminal 0,1) (T.terminal 1,1)) := by
        simpa only [SKUpper.Marked.NativeSchedule.timePoint, timeOne] using h
      _ = _ := (congrArg (e w) P.meet).trans heq
  · change P.history.marks.map (SKUpper.Marked.NativeSchedule.shiftMark (rank w)) = _
    rw [P.marks]
    rfl

theorem independentRankChart_three (D : Trial) :
    (∃ F : HistoryFamily {w : ℝ | freeQuantile D w = 0} 2, ∀ w,
      Nonempty (IndependentRankCertificate (F.history w) (freeQuantile D w) w)) ∧
    (∃ F : HistoryFamily {w : ℝ | 0 < freeQuantile D w ∧ freeQuantile D w < 1} 2, ∀ w,
      Nonempty (IndependentRankCertificate (F.history w) (freeQuantile D w) w)) ∧
    (∃ F : HistoryFamily {w : ℝ | freeQuantile D w = 1} 2, ∀ w,
      Nonempty (IndependentRankCertificate (F.history w) (freeQuantile D w) w)) := by
  let mid : Level := ⟨1/2, by norm_num⟩
  have hMid₀ : 0 < mid := by change (0 : ℝ) < 1/2; norm_num
  have hMid₁ : mid < 1 := by change (1/2 : ℝ) < 1; norm_num
  refine ⟨independentRankChart_exists D 0 _ ?_, independentRankChart_exists D mid _ ?_,
    independentRankChart_exists D 1 _ ?_⟩
  · intro w
    simp [show freeQuantile D w = 0 from w.property]
  · intro w
    exact ⟨iff_of_false hMid₀.ne' w.property.1.ne', iff_of_false hMid₁.ne w.property.2.ne⟩
  · intro w
    simp [show freeQuantile D w = 1 from w.property]

end SKUpper.Route.MarkedHeat
