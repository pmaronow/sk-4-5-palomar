module
public import FlankStep
public import Maximum

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {I Ω : Type*} [LinearOrder I] {m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {m : I → MeasurableSpace Ω} {F : I → Ω → ℝ}
  {n : ℕ} {B C : ℝ} {G : Ω → ℝ}

omit [LinearOrder I] [IsProbabilityMeasure P] in
lemma sup_range (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C) {s : Finset I} (hs : s.Nonempty)
    (ω : Ω) : s.sup' hs F ω ∈ Icc (0:ℝ) C := by
  rw [Finset.sup'_apply]
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' hs (fun i => F i ω)
  rw [h]
  exact hb i ω

omit [LinearOrder I] in
lemma sup_bounded (hf : ∀ i, Measurable (F i))
    (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C) {s : Finset I} (hs : s.Nonempty) :
    MemLp (s.sup' hs F) ⊤ P := by
  refine MemLp.of_bound (Finset.measurable_sup' hs (fun i _ => hf i)).aestronglyMeasurable
    C (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sup_range hb hs ω).1]
  exact (sup_range hb hs ω).2

omit [LinearOrder I] in
lemma measurable_sup {m' : MeasurableSpace Ω} {s : Finset I} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Measurable[m'] (F i)) : Measurable[m'] (s.sup' hs F) :=
  Finset.measurable_sup' hs hf

theorem finite (hm : Monotone m) (h₀ : ∀ i, m i ≤ m₀)
    (hf : ∀ i, Measurable[m i] (F i)) (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C)
    (hg : MomentBound P (n+2) G B) (hd : ∀ i, Tested P (m i) (F i) G)
    (s : Finset I) (hs : s.Nonempty) :
    MomentBound P (n+2) (s.sup' hs F) (2*B) := by
  have hf' (i) := (hf i).mono (h₀ _) le_rfl
  refine Credit.finish ?_ (sup_bounded hf' hb hs) (fun ω => (sup_range hb hs ω).1) hg
  induction s using Finset.induction_on_max with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert i s hi ih =>
    have hn (ω) := (hb i ω).1
    have hu : MemLp (F i) ⊤ P := MemLp.of_bound (hf' i).aestronglyMeasurable C
      (.of_forall fun ω => (Real.norm_of_nonneg (hn ω)).trans_le (hb i ω).2)
    rcases s.eq_empty_or_nonempty with he|hs'
    · subst s
      have h := (Credit.zero P n G).step (memLp_const _) (fun _ => le_rfl)
        measurable_const hu hn (hf i) hg.bounded (hd i)
      change Credit P n (({i} : Finset I).sup' (Finset.singleton_nonempty _) F) G
      rw [Finset.sup'_singleton]
      simpa only [max_eq_left (hn _)] using h
    rw [Finset.sup'_insert hs']
    have hsup : Measurable[m i] (s.sup' hs' F) :=
      measurable_sup hs' fun j hj => (hf j).mono (hm (hi j hj).le) le_rfl
    exact (ih hs').step (sup_bounded hf' hb hs') (fun ω => (sup_range hb hs' ω).1)
      hsup hu hn (hf i) hg.bounded (hd i)

variable [TopologicalSpace I] [TopologicalSpace.SeparableSpace I] [Nonempty I] [CompactSpace I]

theorem maximal (hm : Monotone m) (h₀ : ∀ i, m i ≤ m₀)
    (hf : ∀ i, Measurable[m i] (F i)) (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C)
    (hc : ∀ ω, Continuous (fun i => F i ω))
    (hg : MomentBound P (n+2) G B) (hd : ∀ i, Tested P (m i) (F i) G) :
    MomentBound P (n+2) (peak F) (2*B) := by
  have hf' (i) := (hf i).mono (h₀ _) le_rfl
  have hn (ω) : 0 ≤ peak F ω := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hb i ω).1.trans (le_ciSup (f := fun i => F i ω)
      ⟨C,forall_mem_range.mpr fun i => (hb i ω).2⟩ i)
  refine ⟨MemLp.of_bound (peakMeas hc hf').aestronglyMeasurable C (.of_forall fun ω => ?_),
    mul_nonneg (by norm_num) hg.nonneg,?_⟩
  · rw [Real.norm_of_nonneg (hn _)]
    exact ciSup_le fun i => (hb i ω).2
  simp_rw [abs_of_nonneg (hn _)]
  refine peakIntegral hc hf' (U := C) (fun ω i =>
    (abs_of_nonneg (hb i ω).1).trans_le (hb i ω).2) _ ?_
  intro s hs
  have h := (finite hm h₀ hf hb hg hd s hs).bound
  simpa only [abs_of_nonneg (sup_range hb hs _).1] using h

end
end SKSharp.Flank
