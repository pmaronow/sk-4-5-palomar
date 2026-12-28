module
public import SitesLinear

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

namespace Deletion.Ready

lemma plug (hf : Ready f) (S : Spine X) : Ready (fun u => f (S.plug u)) := by
  induction S generalizing f with
  | hole => exact hf
  | fork p l S r ih => exact ih (hf.inside p l r)

def truncate (k : ℕ) (f : CompactTree X → ℝ) (T : CompactTree X) :=
  if T.size ≤ k then f T else 0

open CompactShape

lemma admissible (hf : Ready f) (k : ℕ) : Sites.Admissible (truncate k f) := by
  constructor
  · intro t
    simp only [truncate,size_realize]
    by_cases h : t.size ≤ k
    · simp only [ite_eq_left h]
      exact (hf.meas t).comp (show Measurable (fun q : clocks t => ((),q)) from
        measurable_const.prodMk measurable_id)
    · simp only [ite_eq_right h]
      exact measurable_const
  · obtain ⟨C,hC,hb⟩ := hf.bound k
    refine ⟨C,hC,fun T => ?_⟩
    unfold truncate
    split
    · exact hb _ ‹_›
    · simpa

lemma choose_sub (hf : Ready f) (hg : Ready g)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (x : X) (a : ClockLevel)
    (T : CompactTree X) :
    T.choose (.ofFree s ν) x a (fun U => f U-g U) =
      T.choose (.ofFree s ν) x a f - T.choose (.ofFree s ν) x a g := by
  let w := CompactWeights.ofFree s ν
  let k := T.size+2
  have e := (hf.admissible k).run_sub (hg.admissible k) s ν a [x] T
  simp only [CompactTree.run] at e
  refine (choose_congr_on_size w x a T _ _ ?_).trans (e.trans
    (congrArg₂ (· - ·) (choose_congr_on_size w x a T _ _ ?_) (choose_congr_on_size w x a T _ _ ?_)))
  all_goals intro U hu; simp only [truncate,k,ite_eq_left hu]

lemma after_choice (hf : Ready f) (s : ℝ) (hν : ∀ z, ν {z} = 0) (x : X) (a : ClockLevel) :
    Ready (fun T => T.choose (.ofFree s ν) x a f) :=
  hf.run s hν a [x]

end Deletion.Ready

end
end SKSharp.Heat
