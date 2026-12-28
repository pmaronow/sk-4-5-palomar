module
public import SitesRun

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open CompactTree Deletion
variable {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {keep : X → Prop}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

structure Admissible (f : CompactTree X → ℝ) : Prop where
  meas : ∀ t, Measurable (fun q : clocks t => f (realize t q))
  bdd : ∃ C ≥ 0, ∀ t, ‖f t‖ ≤ C

theorem run_mul (w : CompactWeights) (a : ClockLevel) (xs : List X) (t : CompactTree X)
    (c : ℝ) (f : CompactTree X → ℝ) :
    t.run w a xs (fun u => c * f u) = c * t.run w a xs f := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp only [run,ih,choose_mulConst]

theorem Admissible.run_sub (hf : Admissible f) (hg : Admissible g)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (a : ClockLevel)
    (xs : List X) (t : CompactTree X) :
    t.run (.ofFree s ν) a xs (fun u => f u - g u) =
      t.run (.ofFree s ν) a xs f - t.run (.ofFree s ν) a xs g := by
  let F (b : Bool) (u : CompactTree X) := if b then f u else (-1)*g u
  have hF : TreeTestMeasurable F := by
    intro u
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((hf.meas u).comp measurable_snd) (measurable_const.mul ((hg.meas u).comp measurable_snd))
  obtain ⟨C,hC,hf'⟩ := hf.bdd
  obtain ⟨E,hE,hg'⟩ := hg.bdd
  have hb (b : Bool) (u : CompactTree X) : ‖F b u‖ ≤ max C E := by
    cases b
    · simpa [F] using (hg' u).trans (le_max_right C _)
    · exact (hf' u).trans (le_max_left _ E)
  let _ : IsFiniteMeasure (CompactWeights.ofFree s ν).free := inferInstanceAs (IsFiniteMeasure ν)
  have e := run_integral_bounded Measure.count _ (CompactWeights.ofFree_bounded s ν)
    (hC.trans (le_max_left _ E)) (CompactWeights.ofFree_left_measurable _ _)
    (CompactWeights.ofFree_right_measurable _ _) a xs t F hF hb
  simp only [integral_count,Fintype.sum_bool,F,↓reduceIte,Bool.false_eq_true,run_mul] at e
  simpa only [neg_one_mul,sub_eq_add_neg] using e

theorem Admissible.run_diff_le (hf : Admissible f) (hg : Admissible g)
    {C : ℝ} (hC : 0 ≤ C) {xs : List X} (hx : ∀ x ∈ xs, ¬keep x)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (a : ClockLevel)
    (T : CompactTree X) (ho : T.orderedForks)
    (e : ∀ U, U.orderedForks → U.trimKeep keep = T.trimKeep keep → U.labels = ↑xs + T.labels →
      |f U - g U| ≤ C) :
    |T.run (.ofFree s ν) a xs f - T.run (.ofFree s ν) a xs g| ≤
      compactRunEnvelope (1+(‖s‖+ν.real univ)+ν.real univ) C xs.length T.size := by
  let _ : IsFiniteMeasure (CompactWeights.ofFree s ν).free := inferInstanceAs (IsFiniteMeasure ν)
  rw [← hf.run_sub hg,← Real.norm_eq_abs]
  exact run_price _ (CompactWeights.ofFree_bounded s ν) hC hx a T ho _
    (fun U hu h hl => by rw [Real.norm_eq_abs]; exact e U hu h hl)

end
end SKSharp.Heat.Sites
