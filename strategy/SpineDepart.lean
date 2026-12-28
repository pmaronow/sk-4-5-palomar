module
public import SpineCenter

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

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

def departure (w : CompactWeights) (x : X) (t : ClockLevel) (K : CompactForest X)
    (B : Spine X → ℝ) :=
  chooseChildren w x t K (fun R => B (sideFrame t R)) -
    K.length * w.right t * B (sideFrame t (.cons (twig x) K))

theorem exterior_eq (hw : w.left = w.right) (x : X) (p t : ClockLevel)
    (K : CompactForest X) (B : Spine X → ℝ) :
    (sideFrame t K).exterior w x 0 p B = departure w x t K B -
      (∫ z in Ioo 0 t, B ((sideFrame t K).lb x z) ∂w.free) -
      ∫ z in Ioo t p, B ((sideFrame t K).onEdge x z) ∂w.free := by
  rw [frame_exterior,hw,departure]
  ring

theorem departure_shift (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hw : Normal (CompactWeights.ofFree s ν)) (x : X) (t : ClockLevel)
    (K : CompactForest X) (ho : OrderedForest t K) (B : Spine X → ℝ) (hb : Single t K x B) :
    let w := CompactWeights.ofFree s ν
    departure w x t K B =
      chooseChildren w x t K (fun R => B (sideFrame t R) - B (sideFrame t (.cons (twig x) K))) := by
  intro w
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let b := B (sideFrame t (.cons (twig x) K))
  have h : Single t K x (fun _ => -b) := by
    exact ⟨⟨‖-b‖,norm_nonneg _,fun _ _ => le_rfl⟩,fun _ => measurable_const,measurable_const,measurable_const⟩
  have hh := single_bool hb h
  obtain ⟨C,hC,hF⟩ := hh.bdd
  have e := CompactForest.choose_integral Measure.count w (CompactWeights.ofFree_bounded s ν)
    hC (CompactWeights.ofFree_left_measurable _ _) (CompactWeights.ofFree_right_measurable _ _)
    x t K _ hh.detached (fun i R => hF i (sideFrame t R))
  simp only [integral_count,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at e
  rw [chooseChildren_constant (w := w) hw x t K ho (-b),mul_neg] at e
  simpa only [departure,sub_eq_add_neg,b] using e.symm

theorem departure_price (s : ℝ) (hs : 0 ≤ s) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : s + ν.real univ = 1) (hν : ∀ q, ν {q} = 0) (x : X) (t : ClockLevel)
    (K : CompactForest X) (ho : orderedForest t K) (B : Spine X → ℝ) (hb : Single t K x B)
    {P : X → Prop} (hx : ¬ P x) {A C : ℝ} (hc : 0 ≤ C)
    (ha : |B (sideFrame t (.cons (twig x) K)) - A| ≤ C)
    (h : ∀ R, orderedForest t R → R.trimKeep P = K.trimKeep P → forestLabels R = x ::ₘ forestLabels K →
      |B (sideFrame t R) - A| ≤ C) :
    |departure (.ofFree s ν) x t K B| ≤ 6*(K.size:ℝ)^2*C := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hw : w.Bounded 1 1 := by
    have h₀ := CompactWeights.ofFree_bounded s ν
    rw [Real.norm_of_nonneg hs,hm] at h₀
    exact {h₀ with m_nonneg := zero_le_one,free := show ν.real univ ≤ 1 by linarith}
  have ho' : OrderedForest t K :=
    (from_strict (T := CompactTree.fork t K) ho).2
  rw [departure_shift s ν (normal hm hν) x t K ho' B hb]
  refine (chooseChildren_price x t K ho hx hw _ (mul_nonneg zero_le_two hc) ?_).trans (by ring_nf; exact le_rfl)
  intro R hr he hl
  exact (abs_sub_le _ A _).trans (by rw [abs_sub_comm A]; linarith [h R hr he hl])

end Spine

end
end SKSharp.Heat
