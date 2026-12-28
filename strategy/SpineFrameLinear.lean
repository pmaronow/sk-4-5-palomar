module
public import SpineFrame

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
open CompactShape

variable {E : Type} [MeasurableSpace E] {t : ClockLevel} {K : CompactForest X}
  {F G : E → Spine X → ℝ}

variable {B C : Spine X → ℝ}

abbrev Single (t : ClockLevel) (K : CompactForest X) (x : X) (B : Spine X → ℝ) :=
  FrameTest t K x (fun _ : Unit => B)

lemma single_mean (h : FrameTest t K x F) (μ : Measure E) [IsFiniteMeasure μ] :
    Single t K x (fun S => ∫ e, F e S ∂μ) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  constructor
  · refine ⟨C * μ.real univ,mul_nonneg hC measureReal_nonneg,fun _ S => ?_⟩
    exact norm_integral_le_of_norm_le_const (.of_forall fun e => hb e S)
  · intro R
    exact (h.detached R).stronglyMeasurable.integral_prod_left' (μ := μ) |>.measurable.comp measurable_snd
  · exact h.before.stronglyMeasurable.integral_prod_left' (μ := μ) |>.measurable.comp measurable_snd
  · exact h.after.stronglyMeasurable.integral_prod_left' (μ := μ) |>.measurable.comp measurable_snd

lemma single_neg (h : Single t K x B) : Single t K x (fun S => -1 * B S) := by
  obtain ⟨C,hC,hb⟩ := h.bdd
  exact ⟨⟨C,hC,fun _ S => by simpa using hb () S⟩,
    fun R => measurable_const.mul (h.detached R),
    measurable_const.mul h.before,measurable_const.mul h.after⟩

lemma single_bool (h : Single t K x B) (g : Single t K x C) :
    FrameTest t K x (fun j : Bool => if j then B else C) := by
  obtain ⟨b,hb,hB⟩ := h.bdd
  obtain ⟨c,_,hC⟩ := g.bdd
  have aux {A : Type} [MeasurableSpace A] (U : A → Spine X)
      (hU : Measurable (fun z : Unit × A => B (U z.2)))
      (gU : Measurable (fun z : Unit × A => C (U z.2))) :
      Measurable (fun z : Bool × A => (if z.1 then B else C) (U z.2)) := by
    have he : ∀ z : Bool × A, (if z.1 then B else C) (U z.2) =
        if z.1 then B (U z.2) else C (U z.2) := fun z => by split <;> rfl
    simp only [he]
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      (hU.comp ((measurable_const (a := ())).prodMk measurable_snd))
      (gU.comp ((measurable_const (a := ())).prodMk measurable_snd))
  constructor
  · refine ⟨max b c,hb.trans (le_max_left ..),fun j S => ?_⟩
    split
    · exact (hB () S).trans (le_max_left ..)
    · exact (hC () S).trans (le_max_right ..)
  · exact fun R => aux (fun u => sideFrame t (realizeForest R u)) (h.detached R) (g.detached R)
  · exact aux _ h.before g.before
  · exact aux (fun z => (sideFrame t K).onEdge x z) h.after g.after

lemma frame_add (h : Single t K x B) (g : Single t K x C) (s : ℝ)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (p : ClockLevel) :
    let w := CompactWeights.ofFree s ν
    (sideFrame t K).exterior w x 0 p (fun S => B S + C S) =
      (sideFrame t K).exterior w x 0 p B + (sideFrame t K).exterior w x 0 p C := by
  simpa only [integral_count,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] using
    (single_bool h g).integral Measure.count s ν p

lemma frame_sub (h : Single t K x B) (g : Single t K x C) (s : ℝ)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (p : ClockLevel) :
    let w := CompactWeights.ofFree s ν
    (sideFrame t K).exterior w x 0 p (fun S => B S - C S) =
      (sideFrame t K).exterior w x 0 p B - (sideFrame t K).exterior w x 0 p C := by
  have e := frame_add h (single_neg g) s ν p
  dsimp only at e
  rw [frame_mul _ _ _ _ _ (-1) C] at e
  simpa only [neg_one_mul,sub_eq_add_neg] using e

lemma single_sub (h : Single t K x B) (g : Single t K x C) :
    Single t K x (fun S => B S - C S) := by
  simpa only [integral_count,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,neg_one_mul,sub_eq_add_neg]
    using single_mean (single_bool h (single_neg g)) Measure.count

end Spine

end
end SKSharp.Heat
