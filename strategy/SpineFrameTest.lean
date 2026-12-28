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

theorem frame_first (t : ClockLevel) (K : CompactForest X) (T : CompactTree X) :
    Rearranged ((sideFrame t K).plug T) (.fork t (.cons T K)) := by
  have h := Rearranged.swap t .nil K (.cons T .nil) .nil
  simpa only [CompactForest.append_nil,CompactForest.append] using! h

open TreeTests (birthShape birthClocks)

theorem frame_test (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (t : ClockLevel) (K : CompactForest X) (x : X)
    (A : CompactShape X) (θ : E → clocks A) (hθ : Measurable θ) :
    FrameTest t K x (fun e S => f (S.plug (CompactShape.realize A (θ e)))) := by
  obtain ⟨c,hc,hb⟩ := hf.bdd
  let R := (forestShapeOf K).1
  let z := (forestShapeOf K).2
  have hz : realizeForest R z = K := realize_forestShapeOf K
  constructor
  · exact ⟨c,hc,fun e S => hb _⟩
  · intro L
    simp only [hs (frame_first t _ _)]
    exact (hf.meas (.fork (.cons A L))).comp (measurable_const.prodMk
      ((hθ.comp measurable_fst).prodMk measurable_snd))
  · have h (z : E × ClockLevel) :
        f (((sideFrame t K).lb x z.2).plug (CompactShape.realize A (θ z.1))) =
          f (branchAt z.2 x (.fork t (.cons (CompactShape.realize A (θ z.1)) K))) :=
      hs ((frame_first t K _).spine (Spine.hole.lb x z.2))
    simp only [h]
    have hg : Measurable (fun y : E × ClockLevel =>
        birthClocks (.fork (.cons A R)) x (t,θ y.1,z) y.2) :=
      measurable_snd.prodMk ((measurable_const.prodMk
        ((hθ.comp measurable_fst).prodMk measurable_const)).prodMk (measurable_const.prodMk measurable_const))
    simpa only [Function.comp_def,birthShape,birthClocks,CompactShape.realize,realizeForest,hz] using!
      (hf.meas (birthShape (.fork (.cons A R)) x)).comp hg
  · simp only [onEdge_plug,hs (frame_first t _ _)]
    have hg : Measurable (fun y : E × ClockLevel =>
        ((t,birthClocks A x (θ y.1) y.2,z) : clocks (.fork (.cons (birthShape A x) R)))) :=
      measurable_const.prodMk ((measurable_snd.prodMk
        ((hθ.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const))).prodMk measurable_const)
    simpa only [Function.comp_def,birthShape,birthClocks,CompactShape.realize,realizeForest,hz] using!
      (hf.meas (.fork (.cons (birthShape A x) R))).comp hg

theorem frame_fixed (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (t : ClockLevel) (K : CompactForest X) (x : X) (T : CompactTree X) :
    FrameTest t K x (fun _ : Unit => fun S => f (S.plug T)) := by
  simpa only [realize_shapeOf] using
    frame_test hf hs t K x (shapeOf T).1 (fun _ : Unit => (shapeOf T).2) measurable_const

end Spine

end
end SKSharp.Heat
