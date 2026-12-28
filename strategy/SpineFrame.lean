module
public import SpinePair
public import EnergySpineSideFrame
public import KCompactIntegrate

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

lemma frame_exterior (w : CompactWeights) (x : X) (t p : ClockLevel) (K : CompactForest X)
    (F : Spine X → ℝ) :
    (sideFrame t K).exterior w x 0 p F =
      chooseChildren w x t K (fun R => F (sideFrame t R)) +
        (w.left t - ((K.length:ℝ)+1)*w.right t) * F (sideFrame t (.cons (twig x) K)) -
        (∫ z in Ioo 0 t, F ((sideFrame t K).lb x z) ∂w.free) -
        ∫ z in Ioo t p, F ((sideFrame t K).onEdge x z) ∂w.free := by
  simp [exterior,cut,outside,sideFrame,chooseChildren,CompactForest.length]

lemma frame_mul (w : CompactWeights) (x : X) (t p : ClockLevel) (K : CompactForest X)
    (c : ℝ) (F : Spine X → ℝ) :
    (sideFrame t K).exterior w x 0 p (fun S => c * F S) =
      c * (sideFrame t K).exterior w x 0 p F := by
  rw [frame_exterior,frame_exterior,chooseForest_mulConst,integral_const_mul,integral_const_mul]
  ring

structure FrameTest (t : ClockLevel) (K : CompactForest X) (x : X)
    (F : E → Spine X → ℝ) : Prop where
  bdd : ∃ C ≥ 0, ∀ e S, ‖F e S‖ ≤ C
  detached : ForestTestMeasurable (fun e R => F e (sideFrame t R))
  before : Measurable (fun z : E × ClockLevel => F z.1 ((sideFrame t K).lb x z.2))
  after : Measurable (fun z : E × ClockLevel => F z.1 ((sideFrame t K).onEdge x z.2))

theorem FrameTest.integral (h : FrameTest t K x F) (μ : Measure E) [IsFiniteMeasure μ]
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (p : ClockLevel) :
    let w := CompactWeights.ofFree s ν
    (sideFrame t K).exterior w x 0 p (fun S => ∫ e, F e S ∂μ) =
      ∫ e, (sideFrame t K).exterior w x 0 p (F e) ∂μ := by
  intro w
  obtain ⟨C,hC,hb⟩ := h.bdd
  let hw := CompactWeights.ofFree_bounded s ν
  let hL := CompactWeights.ofFree_left_measurable s ν
  let hR := CompactWeights.ofFree_right_measurable s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let D (e : E) (R : CompactForest X) := F e (sideFrame t R)
  let b := w.left t - ((K.length:ℝ)+1)*w.right t
  let R := CompactForest.cons (twig x) K
  have hd : Integrable (fun e => chooseChildren w x t K (D e)) μ :=
    h.detached.choose_integrable μ w hw hC (fun e P => hb e (sideFrame t P)) hL hR x t K
  have hx : Integrable (fun e => b * D e R) μ := Integrable.const_mul
    ((integrable_const C).mono' (h.detached.eval R).aestronglyMeasurable
      (.of_forall fun e => hb e _)) _
  have hi : Integrable (fun z : E × ClockLevel => F z.1 ((sideFrame t K).lb x z.2))
      (μ.prod (w.free.restrict (Ioo 0 t))) :=
    (integrable_const C).mono' h.before.aestronglyMeasurable (.of_forall fun z => hb _ _)
  have hj : Integrable (fun z : E × ClockLevel => F z.1 ((sideFrame t K).onEdge x z.2))
      (μ.prod (w.free.restrict (Ioo t p))) :=
    (integrable_const C).mono' h.after.aestronglyMeasurable (.of_forall fun z => hb _ _)
  have ei : (∫ e, ∫ z in Ioo 0 t, F e ((sideFrame t K).lb x z) ∂w.free ∂μ) =
      ∫ z in Ioo 0 t, ∫ e, F e ((sideFrame t K).lb x z) ∂μ ∂w.free := integral_integral_swap hi
  have ej : (∫ e, ∫ z in Ioo t p, F e ((sideFrame t K).onEdge x z) ∂w.free ∂μ) =
      ∫ z in Ioo t p, ∫ e, F e ((sideFrame t K).onEdge x z) ∂μ ∂w.free := integral_integral_swap hj
  have hi' : Integrable (fun e => ∫ z in Ioo 0 t, F e ((sideFrame t K).lb x z) ∂w.free) μ :=
    hi.integral_prod_left
  have hj' : Integrable (fun e => ∫ z in Ioo t p, F e ((sideFrame t K).onEdge x z) ∂w.free) μ :=
    hj.integral_prod_left
  have hk : Integrable (fun e => chooseChildren w x t K (D e) + b * D e R) μ := hd.add hx
  have hk' : Integrable (fun e => chooseChildren w x t K (D e) + b * D e R -
      ∫ z in Ioo 0 t, F e ((sideFrame t K).lb x z) ∂w.free) μ := hk.sub hi'
  simp only [frame_exterior]
  rw [integral_sub hk' hj',integral_sub hk hi',integral_add hd hx,ei,ej,
    CompactForest.choose_integral μ w hw hC hL hR x t K D h.detached (fun e P => hb e _)]
  simp only [b,D,R,integral_const_mul]

end Spine

end
end SKSharp.Heat
