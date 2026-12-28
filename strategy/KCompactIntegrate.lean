module
public import HeatCompactChooseMeasure
public import KCompactChoiceSupport

@[expose] public section

open MeasureTheory Set Filter Multiset SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem TreeTestMeasurable.eval {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (T : CompactTree X) : Measurable (fun e => F e T) := by
  simpa only [Function.comp_def,id_eq,realize_shapeOf] using
    (hF (shapeOf T).1).comp (measurable_id.prodMk (measurable_const (a := (shapeOf T).2)))

theorem ForestTestMeasurable.eval {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (cs : CompactForest X) : Measurable (fun e => F e cs) := by
  simpa only [Function.comp_def,id_eq,realize_forestShapeOf] using
    (hF (forestShapeOf cs).1).comp (measurable_id.prodMk (measurable_const (a := (forestShapeOf cs).2)))

theorem TreeTestMeasurable.birth {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (x : X) : TreeTestMeasurable (fun p : E×ClockLevel => fun T => F p.1 (CompactTree.branchAt p.2 x T)) := by
  intro T
  have h : Measurable (fun p : (E×ClockLevel)×clocks T =>
      (p.1.1,TreeTests.birthClocks T x p.2 p.1.2) :
      _ → E×clocks (TreeTests.birthShape T x)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
  exact (hF (TreeTests.birthShape T x)).comp h

theorem ForestTestMeasurable.headFixed {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (cs : CompactForest X) :
    TreeTestMeasurable (fun e => fun T => F e (.cons T cs)) := by
  intro T
  have h : Measurable (fun p : E×clocks T => ((p.1,(forestShapeOf cs).2),p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  simpa only [Function.comp_def,realize_forestShapeOf] using (hF.head (forestShapeOf cs).1 T).comp h

theorem ForestTestMeasurable.tailFixed {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (T : CompactTree X) :
    ForestTestMeasurable (fun e => fun cs => F e (.cons T cs)) := by
  intro cs
  have h : Measurable (fun p : E×forestClocks cs => ((p.1,(shapeOf T).2),p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  simpa only [Function.comp_def,realize_shapeOf] using (hF.tail (shapeOf T).1 cs).comp h

theorem TreeTestMeasurable.forkFixed {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (q : ClockLevel) :
    ForestTestMeasurable (fun e => fun cs => F e (.fork q cs)) := by
  intro cs
  have h : Measurable (fun p : E×forestClocks cs => ((p.1,q),p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact (hF.fork cs).comp h

theorem TreeTestMeasurable.choose_fixed {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (q : ClockLevel) (T : CompactTree X) :
    Measurable (fun e => T.choose w x q (F e)) := by
  have h : Measurable (fun e : E => (e,(q,(shapeOf T).2)) : _ → E×(ClockLevel×clocks (shapeOf T).1)) :=
    measurable_id.prodMk measurable_const
  simpa only [Function.comp_def,id_eq,realize_shapeOf] using
    (choose_measurable w hL hR x (shapeOf T).1 hF).comp h

theorem TreeTestMeasurable.choose_moving {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) {q : E → ClockLevel} (hq : Measurable q) (T : CompactTree X) :
    Measurable (fun e => T.choose w x (q e) (F e)) := by
  have h : Measurable (fun e : E => (e,(q e,(shapeOf T).2)) : _ → E×(ClockLevel×clocks (shapeOf T).1)) :=
    measurable_id.prodMk (hq.prodMk measurable_const)
  simpa only [Function.comp_def,id_eq,realize_shapeOf] using
    (choose_measurable w hL hR x (shapeOf T).1 hF).comp h

theorem ForestTestMeasurable.choose_fixed {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (q : ClockLevel) (cs : CompactForest X) :
    Measurable (fun e => CompactTree.chooseChildren w x q cs (F e)) := by
  have h : Measurable (fun e : E => (e,(q,(forestShapeOf cs).2)) :
      _ → E×(ClockLevel×forestClocks (forestShapeOf cs).1)) :=
    measurable_id.prodMk measurable_const
  simpa only [Function.comp_def,id_eq,realize_forestShapeOf] using
    (chooseForest_measurable w hL hR x (forestShapeOf cs).1 hF).comp h

theorem TreeTestMeasurable.edge_integrable {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (ν : Measure E) [IsFiniteMeasure ν] (η : Measure ClockLevel) [IsFiniteMeasure η]
    {C : ℝ} (hC : ∀ e T, ‖F e T‖ ≤ C) (x : X) (T : CompactTree X) :
    Integrable (fun p : E×ClockLevel => F p.1 (CompactTree.branchAt p.2 x T)) (ν.prod η) :=
  (integrable_const C).mono' ((hF.birth x).eval T).aestronglyMeasurable
    (.of_forall fun p => hC p.1 _)

theorem TreeTestMeasurable.choose_integrable {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (ν : Measure E) [IsFiniteMeasure ν] (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C : ℝ} (hw : w.Bounded b m) (hC₀ : 0 ≤ C) (hC : ∀ e T, ‖F e T‖ ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (x : X) (q : ClockLevel) (T : CompactTree X) :
    Integrable (fun e => T.choose w x q (F e)) ν :=
  (integrable_const ((1+b+m)*(T.size:ℝ)^2*C)).mono'
    (hF.choose_fixed w hL hR x q T).aestronglyMeasurable
    (.of_forall fun e => T.choose_bound w hw hC₀ x q (F e) (fun U _ => hC e U))

theorem ForestTestMeasurable.choose_integrable {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (ν : Measure E) [IsFiniteMeasure ν] (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C : ℝ} (hw : w.Bounded b m) (hC₀ : 0 ≤ C) (hC : ∀ e cs, ‖F e cs‖ ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (x : X) (q : ClockLevel) (cs : CompactForest X) :
    Integrable (fun e => CompactTree.chooseChildren w x q cs (F e)) ν :=
  (integrable_const ((1+b+m)*(cs.size:ℝ)^2*C)).mono'
    (hF.choose_fixed w hL hR x q cs).aestronglyMeasurable
    (.of_forall fun e => CompactForest.choose_bound w hw hC₀ x q cs (F e) (fun ds _ => hC e ds))

mutual
  theorem CompactTree.choose_integral (ν : Measure E) [IsFiniteMeasure ν]
      (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m)
      (hC₀ : 0 ≤ C) (hL : Measurable w.left) (hR : Measurable w.right)
      (x : X) (q : ClockLevel) (T : CompactTree X)
      (F : E → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (hC : ∀ e U, ‖F e U‖ ≤ C) :
      T.choose w x q (fun U => ∫ e, F e U ∂ν) = ∫ e, T.choose w x q (F e) ∂ν := by
    cases T with
    | leaf A =>
      have hi := hF.edge_integrable ν (w.free.restrict (Ioc q 1)) hC x (.leaf A)
      have hleaf : Integrable (fun e => F e (.leaf (x ::ₘ A))) ν :=
        (integrable_const C).mono' (hF.eval _).aestronglyMeasurable (.of_forall fun e => hC e _)
      have he : (∫ e, ∫ r in Ioc q 1, F e (CompactTree.branchAt r x (.leaf A)) ∂w.free ∂ν) =
          ∫ r in Ioc q 1, ∫ e, F e (CompactTree.branchAt r x (.leaf A)) ∂ν ∂w.free :=
        integral_integral_swap hi
      simp only [CompactTree.choose]
      rw [integral_sub hleaf hi.integral_prod_left,he]
    | fork r cs =>
      let G (e : E) (us : CompactForest X) := F e (.fork r us)
      have hG := hF.forkFixed r
      have hGi := hG.choose_integrable ν w hw hC₀ (fun e us => hC e (.fork r us)) hL hR x r cs
      have hB : Integrable (fun e => F e (.fork r (.cons (.twig x) cs))) ν :=
        (integrable_const C).mono' (hF.eval _).aestronglyMeasurable (.of_forall fun e => hC e _)
      have hI := hF.edge_integrable ν (w.free.restrict (Ioo q r)) hC x (.fork r cs)
      let k := w.left r-(cs.length:ℝ)*w.right r
      let L (e : E) := CompactTree.chooseChildren w x r cs (G e)
      let R (e : E) := k*F e (.fork r (.cons (.twig x) cs))
      let J (e : E) := ∫ z in Ioo q r, F e (CompactTree.branchAt z x (.fork r cs)) ∂w.free
      have hLi : Integrable L ν := hGi
      have hRi : Integrable R ν := hB.const_mul k
      have hJi : Integrable J ν := hI.integral_prod_left
      have hLR : Integrable (fun e => L e+R e) ν := hLi.add hRi
      have he : (∫ e, J e ∂ν) = ∫ z in Ioo q r, ∫ e, F e (CompactTree.branchAt z x (.fork r cs)) ∂ν ∂w.free :=
        integral_integral_swap hI
      simp only [CompactTree.choose]
      change CompactTree.chooseChildren w x r cs (fun ds => ∫ e, G e ds ∂ν)+_ - _ =
        ∫ e, L e+R e-J e ∂ν
      rw [integral_sub hLR hJi,integral_add hLi hRi,he,
        CompactForest.choose_integral ν w hw hC₀ hL hR x r cs G hG (fun e us => hC e (.fork r us))]
      simp only [L,R,k,integral_const_mul]
  termination_by structural T

  theorem CompactForest.choose_integral (ν : Measure E) [IsFiniteMeasure ν]
      (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m)
      (hC₀ : 0 ≤ C) (hL : Measurable w.left) (hR : Measurable w.right)
      (x : X) (q : ClockLevel) (cs : CompactForest X)
      (F : E → CompactForest X → ℝ) (hF : ForestTestMeasurable F) (hC : ∀ e ds, ‖F e ds‖ ≤ C) :
      CompactTree.chooseChildren w x q cs (fun ds => ∫ e, F e ds ∂ν) =
        ∫ e, CompactTree.chooseChildren w x q cs (F e) ∂ν := by
    cases cs with
    | nil => simp [CompactTree.chooseChildren]
    | cons T rest =>
      let L (e : E) (U : CompactTree X) := F e (.cons U rest)
      let R (e : E) (ds : CompactForest X) := F e (.cons T ds)
      have hLm := hF.headFixed rest
      have hRm := hF.tailFixed T
      have hLc (e : E) (U : CompactTree X) : ‖L e U‖ ≤ C := hC e (.cons U rest)
      have hRc (e : E) (ds : CompactForest X) : ‖R e ds‖ ≤ C := hC e (.cons T ds)
      simp only [CompactTree.chooseChildren]
      rw [integral_add (hLm.choose_integrable ν w hw hC₀ hLc hL hR x q T)
        (hRm.choose_integrable ν w hw hC₀ hRc hL hR x q rest),
        CompactTree.choose_integral ν w hw hC₀ hL hR x q T L hLm hLc,
        CompactForest.choose_integral ν w hw hC₀ hL hR x q rest R hRm hRc]
  termination_by structural cs
end

end
end SKSharp.Heat
