module
public import KSpineShape

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

private def forestArity : CompactForestShape X → ℕ
  | .nil => 0
  | .cons _ cs => 1+forestArity cs

private theorem forestLength_realize (S : CompactForestShape X) (c : forestClocks S) :
    (realizeForest S c).length=forestArity S := by
  cases S with
  | nil => rfl
  | cons T ts =>
    simp only [realizeForest,CompactForest.length,forestArity,forestLength_realize ts c.2]
termination_by structural S

set_option maxHeartbeats 1900000 in
theorem SpineShape.outside_measurable (w : CompactWeights) [SFinite w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (x : X) (S : SpineShape X)
    {E : Type} [MeasurableSpace E] (F : E → Spine X → ℝ) (hF : SpineTestMeasurable F) :
    Measurable (fun p : E×(ClockLevel×SpineShape.clocks S) => (S.realize p.2.2).outside w x p.2.1 (F p.1)) := by
  cases S with
  | hole => exact measurable_const
  | fork A S B =>
    let Q := E×(ClockLevel×SpineShape.clocks (.fork A S B))
    let v (q : Q) : ClockLevel := q.2.2.1
    let l (q : Q) : forestClocks A := q.2.2.2.1
    let s (q : Q) : SpineShape.clocks S := q.2.2.2.2.1
    let r (q : Q) : forestClocks B := q.2.2.2.2.2
    let L (q : Q) := realizeForest A (l q)
    let M (q : Q) := S.realize (s q)
    let R (q : Q) := realizeForest B (r q)
    have hv : Measurable v := measurable_snd.snd.fst
    have hl : Measurable l := measurable_snd.snd.snd.fst
    have hs : Measurable s := measurable_snd.snd.snd.snd.fst
    have hr : Measurable r := measurable_snd.snd.snd.snd.snd
    let G (q : Q) (P : Spine X) := F q.1 (.fork (v q) (L q) P (R q))
    have hG : SpineTestMeasurable G := by
      intro P
      let e (z : Q×SpineShape.clocks P) : E×SpineShape.clocks (.fork A P B) :=
        (z.1.1,(v z.1,l z.1,z.2,r z.1))
      have he : Measurable e :=
        measurable_fst.fst.prodMk ((hv.comp measurable_fst).prodMk
          ((hl.comp measurable_fst).prodMk (measurable_snd.prodMk (hr.comp measurable_fst))))
      exact (hF _).comp he
    have hS : Measurable (fun q : Q => (M q).outside w x (v q) (G q)) := by
      exact (SpineShape.outside_measurable w hL hR x S G hG).comp
        (measurable_id.prodMk (hv.prodMk hs))
    let leftTest (q : Q) (U : CompactForest X) := F q.1 (.fork (v q) U (M q) (R q))
    let rightTest (q : Q) (U : CompactForest X) := F q.1 (.fork (v q) (L q) (M q) U)
    have hGL : ForestTestMeasurable leftTest := by
      intro P
      let e (z : Q×forestClocks P) : E×SpineShape.clocks (.fork P S B) :=
        (z.1.1,(v z.1,z.2,s z.1,r z.1))
      have he : Measurable e :=
        measurable_fst.fst.prodMk ((hv.comp measurable_fst).prodMk
          (measurable_snd.prodMk ((hs.comp measurable_fst).prodMk (hr.comp measurable_fst))))
      exact (hF _).comp he
    have hGR : ForestTestMeasurable rightTest := by
      intro P
      let e (z : Q×forestClocks P) : E×SpineShape.clocks (.fork A S P) :=
        (z.1.1,(v z.1,l z.1,s z.1,z.2))
      have he : Measurable e :=
        measurable_fst.fst.prodMk ((hv.comp measurable_fst).prodMk
          ((hl.comp measurable_fst).prodMk ((hs.comp measurable_fst).prodMk measurable_snd)))
      exact (hF _).comp he
    have hSl : Measurable (fun q : Q => CompactTree.chooseChildren w x (v q) (L q) (leftTest q)) :=
      (chooseForest_measurable w hL hR x A hGL).comp (measurable_id.prodMk (hv.prodMk hl))
    have hSr : Measurable (fun q : Q => CompactTree.chooseChildren w x (v q) (R q) (rightTest q)) :=
      (chooseForest_measurable w hL hR x B hGR).comp (measurable_id.prodMk (hv.prodMk hr))
    let C : CompactShape X := .leaf (x ::ₘ 0)
    have hStay : Measurable (fun q : Q => F q.1 (.fork (v q) (.cons (.twig x) (L q)) (M q) (R q))) := by
      let e (q : Q) : E×SpineShape.clocks (.fork (.cons C A) S B) := (q.1,(v q,((),l q),s q,r q))
      have he : Measurable e :=
        measurable_fst.prodMk (hv.prodMk ((measurable_const.prodMk hl).prodMk (hs.prodMk hr)))
      exact (hF _).comp he
    have hN (q : Q) : (L q).length+(1+(R q).length)=forestArity A+(1+forestArity B) := by
      rw [show L q=realizeForest A (l q) from rfl,show R q=realizeForest B (r q) from rfl,
        forestLength_realize,forestLength_realize]
    have hC : Measurable (fun q : Q => w.left (v q)-((forestArity A+(1+forestArity B):ℕ):ℝ)*w.right (v q)) :=
      (hL.comp hv).sub ((hR.comp hv).const_mul _)
    let J (p : Q) (z : ClockLevel) := F p.1 ((Spine.fork (v p) (L p) (M p) (R p)).lb x z)
    have hJ : Measurable (fun p : Q×ClockLevel => J p.1 p.2) := by
      let U : SpineShape X := .fork A S B
      let e (p : Q×ClockLevel) : E×SpineShape.clocks (.fork .nil U (.cons C .nil)) :=
        (p.1.1,(p.2,(),p.1.2.2,((),())))
      have he : Measurable e :=
        measurable_fst.fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk
          ((measurable_snd.snd.comp measurable_fst).prodMk measurable_const)))
      exact (hF _).comp he
    let I (p : Q) (z : ClockLevel) := if p.2.1<z ∧ z<v p then J p z else 0
    have hLeft : Measurable (fun p : Q×ClockLevel => (p.1.2.1:ℝ)) :=
      measurable_subtype_coe.comp measurable_fst.snd.fst
    have hRight : Measurable (fun p : Q×ClockLevel => (v p.1:ℝ)) :=
      measurable_subtype_coe.comp (hv.comp measurable_fst)
    have hDraw : Measurable (fun p : Q×ClockLevel => (p.2:ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    have hI : Measurable (fun p : Q×ClockLevel => I p.1 p.2) := hJ.ite
      ((measurableSet_lt hLeft hDraw).inter (measurableSet_lt hDraw hRight)) measurable_const
    have hInt : Measurable (fun p : Q => ∫ z in Ioo p.2.1 (v p),J p z ∂w.free) := by
      have he (p : Q) : (∫ z,I p z ∂w.free)=∫ z in Ioo p.2.1 (v p),J p z ∂w.free := by
        rw [←integral_indicator measurableSet_Ioo]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        unfold I
        by_cases hz : z∈Ioo p.2.1 (v p)
        · exact (ite_eq_left hz).trans (indicator_of_mem hz _).symm
        · exact (ite_eq_right hz).trans (indicator_of_notMem hz _).symm
      have h := (hI.stronglyMeasurable.integral_prod_right' (ν := w.free)).measurable
      simpa only [he] using h
    change Measurable (fun q : Q => (Spine.fork (v q) (L q) (M q) (R q)).outside w x q.2.1 (F q.1))
    simp only [Spine.outside,hN]
    exact (((hS.add hSl).add hSr).add (hC.mul hStay)).sub hInt
termination_by structural S

theorem SpineTestMeasurable.outside_each {E : Type} [MeasurableSpace E] {F : E → Spine X → ℝ}
    (hF : SpineTestMeasurable F) (w : CompactWeights) [SFinite w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (x : X) (a : ClockLevel) :
    SpineTestMeasurable (fun e S => S.outside w x a (F e)) := by
  intro S
  exact (S.outside_measurable w hL hR x F hF).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

end
end SKSharp.Heat
