module
public import SX.Short.Statements.MovingPlacement
import PlacementMultiplicity
import PlacementEval
import KSpineOutsideBound
import KCompactClockGate
import HeatTrimSelected

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.Sites Scalar
open Heat.MarkedNames (mark)
open scoped Classical Topology ENNReal

noncomputable section

private abbrev ClockBag := Multiset Level

private def spineClocks {X : Type} : Spine X → ClockBag
  | .hole => 0
  | .fork p L S R => p ::ₘ (L.windowForks univ + spineClocks S + R.windowForks univ)

private theorem plug_clocks {X : Type} (S : Spine X) (A : Multiset X) :
    (S.plug (.leaf A)).windowForks univ = spineClocks S := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.plug, CompactTree.windowForks, Set.mem_univ, ite_true,
      CompactForest.windowForks_append, CompactForest.windowForks, ih, spineClocks, add_assoc]

private theorem forest_mem_clocks {X : Type} (C : CompactForest X) (q : Level) :
    q ∈ C.windowForks univ ↔ q ∈ CompactTree.forestForkNodes C := by
  simp [CompactForest.mem_windowForks]

private theorem retime_spine_congr {X : Type} (S : Spine X) (g g' : Times)
    (hh : ∀ q ∈ spineClocks S, g q = g' q) : S.retimeClocks g = S.retimeClocks g' := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [spineClocks, Multiset.mem_cons, Multiset.mem_add] at hh
    rw [Spine.retimeClocks, Spine.retimeClocks, hh p (Or.inl rfl)]
    rw [CompactForest.retime_congr_forkNodes g g' L
        (fun q hq => hh q (Or.inr (Or.inl (Or.inl ((forest_mem_clocks L q).mpr hq))))),
      ih (fun q hq => hh q (Or.inr (Or.inl (Or.inr hq)))),
      CompactForest.retime_congr_forkNodes g g' R
        (fun q hq => hh q (Or.inr (Or.inr ((forest_mem_clocks R q).mpr hq))))]

private def spineSteps {X : Type} (x : X) (u a : Level) : Spine X → List (Step (Spine X))
  | .hole => []
  | .fork p L S R =>
    (spineSteps x u p S).map (Step.map (fun U => .fork p L U R)) ++
    (forestSteps x u p L).map (Step.map (fun U => .fork p U S R)) ++
    (forestSteps x u p R).map (Step.map (fun U => .fork p L S U)) ++
    [⟨.join p (L.length + (1 + R.length)), .fork p (.cons (.twig x) L) S R⟩,
      ⟨.birth u a (some p), (Spine.fork p L S R).lb x u⟩]

private theorem spineSteps_length {X : Type} (x : X) (u a : Level) (S : Spine X) :
    (spineSteps x u a S).length = 2 * S.size := by
  induction S generalizing a with
  | hole => rfl
  | fork p L S R ih =>
    simp only [spineSteps, List.length_append, List.length_map, List.length_cons,
      List.length_nil, forestSteps_length, ih, Spine.size]
    omega

private theorem spineSteps_bounds {X : Type} (x : X) (u a : Level) (S : Spine X)
    {j : Step (Spine X)} (hj : j ∈ spineSteps x u a S) :
    j.result.size ≤ S.size + 2 ∧ j.draw.degree ≤ S.size ∧
      (∀ q ∈ j.draw.fresh, q = u) ∧
      spineClocks j.result = (↑j.draw.fresh : ClockBag) + spineClocks S := by
  induction S generalizing a j with
  | hole => simp [spineSteps] at hj
  | fork p L S R ih =>
    simp only [spineSteps, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hj
    rcases hj with ((⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩) | rfl | rfl
    · obtain ⟨hs,hd,hf,hc⟩ := ih p hj
      refine ⟨?_, ?_, hf, ?_⟩
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, spineClocks, hc, Multiset.add_cons]
        congr 1
        ac_rfl
    · have hb := forest_bound L hj
      have hs := hb.size
      have hd := hb.degree
      refine ⟨?_, ?_, hb.fresh, ?_⟩
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, spineClocks, forest_clocks x u p L hj, Multiset.add_cons]
        congr 1
        ac_rfl
    · have hb := forest_bound R hj
      have hs := hb.size
      have hd := hb.degree
      refine ⟨?_, ?_, hb.fresh, ?_⟩
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, Spine.size]; omega
      · simp only [Step.map, spineClocks, forest_clocks x u p R hj, Multiset.add_cons]
        congr 1
        ac_rfl
    · have hL := L.length_le_size
      have hR := R.length_le_size
      simp only [Spine.size, Draw.degree, Draw.fresh, List.not_mem_nil, false_implies,
        forall_const, Multiset.coe_nil, zero_add, spineClocks, CompactTree.twig,
        CompactForest.size, CompactTree.size, CompactForest.windowForks,
        CompactTree.windowForks, zero_add, and_true]
      omega
    · refine ⟨?_, ?_, by simp [Draw.fresh], ?_⟩
      · simp only [Spine.lb, Spine.size, CompactForest.size, CompactTree.twig, CompactTree.size]
        omega
      · simp [Draw.degree]
      · simp [Spine.lb, spineClocks, Draw.fresh, CompactForest.windowForks, CompactTree.twig,
          CompactTree.windowForks, Multiset.cons_swap]

private theorem costs_map {X Y : Type} (w : CompactWeights) (σ : Times) (u : Level)
    (l : List (Step X)) (g : X → Y)
    (hf : ∀ j ∈ l, ∀ q ∈ j.draw.fresh, q = u) (f : Y → Times → ℝ)
    (F : X → Times → ℝ) (hh : ∀ T, f (g T) σ = F T σ)
    (hh' : ∀ T q, f (g T) (Function.update σ u q) = F T (Function.update σ u q)) :
    ((l.map (Step.map g)).map (Step.cost w σ f)).sum = (l.map (Step.cost w σ F)).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Function.comp_apply, Step.cost_map]
  exact push_eq w σ (hf j hj) (hh j.result) (hh' j.result)

private theorem update_spine {X : Type} (S : Spine X) (σ : Times) (u q : Level)
    (hu : u ∉ spineClocks S) :
    S.retimeClocks (Function.update σ u q) = S.retimeClocks σ := by
  apply retime_spine_congr
  intro p hp
  have hpu : p ≠ u := by
    intro he
    subst p
    exact hu hp
  exact Function.update_of_ne hpu q σ

private theorem outside_steps {X : Type} (w : CompactWeights) (σ : Times)
    (x : X) (u a : Level) (S : Spine X) (hu : u ∉ spineClocks S) (F : Spine X → ℝ) :
    (S.retimeClocks σ).outside w x (σ a) F =
      ((spineSteps x u a S).map
        (Step.cost w σ (fun P τ => F (P.retimeClocks τ)))).sum := by
  induction S generalizing a F with
  | hole => rfl
  | fork p L S R ih =>
    simp only [spineClocks, Multiset.mem_cons, Multiset.mem_add, not_or] at hu
    obtain ⟨hp,⟨hL,hS⟩,hR⟩ := hu
    have hL' : u ∉ CompactTree.forestForkNodes L := fun h => hL ((forest_mem_clocks L u).mpr h)
    have hR' : u ∉ CompactTree.forestForkNodes R := fun h => hR ((forest_mem_clocks R u).mpr h)
    have hp' : p ≠ u := Ne.symm hp
    have hs := costs_map w σ u (spineSteps x u p S) (fun U => Spine.fork p L U R)
      (fun _ hj => (spineSteps_bounds x u p S hj).2.2.1)
      (fun U τ => F (U.retimeClocks τ))
      (fun U τ => F (.fork (σ p) (L.retimeClocks σ) (U.retimeClocks τ) (R.retimeClocks σ)))
      (fun _ => rfl) (fun _ q => by
        rw [Spine.retimeClocks, Function.update_of_ne hp', update_forest _ q hL',
          update_forest _ q hR'])
    have hl := costs_map w σ u (forestSteps x u p L) (fun U => Spine.fork p U S R)
      (fun _ hj => (forest_bound L hj).fresh)
      (fun U τ => F (U.retimeClocks τ))
      (fun U τ => F (.fork (σ p) (U.retimeClocks τ) (S.retimeClocks σ) (R.retimeClocks σ)))
      (fun _ => rfl) (fun _ q => by
        rw [Spine.retimeClocks, Function.update_of_ne hp', update_spine S σ u q hS,
          update_forest _ q hR'])
    have hr := costs_map w σ u (forestSteps x u p R) (fun U => Spine.fork p L S U)
      (fun _ hj => (forest_bound R hj).fresh)
      (fun U τ => F (U.retimeClocks τ))
      (fun U τ => F (.fork (σ p) (L.retimeClocks σ) (S.retimeClocks σ) (U.retimeClocks τ)))
      (fun _ => rfl) (fun _ q => by
        rw [Spine.retimeClocks, Function.update_of_ne hp', update_spine S σ u q hS,
          update_forest _ q hL'])
    rw [spineSteps]
    simp only [List.map_append, List.sum_append]
    rw [hs, hl, hr,
      ← ih p hS (fun U => F (.fork (σ p) (L.retimeClocks σ) U (R.retimeClocks σ))),
      ← chooseForest_eq w σ x u p L hL'
        (fun U => F (.fork (σ p) U (S.retimeClocks σ) (R.retimeClocks σ))),
      ← chooseForest_eq w σ x u p R hR'
        (fun U => F (.fork (σ p) (L.retimeClocks σ) (S.retimeClocks σ) U))]
    simp only [Spine.retimeClocks, Spine.outside, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Step.cost, Draw.apply, Draw.domain, add_zero, CompactForest.retimeLength,
      CompactForest.retimeClocks, CompactTree.twig, CompactTree.retimeClocks, Spine.lb, Function.update_self,
      Function.update_of_ne hp', update_forest _ _ hL', update_forest _ _ hR',
      update_spine S σ u _ hS]
    ring

open MovingPlacement (N Pay marks liftTwo)

private theorem spine_retime_eq_ren {h : ℕ} (P : Spine (N h)) (σ : Times) :
    P.retimeClocks σ = MovingPlacement.ren σ P := by
  induction P with
  | hole => rfl
  | fork p L P R ih => simp only [Spine.retimeClocks, MovingPlacement.ren, ih]

private def retimeSpineClocks {X : Type} (σ : Times) :
    (S : SpineShape X) → S.clocks → S.clocks
  | .hole, _ => ()
  | .fork L S R, c =>
    (σ c.1, CompactShape.mapForestClocks σ L c.2.1,
      retimeSpineClocks σ S c.2.2.1, CompactShape.mapForestClocks σ R c.2.2.2)

private theorem realize_retimeSpine {X : Type} (σ : Times) (S : SpineShape X)
    (c : S.clocks) :
    S.realize (retimeSpineClocks σ S c) = (S.realize c).retimeClocks σ := by
  induction S with
  | hole => rfl
  | fork L S R ih =>
    simp only [retimeSpineClocks, SpineShape.realize, Spine.retimeClocks, ih,
      realize_mapForestClocks_retime]

private theorem measurable_retimeSpine {X : Type} (S : SpineShape X) (c : S.clocks) :
    Measurable (fun σ : Times => retimeSpineClocks σ S c) := by
  induction S with
  | hole => exact measurable_const
  | fork L S R ih =>
    exact (measurable_pi_apply c.1).prodMk
      ((times_forest_measurable L c.2.1).prodMk
        ((ih c.2.2.1).prodMk (times_forest_measurable R c.2.2.2)))

private theorem spine_times_eval {X : Type} {F : Spine X → ℝ}
    (hF : SpineTestMeasurable (fun _ : Unit => F)) (P : Spine X) :
    Measurable (fun σ : Times => F (P.retimeClocks σ)) := by
  have H := (hF P.shapeOf.1).comp
    (measurable_const.prodMk (measurable_retimeSpine P.shapeOf.1 P.shapeOf.2) :
      Measurable (fun σ : Times => ((), retimeSpineClocks σ P.shapeOf.1 P.shapeOf.2)))
  simpa only [Function.comp_def, realize_retimeSpine, Spine.realize_shapeOf] using H

private theorem spine_times_regular {h : ℕ} {F : Spine (N h) → ℝ}
    (hF : MovingPlacement.ok F) (P : Spine (N h)) :
    Placement.Regular (fun σ => F (P.retimeClocks σ)) := by
  obtain ⟨B,hB⟩ := hF.2
  refine ⟨spine_times_eval hF.1 P, B, (abs_nonneg (F .hole)).trans (hB .hole), ?_⟩
  intro σ
  exact hB _

private def weights (D : Trial) := nativeScalarWeights (imageProfile D) D.s

private theorem weights_bdd (D : Trial) : (weights D).Bounded 1 1 :=
  nativeScalarWeights_bounded _ _ ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

private theorem weights_left (D : Trial) : Measurable (weights D).left :=
  nativeScalarWeights_left_measurable _ _

private theorem weights_right (D : Trial) : Measurable (weights D).right :=
  nativeScalarWeights_right_measurable _ _

private theorem weights_free (D : Trial) (hc : WeakClock D) :
    (weights D).free = (freeMeasure D).map (varianceMap D) := hc.free.symm

private instance finiteFree (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  freeMeasure_finite_reserve D

private instance finiteMarks (D : Trial) : IsFiniteMeasure (marks D) := by
  unfold marks
  infer_instance

private instance finiteWeights (D : Trial) : IsFiniteMeasure (weights D).free :=
  parisiFreeMeasure_finite _ _

private theorem integrable_of_bound {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {g : Z → ℝ} (hg : Measurable g) {C : ℝ} (h : ∀ z, |g z| ≤ C) :
    Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (.of_forall h)

private theorem clock_zero {D : Trial} (hc : WeakClock D) : varianceMap D 0 = 0 :=
  hc.2.2.2.2.2.1

private theorem clock_one {D : Trial} (hc : WeakClock D) : varianceMap D 1 = 1 :=
  hc.2.2.2.2.2.2.1

private theorem lift_zero (D : Trial) (r y : Level) : liftTwo D r y 0 = varianceMap D r := by
  unfold liftTwo
  exact ite_eq_left rfl

private theorem lift_one (D : Trial) (r y : Level) : liftTwo D r y 1 = varianceMap D y := by
  simp [liftTwo, one_ne_zero]

private theorem update_first (D : Trial) (r : Level) :
    Function.update (liftTwo D 0 0) 0 (varianceMap D r) = liftTwo D r 0 := by
  funext q
  by_cases h : q = 0
  · subst q; rw [Function.update_self, lift_zero]
  · simp [liftTwo, h]

private theorem update_second (D : Trial) (r y : Level) :
    Function.update (liftTwo D r 0) 1 (varianceMap D y) = liftTwo D r y := by
  funext q
  by_cases h : q = 1
  · subst q; rw [Function.update_self, lift_one]
  · simp [liftTwo, h]

private theorem lift_measurable {D : Trial} (hc : WeakClock D) :
    Measurable (fun z : Level × Level => liftTwo D z.1 z.2) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q = 0
  · subst q
    simpa only [lift_zero, Function.comp_def] using hc.continuous.measurable.comp
      (measurable_fst : Measurable (Prod.fst : Level × Level → Level))
  · by_cases h' : q = 1
    · subst q
      simpa only [lift_one, Function.comp_def] using hc.continuous.measurable.comp
        (measurable_snd : Measurable (Prod.snd : Level × Level → Level))
    · simpa only [liftTwo, h, h', ite_false] using
        (measurable_const (a := q) : Measurable (fun _ : Level × Level => q))

private def zeroMarkMass (D : Trial) := (marks D).real {(0 : Level)}

private theorem zeroMarkMass_ge (D : Trial) : 1 ≤ zeroMarkMass D := by
  unfold zeroMarkMass marks
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  have h : (Measure.dirac (0 : Level)).real {0} = 1 := by simp [Measure.real]
  rw [h]
  linarith only [measureReal_nonneg (μ := freeMeasure D) (s := ({0} : Set Level))]

private def dummy (D : Trial) (q : Level) : ℝ :=
    if q = 0 then (zeroMarkMass D)⁻¹ else 0

private theorem dummy_measurable (D : Trial) : Measurable (dummy D) :=
  measurable_const.ite (measurableSet_singleton _) measurable_const

private theorem dummy_bound (D : Trial) (q : Level) : |dummy D q| ≤ 1 := by
  unfold dummy
  split_ifs
  · rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (zeroMarkMass_ge D)))]
    exact inv_le_one_of_one_le₀ (zeroMarkMass_ge D)
  · simp

private theorem dummy_integral (D : Trial) (G : Level → ℝ) :
    (∫ q, dummy D q * G q ∂marks D) = G 0 := by
  have hh : (fun q => dummy D q * G q) =
      ({0} : Set Level).indicator (fun q => (zeroMarkMass D)⁻¹ * G q) := by
    funext q
    by_cases h : q = 0 <;> simp [dummy, Set.indicator, h]
  rw [hh, integral_indicator (measurableSet_singleton _), integral_singleton]
  change zeroMarkMass D * ((zeroMarkMass D)⁻¹ * G 0) = G 0
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le (zeroMarkMass_ge D))), one_mul]

private def density (D : Trial) (σ : Times) (j : Draw) (q : Level) : ℝ :=
  match j with
  | .stay => dummy D q
  | .join p k => ((weights D).left (σ p) - (k : ℝ) * (weights D).right (σ p)) * dummy D q
  | .birth _ a b => if varianceMap D q ∈ Draw.domain σ a b then -1 else 0

private theorem density_measurable {D : Trial} (hc : WeakClock D) (j : Draw) :
    Measurable (fun z : Times × Level => density D z.1 j z.2) := by
  cases j with
  | stay => exact (dummy_measurable D).comp measurable_snd
  | join p k =>
    have hs := (measurable_pi_apply p).comp (measurable_fst :
      Measurable (Prod.fst : Times × Level → Times))
    exact (((weights_left D).comp hs).sub
      (((weights_right D).comp hs).const_mul (k : ℝ))).mul
        ((dummy_measurable D).comp measurable_snd)
  | birth u a b =>
    exact measurable_const.ite
      ((Draw.measurableDomain a b).preimage
        (measurable_fst.prodMk (hc.continuous.measurable.comp measurable_snd))) measurable_const

private theorem density_bound (D : Trial) (σ : Times) (j : Draw) (q : Level) :
    |density D σ j q| ≤ 1 + (j.degree : ℝ) := by
  cases j with
  | stay => simpa [density, Draw.degree] using dummy_bound D q
  | join p k =>
    have hw := weights_bdd D
    have ha := hw.left (σ p)
    have hb := hw.right (σ p)
    simp only [density, Draw.degree, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (dummy_bound D q)).trans ?_
    refine (abs_sub_le _ 0 _).trans ?_
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    exact add_le_add ha ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans_eq (mul_one _))
  | birth u a b =>
    simp only [density, Draw.degree, Nat.cast_zero, add_zero]
    split_ifs <;> norm_num

private theorem domain_measurable (σ : Times) (a : Level) (b : Option Level) :
    MeasurableSet (Draw.domain σ a b) := by
  cases b
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

private theorem zero_not_domain (σ : Times) (a : Level) (b : Option Level) :
    0 ∉ Draw.domain σ a b := by
  cases b <;> exact fun h => (not_lt_of_ge (σ a).property.1) h.1

private theorem draw_integral {D : Trial} (hc : WeakClock D) (σ : Times)
    (u : Level) (h0 : σ u = 0) (j : Draw) (hj : ∀ q ∈ j.fresh, q = u)
    (G : Times → ℝ) (hG : Placement.Regular G) :
    (∫ q, density D σ j q * G (Function.update σ u (varianceMap D q)) ∂marks D) =
      j.apply (weights D) σ G := by
  have he : Function.update σ u (varianceMap D 0) = σ := by
    rw [clock_zero hc, ← h0, Function.update_eq_self]
  cases j with
  | stay => simp only [density, Draw.apply, dummy_integral, he]
  | join p k =>
    simp only [density, Draw.apply, mul_assoc, integral_const_mul, dummy_integral, he]
  | birth v a b =>
    have huv := hj v (by simp [Draw.fresh])
    subst v
    let J := Draw.domain σ a b
    let H (t : Level) := G (Function.update σ u t)
    let K := J.indicator (fun t => -H t)
    have hmK : Measurable K :=
      ((hG.meas.comp (measurable_update σ)).neg).indicator (domain_measurable σ a b)
    obtain ⟨B,hB,hGB⟩ := hG.bound
    have hbK (t : Level) : |K t| ≤ B := by
      unfold K H
      by_cases ht : t ∈ J
      · simpa only [indicator_of_mem ht, abs_neg, Real.norm_eq_abs] using hGB (Function.update σ u t)
      · simpa only [indicator_of_notMem ht, abs_zero] using hB
    have heq (q : Level) : density D σ (.birth u a b) q *
        G (Function.update σ u (varianceMap D q)) = K (varianceMap D q) := by
      change (if varianceMap D q ∈ J then (-1 : ℝ) else 0) * H (varianceMap D q) = _
      by_cases hq : varianceMap D q ∈ J
      · rw [ite_eq_left hq, show K (varianceMap D q) = -H (varianceMap D q) from indicator_of_mem hq _,
          neg_one_mul]
      · rw [ite_eq_right hq, show K (varianceMap D q) = 0 from indicator_of_notMem hq _, zero_mul]
    simp_rw [heq]
    have hm : Measurable (fun q : Level => K (varianceMap D q)) :=
      hmK.comp hc.continuous.measurable
    have hi := integrable_of_bound (μ := freeMeasure D) hm (fun q => hbK (varianceMap D q))
    have hd := integrable_of_bound (μ := Measure.dirac 0) hm (fun q => hbK (varianceMap D q))
    have hmap := integral_map (μ := freeMeasure D) hc.continuous.measurable.aemeasurable
      hmK.aestronglyMeasurable
    unfold marks
    rw [integral_add_measure hi hd, integral_dirac, clock_zero hc,
      show K 0 = 0 from indicator_of_notMem (zero_not_domain σ a b) _, add_zero, ← hmap,
      ← weights_free D hc]
    unfold K
    rw [integral_indicator (domain_measurable σ a b), integral_neg]
    rfl

private structure Raw (h : ℕ) where
  e : Option Bool
  P : Spine (N h)
  first : Draw
  second : Draw

private def nextSteps {h : ℕ} (e : Option Bool) (P : Spine (N h)) : List (Step (Spine (N h))) :=
  match e with
  | none => spineSteps (mark 0 true) 1 1 P
  | some _ => [⟨.stay, P⟩]

private def segment {h : ℕ} (S : Spine (N h)) (e : Option Bool) (b : Bool) : List (Raw h) :=
  (spineSteps (mark 0 b) 0 0 S).flatMap fun j =>
    (nextSteps e j.result).map fun l => ⟨e, l.result, j.draw, l.draw⟩

private def rawRows {h : ℕ} (S : Spine (N h)) : List (Raw h) :=
  segment S none false ++ segment S (some true) false ++ segment S (some false) true

private theorem next_bounds {h : ℕ} (e : Option Bool) (P : Spine (N h))
    {l : Step (Spine (N h))} (hl : l ∈ nextSteps e P) :
    l.draw.degree ≤ P.size ∧ (∀ q ∈ l.draw.fresh, q = 1) ∧
      spineClocks l.result = (↑l.draw.fresh : ClockBag) + spineClocks P := by
  cases e with
  | none => exact (spineSteps_bounds _ _ _ P hl).2
  | some b =>
    simp only [nextSteps, List.mem_singleton] at hl
    subst l
    simp [Draw.degree, Draw.fresh]

private theorem segment_bounds {h : ℕ} {S : Spine (N h)} {e : Option Bool}
    {b : Bool} {C : Raw h} (hC : C ∈ segment S e b) :
    C.first.degree ≤ S.size ∧ C.second.degree ≤ S.size + 2 ∧
      (∀ q ∈ C.first.fresh, q = 0) ∧ (∀ q ∈ C.second.fresh, q = 1) ∧
      spineClocks C.P = (↑C.second.fresh : ClockBag) + (↑C.first.fresh : ClockBag) + spineClocks S := by
  obtain ⟨j,hj,hi⟩ := List.mem_flatMap.mp hC
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hs,hd,hf,hc⟩ := spineSteps_bounds _ _ _ S hj
  obtain ⟨hd',hf',hc'⟩ := next_bounds e j.result hl
  exact ⟨hd, hd'.trans hs, hf, hf', by rw [hc', hc, add_assoc]⟩

private theorem raw_bounds {h : ℕ} {S : Spine (N h)} {C : Raw h} (hC : C ∈ rawRows S) :
    C.first.degree ≤ S.size ∧ C.second.degree ≤ S.size + 2 ∧
      (∀ q ∈ C.first.fresh, q = 0) ∧ (∀ q ∈ C.second.fresh, q = 1) ∧
      spineClocks C.P = (↑C.second.fresh : ClockBag) + (↑C.first.fresh : ClockBag) + spineClocks S := by
  simp only [rawRows, List.mem_append] at hC
  rcases hC with (hc | hc) | hc <;> exact segment_bounds hc

private theorem segment_count {h : ℕ} (S : Spine (N h)) (e : Option Bool) (b : Bool) :
    (segment S e b).length ≤ (2 * S.size) * (2 * (S.size + 2) + 1) := by
  unfold segment
  rw [← spineSteps_length (mark 0 b) 0 0 S]
  apply flat_length
  intro j hj
  rw [List.length_map]
  cases e with
  | none =>
    rw [nextSteps, spineSteps_length]
    have hs := (spineSteps_bounds _ _ _ S hj).1
    omega
  | some b =>
    simp [nextSteps]

private theorem raw_count {h : ℕ} (S : Spine (N h)) :
    (rawRows S).length ≤ 3 * ((2 * S.size) * (2 * (S.size + 2) + 1)) := by
  have ha := segment_count S none false
  have hb := segment_count S (some true) false
  have hc := segment_count S (some false) true
  simp only [rawRows, List.length_append]
  omega

private def rawDensity {h : ℕ} (D : Trial) (C : Raw h) (z : Level × Level) : ℝ :=
  density D (liftTwo D 0 0) C.first z.1 * density D (liftTwo D z.1 0) C.second z.2

private theorem density_param {Z : Type} [MeasurableSpace Z] {D : Trial} (hc : WeakClock D)
    (j : Draw) {σ : Z → Times} {q : Z → Level} (hσ : Measurable σ) (hq : Measurable q) :
    Measurable (fun z => density D (σ z) j (q z)) :=
  (density_measurable hc j).comp (hσ.prodMk hq)

private theorem lift_outer_measurable {D : Trial} (hc : WeakClock D) :
    Measurable (fun z : Level × Level => liftTwo D z.1 0) := by
  let diag (z : Level × Level) : Level × Level := (z.1, 0)
  have hd : Measurable diag := measurable_fst.prodMk measurable_const
  change Measurable ((fun z : Level × Level => liftTwo D z.1 z.2) ∘ diag)
  exact (lift_measurable hc).comp hd

private theorem rawDensity_measurable {h : ℕ} {D : Trial} (hc : WeakClock D) (C : Raw h) :
    Measurable (rawDensity D C) := by
  unfold rawDensity
  apply Measurable.mul
  · exact density_param hc C.first (σ := fun _ : Level × Level => liftTwo D 0 0)
      (q := Prod.fst) measurable_const measurable_fst
  · exact density_param hc C.second (σ := fun z : Level × Level => liftTwo D z.1 0)
      (q := Prod.snd) (lift_outer_measurable hc) measurable_snd

private theorem rawDensity_bound {h : ℕ} (D : Trial) (C : Raw h) (z : Level × Level) :
    |rawDensity D C z| ≤ (1 + (C.first.degree : ℝ)) * (1 + (C.second.degree : ℝ)) := by
  rw [rawDensity, abs_mul]
  exact mul_le_mul (density_bound ..) (density_bound ..) (abs_nonneg _) (by positivity)

private def rawPay {h : ℕ} (D : Trial) (F : Pay h) (C : Raw h) (z : Level × Level) : ℝ :=
  rawDensity D C z * F C.e (C.P.retimeClocks (liftTwo D z.1 z.2))

private theorem rawPay_integrable {h : ℕ} {D : Trial} (hc : WeakClock D) (F : Pay h)
    (C : Raw h) (hF : MovingPlacement.ok (F C.e)) :
    Integrable (rawPay D F C) ((marks D).prod (marks D)) := by
  obtain ⟨B,hB⟩ := hF.2
  refine integrable_of_bound (C := (1 + (C.first.degree : ℝ)) * (1 + (C.second.degree : ℝ)) * B)
    ((rawDensity_measurable hc C).mul
      ((spine_times_eval hF.1 C.P).comp (lift_measurable hc))) (fun z => ?_)
  rw [rawPay, abs_mul]
  exact mul_le_mul (rawDensity_bound D C z) (hB _) (abs_nonneg _) (by positivity)

private theorem raw_integral {h : ℕ} {D : Trial} (hc : WeakClock D) (F : Pay h) (C : Raw h)
    (hf : ∀ q ∈ C.first.fresh, q = 0) (hs : ∀ q ∈ C.second.fresh, q = 1)
    (hF : MovingPlacement.ok (F C.e)) :
    (∫ r, ∫ y, rawPay D F C (r,y) ∂marks D ∂marks D) =
      C.first.apply (weights D) (liftTwo D 0 0)
        (fun σ => C.second.apply (weights D) σ (fun τ => F C.e (C.P.retimeClocks τ))) := by
  let G (τ : Times) := F C.e (C.P.retimeClocks τ)
  have hG : Placement.Regular G := spine_times_regular hF C.P
  have hi (r : Level) : (∫ y, rawPay D F C (r,y) ∂marks D) =
      density D (liftTwo D 0 0) C.first r * C.second.apply (weights D) (liftTwo D r 0) G := by
    simp only [rawPay, rawDensity, ← show ∀ τ, G τ = F C.e (C.P.retimeClocks τ) from fun _ => rfl,
      mul_assoc, integral_const_mul]
    congr 1
    simpa only [update_second] using
      draw_integral hc (liftTwo D r 0) 1 (by rw [lift_one, clock_zero hc]) C.second hs G hG
  simp_rw [hi]
  exact (by
    simpa only [update_first] using
      draw_integral hc (liftTwo D 0 0) 0 (by rw [lift_zero, clock_zero hc]) C.first hf
        (fun σ => C.second.apply (weights D) σ G)
        (C.second.regular (weights_bdd D) (weights_left D) (weights_right D) hG))

private def continuation {h : ℕ} (D : Trial) (e : Option Bool) (F : Pay h) (P : Spine (N h)) : ℝ :=
  match e with
  | none => P.outside (weights D) (mark 0 true) 0 (F none)
  | some b => F (some b) P

private theorem continuation_eq {h : ℕ} (D : Trial) (e : Option Bool) (F : Pay h)
    (P : Spine (N h)) (hP : 1 ∉ spineClocks P) (σ : Times) (hσ : σ 1 = 0) :
    continuation D e F (P.retimeClocks σ) =
      ((nextSteps e P).map (Step.cost (weights D) σ (fun U τ => F e (U.retimeClocks τ)))).sum := by
  cases e with
  | none =>
    have he := outside_steps (weights D) σ (mark 0 true) 1 1 P hP (F none)
    rw [hσ] at he
    exact he
  | some b => simp [continuation, nextSteps, Step.cost, Draw.apply]

private theorem sum_flat_map {A B : Type} (l : List A) (k : A → List B) (F : B → ℝ) :
    ((l.flatMap k).map F).sum = (l.map (fun j => ((k j).map F).sum)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.flatMap_cons, ih]

private theorem segment_integral {h : ℕ} {D : Trial} (hc : WeakClock D)
    (S : Spine (N h)) (h0 : 0 ∉ spineClocks S) (h1 : 1 ∉ spineClocks S)
    (e : Option Bool) (b : Bool) (F : Pay h) (hF : MovingPlacement.ok (F e)) :
    (S.retimeClocks (liftTwo D 0 0)).outside (weights D) (mark 0 b) 0 (continuation D e F) =
      ((segment S e b).map (fun C => ∫ r, ∫ y, rawPay D F C (r,y) ∂marks D ∂marks D)).sum := by
  have hz : liftTwo D 0 0 0 = 0 := (lift_zero D 0 0).trans (clock_zero hc)
  have ho := outside_steps (weights D) (liftTwo D 0 0) (mark 0 b) 0 0 S h0 (continuation D e F)
  rw [hz] at ho
  rw [ho]
  rw [segment, sum_flat_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨_,_,hf,hc'⟩ := spineSteps_bounds _ _ _ S hj
  have hJ : 1 ∉ spineClocks j.result := by
    rw [hc', Multiset.mem_add, Multiset.mem_coe, not_or]
    exact ⟨fun he => one_ne_zero (hf 1 he), h1⟩
  let H (P : Spine (N h)) (τ : Times) :=
    ((nextSteps e P).map (Step.cost (weights D) τ (fun U θ => F e (U.retimeClocks θ)))).sum
  have hA : liftTwo D 0 0 1 = 0 := (lift_one D _ _).trans (clock_zero hc)
  have hcongr := push_eq (weights D) (liftTwo D 0 0) (s := j) hf
    (f := fun P τ => continuation D e F (P.retimeClocks τ)) (g := H)
    (continuation_eq D e F j.result hJ _ hA)
    (fun q => continuation_eq D e F j.result hJ _ (by rw [Function.update_of_ne one_ne_zero, hA]))
  rw [hcongr]
  change j.draw.apply (weights D) (liftTwo D 0 0) (H j.result) = _
  unfold H
  rw [Draw.sum]
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact (raw_integral hc F ⟨e,l.result,j.draw,l.draw⟩ hf
      (next_bounds e j.result hl).2.1 hF).symm
  · intro l _
    exact l.draw.regular (weights_bdd D) (weights_left D) (weights_right D)
      (spine_times_regular hF l.result)

private theorem comb_spine_info {X : Type} (b : Observations X) :
    (comb b).size = 3 * b.length ∧ spineClocks (comb b) = ↑(b.map Prod.fst) := by
  induction b with
  | nil => exact ⟨rfl, rfl⟩
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [comb, Spine.size, CompactForest.size, CompactTree.size, CompactTree.twig, ih.1,
      List.length_cons, spineClocks, CompactForest.windowForks, CompactTree.windowForks,
      zero_add, add_zero, List.map_cons, Multiset.cons_coe, ih.2, and_true]
    omega

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem starting_clocks (d : MovingProbe f h) (q : Level) :
    q ∈ spineClocks d.spine ↔ ∃ i, varianceMap x.D (d.v i) = q := by
  simp only [MovingProbe.spine, (comb_spine_info _).2, Multiset.mem_coe, List.mem_map,
    jointPast, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_, ⟨i,rfl⟩, rfl⟩

private theorem starting_interior (d : MovingProbe f h) {q : Level}
    (hq : q ∈ spineClocks d.spine) : q ∈ Ioo (0 : Level) 1 := by
  obtain ⟨i,rfl⟩ := (starting_clocks d q).mp hq
  have hi : d.v i ∈ List.ofFn d.v ++ [d.t] :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hv := (d.chart.2 _ hi).1
  exact ⟨(clock_zero f.hc) ▸ f.hc.monotone hv.1, (clock_one f.hc) ▸ f.hc.monotone hv.2⟩

private theorem starting_size (d : MovingProbe f h) : d.spine.size = 3 * h := by
  simp only [MovingProbe.spine, (comb_spine_info _).1, jointPast, List.length_ofFn]

private theorem raw_outside (d : MovingProbe f h) (F : Pay h) (hF : ∀ e, MovingPlacement.ok (F e)) :
    MovingPlacement.outside d F =
      ((rawRows d.spine).map fun C => ∫ r, ∫ y, rawPay x.D F C (r,y) ∂marks x.D ∂marks x.D).sum := by
  have h0 : 0 ∉ spineClocks d.spine := fun hq => (lt_irrefl _) (starting_interior d hq).1
  have h1 : 1 ∉ spineClocks d.spine := fun hq => (lt_irrefl _) (starting_interior d hq).2
  have hS : d.spine.retimeClocks (liftTwo x.D 0 0) = d.spine.retimeClocks id := by
    apply retime_spine_congr
    intro p hp
    have hi := starting_interior d hp
    simp [liftTwo, hi.1.ne', hi.2.ne]
  have hre : ∀ (S : Spine (N h)), S.retimeClocks id = S := by
    intro S
    induction S with
    | hole => rfl
    | fork p L S R ih =>
      simp only [Spine.retimeClocks, id_eq, CompactForest.retime_eq_of_fixed id _ (fun _ _ => rfl), ih]
  rw [hre] at hS
  simp only [rawRows, List.map_append, List.sum_append, ← segment_integral f.hc d.spine h0 h1 _ _ F (hF _),
    hS]
  rfl

open MovingPlacement (Tree level)

mutual
  private theorem forks_window (T : Tree h) :
      MovingPlacement.forks T = T.windowForks univ := by
    cases T with
    | leaf A => rfl
    | fork p cs =>
      simp only [MovingPlacement.forks, CompactTree.windowForks, Set.mem_univ, ite_true,
        forest_window cs]
  termination_by structural T

  private theorem forest_window (cs : CompactForest (N h)) :
      MovingPlacement.forest cs = cs.windowForks univ := by
    cases cs with
    | nil => rfl
    | cons T cs =>
      simp only [MovingPlacement.forest, CompactForest.windowForks, forks_window T, forest_window cs]
  termination_by structural cs
end

mutual
  private theorem forks_retime (T : Tree h) (g : Times) :
      MovingPlacement.forks (T.retimeClocks g) = (MovingPlacement.forks T).map g := by
    cases T with
    | leaf A => rfl
    | fork p cs =>
      simp only [CompactTree.retimeClocks, MovingPlacement.forks, Multiset.map_cons, forest_retime cs g]
  termination_by structural T

  private theorem forest_retime (cs : CompactForest (N h)) (g : Times) :
      MovingPlacement.forest (cs.retimeClocks g) = (MovingPlacement.forest cs).map g := by
    cases cs with
    | nil => rfl
    | cons T cs =>
      simp only [CompactForest.retimeClocks, MovingPlacement.forest, Multiset.map_add,
        forks_retime T g, forest_retime cs g]
  termination_by structural cs
end

private theorem plug_exterior_clocks (P : Spine (N h)) (e : Option Bool) :
    MovingPlacement.forks (P.plug (exteriorLeaf 0 e)) = spineClocks P := by
  rw [forks_window]
  cases e <;> exact plug_clocks P _

private theorem mem_forks (T : Tree h) (q : Level) :
    q ∈ MovingPlacement.forks T ↔ q ∈ T.forkNodes := by
  rw [forks_window, CompactTree.mem_windowForks]
  exact ⟨And.right, fun he => ⟨mem_univ _, he⟩⟩

mutual
  private theorem measurable_retime_eq {X : Type} (T V : CompactTree X) :
      MeasurableSet {g : Times | T.retimeClocks g = V} := by
    cases T <;> cases V <;> simp only [CompactTree.retimeClocks, reduceCtorEq]
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    case fork.fork p cs q ds =>
      simp only [CompactTree.fork.injEq, Set.ofPred_and]
      exact ((measurable_pi_apply p) (measurableSet_singleton q)).inter (measurable_forest_eq cs ds)
  termination_by structural T

  private theorem measurable_forest_eq {X : Type} (cs ds : CompactForest X) :
      MeasurableSet {g : Times | cs.retimeClocks g = ds} := by
    cases cs <;> cases ds <;> simp only [CompactForest.retimeClocks, reduceCtorEq]
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    case cons.cons T ts U us =>
      simp only [CompactForest.cons.injEq, Set.ofPred_and]
      exact (measurable_retime_eq T U).inter (measurable_forest_eq ts us)
  termination_by structural cs
end

private theorem measurable_bag_all (M : ClockBag) (B : Level → Set Times)
    (hB : ∀ q, MeasurableSet (B q)) :
    MeasurableSet {g : Times | ∀ q ∈ M, g ∈ B q} := by
  induction M using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.notMem_zero, false_implies, implies_true] using (MeasurableSet.const True)
  | cons p M ih =>
    convert (hB p).inter ih using 1
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, Multiset.mem_cons]
    exact ⟨fun H => ⟨H p (Or.inl rfl), fun q hq => H q (Or.inr hq)⟩,
      fun H q hq => hq.elim (fun he => he ▸ H.1) (H.2 q)⟩

private theorem measurable_bag_nodup (M : ClockBag) :
    MeasurableSet {g : Times | (M.map g).Nodup} := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.nodup_zero]
    exact MeasurableSet.const True
  | cons p M ih =>
    have hN := measurable_bag_all M (fun q => {g : Times | g q ≠ g p})
      (fun q => (measurableSet_eq_fun (measurable_pi_apply q) (measurable_pi_apply p)).compl)
    convert hN.inter ih using 1
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, Multiset.map_cons, Multiset.nodup_cons,
      Multiset.mem_map, not_exists, not_and]

private theorem regular_measurable (d : MovingProbe f h) (T : Tree h) :
    MeasurableSet {g : Times | MovingPlacement.Regular d (T.retimeClocks g)} := by
  have ho : MeasurableSet {g : Times | (T.retimeClocks g).orderedForks} := by
    have hM := (measurable_ordered_realize (CompactShape.shapeOf T).1).preimage
      (times_measurable (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2)
    simpa only [Set.preimage_ofPred_eq, realize_mapClocks_retime, CompactShape.realize_shapeOf] using hM
  let K := MovingPlacement.old (h := h)
  have ht : MeasurableSet {g : Times | (T.trimKeep K).map (CompactTree.retimeClocks g) =
      (jointTree (d.v,d.t)).trimKeep K} := by
    cases T.trimKeep K <;> cases (jointTree (d.v,d.t)).trimKeep K <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq]
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
    case some.some U V =>
      simpa only [Option.some.injEq] using measurable_retime_eq U V
  have hi := measurable_bag_all (MovingPlacement.forks T)
    (fun q => {g : Times | g q ∈ Ioo (0 : Level) 1})
    (fun q => (measurable_pi_apply q) measurableSet_Ioo)
  have hn : MeasurableSet {g : Times | T.labels.Nodup} := MeasurableSet.const _
  have he : MeasurableSet {g : Times | ∀ z, z ∈ T.labels ↔
      K z ∨ z = mark 0 false ∨ z = mark 0 true} := MeasurableSet.const _
  have hl : MeasurableSet {g : Times | ¬T.shareLeaf (mark 0 false) (mark 0 true)} :=
    MeasurableSet.const _
  convert ho.inter (hn.inter (he.inter (ht.inter (hl.inter
    ((measurable_bag_nodup (MovingPlacement.forks T)).inter hi))))) using 1
  ext g
  simp only [mem_ofPred_eq, mem_inter_iff]
  have hi' : (∀ q ∈ (MovingPlacement.forks T).map g, q ∈ Ioo (0 : Level) 1) ↔
      ∀ q ∈ MovingPlacement.forks T, g q ∈ Ioo (0 : Level) 1 := by
    simp only [Multiset.mem_map]
    exact ⟨fun H q hq => H _ ⟨q,hq,rfl⟩, fun H q ⟨p,hp,heq⟩ => heq ▸ H p hp⟩
  constructor
  · intro H
    exact ⟨H.ordered, by simpa only [CompactTree.retime_labels] using H.names, by simpa only [CompactTree.retime_labels] using H.exactNames,
      by simpa only [CompactTree.retime_trim] using H.oldChart,
      by simpa only [CompactTree.retime_shareLeaf] using H.live,
      by simpa only [forks_retime] using H.nodup,
      hi'.mp (by simpa only [forks_retime] using H.interior)⟩
  · rintro ⟨ho',hn',he',ht',hl',hd',hi''⟩
    exact ⟨ho', by simpa only [CompactTree.retime_labels] using hn',
      by simpa only [CompactTree.retime_labels] using he',
      by simpa only [CompactTree.retime_trim] using ht',
      by simpa only [CompactTree.retime_shareLeaf] using hl',
      by simpa only [forks_retime] using hd',
      by simpa only [forks_retime] using hi'.mpr hi''⟩

private def physicalTimes (D : Trial) (hc : WeakClock D) (σ : Times) : Times :=
  (trialClockEquiv D hc).symm ∘ σ

private theorem physicalTimes_measurable {D : Trial} (hc : WeakClock D) :
    Measurable (physicalTimes D hc) := by
  apply Measurable.of_eval
  intro q
  exact (trialClockEquiv D hc).symm.continuous.measurable.comp (measurable_pi_apply q)

private theorem from_variance {D : Trial} (hc : WeakClock D) (q : Level) :
    (trialClockEquiv D hc).symm (varianceMap D q) = q := by
  rw [← trialClockEquiv_eq D hc]
  exact Homeomorph.symm_apply_apply _ _

private theorem view_retime (d : MovingProbe f h) (e : Option Bool) (P : Spine (N h)) (σ : Times) :
    MovingPlacement.view d e (P.retimeClocks σ) =
      (P.plug (exteriorLeaf 0 e)).retimeClocks (physicalTimes x.D f.hc σ) := by
  unfold MovingPlacement.view physicalTimes
  have he : (exteriorLeaf 0 e : Tree h).retimeClocks σ = exteriorLeaf 0 e := by
    cases e <;> rfl
  rw [← CompactTree.retime_comp, Spine.retime_plug σ P, he]

mutual
  private theorem shared_retime {X : Type} (T : CompactTree X) (g : Times) (a b : X)
      (ha : a ∈ T.labels) (hb : b ∈ T.labels) (hs : ¬T.shareLeaf a b) :
      (T.retimeClocks g).sharedLevel a b = g (T.sharedLevel a b) := by
    cases T with
    | leaf A => exact (hs ⟨ha,hb⟩).elim
    | fork q cs => exact shared_forest_retime cs g a b q hs
  termination_by structural T

  private theorem shared_forest_retime {X : Type} (cs : CompactForest X) (g : Times)
      (a b : X) (q : Level) (hs : ¬CompactTree.shareLeafForest a b cs) :
      CompactTree.sharedLevelForest a b (g q) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest a b q cs) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, CompactTree.retime_labels]
      split_ifs with ht
      · exact shared_retime T g a b ht.1 ht.2 (fun H => hs (Or.inl H))
      · exact shared_forest_retime ts g a b q (fun H => hs (Or.inr H))
  termination_by structural cs
end

private theorem level_mem {d : MovingProbe f h} {U : Tree h} (hU : MovingPlacement.Regular d U) :
    level U ∈ MovingPlacement.forks U :=
  (mem_forks U _).mpr (CompactTree.sharedLevel_mem hU.names
    ((hU.exactNames _).mpr (Or.inr (Or.inl rfl)))
    ((hU.exactNames _).mpr (Or.inr (Or.inr rfl))) hU.live)

private def template {h : ℕ} (C : Raw h) : Tree h := C.P.plug (exteriorLeaf 0 C.e)

private def meetClock {h : ℕ} (C : Raw h) : Level := level (template C)

private def atPoint (d : MovingProbe f h) (C : Raw h) (z : Level × Level) : Tree h :=
  MovingPlacement.view d C.e (C.P.retimeClocks (liftTwo x.D z.1 z.2))

private theorem raw_key (d : MovingProbe f h) (C : Raw h) (z : Level × Level)
    (H : MovingPlacement.Regular d (atPoint d C z)) :
    meetClock C ∈ spineClocks C.P ∧
      level (atPoint d C z) = physicalTimes x.D f.hc (liftTwo x.D z.1 z.2) (meetClock C) ∧
      ((spineClocks C.P).map (physicalTimes x.D f.hc (liftTwo x.D z.1 z.2))).Nodup := by
  let g := physicalTimes x.D f.hc (liftTwo x.D z.1 z.2)
  have he : atPoint d C z = (template C).retimeClocks g := view_retime d ..
  rw [he] at H ⊢
  have hn : (template C).labels.Nodup := by simpa only [CompactTree.retime_labels] using H.names
  have ha : mark 0 false ∈ (template C).labels := by
    rw [← CompactTree.retime_labels g]
    exact (H.exactNames _).mpr (Or.inr (Or.inl rfl))
  have hb : mark 0 true ∈ (template C).labels := by
    rw [← CompactTree.retime_labels g]
    exact (H.exactNames _).mpr (Or.inr (Or.inr rfl))
  have hl : ¬(template C).shareLeaf (mark 0 false) (mark 0 true) := by
    simpa only [CompactTree.retime_shareLeaf] using H.live
  have hW : MovingPlacement.forks (template C) = spineClocks C.P := plug_exterior_clocks C.P C.e
  refine ⟨?_, shared_retime (template C) g _ _ ha hb hl, ?_⟩
  · rw [← hW]
    exact (mem_forks _ _).mpr (CompactTree.sharedLevel_mem hn ha hb hl)
  · simpa only [forks_retime, hW] using H.nodup

private def swapEndpoints (q : Level) : Level :=
  if q = 0 then 1 else if q = 1 then 0 else q

private theorem lift_swap (D : Trial) (r y : Level) :
    liftTwo D r y ∘ swapEndpoints = liftTwo D y r := by
  funext q
  by_cases hq : q = 0
  · subst q
    simp [swapEndpoints, lift_zero, lift_one]
  · by_cases hq' : q = 1
    · subst q
      simp [swapEndpoints, lift_zero, lift_one, one_ne_zero]
    · simp [swapEndpoints, liftTwo, hq, hq']

private theorem spine_retime_comp {X : Type} (P : Spine X) (g σ : Times) :
    (P.retimeClocks g).retimeClocks σ = P.retimeClocks (σ ∘ g) := by
  induction P with
  | hole => rfl
  | fork p L P R ih =>
    simp only [Spine.retimeClocks, CompactForest.retime_comp, Function.comp_def, ih]

private def coords {h : ℕ} (C : Raw h) (z : Level × Level) : Level × Level :=
  if meetClock C = 0 then z.swap else z

private def orientedSpine {h : ℕ} (C : Raw h) : Spine (N h) :=
  if meetClock C = 0 then C.P.retimeClocks swapEndpoints else C.P

private theorem oriented_slot {h : ℕ} (D : Trial) (C : Raw h) (z : Level × Level) :
    (orientedSpine C).retimeClocks (liftTwo D z.1 z.2) =
      C.P.retimeClocks (liftTwo D (coords C z).1 (coords C z).2) := by
  by_cases hk : meetClock C = 0
  · simp only [orientedSpine, coords, hk, ite_true, Prod.swap, spine_retime_comp, lift_swap]
  · simp only [orientedSpine, coords, hk, ite_false]

private theorem coords_measurable {h : ℕ} (C : Raw h) : Measurable (coords C) := by
  unfold coords
  by_cases hk : meetClock C = 0
  · simpa only [hk, ite_true] using (measurable_swap : Measurable (Prod.swap : Level × Level → _))
  · simp only [hk, ite_false]
    exact measurable_id

private def cellFresh {h : ℕ} (C : Raw h) : Bool := decide (meetClock C = 0 ∨ meetClock C = 1)

private def cellDensity (d : MovingProbe f h) (C : Raw h) (z : Level × Level) : ℝ :=
  if MovingPlacement.Regular d (atPoint d C (coords C z)) then rawDensity x.D C (coords C z) else 0

private theorem regular_point (d : MovingProbe f h) (C : Raw h) :
    MeasurableSet {z : Level × Level | MovingPlacement.Regular d (atPoint d C z)} := by
  have hm : Measurable (fun z : Level × Level => physicalTimes x.D f.hc (liftTwo x.D z.1 z.2)) :=
    (physicalTimes_measurable f.hc).comp (lift_measurable f.hc)
  simpa only [Set.preimage_ofPred_eq, atPoint, view_retime, template] using
    (regular_measurable d (template C)).preimage hm

private theorem cellDensity_measurable (d : MovingProbe f h) (C : Raw h) :
    Measurable (cellDensity d C) :=
  ((rawDensity_measurable f.hc C).comp (coords_measurable C)).ite
    ((regular_point d C).preimage (coords_measurable C)) measurable_const

private theorem cellDensity_bound (d : MovingProbe f h) (C : Raw h) (z : Level × Level) :
    |cellDensity d C z| ≤ (1 + (C.first.degree : ℝ)) * (1 + (C.second.degree : ℝ)) := by
  unfold cellDensity
  split_ifs
  · exact rawDensity_bound x.D C _
  · simp only [abs_zero]
    positivity

private theorem cell_support (d : MovingProbe f h) (C : Raw h) (hC : C ∈ rawRows d.spine)
    (z : Level × Level) (hz : cellDensity d C z ≠ 0) :
    MovingPlacement.Regular d (atPoint d C (coords C z)) ∧
      if cellFresh C then level (atPoint d C (coords C z)) = z.2 ∧ z.2 ∉ range d.v
      else level (atPoint d C (coords C z)) ∈ range d.v := by
  have hR : MovingPlacement.Regular d (atPoint d C (coords C z)) := by
    by_contra hl
    exact hz (ite_eq_right hl)
  obtain ⟨hk, hLevel, hN⟩ := raw_key d C (coords C z) hR
  obtain ⟨_,_,hFirst,hSecond,hClocks⟩ := raw_bounds hC
  let g := physicalTimes x.D f.hc (liftTwo x.D (coords C z).1 (coords C z).2)
  have hold (q : Level) (hq : q ∈ spineClocks d.spine) : g q = (trialClockEquiv x.D f.hc).symm q := by
    have hI := starting_interior d hq
    simp only [g, physicalTimes, Function.comp_def, liftTwo, hI.1.ne', hI.2.ne, ite_false]
  refine ⟨hR,?_⟩
  by_cases hNew : meetClock C = 0 ∨ meetClock C = 1
  · have he : level (atPoint d C (coords C z)) = z.2 := by
      rw [hLevel]
      rcases hNew with hZ | hO
      · simp only [hZ, coords, ite_true, Prod.swap, physicalTimes, Function.comp_def,
          lift_zero, from_variance]
      · simp only [hO, coords, one_ne_zero, ite_false, physicalTimes, Function.comp_def,
          lift_one, from_variance]
    simp only [cellFresh, decide_eq_true_eq, hNew, ite_true]
    refine ⟨he, ?_⟩
    rintro ⟨i,hi⟩
    let q := varianceMap x.D (d.v i)
    have hq : q ∈ spineClocks d.spine := (starting_clocks d q).mpr ⟨i,rfl⟩
    have hqC : q ∈ spineClocks C.P := by
      rw [hClocks]
      exact Multiset.mem_add.mpr (Or.inr hq)
    have hqg : g q = d.v i := (hold q hq).trans (from_variance f.hc _)
    have heq : meetClock C = q :=
      Multiset.inj_on_of_nodup_map hN _ hk _ hqC (hLevel.symm.trans (he.trans (hi.symm.trans hqg.symm)))
    have hI := starting_interior d hq
    exact hNew.elim (fun hZ => hI.1.ne' (heq.symm.trans hZ)) (fun hO => hI.2.ne (heq.symm.trans hO))
  · simp only [cellFresh, decide_eq_true_eq, hNew, ite_false]
    have hOld : meetClock C ∈ spineClocks d.spine := by
      rw [hClocks, Multiset.mem_add, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe] at hk
      rcases hk with (hk | hk) | hk
      · exact (hNew (Or.inr (hSecond _ hk))).elim
      · exact (hNew (Or.inl (hFirst _ hk))).elim
      · exact hk
    obtain ⟨i,hi⟩ := (starting_clocks d _).mp hOld
    refine ⟨i, ?_⟩
    rw [hLevel]
    change d.v i = g (meetClock C)
    rw [hold _ hOld, ← hi, from_variance]

private theorem fresh_zero (d : MovingProbe f h) (C : Raw h) (hC : C ∈ rawRows d.spine)
    (hF : cellFresh C = true) (r : Level) : cellDensity d C (r,0) = 0 := by
  by_contra hN
  obtain ⟨hReg,hLevel⟩ := cell_support d C hC (r,0) hN
  simp only [hF, ite_true] at hLevel
  have hpos := (hReg.interior _ (level_mem hReg)).1
  rw [hLevel.1] at hpos
  exact (lt_irrefl (0 : Level)) hpos

private def cellPay (d : MovingProbe f h) (F : Pay h) (C : Raw h) (z : Level × Level) : ℝ :=
  cellDensity d C z * F C.e ((orientedSpine C).retimeClocks (liftTwo x.D z.1 z.2))

private theorem cellPay_eq (d : MovingProbe f h) (F : Pay h) (C : Raw h) (z : Level × Level) :
    cellPay d F C z = rawPay x.D (MovingPlacement.gate d F) C (coords C z) := by
  unfold cellPay
  rw [oriented_slot]
  change (if MovingPlacement.Regular d (atPoint d C (coords C z)) then rawDensity x.D C (coords C z)
      else 0) * F C.e (C.P.retimeClocks (liftTwo x.D (coords C z).1 (coords C z).2)) =
    rawDensity x.D C (coords C z) *
      (if MovingPlacement.Regular d (atPoint d C (coords C z)) then
        F C.e (C.P.retimeClocks (liftTwo x.D (coords C z).1 (coords C z).2)) else 0)
  split_ifs <;> simp

private theorem cellSlice_integrable (d : MovingProbe f h) (F : Pay h) (C : Raw h) (r : Level)
    (hF : MovingPlacement.ok (F C.e)) (μ : Measure Level) [IsFiniteMeasure μ] :
    Integrable (fun y => cellPay d F C (r,y)) μ := by
  obtain ⟨B,hB⟩ := hF.2
  have hm : Measurable (fun z : Level × Level => cellPay d F C z) :=
    (cellDensity_measurable d C).mul
      ((spine_times_eval hF.1 (orientedSpine C)).comp (lift_measurable f.hc))
  refine integrable_of_bound (C := (1 + (C.first.degree : ℝ)) * (1 + (C.second.degree : ℝ)) * B)
    (hm.comp (measurable_const.prodMk measurable_id)) (fun y => ?_)
  rw [cellPay, abs_mul]
  exact mul_le_mul (cellDensity_bound d C (r,y)) (hB _) (abs_nonneg _) (by positivity)

private theorem cell_integral (d : MovingProbe f h) (F : Pay h) (C : Raw h) (hC : C ∈ rawRows d.spine)
    (hF : MovingPlacement.ok (F C.e)) (hG : MovingPlacement.ok (MovingPlacement.gate d F C.e)) :
    (∫ r, ∫ y, cellPay d F C (r,y) ∂MovingPlacement.rho x.D (cellFresh C) ∂marks x.D) =
      (∫ r, ∫ y, rawPay x.D (MovingPlacement.gate d F) C (r,y) ∂marks x.D ∂marks x.D) := by
  have he (r : Level) : (∫ y, cellPay d F C (r,y) ∂MovingPlacement.rho x.D (cellFresh C)) =
      (∫ y, cellPay d F C (r,y) ∂marks x.D) := by
    unfold MovingPlacement.rho
    split_ifs with hh
    · unfold marks
      rw [integral_add_measure (cellSlice_integrable d F C r hF _)
        (cellSlice_integrable d F C r hF (Measure.dirac 0)), integral_dirac]
      simp only [cellPay, fresh_zero d C hC hh, zero_mul, add_zero]
    · rfl
  simp_rw [he, cellPay_eq]
  by_cases hk : meetClock C = 0
  · simp only [coords, hk, ite_true, Prod.swap]
    exact (integral_integral_swap
      (f := fun r y => rawPay x.D (MovingPlacement.gate d F) C (r,y))
      (rawPay_integrable f.hc _ C hG)).symm
  · simp only [coords, hk, ite_false]

private def gridOf (d : MovingProbe f h) : MovingPlacement.Grid h :=
  let L := rawRows d.spine
  { m := L.length
    e := fun i => (L.get i).e
    P := fun i => orientedSpine (L.get i)
    a := fun i => cellDensity d (L.get i)
    fresh := fun i => cellFresh (L.get i) }

private theorem grid_slot {h : ℕ} (D : Trial) (C : Raw h) (r y : Level) :
    MovingPlacement.ren (liftTwo D r y) (orientedSpine C) =
      C.P.retimeClocks (liftTwo D (coords C (r,y)).1 (coords C (r,y)).2) :=
  (spine_retime_eq_ren _ _).symm.trans (oriented_slot D C (r,y))

private theorem price_mono {h j k : ℕ} (hk : j ≤ k) : Sides.price h j ≤ Sides.price h k :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem grid_count (d : MovingProbe f h) : ((gridOf d).m : ℝ) ≤ Sides.price h 48 := by
  let A := 16 * (h + 1)
  have hp : Sides.Small h 16 (A : ℝ) := Sides.Small.of_nat le_rfl
  have hm := raw_count d.spine
  rw [starting_size d] at hm
  have hA : 3 ≤ A := by dsimp [A]; omega
  have hA' : 2 * (3 * h) ≤ A := by dsimp [A]; omega
  have hA'' : 2 * (3 * h + 2) + 1 ≤ A := by dsimp [A]; omega
  have hM : (rawRows d.spine).length ≤ A * (A * A) :=
    hm.trans (Nat.mul_le_mul hA (Nat.mul_le_mul hA' hA''))
  exact (show ((rawRows d.spine).length : ℝ) ≤ (A : ℝ) * ((A : ℝ) * (A : ℝ)) by
    exact_mod_cast hM).trans (hp.mul (hp.mul hp)).2

private theorem grid_density_bound (d : MovingProbe f h) (C : Raw h)
    (hC : C ∈ rawRows d.spine) (z : Level × Level) :
    |cellDensity d C z| ≤ Sides.price h 32 := by
  let A := 16 * (h + 1)
  have hp : Sides.Small h 16 (A : ℝ) := Sides.Small.of_nat le_rfl
  obtain ⟨ha,hb,_⟩ := raw_bounds hC
  rw [starting_size d] at ha hb
  have ha' : 1 + C.first.degree ≤ A := by dsimp [A]; omega
  have hb' : 1 + C.second.degree ≤ A := by dsimp [A]; omega
  have h₁ : 1 + (C.first.degree : ℝ) ≤ (A : ℝ) := by exact_mod_cast ha'
  have h₂ : 1 + (C.second.degree : ℝ) ≤ (A : ℝ) := by exact_mod_cast hb'
  exact (cellDensity_bound d C z).trans
    ((mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)).trans (hp.mul hp).2)

private theorem list_fin_sum {A : Type} (L : List A) (F : A → ℝ) :
    (∑ i : Fin L.length, F (L.get i)) = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons j L _ => simp [Fin.sum_univ_succ, List.get_eq_getElem]

private theorem grid_sum (d : MovingProbe f h) (F : Pay h)
    (hF : MovingPlacement.live d F) (hG : MovingPlacement.live d (MovingPlacement.gate d F)) :
    (gridOf d).sum x.D F = MovingPlacement.outside d (MovingPlacement.gate d F) := by
  rw [raw_outside d _ hG.1]
  simp only [MovingPlacement.Grid.sum, MovingPlacement.Grid.slot, ← spine_retime_eq_ren]
  let L := rawRows d.spine
  change (∑ i : Fin L.length, ∫ r, ∫ y, cellPay d F (L.get i) (r,y)
    ∂MovingPlacement.rho x.D (cellFresh (L.get i)) ∂marks x.D) = _
  rw [list_fin_sum L (fun C => ∫ r, ∫ y, cellPay d F C (r,y)
    ∂MovingPlacement.rho x.D (cellFresh C) ∂marks x.D)]
  congr 1
  apply List.map_congr_left
  intro C hC
  exact cell_integral d F C hC (hF.1 _) (hG.1 _)

private theorem grid_covers (d : MovingProbe f h) {j k : ℕ} (hk : 48 ≤ k)
    (hS : MovingPlacement.support d j) (hD : d.strict) :
    MovingPlacement.Grid.Covers d (gridOf d) k := by
  refine ⟨(grid_count d).trans (price_mono hk), ?_, ?_, ?_⟩
  · intro i
    let L := rawRows d.spine
    exact ⟨cellDensity_measurable d (L.get i), fun z =>
      (grid_density_bound d (L.get i) (List.get_mem L i) z).trans (price_mono (by omega))⟩
  · intro F hF
    obtain ⟨hG,he⟩ := hS hD F hF
    exact he.trans (grid_sum d F hF hG).symm
  · intro i
    let L := rawRows d.spine
    let C := L.get i
    refine Eventually.of_forall fun r => Eventually.of_forall fun y hy => ?_
    have he : (gridOf d).U d i r y = atPoint d C (coords C (r,y)) := by
      exact congrArg (MovingPlacement.view d C.e) (grid_slot x.D C r y)
    rw [he]
    exact cell_support d C (List.get_mem L i) (r,y) hy

public theorem MovingCover : SKSharp.MovingPlacement.MovingCoverStatement := by
  intro _ s j
  filter_upwards [eventually_ge_atTop (48 : ℕ)] with k hk
  exact Eventually.of_forall fun n x f h d hS hD => ⟨gridOf d, grid_covers d hk hS hD⟩

end

end SKSharp.Short.Proofs
