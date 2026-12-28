module
public import SX.Long.Statements.ExteriorTwig
public import KCompactRunLinear
public import KCompactTwigIntegrate
public import HeatCubicTrialFamily
public import KScalarMovingMoments
public import KCompactWindowMeasure
public import UQExteriorAverage
public import SitesSupport

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.Heat SKSharp.Heat.Sites CompactShape
open scoped Classical

noncomputable section

private theorem outer_congr {X : Type} (w : CompactWeights) (q : ClockLevel) (c x y : X)
    (F G : CompactTree X → ℝ)
    (h : ∀ U : CompactTree X, U.orderedForks → Sites.Before q U → U.size ≤ 5 →
      U.labels = c ::ₘ x ::ₘ y ::ₘ 0 → F U = G U) :
    (CompactTree.twig c).run w q [x,y] F = (CompactTree.twig c).run w q [x,y] G := by
  let F1 : CompactTree X → ℝ := fun U => if U.orderedForks ∧ Sites.Before q U then F U else G U
  let F2 : CompactTree X → ℝ := fun U => if U.labels = y ::ₘ x ::ₘ c ::ₘ 0 then F1 U else G U
  let F3 : CompactTree X → ℝ := fun U => if U.size ≤ 5 then F2 U else G U
  have s1 : (CompactTree.twig c).run w q [x,y] F = (CompactTree.twig c).run w q [x,y] F1 := by
    simp only [CompactTree.run]
    refine Sites.choice_keep (keep := fun _ => False) (x := x) w (by simp) q
      (CompactTree.twig c) (by exact trivial) _ _ ?_
    intro U hU hB _
    refine Sites.choice_keep (keep := fun _ => False) (x := y) w (by simp) q U hU _ _ ?_
    intro V hV hB' _
    have hb : Sites.Before q V := hB' (hB (by rintro _ _ ⟨⟩))
    simp only [F1, hV, hb, and_self, ite_true]
  have s2 : (CompactTree.twig c).run w q [x,y] F1 = (CompactTree.twig c).run w q [x,y] F2 := by
    apply CompactTree.runTwoTwig_congr_on_labels
    intro T hT
    simp only [F2, hT, ite_true]
  have s3 : (CompactTree.twig c).run w q [x,y] F2 = (CompactTree.twig c).run w q [x,y] F3 := by
    simp only [CompactTree.run]
    apply CompactTree.choose_congr_on_size
    intro U hU
    apply CompactTree.choose_congr_on_size
    intro V hV
    have h1 : (CompactTree.twig c).size = 1 := rfl
    have hv : V.size ≤ 5 := by omega
    simp only [F3, hv, ite_true]
  have s4 : F3 = G := by
    funext U
    simp only [F3, F2, F1]
    split_ifs with h3 h2 h1
    · apply h U h1.1 h1.2 h3
      rw [h2, Multiset.cons_swap y x, Multiset.cons_swap y c, Multiset.cons_swap x c]
    all_goals rfl
  rw [s1, s2, s3, s4]

private theorem inner_congr (w : CompactWeights) (p : ClockLevel) (h x k y : LongTwig.X)
    (F G : LongTwig.Tree → LongTwig.Tree → ℝ)
    (hFG : ∀ V W, SKSharp.Long.Exterior.Arm p h x V → SKSharp.Long.Exterior.Arm p k y W →
      F V W = G V W) :
    (CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y] (F V)) =
      (CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y] (G V)) := by
  have inner : ∀ V, SKSharp.Long.Exterior.Arm p h x V →
      (CompactTree.twig k).run w p [y] (F V) = (CompactTree.twig k).run w p [y] (G V) := by
    intro V hV
    simp only [CompactTree.run]
    apply CompactTree.chooseTwig_congr
    · exact hFG V _ hV (Or.inl rfl)
    · intro r hr
      exact hFG V _ hV (Or.inr ⟨r, hr.1, rfl⟩)
  simp only [CompactTree.run] at inner ⊢
  apply CompactTree.chooseTwig_congr
  · exact inner _ (Or.inl rfl)
  · intro r hr
    exact inner _ (Or.inr ⟨r, hr.1, rfl⟩)

private theorem pack_meas (g : LongTwig.Tree → ℝ) (hg : TreeTestMeasurable (fun _ : Unit => g))
    (p q : ClockLevel) (u : LongTwig.Choice) (tU tV : CompactShape LongTwig.X) :
    TreeTestMeasurable (fun (e : clocks tU × clocks tV) (W : LongTwig.Tree) =>
      g (LongTwig.pack p q u (CompactShape.realize tU e.1) (CompactShape.realize tV e.2) W)) := by
  intro tW
  rcases u with ⟨c, h, e, f⟩
  cases c <;> cases h
  · have := hg (.fork (.cons tU (.cons (.leaf (.inl (LongTwig.side true) ::ₘ 0))
      (.cons (.fork (.cons tV (.cons tW .nil))) .nil))))
    exact this.comp (f := fun x : (clocks tU × clocks tV) × clocks tW =>
      ((), (q, (x.1.1, ((), ((p, (x.1.2, (x.2, ()))), ())))))) (by fun_prop)
  · have := hg (.fork (.cons tU (.cons (.leaf (.inl (LongTwig.side true) ::ₘ 0))
      (.cons (.fork (.cons tW (.cons tV .nil))) .nil))))
    exact this.comp (f := fun x : (clocks tU × clocks tV) × clocks tW =>
      ((), (q, (x.1.1, ((), ((p, (x.2, (x.1.2, ()))), ())))))) (by fun_prop)
  · have := hg (.fork (.cons (.leaf (.inl (LongTwig.side false) ::ₘ 0)) (.cons tU
      (.cons (.fork (.cons tV (.cons tW .nil))) .nil))))
    exact this.comp (f := fun x : (clocks tU × clocks tV) × clocks tW =>
      ((), (q, ((), (x.1.1, ((p, (x.1.2, (x.2, ()))), ())))))) (by fun_prop)
  · have := hg (.fork (.cons (.leaf (.inl (LongTwig.side false) ::ₘ 0)) (.cons tU
      (.cons (.fork (.cons tW (.cons tV .nil))) .nil))))
    exact this.comp (f := fun x : (clocks tU × clocks tV) × clocks tW =>
      ((), (q, ((), (x.1.1, ((p, (x.2, (x.1.2, ()))), ())))))) (by fun_prop)

private theorem inner_meas (g : LongTwig.Tree → ℝ) (hg : TreeTestMeasurable (fun _ : Unit => g))
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (p q : ClockLevel) (u : LongTwig.Choice) (h x k y : LongTwig.X) :
    TreeTestMeasurable (fun (_ : Unit) (U : LongTwig.Tree) =>
      (CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y]
        (fun W => g (LongTwig.pack p q u U V W)))) := by
  intro tU
  have h1 : TreeTestMeasurable (fun (c : clocks tU) (V : LongTwig.Tree) =>
      (CompactTree.twig k).run w p [y] (fun W => g (LongTwig.pack p q u (CompactShape.realize tU c) V W))) :=
    fun tV => ((pack_meas g hg p q u tU tV).run_each w hL hR p [y]).eval (CompactTree.twig k)
  exact ((h1.run_each w hL hR p [x]).eval (CompactTree.twig h)).comp measurable_snd

private theorem leafPack_meas (g : LongTwig.Tree → ℝ) (hg : TreeTestMeasurable (fun _ : Unit => g))
    (p q : ClockLevel) (u : LongTwig.Choice) (A B : Multiset LongTwig.X) :
    TreeTestMeasurable (fun (_ : Unit) (U : LongTwig.Tree) =>
      g (LongTwig.pack p q u U (.leaf A) (.leaf B))) := by
  intro tU
  exact ((pack_meas g hg p q u tU (.leaf A)).eval (.leaf B)).comp
    (f := fun x : Unit × clocks tU => (x.2, ())) (by fun_prop)

private theorem inner_bound (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (p : ClockLevel) (h x k y : LongTwig.X) (F : LongTwig.Tree → LongTwig.Tree → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hF : ∀ V W, ‖F V W‖ ≤ C) :
    ‖(CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y] (F V))‖ ≤ 9 * C := by
  have h1 : ∀ V, ‖(CompactTree.twig k).run w p [y] (F V)‖ ≤ 3 * C := fun V =>
    (CompactTree.run_bound w hw hC p [y] (CompactTree.twig k) (F V) (hF V) 1
      (by simp [CompactTree.twig, CompactTree.size])).trans (le_of_eq (by
        norm_num [compactRunEnvelope]))
  exact (CompactTree.run_bound w hw (by linarith) p [x] (CompactTree.twig h) _ h1 1
      (by simp [CompactTree.twig, CompactTree.size])).trans (le_of_eq (by
        norm_num [compactRunEnvelope]; ring))

private theorem inner_mul (w : CompactWeights) (p : ClockLevel) (h x k y : LongTwig.X)
    (c : ℝ) (F : LongTwig.Tree → LongTwig.Tree → ℝ) :
    (CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y] (fun W => c * F V W)) =
      c * (CompactTree.twig h).run w p [x] (fun V => (CompactTree.twig k).run w p [y] (F V)) := by
  have e : ∀ V, (CompactTree.twig k).run w p [y] (fun W => c * F V W) =
      c * (CompactTree.twig k).run w p [y] (F V) := fun V =>
    Sites.run_mul w p [y] (CompactTree.twig k) c (F V)
  simp only [e]
  exact Sites.run_mul w p [x] (CompactTree.twig h) c _

private theorem clamp_eq {B e : ℝ} (h : |e| ≤ B) : max (-B) (min B e) = e := by
  have := abs_le.mp h
  rw [min_eq_right this.2, max_eq_right this.1]

private theorem clamp_abs {B : ℝ} (hB : 0 ≤ B) (e : ℝ) : ‖max (-B) (min B e)‖ ≤ B := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem pack_ordered (p q : ClockLevel) (u : LongTwig.Choice) (U : LongTwig.Tree)
    (hU : U.orderedForks) (hb : Sites.Before q U) (hqp : q < p) (A B : Multiset LongTwig.X) :
    (LongTwig.pack p q u U (.leaf A) (.leaf B)).orderedForks := by
  have hb' : ∀ r cs, U = .fork r cs → q < r := hb
  rcases u with ⟨c, h, e, f⟩
  cases c <;> cases h <;>
    simp [LongTwig.pack, CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig,
      hU, hqp] <;>
    intro a h1 h2 cs hcs <;> exact hb' _ cs hcs

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter SKUpper
open Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Scalar CompactShape UpperFlank SKSharp.Long.Exterior
open Heat.MarkedNames Cavity LongTwig
open scoped Classical

private theorem inc_bound {X : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p b : Level}
    (hqp : q ≤ p) (old x y : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) (U : CompactTree X) :
    |sameChildPhysical D q p b old x y G U| ≤
      |L*(4*physicalThermalSquare D q)| + |frozenExteriorPayoff D q p b G| := by
  unfold sameChildPhysical
  split_ifs with hU
  · let A := shapeOf U
    have hA : shapeLabels A.1 = U.labels := by rw [← labels_realize A.1 A.2, realize_shapeOf]
    have hx : (shapeLabels A.1).count x = 1 := hA ▸ hU.2.2.1
    have hy : (shapeLabels A.1).count y = 1 := hA ▸ hU.2.2.2
    exact (rawExteriorPayoff_thermal D hN hρ hqp A.1 (CompactShape.clip q A.1 A.2)
      (clip_ordered q A.1 A.2) old x y hx hy hG hL hGb).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem freeAtomless_of (D : Trial) (g : VarianceClockGeometry D)
    (t : VarianceClockMassTransport D) : ∀ q : Level, freeMeasure D {q} = 0 := by
  intro q
  have h := t.2.2.2.2.2.1 (varianceMap D q)
  obtain ⟨e, he⟩ := g.2.2.2.1
  have hc : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  rw [imageFreeMeasure, Measure.map_apply hc.measurable (measurableSet_singleton _)] at h
  convert h using 2
  ext x
  exact ⟨fun hx => congrArg (varianceMap D) hx, fun hx => g.2.2.2.2.1.injective hx⟩

private theorem endpoint_eq (d : Row) (z : LongList) (A : Labels) (T : LongTwig.Tree)
    (hT : T.orderedForks) :
    endpointProductMoment d.D d.ht.1 id (oldClip d z) A T =
      productMoment d.D d.ht.1 (oldClip d z) A T := by
  simp only [endpointProductMoment_ordered d.D d.ht.1 id (oldClip d z) A T hT, productMoment]
  rfl

private theorem innerRun_congr (d : Row) (f : Panel) (u : Choice) (p : Level)
    (F G : LongTwig.Tree → LongTwig.Tree → ℝ)
    (h : ∀ V W, Arm p (hName u) (xMate f u) V → Arm p (kName u) (yMate f u) W → F V W = G V W) :
    innerRun d f u p F = innerRun d f u p G :=
  inner_congr _ _ _ _ _ _ F G h

private theorem innerRun_mul (d : Row) (f : Panel) (u : Choice) (p : Level) (c : ℝ)
    (F : LongTwig.Tree → LongTwig.Tree → ℝ) :
    innerRun d f u p (fun V W => c * F V W) = c * innerRun d f u p F :=
  inner_mul _ _ _ _ _ _ c F

set_option maxHeartbeats 1000000 in
public theorem ExteriorTwigSplit : SKSharp.Long.Exterior.TwigSplitStatement := by
  intro d t hD f u z hz hPhys hPhysD hInc hDisc hFreeze
  unfold TwigSplit diff
  have hHpos : 0 < d.H := hD.scale.pos.2.2.1
  have hH : 0 ≤ d.H := hHpos.le
  have hvpos : 0 < d.v := hD.scale.pos.2.1
  have ht : (10:ℝ)^12 ≤ t := hD.scale.large
  have hβK : d.β^2*d.K.far ≤ t := hD.scale.par.2.2.1
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hρ : 0 < d.D.ρ := d.ht.1
  have hqp : z.2 < z.1 := hz.1.2.1
  have hatom := freeAtomless_of d.D d.geo.clock d.geo.mass
  have : IsFiniteMeasure (freeMeasure d.D) := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hm0 : d.D.s + (freeMeasure d.D).real univ ≤ 1 := (Sites.freeMass d.D).le
  have hm1 : (freeMeasure d.D).real univ ≤ 1 := by linarith [d.D.floorRange.1]
  have hg : Continuous (varianceMap d.D) := (CompactRow.trialVarianceClock_properties d.D d.hc).1
  have hw : (CompactWeights.ofFree d.D.s (freeMeasure d.D)).Bounded 1 1 :=
    CompactTree.bounded_one _ (CompactWeights.ofFree_cdf_eq d.D.s (freeMeasure d.D) hatom) hm1
      (CompactWeights.ofFree_cdf_range d.D.s (freeMeasure d.D) d.D.floorRange.1.le hm0)
  have hL : Measurable (CompactWeights.ofFree d.D.s (freeMeasure d.D)).left :=
    CompactWeights.ofFree_left_measurable d.D.s (freeMeasure d.D)
  have hR : Measurable (CompactWeights.ofFree d.D.s (freeMeasure d.D)).right :=
    CompactWeights.ofFree_right_measurable d.D.s (freeMeasure d.D)
  have hIF : IsFiniteMeasure (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free :=
    inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))

  let S : LongTwig.Tree → ℝ := scalarFactor d.Q d.D.profile.val (pair a b) {f.i,f.j}
  let P : LongTwig.Tree → ℝ := endpointProductMoment d.D d.ht.1 id (oldClip d z) {f.i,f.j}
  let Yp : LongTwig.Tree → ℝ := fun U =>
    P (pack z.1 z.2 u U (SKSharp.Long.Exterior.leaf (hName u) (xMate f u))
      (SKSharp.Long.Exterior.leaf (kName u) (yMate f u)))
  let Z : LongTwig.Tree → ℝ := SKSharp.Long.Exterior.increment d f u z
  let Cq : LongTwig.Tree → ℝ := SKSharp.Long.Exterior.connected d f u (diag z)
  let Cp : LongTwig.Tree → ℝ := SKSharp.Long.Exterior.connected d f u z
  let Fp : LongTwig.Tree → ℝ := SKSharp.Long.Exterior.full d f u z
  let A1 : LongTwig.Tree → ℝ := fun U => (Yp U - Z U) * Cq U
  let A2 : LongTwig.Tree → ℝ := fun U => Yp U * Cp U
  let A3 : LongTwig.Tree → ℝ := fun U => Fp U * Z U

  have hSm : TreeTestMeasurable (fun _ : Unit => S) := fun T =>
    ((scalar_admissible d.Q d.D.profile.val (pair a b) (fun σ => (pair_abs a b σ).le)
      {f.i,f.j}).meas T).comp measurable_snd
  have hPm : TreeTestMeasurable (fun _ : Unit => P) :=
    endpointProductMoment_measurable d.D d.ht.1 id measurable_id (fun _ : Unit => oldClip d z)
      (fun _ => measurable_const) _
  have hFsm : TreeTestMeasurable (fun _ : Unit => fun T : LongTwig.Tree =>
      Scalar.scalarSelected (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D) (mask f)
        (T.retimeClocks (varianceMap d.D))) :=
    (scalarSelected_measurable (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D)
      (mask f)).retime_family (fun _ => varianceMap d.D) (hg.measurable.comp measurable_snd)
  have hG0m : Measurable (clippedExteriorWeight d.D d.H z.2) :=
    clippedExteriorWeight_measurable d.D d.H z.2
  have hG0b : ∀ x, |clippedExteriorWeight d.D d.H z.2 x| ≤ 2 * d.H :=
    clippedExteriorWeight_bound d.D hH z.2
  have hZm : TreeTestMeasurable (fun _ : Unit => Z) :=
    sameChildPhysical_measurable d.D hρ z.2 z.1 z.2 (cName u) (xName f u) (yName f u) hG0m
      (by linarith) hG0b
  have hCqm : TreeTestMeasurable (fun _ : Unit => Cq) :=
    inner_meas S hSm _ hL hR z.2 z.2 u (hName u) (xMate f u) (kName u) (yMate f u)
  have hCpm : TreeTestMeasurable (fun _ : Unit => Cp) :=
    inner_meas S hSm _ hL hR z.1 z.2 u (hName u) (xMate f u) (kName u) (yMate f u)
  have hFpm : TreeTestMeasurable (fun _ : Unit => Fp) :=
    inner_meas _ hFsm _ hL hR z.1 z.2 u (hName u) (xMate f u) (kName u) (yMate f u)
  have hYpm : TreeTestMeasurable (fun _ : Unit => Yp) :=
    leafPack_meas P hPm z.1 z.2 u _ _
  have hA1m : TreeTestMeasurable (fun _ : Unit => A1) := fun T =>
    ((hYpm T).sub (hZm T)).mul (hCqm T)
  have hA2m : TreeTestMeasurable (fun _ : Unit => A2) := fun T => (hYpm T).mul (hCpm T)
  have hA3m : TreeTestMeasurable (fun _ : Unit => A3) := fun T => (hFpm T).mul (hZm T)

  set cb : ℝ := cumulantBound ({f.i,f.j} : Labels) with hcbdef
  have hcb : 0 ≤ cb := by rw [hcbdef]; unfold cumulantBound; positivity
  have hSb : ∀ T, ‖S T‖ ≤ cb := fun T => by
    rw [Real.norm_eq_abs]
    exact abs_scalarFactor d.Q d.D.profile.val (pair a b) (fun σ => (pair_abs a b σ).le) _ T
  set BP : ℝ := 2 * d.H * 2 ^ ({f.i,f.j} : Labels).card with hBPdef
  have hBP : 0 ≤ BP := by positivity
  have hPb : ∀ T, ‖P T‖ ≤ BP := fun T =>
    endpointProductMoment_bound d.D d.ht.1 id zero_le_two (by linarith : (0:ℝ) ≤ 2 * d.H)
      (fun x hx => by simpa using hx) (oldClip d z)
      (fun w => centeredPairClipAt_bound d.D hH z.2 _ _) _ T
  set Cinc : ℝ := |(2 * d.H) * (4 * physicalThermalSquare d.D z.2)| +
    |frozenExteriorPayoff d.D z.2 z.1 z.2 (clippedExteriorWeight d.D d.H z.2)| with hCincdef
  have hCinc : 0 ≤ Cinc := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hZb : ∀ U, ‖Z U‖ ≤ Cinc := fun U => by
    rw [Real.norm_eq_abs]
    exact inc_bound d.D hN hρ hqp.le (cName u) (xName f u) (yName f u) hG0m (by linarith) hG0b U
  have hCqb : ∀ U, ‖Cq U‖ ≤ 9 * cb := fun U =>
    inner_bound _ hw z.2 (hName u) (xMate f u) (kName u) (yMate f u) _ cb hcb (fun V W => hSb _)
  have hCpb : ∀ U, ‖Cp U‖ ≤ 9 * cb := fun U =>
    inner_bound _ hw z.1 (hName u) (xMate f u) (kName u) (yMate f u) _ cb hcb (fun V W => hSb _)
  have hFpb : ∀ U, ‖Fp U‖ ≤ 9 * 1 := fun U =>
    inner_bound _ hw z.1 (hName u) (xMate f u) (kName u) (yMate f u) _ 1 zero_le_one
      (fun V W => scalarSelected_bound _ _ _ _)
  have hA1b : ∀ U, ‖A1 U‖ ≤ (BP + Cinc) * (9 * cb) := fun U => by
    simp only [A1, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hPb _) (hZb U))) (hCqb U)
      (norm_nonneg _) (by positivity)
  have hA2b : ∀ U, ‖A2 U‖ ≤ BP * (9 * cb) := fun U => by
    simp only [A2, norm_mul]
    exact mul_le_mul (hPb _) (hCpb U) (norm_nonneg _) hBP
  have hA3b : ∀ U, ‖A3 U‖ ≤ (9 * 1) * Cinc := fun U => by
    simp only [A3, norm_mul]
    exact mul_le_mul (hFpb U) (hZb U) (norm_nonneg _) (by norm_num)

  let R : (LongTwig.Tree → ℝ) → ℝ := fun F =>
    (CompactTree.twig (cName u)).run (CompactWeights.ofFree d.D.s (freeMeasure d.D)) z.2
      [xName f u, yName f u] F
  have lin1 : R (fun U => A1 U - A2 U) = R A1 - R A2 :=
    CompactTree.run_static_sub _ hw (by positivity) hL hR z.2 _ _ A1 A2 hA1m hA2m hA1b hA2b
  have hA12b : ∀ U, ‖A1 U - A2 U‖ ≤ (BP + Cinc) * (9 * cb) + BP * (9 * cb) := fun U =>
    (norm_sub_le _ _).trans (add_le_add (hA1b U) (hA2b U))
  have hA3b' : ∀ U, ‖-A3 U‖ ≤ (9 * 1) * Cinc := fun U => by rw [norm_neg]; exact hA3b U
  have lin2 : R (fun U => (A1 U - A2 U) - -A3 U) = R (fun U => A1 U - A2 U) - R (fun U => -A3 U) :=
    CompactTree.run_static_sub _ hw (by positivity) hL hR z.2 _ _ (fun U => A1 U - A2 U)
      (fun U => -A3 U) (fun T => (hA1m T).sub (hA2m T)) (fun T => (hA3m T).neg) hA12b hA3b'
  have neg3 : R (fun U => -A3 U) = -R A3 := by
    have h := Sites.run_mul (CompactWeights.ofFree d.D.s (freeMeasure d.D)) z.2
      [xName f u, yName f u] (CompactTree.twig (cName u)) (-1) A3
    simpa only [neg_one_mul] using h

  have eGq : groupedAt d f u (diag z) = R A1 := by
    change outerRun d f u z.2 (fun U => innerRun d f u z.2 (fun V W =>
      S (pack z.2 z.2 u U V W) * physical d f u (diag z) U V W)) = _
    apply outer_congr
    intro U ho hb hs hl
    have hLeg : Legal f u z.2 U := ⟨ho, hb, hs, hl⟩
    rw [innerRun_congr d f u z.2 _ (fun V W => collapsed d f u (diag z) U * S (pack z.2 z.2 u U V W))
      (fun V W hV hW => by rw [(hPhysD U hLeg).1 V W hV hW, mul_comm]), innerRun_mul]
    have h1 := (hInc U hLeg).1
    have h2 : Yp U = collapsed d f u z U :=
      endpoint_eq d z _ _ (pack_ordered z.1 z.2 u U ho hb hqp _ _)
    have h3 : collapsed d f u (diag z) U = Yp U - Z U := by
      simp only [Z]
      linarith
    rw [h3]
    rfl
  have eGp : groupedAt d f u z = R A2 := by
    change outerRun d f u z.2 (fun U => innerRun d f u z.1 (fun V W =>
      S (pack z.1 z.2 u U V W) * physical d f u z U V W)) = _
    apply outer_congr
    intro U ho hb hs hl
    have hLeg : Legal f u z.2 U := ⟨ho, hb, hs, hl⟩
    rw [innerRun_congr d f u z.1 _ (fun V W => collapsed d f u z U * S (pack z.1 z.2 u U V W))
      (fun V W hV hW => by rw [(hPhys U hLeg).1 V W hV hW, mul_comm]), innerRun_mul]
    have h2 : Yp U = collapsed d f u z U :=
      endpoint_eq d z _ _ (pack_ordered z.1 z.2 u U ho hb hqp _ _)
    rw [← h2]
    rfl
  have eM : SKSharp.Long.Exterior.movingFull d f u z = R A3 := rfl
  rw [eGq, eGp, eM]

  let E : LongTwig.Tree → ℝ := fun U => (A1 U - A2 U) - -A3 U
  have key : R A1 - R A2 + R A3 = R E := by
    show _ = R (fun U => (A1 U - A2 U) - -A3 U)
    rw [lin2, lin1, neg3]
    ring
  rw [key]
  set V0 := replicaVariance d.D z.2 with hV0
  set T0 := physicalThermalSquare d.D z.2 with hT0
  set B : ℝ := 2 * d.H * V0 * (t^2 * d.H) + 8 * d.H * T0 * (20 * d.β^2 * d.K.far * d.v) with hBdef
  set B' : ℝ := max B 0 with hB'def
  have hB' : 0 ≤ B' := le_max_right _ _
  have hEleg : ∀ U, Legal f u z.2 U → |E U| ≤ B := by
    intro U hLeg
    have h1 := (hInc U hLeg).1
    have h2 : Yp U = collapsed d f u z U :=
      endpoint_eq d z _ _ (pack_ordered z.1 z.2 u U hLeg.1 hLeg.2.1 hqp _ _)
    have hY : |Yp U - Z U| ≤ 2 * d.H * V0 := by
      have h3 : Yp U - Z U = collapsed d f u (diag z) U := by
        simp only [Z]
        linarith
      rw [h3]
      exact (hPhysD U hLeg).2
    have hC : |Cq U - Cp U| ≤ t^2 * d.H := by
      rw [abs_sub_comm]
      exact hFreeze U hLeg
    have hZ : |Z U| ≤ 8 * d.H * T0 := (hInc U hLeg).2
    have hF : |Cp U - Fp U| ≤ 20 * d.β^2 * d.K.far * d.v := hDisc U hLeg
    have hEq : E U = (Yp U - Z U) * (Cq U - Cp U) - Z U * (Cp U - Fp U) := by
      simp only [E, A1, A2, A3]
      ring
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul hY hC (abs_nonneg _) ((abs_nonneg _).trans hY))
      (mul_le_mul hZ hF (abs_nonneg _) ((abs_nonneg _).trans hZ))
  let Ec : LongTwig.Tree → ℝ := fun U => max (-B') (min B' (E U))
  have eEc : R E = R Ec := by
    apply outer_congr
    intro U ho hb hs hl
    have hLeg : Legal f u z.2 U := ⟨ho, hb, hs, hl⟩
    exact (clamp_eq ((hEleg U hLeg).trans (le_max_left _ _))).symm
  rw [eEc]
  have hbound : ‖R Ec‖ ≤ 81 * B' := by
    refine (CompactTree.run_bound _ hw hB' z.2 [xName f u, yName f u]
      (CompactTree.twig (cName u)) Ec (fun U => clamp_abs hB' _) 1
      (by simp [CompactTree.twig, CompactTree.size])).trans (le_of_eq ?_)
    norm_num [compactRunEnvelope]
    ring
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have hV0n : 0 ≤ V0 := replicaVariance_nonneg d.D z.2
  have hT0n : 0 ≤ T0 := by
    rw [hT0]
    unfold physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hX1 : 0 ≤ d.H^2 * V0 := by positivity
  have hX2 : 0 ≤ d.H * d.v * T0 := by positivity
  have hRHS : 0 ≤ t^3 * (d.H^2 * V0 + d.H * d.v * T0) := by positivity
  have ht162 : 162 * t^2 ≤ t^3 := by
    have : t^3 = t * t^2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ht12960 : 12960 * t ≤ t^3 := by
    have : t^3 = t^2 * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht0
  have hB81 : 81 * B ≤ t^3 * (d.H^2 * V0 + d.H * d.v * T0) := by
    have e1 : 81 * B = 162 * t^2 * (d.H^2 * V0) + 12960 * (d.β^2 * d.K.far) * (d.H * d.v * T0) := by
      rw [hBdef]
      ring
    have e2 : 162 * t^2 * (d.H^2 * V0) ≤ t^3 * (d.H^2 * V0) :=
      mul_le_mul_of_nonneg_right ht162 hX1
    have e3 : 12960 * (d.β^2 * d.K.far) * (d.H * d.v * T0) ≤ 12960 * t * (d.H * d.v * T0) :=
      mul_le_mul_of_nonneg_right (by linarith) hX2
    have e4 : 12960 * t * (d.H * d.v * T0) ≤ t^3 * (d.H * d.v * T0) :=
      mul_le_mul_of_nonneg_right ht12960 hX2
    rw [e1]
    nlinarith
  rcases le_total B 0 with hB0 | hB0
  · rw [hB'def, max_eq_right hB0]
    linarith
  · rw [hB'def, max_eq_left hB0]
    exact hB81

end
end SKSharp.Long.Proofs
