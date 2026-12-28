module
public import SX.Short.Statements.MovingExterior

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale Thermal CompactShape
open SKSharp.Thermal

noncomputable section

private theorem project_sum {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)
    (hs : d.strict) (y : Level) :
    SKSharp.MovingPlacement.project d y =
      ∑ i, Set.indicator {d.v i} (fun _ => d.pair (d.v i)) y := by
  have hinj : Function.Injective d.v := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := List.pairwise_ofFn.1 hs hlt
      rw [hij] at h
      exact lt_irrefl _ h
    · have h := List.pairwise_ofFn.1 hs hlt
      rw [hij] at h
      exact lt_irrefl _ h
  unfold SKSharp.MovingPlacement.project
  split_ifs with hy
  · obtain ⟨j, rfl⟩ := hy
    rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem (Set.mem_singleton _)]
    · intro i _ hij
      rw [Set.indicator_of_notMem]
      intro hm
      exact hij (hinj (Set.mem_singleton_iff.1 hm).symm)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Set.indicator_of_notMem]
    intro hm
    exact hy ⟨i, (Set.mem_singleton_iff.1 hm).symm⟩

private theorem project_measurable {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)
    (hs : d.strict) : Measurable (SKSharp.MovingPlacement.project d) := by
  have heq : SKSharp.MovingPlacement.project d =
      fun y => ∑ i, Set.indicator {d.v i} (fun _ => d.pair (d.v i)) y :=
    funext (project_sum d hs)
  rw [heq]
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.indicator (measurableSet_singleton _))

private theorem project_bound {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)
    (hs : d.strict) (y : Level) :
    |SKSharp.MovingPlacement.project d y| ≤ ∑ i, |d.pair (d.v i)| := by
  rw [project_sum d hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hm : y ∈ ({d.v i} : Set Level)
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, abs_zero]
    exact abs_nonneg _

private theorem varianceMap_symm (D : SKUpper.Trial) (hc : SKSharp.WeakClock D)
    (c : SKSharp.Heat.ClockLevel) :
    SKUpper.varianceMap D ((SKSharp.Heat.trialClockEquiv D hc).symm c) = c := by
  rw [← SKSharp.Heat.trialClockEquiv_eq D hc]
  exact (SKSharp.Heat.trialClockEquiv D hc).apply_symm_apply c

private theorem cut_ofFn_last {X : Type} : ∀ (m : ℕ) (u : Fin (m + 1) → Level)
    (c d : Fin (m + 1) → X) (a : Level),
    SKSharp.Heat.Spine.cut a (comb (List.ofFn fun i => (u i, c i, d i))) = u (Fin.last m)
  | 0, u, c, d, a => by simp [comb, Spine.cut]
  | m + 1, u, c, d, a => by
      rw [List.ofFn_succ]
      simp only [comb, Spine.cut]
      rw [cut_ofFn_last m (fun i => u i.succ) (fun i => c i.succ)
        (fun i => d i.succ) (u 0)]
      simp [Fin.succ_last]

private theorem spine_cut_jointPast {m : ℕ} (u : Fin (m + 1) → Level)
    (a : Level) :
    SKSharp.Heat.Spine.cut a (comb (SKSharp.jointPast u)) = u (Fin.last m) := by
  unfold SKSharp.jointPast
  exact cut_ofFn_last m u _ _ a

private theorem spine_cut_eq {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)
    (hs : d.strict) :
    d.spine.cut 0 = SKUpper.varianceMap x.D d.t := by
  obtain ⟨i, hi⟩ := d.last
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by have := i.isLt; omega⟩
  have hch := d.chart
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at hch
  have hrel : ∀ a ∈ List.ofFn d.v, a ≤ d.t := fun a ha =>
    (List.pairwise_append.1 hch.1).2.2 a ha d.t (List.mem_singleton_self _)
  have hmono : StrictMono d.v := List.pairwise_ofFn.1 hs
  have hlast : d.v (Fin.last m) ∈ List.ofFn d.v := by
    rw [List.mem_ofFn]
    exact ⟨Fin.last m, rfl⟩
  have h1 : d.v (Fin.last m) ≤ d.t := hrel _ hlast
  have h2 : d.t ≤ d.v (Fin.last m) := by
    rw [← hi]
    exact hmono.monotone (Fin.le_last i)
  have heq : d.v (Fin.last m) = d.t := le_antisymm h1 h2
  unfold SKSharp.MovingProbe.spine
  rw [spine_cut_jointPast]
  simp only [heq]

private theorem symm_one {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    (f : SKSharp.ShortFrame x) :
    (SKSharp.Heat.trialClockEquiv x.D f.hc).symm 1 = 1 := by
  rw [Homeomorph.symm_apply_eq]
  have h1 : SKUpper.varianceMap x.D 1 = 1 := f.hc.2.2.2.2.2.2.1
  have h2 := congrFun (SKSharp.Heat.trialClockEquiv_eq x.D f.hc) 1
  rw [h2, h1]

private theorem project_view_eq {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)
    (e : Option Bool) (P : Spine (SKSharp.MovingPlacement.N h)) :
    SKSharp.MovingPlacement.project d
        (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P)) =
      SKSharp.MovingPlacement.project d
        ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm
          ((P.plug (exteriorLeaf 0 e)).sharedLevel (mark 0 false) (mark 0 true))) := by
  unfold SKSharp.MovingPlacement.level SKSharp.MovingPlacement.view
  rw [CompactTree.retime_sharedLevel _ (symm_one f)]

private theorem project_view_measurable {s : SKSharp.ShortScope} {n : ℕ}
    {x : SKSharp.ShortCase s n} {f : SKSharp.ShortFrame x} {h : ℕ}
    (d : SKSharp.MovingProbe f h) (hs : d.strict) (e : Option Bool) :
    SpineTestMeasurable (fun _ : Unit => fun P : Spine (SKSharp.MovingPlacement.N h) =>
      SKSharp.MovingPlacement.project d
        (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P))) := by
  intro S
  let F : CompactTree (SKSharp.MovingPlacement.N h) → ℝ := fun T =>
    SKSharp.MovingPlacement.project d
      ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm
        (T.sharedLevel (mark 0 false) (mark 0 true)))
  have hF : TreeTestMeasurable (fun _ : Unit => F) := by
    intro T
    let _ : BorelSpace (clocks T) := clockBorel T
    exact (project_measurable d hs).comp
      (((SKSharp.Heat.trialClockEquiv x.D f.hc).symm.continuous.measurable).comp
        ((CompactShape.continuous_sharedLevel (mark 0 false) (mark 0 true) T).measurable.comp
          measurable_snd))
  have hcm := S.plug_clockMeasurable
    (Prod.snd : Unit × SpineShape.clocks S → SpineShape.clocks S) measurable_snd
    (CompactTree.ClockMeasurable.const (exteriorLeaf 0 e))
  have ht := hcm.test hF
  show Measurable (fun p : Unit × SpineShape.clocks S =>
    SKSharp.MovingPlacement.project d
      (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e (S.realize p.2))))
  have heq : (fun p : Unit × SpineShape.clocks S =>
      SKSharp.MovingPlacement.project d
        (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e (S.realize p.2)))) =
      fun z => F ((S.realize z.2).plug (exteriorLeaf 0 e)) := by
    funext p
    exact project_view_eq d e (S.realize p.2)
  rw [heq]
  exact ht

private def projectedExteriorPay {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h) (r : ℝ) :
    SKSharp.MovingPlacement.Pay h := fun e P =>
      SKSharp.MovingPlacement.project d
          (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P)) *
        anchoredExteriorCovariance (siteScalarBeta x.D) (imageProfile x.D)
          (SKSharp.MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0)
          e.isSome P r

private theorem projectedExterior_hasDerivAt {s : SKSharp.ShortScope} {n : ℕ}
    {x : SKSharp.ShortCase s n} {f : SKSharp.ShortFrame x} {h : ℕ}
    (d : SKSharp.MovingProbe f h) (hs : d.strict) {q : ℝ}
    (hq : q ∈ Ioo (d.spine.cut 0 : ℝ) 1) :
    HasDerivAt (fun r => SKSharp.MovingPlacement.outside d (projectedExteriorPay d r))
      (SKSharp.MovingPlacement.outside d (fun e P =>
        SKSharp.MovingPlacement.project d
            (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P)) *
          anchoredExteriorSlope (siteScalarBeta x.D) (imageProfile x.D)
            (SKSharp.MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0)
            e.isSome P q)) q := by
  let β := siteScalarBeta x.D
  let μ := imageProfile x.D
  let A := SKSharp.MovingPlacement.A d
  let t := d.spine.cut 0
  let H (e : Option Bool) (P : Spine (SKSharp.MovingPlacement.N h)) :=
    SKSharp.MovingPlacement.project d
      (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P))
  let F (e : Option Bool) (r : ℝ) (P : Spine (SKSharp.MovingPlacement.N h)) :=
    H e P * anchoredExteriorCovariance β μ A (exteriorMarkerMask 0 e) t e.isSome P r
  let J (e : Option Bool) (r : ℝ) (P : Spine (SKSharp.MovingPlacement.N h)) :=
    H e P * anchoredExteriorSlope β μ A (exteriorMarkerMask 0 e) t e.isSome P r
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr f.hc.2.2.1).ne'
  have hF (e : Option Bool) : SpineTestMeasurable (F e) := by
    intro P
    have hGate₀ := project_view_measurable d hs e P
    have hGate : Measurable (fun p : ℝ × P.clocks => H e (P.realize p.2)) := by
      have hm : Measurable (fun p : ℝ × P.clocks => ((), p.2)) :=
        Measurable.prodMk (measurable_const (a := ())) measurable_snd
      simpa [Function.comp_def, H] using hGate₀.comp hm
    exact hGate.mul
      (anchoredExteriorCovariance_measurable β hβ μ A (exteriorMarkerMask 0 e) t e.isSome P)
  have hJ (e : Option Bool) : SpineTestMeasurable (J e) := by
    intro P
    have hGate₀ := project_view_measurable d hs e P
    have hGate : Measurable (fun p : ℝ × P.clocks => H e (P.realize p.2)) := by
      have hm : Measurable (fun p : ℝ × P.clocks => ((), p.2)) :=
        Measurable.prodMk (measurable_const (a := ())) measurable_snd
      simpa [Function.comp_def, H] using hGate₀.comp hm
    exact hGate.mul
      (anchoredExteriorSlope_measurable β hβ μ A (exteriorMarkerMask 0 e) t e.isSome P)
  let R := FRSB.uniformSpatialConstant β
  have hR₀ (j : ℕ) : 0 ≤ R j := (FRSB.uniformSpatialConstant_pos β j).le
  let M := ∑ i, |d.pair (d.v i)|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let C := M * (exteriorPayoffCap β R + jetPrice R gradientSquare)
  let E := M * (exteriorRateCap β R + β ^ 2 * jetPrice R hessianSquare)
  have hFb (e : Option Bool) (r : ℝ) (P : Spine (SKSharp.MovingPlacement.N h)) :
      ‖F e r P‖ ≤ C := by
    rw [show F e r P = H e P * _ from rfl, norm_mul]
    have hH : ‖H e P‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact project_bound d hs _
    have hV := anchoredExteriorCovariance_bdd (β := β) (B₀ := β) (R := R)
      hβ le_rfl (singleJetCaps β) hR₀ μ A (exteriorMarkerMask 0 e) t e.isSome P r
    exact mul_le_mul hH hV (norm_nonneg _) hM
  have hJb (e : Option Bool) (r : ℝ) (P : Spine (SKSharp.MovingPlacement.N h)) :
      ‖J e r P‖ ≤ E := by
    rw [show J e r P = H e P * _ from rfl, norm_mul]
    have hH : ‖H e P‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact project_bound d hs _
    have hV := anchoredExteriorSlope_bdd (β := β) (B₀ := β) (R := R)
      le_rfl (singleJetCaps β) hR₀ μ A (exteriorMarkerMask 0 e) t e.isSome P r
    exact mul_le_mul hH hV (norm_nonneg _) hM
  have hC : 0 ≤ C := (norm_nonneg _).trans (hFb none q d.spine)
  have hE : 0 ≤ E := (norm_nonneg _).trans (hJb none q d.spine)
  have hd (e : Option Bool) (r : ℝ) (hr : r ∈ Ioo (t : ℝ) 1)
      (P : Spine (SKSharp.MovingPlacement.N h)) : HasDerivAt (fun z => F e z P) (J e r P) r := by
    have hbase := anchoredExteriorCovariance_hasDerivAt β hβ μ A
      (exteriorMarkerMask 0 e) t e.isSome P hr
    exact hbase.const_mul (H e P)
  have hw : IsFiniteMeasure (nativeScalarWeights μ x.D.s).free :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ x.D.s))
  have hW := nativeScalarWeights_bounded μ x.D.s
    ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
  have hL := nativeScalarWeights_left_measurable μ x.D.s
  have hRgt := nativeScalarWeights_right_measurable μ x.D.s
  have hTwo := d.spine.outsideTwo_hasDerivAt (nativeScalarWeights μ x.D.s) hW hL hRgt
    (mark 0 false) (mark 0 true) 0 (F none) (J none) (hF none) (hJ none)
    hC hE (hFb none) (hJb none) isOpen_Ioo hq (hd none)
  have hOne (e : Bool) := d.spine.outside_hasDerivAt (nativeScalarWeights μ x.D.s)
    (mark 0 (!e)) 0 (F (some e)) (J (some e)) (hF (some e)) (hJ (some e))
    (hFb (some e)) (hJb (some e)) isOpen_Ioo hq (hd (some e))
  have hsum := (hTwo.add (hOne true)).add (hOne false)
  exact hsum

private theorem cross_replace {X : Type} (S : Spine X) (T U : CompactTree X) (x y : X)
    (hS : S.omitsOutside x) (hy : y ∈ S.labels) (hxT : x ∈ T.labels) (hxU : x ∈ U.labels)
    (hyT : y ∉ T.labels) (hyU : y ∉ U.labels) :
    (S.plug T).sharedLevel x y = (S.plug U).sharedLevel x y := by
  induction S with
  | hole => exact absurd hy (Multiset.notMem_zero y)
  | fork p L S R ih =>
    have h₁ : ¬(x ∈ CompactTree.forestLabels L ∧ y ∈ CompactTree.forestLabels L) :=
      fun h => hS.1 h.1
    have h₂ : ¬(x ∈ CompactTree.forestLabels R ∧ y ∈ CompactTree.forestLabels R) :=
      fun h => hS.2.2 h.1
    simp only [Spine.plug, CompactTree.sharedLevel, Rearranged.append_level, Rearranged.skip _ h₁,
      CompactTree.sharedLevelForest]
    have hxT' : x ∈ (S.plug T).labels := Spine.mem_plug S T hxT
    have hxU' : x ∈ (S.plug U).labels := Spine.mem_plug S U hxU
    by_cases hyS : y ∈ S.labels
    · have a : y ∈ (S.plug T).labels := by rw [Spine.plug_labels]; exact Multiset.mem_add.2 (.inl hyS)
      have b : y ∈ (S.plug U).labels := by rw [Spine.plug_labels]; exact Multiset.mem_add.2 (.inl hyS)
      simp only [hxT', hxU', a, b, and_self, ↓reduceIte]
      exact ih hS.2.1 hyS
    · have a : y ∉ (S.plug T).labels := by
        rw [Spine.plug_labels, Multiset.mem_add]; exact fun h => h.elim hyS hyT
      have b : y ∉ (S.plug U).labels := by
        rw [Spine.plug_labels, Multiset.mem_add]; exact fun h => h.elim hyS hyU
      simp only [a, b, and_false, ↓reduceIte]

private theorem anchored_eq {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (R : Spine X)
    (o p x y : X) (r : ClockLevel) (inside : Bool) :
    anchoredExteriorCovariance β μ (keepPair o p) (keepPair x y) (R.cut 0) inside R r =
      if inside then oneInsideCovariance β μ R o p x y r
      else exteriorCovariance β μ R o p x y r := by
  cases inside
  · have hJ : exteriorJointPayoff β μ (R.cut 0) false (r:ℝ) =
        conditionalMoment β μ gradientSquare (R.cut 0) r := by
      funext v
      simp only [exteriorJointPayoff, Bool.false_eq_true, ite_false, kernelLevel_coe]
    have hM : exteriorMassPayoff β μ (R.cut 0) false = (fun _ => 1) := by
      funext v
      rfl
    simp only [anchoredExteriorCovariance, hJ, hM, kernelLevel_coe, Bool.false_eq_true, ite_false]
    rfl
  · have hJ : exteriorJointPayoff β μ (R.cut 0) true (r:ℝ) =
        signedContinuationSquare β μ (R.cut 0) r := by
      funext v
      simp only [exteriorJointPayoff, ite_true, kernelLevel_coe]
    have hM : exteriorMassPayoff β μ (R.cut 0) true = signedContinuationMass β μ (R.cut 0) := by
      funext v
      rfl
    simp only [anchoredExteriorCovariance, hJ, hM, kernelLevel_coe, ite_true]
    rfl

private theorem level_orient {O : Type} (T : CompactTree (Name O)) (e : Bool) :
    T.sharedLevel (mark 0 false) (mark 0 true) =
      T.sharedLevel (mark 0 e) (mark 0 (!e)) := by
  cases e
  · rfl
  · exact CompactTree.sharedLevel_comm _ _ T

section Probe
variable {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
  {f : SKSharp.ShortFrame x} {h : ℕ} (d : SKSharp.MovingProbe f h)

private theorem v_le_t (i : Fin h) : d.v i ≤ d.t := by
  have hch := d.chart
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at hch
  exact (List.pairwise_append.1 hch.1).2.2 (d.v i) (List.mem_ofFn.2 ⟨i, rfl⟩) d.t
    (List.mem_singleton_self _)

private theorem project_zero (z : ClockLevel) (hz : SKUpper.varianceMap x.D d.t < z) :
    SKSharp.MovingPlacement.project d ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm z) = 0 := by
  have hm : StrictMono (SKUpper.varianceMap x.D) := f.hc.2.2.2.2.1
  have hlt : d.t < (SKSharp.Heat.trialClockEquiv x.D f.hc).symm z := by
    by_contra hle
    have h1 := hm.monotone (not_lt.1 hle)
    rw [varianceMap_symm] at h1
    exact (not_lt.2 h1) hz
  unfold SKSharp.MovingPlacement.project
  split_ifs with hr
  · obtain ⟨i, hi⟩ := hr
    exact absurd (hi ▸ v_le_t d i) (not_le.2 hlt)
  · rfl

private theorem spine_labels_facts :
    d.spine.labels.Nodup ∧
      (∀ c : Bool, (mark 0 c : SKSharp.MovingPlacement.N h) ∉ d.spine.labels) ∧
      (∀ c : Bool, (Sum.inl (none, c) : SKSharp.MovingPlacement.N h) ∉ d.spine.labels) := by
  have hl := comb_labels (x := (Sum.inl (none,false) : SKSharp.MovingPlacement.N h))
    (y := .inl (none,true)) (b := SKSharp.jointPast (fun i => SKUpper.varianceMap x.D (d.v i))) 1
  change (d.spine.plug (scalarPairTree _ _ 1)).labels = _ at hl
  rw [Spine.plug_labels, scalarPairTree_labels] at hl
  have hS := add_right_cancel hl
  rw [hS]
  refine ⟨Multiset.coe_nodup.2 ?_, ?_, ?_⟩
  · rw [SKSharp.jointPast, List.ofFn_eq_map, List.flatMap_map]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp, (List.nodup_finRange h).imp ?_⟩
    intro i j hij
    simp [Function.onFun, Ne.symm hij]
  · intro c hc
    simp [SKSharp.jointPast, List.mem_flatMap, mark] at hc
  · intro c hc
    simp [SKSharp.jointPast, List.mem_flatMap] at hc

private theorem chart_strict (hs : d.strict) (r : ClockLevel)
    (hr : SKUpper.varianceMap x.D d.t < r) :
    StrictAt 0 (d.spine.pairChart (Sum.inl (none,false) : SKSharp.MovingPlacement.N h)
      (.inl (none,true)) r) := by
  have hm : StrictMono (SKUpper.varianceMap x.D) := f.hc.2.2.2.2.1
  have h₀ : SKUpper.varianceMap x.D 0 = 0 := f.hc.2.2.2.2.2.1
  have hv : List.Pairwise (· < ·) ((0 : ClockLevel) ::
      (List.ofFn (fun i => SKUpper.varianceMap x.D (d.v i)) ++ [r])) := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_ofFn.2 (fun i j hij => hm (List.pairwise_ofFn.1 hs hij)),
      by simp, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        rw [← h₀]
        exact hm (d.chart.2 (d.v i) (List.mem_append.mpr (.inl (List.mem_ofFn.2 ⟨i, rfl⟩)))).1.1
      · rw [List.mem_singleton.mp ha]
        exact lt_of_le_of_lt
          (show (0 : ClockLevel) ≤ _ from (SKUpper.varianceMap x.D d.t).property.1) hr
    · intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      rw [List.mem_singleton.mp hb]
      exact lt_of_le_of_lt (hm.monotone (v_le_t d i)) hr
  apply (comb_order _ _ (SKSharp.jointPast (fun i => SKUpper.varianceMap x.D (d.v i))) 0 r).mpr
  simpa only [SKSharp.jointPast, List.map_append, List.map_ofFn, Function.comp_def] using hv

private def gate (U : SKSharp.MovingPlacement.Tree h) : ℝ :=
  SKSharp.MovingPlacement.project d
    ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm (U.sharedLevel (mark 0 false) (mark 0 true)))

private def gateF (U : SKSharp.MovingPlacement.Tree h) : ℝ :=
  gate d U * scalarCovariance (siteScalarBeta x.D) (imageProfile x.D)
    (keepPair (Sum.inl (none,false)) (Sum.inl (none,true))) (keepPair (mark 0 false) (mark 0 true)) U

private theorem gate_measurable (hs : d.strict) :
    TreeTestMeasurable (fun _ : Unit => gate d) := by
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  exact (project_measurable d hs).comp
    (((SKSharp.Heat.trialClockEquiv x.D f.hc).symm.continuous.measurable).comp
      ((CompactShape.continuous_sharedLevel (mark 0 false) (mark 0 true) T).measurable.comp
        measurable_snd))

private theorem gateF_measurable (hs : d.strict) :
    TreeTestMeasurable (fun _ : Unit => gateF d) := by
  intro T
  exact (gate_measurable d hs T).mul
    ((scalarSelected_measurable _ _ _ T).sub
      ((scalarSelected_measurable _ _ _ T).mul (scalarSelected_measurable _ _ _ T)))

private theorem gateF_bound (hs : d.strict) (U : SKSharp.MovingPlacement.Tree h) :
    ‖gateF d U‖ ≤ (∑ i, |d.pair (d.v i)|) * 2 := by
  rw [gateF, norm_mul]
  exact mul_le_mul (by rw [Real.norm_eq_abs]; exact project_bound d hs _)
    (scalarCovariance_bound _ _ _ _ _) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem chart_nodup (r : ClockLevel) :
    (d.spine.plug (scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h)
      (.inl (none,true)) r)).labels.Nodup := by
  obtain ⟨h1, h2, h3⟩ := spine_labels_facts d
  rw [Spine.plug_labels, scalarPairTree_labels, Multiset.add_cons, Multiset.add_cons, add_zero]
  simp [Multiset.nodup_cons, h1, h3]

private theorem chart_mark (r : ClockLevel) (c : Bool) :
    (mark 0 c : SKSharp.MovingPlacement.N h) ∉ (d.spine.plug (scalarPairTree
      (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true)) r)).labels := by
  obtain ⟨h1, h2, h3⟩ := spine_labels_facts d
  rw [Spine.plug_labels, scalarPairTree_labels, Multiset.add_cons, Multiset.add_cons, add_zero,
    Multiset.mem_cons, Multiset.mem_cons]
  rintro (he | he | he)
  · simp [mark] at he
  · simp [mark] at he
  · exact h2 c he

private theorem chart_valid (hs : d.strict) (r : ClockLevel)
    (hr : SKUpper.varianceMap x.D d.t < r) (hr1 : r < 1) :
    d.spine.ContinuationValid 0 (scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h)
      (.inl (none,true)) r) := by
  have hst := chart_strict d hs r hr
  have hQ : d.spine.cut 0 < r := (spine_cut_eq d hs) ▸ hr
  exact ⟨hst.2, hst.1, (scalarPairTree_order_before r _ _).2 _ hQ, hQ.trans hr1⟩

private theorem desc_zero (hs : d.strict) (r : ClockLevel)
    (hr : SKUpper.varianceMap x.D d.t < r) (hr1 : r < 1) :
    (d.spine.plug (scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h)
      (.inl (none,true)) r)).run (nativeScalarWeights (imageProfile x.D) x.D.s) 0
      [mark 0 false, mark 0 true]
      (descendantPairTest (d.spine.cut 0) (Sum.inl (none,false)) (mark 0 false) (mark 0 true)
        (gateF d)) = 0 := by
  let S := d.spine
  let T := scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true)) r
  let w := nativeScalarWeights (imageProfile x.D) x.D.s
  have hV := chart_valid d hs r hr hr1
  have hY := chart_mark d r true
  have hcut := spine_cut_eq d hs
  rw [S.run_pair_both_inside w 0 T _ _ _ (gateF d) (mark_distinct 0) (by simp [T, scalarPairTree_labels])
    (chart_mark d r false) hY (chart_nodup d r) hV.ordered hV.before hV.beforeCut hV.cut_lt_one]
  have hc : T.run w (S.cut 0) [mark 0 false, mark 0 true] (fun V => gateF d (S.plug V)) =
      T.run w (S.cut 0) [mark 0 false, mark 0 true] (fun V => 0 * gateF d V) := by
    apply T.run_congr_chronology_labels w (S.cut 0) _ (scalarPairTree_order_before r _ _).1
      hV.beforeCut
    intro U hUo hUb hUL
    rw [zero_mul, gateF, gate]
    have hxU : (mark 0 false : SKSharp.MovingPlacement.N h) ∈ U.labels := by rw [hUL]; simp
    have hyU : (mark 0 true : SKSharp.MovingPlacement.N h) ∈ U.labels := by rw [hUL]; simp
    rw [Spine.sharedLevel_plug S U _ _ hxU hyU (Spine.omitsOutside_of_notMem S T _ hY)]
    have hgt : S.cut 0 < U.sharedLevel (mark 0 false) (mark 0 true) :=
      CompactTree.forksAfter_sharedLevel_gt (S.cut 0) hV.cut_lt_one _ _ U
        (U.forksAfter_of_orderedForest_child _ ⟨hUb, hUo, trivial⟩)
    rw [project_zero d _ (hcut ▸ hgt), zero_mul]
  rw [hc, CompactTree.run_mulConst, zero_mul]

private theorem both_eq (hs : d.strict) (r : ClockLevel)
    (hr : SKUpper.varianceMap x.D d.t < r) (hr1 : r < 1) :
    let S := d.spine
    let T := scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true)) r
    let w := nativeScalarWeights (imageProfile x.D) x.D.s
    S.outside w (mark 0 false) 0 (fun P => P.outside w (mark 0 true) 0
      (fun R => gateF d (R.plug T))) =
    S.outside w (mark 0 false) 0 (fun P => P.outside w (mark 0 true) 0
      (projectedExteriorPay d r none)) := by
  intro S T w
  have hV := chart_valid d hs r hr hr1
  have hβ : siteScalarBeta x.D ≠ 0 := (Real.sqrt_pos.mpr f.hc.2.2.1).ne'
  have hQ : S.cut 0 < r := (spine_cut_eq d hs) ▸ hr
  obtain ⟨h1, h2, h3⟩ := spine_labels_facts d
  apply S.outside_congr_support w _ 0 T hV.ordered hV.before
  intro P hP
  apply P.outside_congr_support w _ 0 T hP.ordered hP.before
  intro R hR
  have hRl : R.labels = mark 0 true ::ₘ mark 0 false ::ₘ S.labels := by rw [hR.labels, hP.labels]
  have hRc : R.cut 0 = S.cut 0 := hR.cut.trans hP.cut
  have hxR : (mark 0 false : SKSharp.MovingPlacement.N h) ∈ R.labels := by rw [hRl]; simp
  have hyR : (mark 0 true : SKSharp.MovingPlacement.N h) ∈ R.labels := by rw [hRl]; simp
  have hxT : (mark 0 false : SKSharp.MovingPlacement.N h) ∉ T.labels := by
    simp [T, scalarPairTree_labels, mark]
  have hyT : (mark 0 true : SKSharp.MovingPlacement.N h) ∉ T.labels := by
    simp [T, scalarPairTree_labels, mark]
  have hlev := R.sharedLevel_exterior_replace T (.leaf 0) _ _ hxR hyR hxT hyT
    (Multiset.notMem_zero _) (Multiset.notMem_zero _)
  have hNR : (R.plug T).labels.Nodup := by
    rw [Spine.plug_labels, hRl, scalarPairTree_labels, Multiset.cons_add, Multiset.cons_add,
      Multiset.add_cons, Multiset.add_cons, add_zero]
    have h2f := h2 false
    have h2t := h2 true
    simp only [mark] at h2f h2t
    simp [Multiset.nodup_cons, mark]
    exact ⟨h2t, h2f, h3 false, h3 true, h1⟩
  have hQR : R.cut 0 < r := hRc ▸ hQ
  have hCov := scalarCovariance_exterior_pair (siteScalarBeta x.D) hβ (imageProfile x.D) R
    (Sum.inl (none,false)) (.inl (none,true)) (mark 0 false) (mark 0 true) r (by simp) hQR.le
    (by simp [mark]) (by simp [mark]) (by simp [mark]) (by simp [mark])
    ⟨hR.ordered, hR.before, (scalarPairTree_order_before r _ _).2 _ hQR, hQR.trans hr1⟩ hNR
  have hA := anchored_eq (siteScalarBeta x.D) (imageProfile x.D) R
    (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true))
    (mark 0 false) (mark 0 true) r false
  simp only [Bool.false_eq_true, ite_false] at hA
  change gate d (R.plug T) * _ = SKSharp.MovingPlacement.project d _ *
    anchoredExteriorCovariance _ _ _ _ (S.cut 0) false R r
  rw [project_view_eq d none R, ← hRc]
  change gate d (R.plug T) * _ = _ * anchoredExteriorCovariance _ _
    (keepPair (Sum.inl (none,false)) (.inl (none,true))) (keepPair (mark 0 false) (mark 0 true))
    (R.cut 0) false R r
  rw [hA, ← hCov, gate, hlev]
  rfl

private theorem one_eq (hs : d.strict) (r : ClockLevel)
    (hr : SKUpper.varianceMap x.D d.t < r) (hr1 : r < 1) (e : Bool) :
    let S := d.spine
    let T := scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true)) r
    let w := nativeScalarWeights (imageProfile x.D) x.D.s
    S.outside w (mark 0 (!e)) 0 (fun P => T.choose w (mark 0 e) (P.cut 0)
      (fun U => gateF d (P.plug U))) =
    S.outside w (mark 0 (!e)) 0 (projectedExteriorPay d r (some e)) := by
  intro S T w
  have hV := chart_valid d hs r hr hr1
  have hβ : siteScalarBeta x.D ≠ 0 := (Real.sqrt_pos.mpr f.hc.2.2.1).ne'
  have hQ : S.cut 0 < r := (spine_cut_eq d hs) ▸ hr
  have hsI : x.D.s ∈ Icc (0:ℝ) 1 := ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
  have hμ := SKSharp.WeakClock.floor f.hc
  obtain ⟨h1, h2, h3⟩ := spine_labels_facts d
  apply S.outside_congr_support w _ 0 T hV.ordered hV.before
  intro P hP
  have hPl : P.labels = mark 0 (!e) ::ₘ S.labels := hP.labels
  have hPc : P.cut 0 = S.cut 0 := hP.cut
  have hQ' : P.cut 0 < r := hPc ▸ hQ
  have hPT : P.ContinuationValid 0 T :=
    ⟨hP.ordered, hP.before, (scalarPairTree_order_before r _ _).2 _ hQ', hQ'.trans hr1⟩
  have hne : (mark 0 e : SKSharp.MovingPlacement.N h) ≠ mark 0 (!e) := by cases e <;> simp [mark]
  have hPt : (mark 0 e : SKSharp.MovingPlacement.N h) ∉ (P.plug T).labels := by
    rw [Spine.plug_labels, hPl, scalarPairTree_labels, Multiset.cons_add, Multiset.add_cons,
      Multiset.add_cons, add_zero]
    simp only [Multiset.mem_cons, not_or]
    exact ⟨hne, by simp [mark], by simp [mark], h2 e⟩
  have hN : (P.plug T).labels.Nodup := by
    rw [Spine.plug_labels, hPl, scalarPairTree_labels, Multiset.cons_add, Multiset.add_cons,
      Multiset.add_cons, add_zero]
    refine Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_cons.2 ⟨h3 true, h1⟩⟩⟩
    · simp only [Multiset.mem_cons, not_or]
      exact ⟨by simp [mark], by simp [mark], h2 _⟩
    · simp only [Multiset.mem_cons, not_or]
      exact ⟨by simp, h3 false⟩
  have hEq := scalarCovariance_choose_one_inside (siteScalarBeta x.D) hβ (imageProfile x.D) x.D.s
    hsI hμ P (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true))
    (mark 0 e) (mark 0 (!e)) r (by simp) hQ' (by simp [mark]) (by simp [mark]) (by simp [mark])
    (by simp [mark]) hPt hPT hN
  have hkp : keepPair (mark 0 false : SKSharp.MovingPlacement.N h) (mark 0 true) =
      keepPair (mark 0 e) (mark 0 (!e)) := by
    cases e
    · rfl
    · funext z
      simp only [keepPair, Bool.not_true, Finset.pair_comm]
  have hstep : T.choose w (mark 0 e) (P.cut 0) (fun U => gateF d (P.plug U)) =
      T.choose w (mark 0 e) (P.cut 0) (fun U => gate d (P.plug (CompactTree.twig (mark 0 e))) *
        scalarCovariance (siteScalarBeta x.D) (imageProfile x.D)
          (keepPair (Sum.inl (none,false)) (Sum.inl (none,true)))
          (keepPair (mark 0 e) (mark 0 (!e))) (P.plug U)) := by
    change T.run w (P.cut 0) [mark 0 e] _ = T.run w (P.cut 0) [mark 0 e] _
    apply T.run_congr_chronology_labels w (P.cut 0) _ (scalarPairTree_order_before r _ _).1
      hPT.beforeCut
    intro U hUo hUb hUL
    have hUlabels : U.labels = mark 0 e ::ₘ T.labels := by
      simpa only [Multiset.coe_singleton, Multiset.singleton_add] using hUL
    show gate d (P.plug U) * scalarCovariance _ _ _ (keepPair (mark 0 false) (mark 0 true)) _ =
      gate d (P.plug (CompactTree.twig (mark 0 e))) * _
    rw [hkp]
    congr 1
    rw [gate, gate, level_orient (P.plug U) e, level_orient (P.plug (CompactTree.twig (mark 0 e))) e]
    rw [cross_replace P U (CompactTree.twig (mark 0 e)) (mark 0 e) (mark 0 (!e))
      (Spine.omitsOutside_of_notMem P T _ hPt) (by rw [hPl]; exact Multiset.mem_cons_self _ _)
      (by rw [hUlabels]; exact Multiset.mem_cons_self _ _)
      (by simp [CompactTree.twig, CompactTree.labels]) ?_ ?_]
    · rw [hUlabels, scalarPairTree_labels]
      cases e <;> simp [mark]
    · cases e <;> simp [CompactTree.twig, CompactTree.labels, mark]
  rw [hstep, CompactTree.choose_mulConst, hEq]
  change _ = SKSharp.MovingPlacement.project d _ *
    anchoredExteriorCovariance _ _ _ _ (S.cut 0) true P r
  rw [project_view_eq d (some e) P, ← hPc]
  have hA := anchored_eq (siteScalarBeta x.D) (imageProfile x.D) P
    (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true))
    (mark 0 e) (mark 0 (!e)) r true
  simp only [↓reduceIte] at hA
  change _ = _ * anchoredExteriorCovariance _ _
    (keepPair (Sum.inl (none,false)) (.inl (none,true))) (keepPair (mark 0 e) (mark 0 (!e)))
    (P.cut 0) true P r
  rw [hA]
  rfl

private theorem retained_eq (hs : d.strict) (q : Level)
    (hr : SKUpper.varianceMap x.D d.t < SKUpper.varianceMap x.D q)
    (hr1 : SKUpper.varianceMap x.D q < 1) :
    SKSharp.MovingPlacement.retained d q =
      SKSharp.MovingPlacement.outside d (projectedExteriorPay d (SKUpper.varianceMap x.D q)) := by
  let r := SKUpper.varianceMap x.D q
  let S := d.spine
  let T := scalarPairTree (Sum.inl (none,false) : SKSharp.MovingPlacement.N h) (.inl (none,true)) r
  let w := nativeScalarWeights (imageProfile x.D) x.D.s
  have : IsFiniteMeasure w.free :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure (imageProfile x.D) x.D.s))
  have hsI : x.D.s ∈ Icc (0:ℝ) 1 := ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
  have hV := chart_valid d hs r hr hr1
  have hB0 : (0:ℝ) ≤ (∑ i, |d.pair (d.v i)|) * 2 :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
  have hpart := S.run_pair_partition w (nativeScalarWeights_bounded (imageProfile x.D) x.D.s hsI)
    (nativeScalarWeights_left_measurable _ _) (nativeScalarWeights_right_measurable _ _) 0 T hV
    (chart_nodup d r) (Sum.inl (none,false)) (mark 0 false) (mark 0 true)
    (by simp [T, scalarPairTree_labels]) (chart_mark d r false) (chart_mark d r true)
    (mark_distinct 0) (gateF d) (gateF_measurable d hs) hB0 (gateF_bound d hs)
  have hOB : S.outside w (mark 0 true) 0 (fun P => T.choose w (mark 0 false) (S.cut 0)
      (fun U => gateF d (P.plug U))) =
      S.outside w (mark 0 true) 0 (fun P => T.choose w (mark 0 false) (P.cut 0)
      (fun U => gateF d (P.plug U))) :=
    S.outside_congr_support w _ 0 T hV.ordered hV.before _ _ (fun P hP => by rw [hP.cut])
  change (S.plug T).run w 0 [mark 0 false, mark 0 true] (gateF d) = _
  rw [hpart, desc_zero d hs r hr hr1, zero_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (both_eq d hs r hr hr1) (one_eq d hs r hr hr1 true))
    (hOB.trans (one_eq d hs r hr hr1 false))

end Probe

public theorem MovingCancel : SKSharp.MovingPlacement.MovingCancelStatement := by
  unfold SKSharp.MovingPlacement.MovingCancelStatement SKSharp.MovingAfter
    SKSharp.MovingPlacement.deleted SKSharp.MovingPlacement.canceled
  intro s j
  refine Filter.Eventually.of_forall ?_
  intro k
  refine Filter.Eventually.of_forall ?_
  intro n x f h d hdeleted hs q hq
  have hm : StrictMono (SKUpper.varianceMap x.D) := f.hc.2.2.2.2.1
  have h₁ : SKUpper.varianceMap x.D 1 = 1 := f.hc.2.2.2.2.2.2.1
  have hcut := spine_cut_eq d hs
  have key : ∀ q' : Level, q' ∈ Ioo d.t 1 →
      SKSharp.MovingPlacement.outside d (projectedExteriorPay d (SKUpper.varianceMap x.D q')) = 0 := by
    intro q' hq'
    have hlt := hm hq'.2
    rw [h₁] at hlt
    rw [← retained_eq d hs q' (hm hq'.1) hlt]
    exact hdeleted hs q' hq'
  have hr0 : (SKUpper.varianceMap x.D q : ℝ) ∈ Ioo (d.spine.cut 0 : ℝ) 1 := by
    have hlt := hm hq.2
    rw [h₁] at hlt
    rw [hcut]
    exact ⟨hm hq.1, hlt⟩
  have hzero : (fun r => SKSharp.MovingPlacement.outside d (projectedExteriorPay d r)) =ᶠ[𝓝
      (SKUpper.varianceMap x.D q : ℝ)] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr0] with r hr
    have h0r : 0 ≤ r := le_trans (d.spine.cut 0).property.1 hr.1.le
    let c : ClockLevel := ⟨r, h0r, hr.2.le⟩
    have hc : SKUpper.varianceMap x.D ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm c) = c :=
      varianceMap_symm x.D f.hc c
    have hq' : (SKSharp.Heat.trialClockEquiv x.D f.hc).symm c ∈ Ioo d.t 1 := by
      constructor
      · by_contra hle
        have h2 := hm.monotone (not_lt.1 hle)
        rw [hc, ← hcut] at h2
        exact (not_le.2 (show d.spine.cut 0 < c from hr.1)) h2
      · refine lt_of_le_of_ne ((SKSharp.Heat.trialClockEquiv x.D f.hc).symm c).property.2 ?_
        intro he
        rw [he, h₁] at hc
        exact hr.2.ne (congrArg Subtype.val hc.symm)
    have h3 := key _ hq'
    rwa [hc] at h3
  have hd := projectedExterior_hasDerivAt d hs hr0
  have h0 : HasDerivAt (fun r => SKSharp.MovingPlacement.outside d (projectedExteriorPay d r)) 0
      (SKUpper.varianceMap x.D q : ℝ) :=
    (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq hzero
  exact hd.unique h0

end
end SKSharp.Short.Proofs
