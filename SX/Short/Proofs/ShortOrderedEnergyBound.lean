module
public import SX.Short.Statements.OrderedFresh
import HeatCubicTemplateEnergy
import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactShape Heat.Cubic Heat.Spine
open Heat.CompactTree Scalar Cavity Thermal SKSharp.Path UpperFlank
open scoped Classical BigOperators Topology ENNReal

noncomputable section

set_option maxHeartbeats 800000

private abbrev ChartName := Name (JointName 1)

private abbrev oldTree {a : ℕ} (c : ShortOrderedChart a) :=
  jointTree (![c.q], c.p)

private theorem mem_oldTree {a : ℕ} (c : ShortOrderedChart a) (r : Level) :
    r ∈ (oldTree c).forkNodes ↔ r = c.q ∨ r = c.p := by
  change r ∈ (combTree (Sum.inl ((none, false) : JointName 1)) (Sum.inl (none, true))
    c.p (jointPast ![c.q])).forkNodes ↔ _
  rw [comb_forks]
  simp [jointPast]

private theorem set_zero {a : ℕ} (c : ShortOrderedChart a) (u v : Level) (σ : Times) :
    c.set u v σ 0 = 0 := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne]

private theorem set_one {a : ℕ} (c : ShortOrderedChart a) (u v : Level) (σ : Times) :
    c.set u v σ 1 = 1 := by
  simp [ShortOrderedChart.set, c.ht.ne', (c.hp.trans c.ht).ne']

private theorem set_earlier {a : ℕ} (c : ShortOrderedChart a) (u v : Level) (σ : Times) :
    c.set u v σ c.q = u := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem set_later {a : ℕ} (c : ShortOrderedChart a) (u v : Level) (σ : Times) :
    c.set u v σ c.p = v := by
  simp [ShortOrderedChart.set]

private theorem set_outside_old {a : ℕ} (c : ShortOrderedChart a) (u v u' v' : Level)
    (σ : Times) {r : Level} (hr : r ∉ (oldTree c).forkNodes) :
    c.set u v σ r = c.set u' v' σ r := by
  rw [mem_oldTree, not_or] at hr
  simp [ShortOrderedChart.set, hr.1, hr.2]

private theorem set_on_slot {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (u v : Level) (σ : Times) {r : Level} (hr : r ∈ R.freeSlots) :
    c.set u v σ r = σ r := by
  have h := freeSlots_disjoint c.panel.fresh hR hr
  change r ∉ insert 0 (oldTree c).forkNodes at h
  rw [Finset.mem_insert, not_or, mem_oldTree, not_or] at h
  have h₁ : r ≠ 1 := fun e => c.panel.route_top hR (e ▸ hr)
  simp [ShortOrderedChart.set, h.1, h.2.1, h.2.2, h₁]

private theorem slot_not_old {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {r : Level} (hr : r ∈ R.freeSlots) :
    r ∉ (oldTree c).forkNodes := by
  have h := freeSlots_disjoint c.panel.fresh hR hr
  rw [Finset.mem_insert, not_or] at h
  exact h.2

private theorem old_order {a : ℕ} (c : ShortOrderedChart a) (σ : Times) {u v : Level}
    (hu : 0 < u) (huv : u < v) :
    StrictAt 0 ((oldTree c).retimeClocks (c.set u v σ)) := by
  change StrictAt 0 ((combTree (Sum.inl ((none, false) : JointName 1)) (Sum.inl (none, true))
    c.p [(c.q, Sum.inl (some 0, false), Sum.inl (some 0, true))]).retimeClocks (c.set u v σ))
  rw [comb_cons]
  simp [comb_empty, CompactTree.retimeClocks, CompactForest.retimeClocks, scalarPairTree,
    CompactTree.twig, CompactTree.orderedForks, CompactTree.orderedForest, set_earlier,
    set_later, hu, huv]

private theorem route_order {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (σ : Times) {u v : Level} (hu : 0 < u) (huv : u < v)
    (hLegal : c.legal R u v σ) :
    StrictAt 0 (R.tree.retimeClocks (c.set u v σ)) := by
  have h := (order_route (c.set u v σ) hR).2
  rw [set_zero] at h
  exact h ⟨old_order c σ hu huv, hLegal⟩

private theorem fresh_stem_before {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (f : c.Moved R) (σ : Times) {z : ShortOrderedZ}
    (ho : StrictAt 0 (R.tree.retimeClocks (c.set z.2 z.1 σ)))
    (hh : ¬ShortOrderedChart.hit R z σ) {r : Level} (hr : r ∈ stem f.S)
    (hr' : r ∉ (oldTree c).forkNodes) :
    c.set z.2 z.1 σ r < z.2 := by
  have hRr : r ∈ R.tree.forkNodes := f.frame.plug.symm ▸ stem_slot f.S _ hr
  have hslot := ((route_has_slot hR r).mp hRr).resolve_right hr'
  rw [f.frame.plug] at ho
  have hlt := (stem_retime_bounds f.S ho).2 r hr |>.2
  rw [set_later, set_on_slot c hR _ _ σ hslot] at hlt
  rw [set_on_slot c hR _ _ σ hslot]
  exact lt_of_not_ge fun h => hh ⟨r, hslot, h, hlt.le⟩

private theorem split_frame {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (f : c.Moved R) (σ : Times) {z : ShortOrderedZ}
    (ho : StrictAt 0 (R.tree.retimeClocks (c.set z.2 z.1 σ)))
    (hh : ¬ShortOrderedChart.hit R z σ) (hz : z.2 ≤ z.1) :
    ∃ U V : Spine ChartName, f.S = U.concat V ∧
      U.avoidsWindow ↑(oldTree c).forkNodes ∧ stem V ⊆ ↑(oldTree c).forkNodes := by
  let τ := c.set z.2 z.1 σ
  have ho' : StrictAt (τ 0) (R.tree.retimeClocks τ) := by
    simpa only [τ, set_zero] using ho
  refine f.frame.split hR ho' (fun r hr hlt t ht => ?_)
  have hstem : τ r < z.2 := by
    have he : τ r = σ r := set_on_slot c hR _ _ σ hr
    rw [he, show τ c.p = z.1 from set_later c _ _ σ] at hlt
    exact he ▸ (lt_of_not_ge fun h => hh ⟨r, hr, h, hlt.le⟩)
  change t ∈ (oldTree c).forkNodes at ht
  rcases (mem_oldTree c t).mp ht with rfl | rfl
  · simpa only [τ, set_earlier] using hstem
  · exact hstem.trans_le (by simpa only [τ, set_later] using hz)

private theorem stem_concat_subset {X : Type} (U V : Spine X) :
    stem U ⊆ stem (U.concat V) := by
  induction U with
  | hole => exact Set.empty_subset _
  | fork q L S R ih =>
    exact Set.insert_subset_insert ih

private theorem stem_disjoint {X : Type} {J : Set Level} (U : Spine X)
    (hU : U.avoidsWindow J) {r : Level} (hr : r ∈ stem U) : r ∉ J := by
  induction U with
  | hole => exact hr.elim
  | fork q L S R ih =>
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hU.1
    · exact ih hU.2.2.1 hr

private theorem cut_le_from_stem {X : Type} (U : Spine X) {u v : Level}
    (hu : u ≤ v) (h : ∀ r ∈ stem U, r ≤ v) : U.cut u ≤ v := by
  induction U generalizing u with
  | hole => exact hu
  | fork q L S R ih =>
    exact ih (h q (Set.mem_insert _ _)) fun r hr => h r (Set.mem_insert_of_mem _ hr)

private theorem lower_order {X : Type} {u v : Level} (h : u ≤ v)
    (T : CompactShape X) (τ : clocks T) (ho : clockOrdered v T τ) :
    clockOrdered u T τ := by
  cases T with
  | leaf => trivial
  | fork => exact ⟨h.trans ho.1, ho.2⟩

private theorem arm_sum_prefix {X : Type} (D : Trial) (U V : Spine X)
    (hU : U.ordered 0) (hV : (U.concat V).ordered 0)
    (T : CompactTree X) (G : SideOutcome D.N U → ForkChild D T → ℝ) (x y : Level) :
    (∑ ζ, armEnergy D (trialSideMass D (U.concat V) ζ) T (G (sidePrefix U V ζ)) x y) =
      ∑ ζ, armEnergy D (trialSideMass D U ζ) T (G ζ) x y := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := forestOutcomeSingleton (S := Configuration D.N) U.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (U.concat V).sideShape
  let _ := U.trialSideKernel_markov D
  let _ := (U.concat V).trialSideKernel_markov D
  let g (ζ : SideOutcome D.N U) (ω : Sample D) :=
    (compactArm D y T (G ζ) ω - compactArm D x T (G ζ) ω)^2
  have hg (ζ : SideOutcome D.N U) : MemLp (g ζ) ⊤ P := by
    have h := (armProjection_memLp D y (shapeOf T).1 (shapeOf T).2 (G ζ)).sub
      (armProjection_memLp D x (shapeOf T).1 (shapeOf T).2 (G ζ))
    simpa only [g, pow_two, Pi.sub_apply] using h.fun_mul (r := ⊤) h
  have hW (S : Spine X) (hS : S.ordered 0) (ξ : SideOutcome D.N S) :
      MemLp (trialSideMass D S ξ) ⊤ P := by
    simpa only [mul_one] using (sideWeighted_memLp D S ξ (S.cut 0) 0 hS le_rfl 1).2
  change (∑ ζ, ∫ ω, trialSideMass D (U.concat V) ζ ω * g (sidePrefix U V ζ) ω ∂P) =
    ∑ ζ, ∫ ω, trialSideMass D U ζ ω * g ζ ω ∂P
  rw [← integral_finsetSum _ (fun ζ _ => ((hW _ hV ζ).fun_mul (r := ⊤) (hg _)).integrable le_top),
    ← integral_finsetSum _ (fun ζ _ => ((hW _ hU ζ).fun_mul (r := ⊤) (hg _)).integrable le_top)]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  have h : (∫ ζ, g ζ ω ∂U.trialSideKernel D ω) =
      ∫ ζ, g (sidePrefix U V ζ) ω ∂(U.concat V).trialSideKernel D ω := by
    rw [← trialSideKernel_map_prefix D U V ω,
      integral_map (sidePrefix_measurable U V).aemeasurable
        (measurable_of_finite (fun ζ => g ζ ω)).aestronglyMeasurable]
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite] at h
  exact h.symm

private theorem arm_projection_norm {X : Type} (D : Trial) (T : CompactTree X)
    (G : ForkChild D T → ℝ) {u v : Level} (huv : u ≤ v)
    (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D u] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W) :
    ∃ E : Level → ℝ, Monotone E ∧
      E 1 - E 0 ≤ (∫ ω, W ω * compactArm D v T (fun z => (G z)^2) ω ∂physicalLaw D) ∧
      ∀ x y : Level, x ≤ y → u ≤ x → clockOrdered y (shapeOf T).1 (shapeOf T).2 →
        armEnergy D W T G x y = E y - E x := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let M (t : Level) := brownianPast D (max u t)
  let F := armTerminal D (shapeOf T).1 (shapeOf T).2 G
  let E := projectionEnergy P M F W
  have hM (t : Level) : M t ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le _ _
  have hm : Monotone M := fun _ _ h => vectorSpinPast_mono (max_le_max le_rfl h)
  have hMW (t : Level) : StronglyMeasurable[M t] W :=
    hW.mono (vectorSpinPast_mono (le_max_left _ _))
  have hF : MemLp F ⊤ P := armTerminal_memLp D _ _ _
  refine ⟨E, projectionEnergy_mono M hM hm hF hMW hWb hW₀, ?_, ?_⟩
  · exact ((sub_le_self _ (projectionEnergy_nonneg M F hW₀ 0)).trans
      (projectionEnergy_le M hM hF hMW hWb hW₀ 1)).trans
      (armTerminal_weighted_sq_le D v _ _ hv G (hW.mono (vectorSpinPast_mono huv)) hWb hW₀)
  · intro x y hxy hux hy
    have hx := lower_order hxy _ _ hy
    unfold E
    rw [← projectionEnergy_increment M hM hm hF hMW hWb hxy]
    have hm₁ : M x = brownianPast D x := by simp only [M, max_eq_right hux]
    have hm₂ : M y = brownianPast D y := by simp only [M, max_eq_right (hux.trans hxy)]
    rw [hm₁, hm₂]
    obtain ⟨C, hC⟩ := (finite_range (fun z : ForkChild D T => ‖G z‖)).bddAbove
    have hb (z : ForkChild D T) : ‖G z‖ ≤ C := hC (mem_range_self z)
    apply integral_congr_ae
    filter_upwards [armProjection_condExp D x _ _ hx G hb,
      armProjection_condExp D y _ _ hy G hb] with ω h₁ h₂
    change W ω * (_ - _)^2 = W ω * ((physicalLaw D)[F|brownianPast D y] ω -
      (physicalLaw D)[F|brownianPast D x] ω)^2
    rw [h₁, h₂]

private theorem side_projection_norm {X : Type} (D : Trial) (U : Spine X)
    (hU : U.ordered 0) (T : CompactTree X)
    (G : SideOutcome D.N U → ForkChild D T → ℝ) {v : Level} (huv : U.cut 0 ≤ v)
    (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2) :
    ∃ E : Level → ℝ, Monotone E ∧ E 1 - E 0 ≤ sideArmEnergy D T G (trialSideMass D U) v ∧
      ∀ x y : Level, x ≤ y → U.cut 0 ≤ x → clockOrdered y (shapeOf T).1 (shapeOf T).2 →
        (∑ ζ, armEnergy D (trialSideMass D U ζ) T (G ζ) x y) = E y - E x := by
  have h (ζ : SideOutcome D.N U) := sideWeighted_memLp D U ζ (U.cut 0) 0 hU le_rfl 1
  have hE (ζ : SideOutcome D.N U) := arm_projection_norm D T (G ζ) huv hv (trialSideMass D U ζ)
    (by simpa only [mul_one] using (h ζ).1) (by simpa only [mul_one] using (h ζ).2)
    (.of_forall (trialSideMass_nonneg D U ζ))
  choose E hM hB hI using hE
  refine ⟨fun t => ∑ ζ, E ζ t, fun x y hxy => Finset.sum_le_sum (fun ζ _ => hM ζ hxy), ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun ζ _ => hB ζ)
  · intro x y hxy hx hy
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun ζ _ => hI ζ x y hxy hx hy)

private abbrev splitTime (R : ShortOrderedRoute) (σ : Times) (i : ℕ) : Level :=
  σ (R.tree.sharedLevel (markLeft i) (markRight i))

private theorem replica_square_nonneg (D : Trial) (x : Level) :
    0 ≤ replicaMoment D x 1 2 := by
  unfold replicaMoment
  exact integral_nonneg fun _ => sq_nonneg _

private theorem scaled_pair_abs_le_one {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (hcut : 0 < d.cut) (R : ShortOrderedRoute) (σ : Times) (i : ℕ)
    (x y : Configuration d.D.N) : |d.scaledPair R σ i x y| ≤ 1 := by
  unfold ShortOrderedData.scaledPair
  dsimp only
  rw [abs_div, abs_of_pos hcut, div_le_iff₀ hcut, one_mul]
  exact clip_abs_bound hcut.le

private theorem side_square_le {s : ShortScope} {n m : ℕ} (d : ShortOrderedData s n)
    (hcut : 0 < d.cut) (R : ShortOrderedRoute) (σ : Times) (S : Spine ChartName)
    (T : Fin m → CompactTree ChartName) {v : Level} (hS : S.ordered 0) (hv : S.cut 0 ≤ v)
    (A : Labels) (j : Fin m) (hj : j ∈ usedChildren T A markLeft markRight)
    (hNames : (S.plug (.fork v (indexedForest T))).labels = (active A).val)
    (ho : (S.plug (.fork v (indexedForest T))).orderedForks)
    (hTimes : ∀ i ∈ A, (S.plug (.fork v (indexedForest T))).sharedLevel
      (markLeft i) (markRight i) = splitTime R σ i)
    (hOff : ∀ i ∈ A, splitTime R σ i ≠ v)
    (hLive : ∀ i ∈ A, ¬(S.plug (.fork v (indexedForest T))).shareLeaf (markLeft i) (markRight i)) :
    sideArmEnergy d.D (T j) (armProduct d.D S T A markLeft markRight (d.scaledPair R σ) j)
      (trialSideMass d.D S) v ≤ (∑ i ∈ A, replicaMoment d.D (splitTime R σ i) 1 2) / d.cut^2 := by
  let U := S.plug (.fork v (indexedForest T))
  have hρ := d.f.ht
  have hClock := Sites.forward 0 U (Deletion.from_strict ho)
  have hN : U.labels.Nodup := hNames ▸ (active A).nodup
  have hA (i : ℕ) (hi : i ∈ A) :
      markLeft i ∈ U.labels ∧ markRight i ∈ U.labels :=
    ⟨hNames ▸ (active_mark A i false).mpr hi, hNames ▸ (active_mark A i true).mpr hi⟩
  rw [sideArmEnergy_eq_pairSquares d.D hρ.1 S hS hv T j hN hClock A markLeft markRight
    (d.scaledPair R σ) hA (fun i hi => (hTimes i hi).trans_ne (hOff i hi))]
  let B := armPairSet T A markLeft markRight j
  obtain ⟨i, hi⟩ := armPairSet_nonempty T A markLeft markRight hj
  have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
  have hAtom := actualFree_atomless d.x.geometry.2.1 d.x.geometry.2.2.1
  have hMarg :
      U.namedEval (trialCompleted d.D hρ.1) d.D.profile.val d.D.s
        (fun w => |markedFluctuation d.D i U w|^2) = replicaMoment d.D (splitTime R σ i) 1 2 := by
    rw [fluctuationPower_read d.D d.f.hm d.f.size hρ d.f.hc hAtom U ho hNames hiA (by decide)]
    unfold productReplicaPower
    rw [ite_eq_right (hLive i hiA), hTimes i hiA]
  let P := spinLaw (trialCompleted d.D hρ.1) d.D.profile.val d.D.s (shapeOf U).1 (shapeOf U).2
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let _ := outcomeSingleton (S := Configuration d.D.N) (shapeOf U).1
  let W (z : Outcome (Configuration d.D.N) (shapeOf U).1) := readName (shapeOf U).1 z
  change (∫ z, ∏ l ∈ B, (d.scaledPair R σ l (W z (markLeft l)) (W z (markRight l)))^2 ∂P) ≤ _
  calc
    _ ≤ ∫ z, |markedFluctuation d.D i U (W z)|^2 / d.cut^2 ∂P := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro z
      let g (l : ℕ) := (d.scaledPair R σ l (W z (markLeft l)) (W z (markRight l)))^2
      change (∏ l ∈ B, g l) ≤ _
      have hg (l : ℕ) : g l ≤ 1 := by
        exact (sq_abs _).symm.trans_le (by
          simpa only [one_pow] using
            pow_le_pow_left₀ (abs_nonneg _) (scaled_pair_abs_le_one d hcut R σ l
              (W z (markLeft l)) (W z (markRight l))) 2)
      rw [← Finset.mul_prod_erase B g hi]
      calc
        _ ≤ g i * 1 := mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun l _ => hg l)) (sq_nonneg _)
        _ ≤ _ := by
          have hL : ¬U.shareLeaf (markLeft i) (markRight i) := hLive i hiA
          have ht : U.sharedLevel (markLeft i) (markRight i) = splitTime R σ i := hTimes i hiA
          simp only [mul_one, g, ShortOrderedData.scaledPair, markedFluctuation,
            ite_eq_right hL, ht]
          let b := overlap d.D.N (W z (markLeft i)) (W z (markRight i)) -
            expectedSelfOverlap d.D (splitTime R σ i)
          change (SKUpper.clip d.cut b / d.cut)^2 ≤ |b|^2 / d.cut^2
          rw [div_pow, ← sq_abs (SKUpper.clip d.cut b)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (clip_abs_le_input hcut.le) 2) (sq_nonneg _)
    _ = replicaMoment d.D (splitTime R σ i) 1 2 / d.cut^2 := by
      rw [integral_div]
      exact congrArg (· / d.cut^2) hMarg
    _ ≤ _ := div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun l _ => replica_square_nonneg d.D (splitTime R σ l)) hiA) (sq_nonneg _)

private def offWindow {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (σ : Times) (z : ShortOrderedZ) : Prop :=
  ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ

private theorem prefix_cut_le {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (f : c.Moved R) (σ : Times) (U V : Spine ChartName)
    (hUV : f.S = U.concat V) (hU : U.avoidsWindow ↑(oldTree c).forkNodes)
    {z : ShortOrderedZ} (ho : StrictAt 0 (R.tree.retimeClocks (c.set z.2 z.1 σ)))
    (hh : ¬ShortOrderedChart.hit R z σ) :
    (U.retimeClocks (c.set 0 0 σ)).cut 0 ≤ z.2 := by
  apply cut_le_from_stem _ z.2.2.1
  rw [stem_retime]
  rintro _ ⟨r, hr, rfl⟩
  have hr' : r ∉ (oldTree c).forkNodes := stem_disjoint U hU hr
  rw [← set_outside_old c z.2 z.1 0 0 σ hr']
  apply (fresh_stem_before c hR f σ ho hh _ hr').le
  rw [hUV]
  exact stem_concat_subset U V hr

private theorem spine_lower_eq {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (f : c.Moved R) (σ : Times) (U V : Spine ChartName)
    (hUV : f.S = U.concat V) (hU : U.avoidsWindow ↑(oldTree c).forkNodes)
    (z : ShortOrderedZ) :
    f.S.retimeClocks (c.set z.2 z.2 σ) =
      (U.retimeClocks (c.set 0 0 σ)).concat (V.retimeClocks (c.set z.2 z.1 σ)) := by
  have he (r : Level) (hr : r ∉ ({c.p} : Set Level)) : c.set z.2 z.2 σ r = c.set z.2 z.1 σ r := by
    simp [ShortOrderedChart.set, show r ≠ c.p from hr]
  rw [f.S.retime_congr_of_avoidsWindow _ _ he f.frame.free, hUV, retime_concat,
    U.retime_congr_of_avoidsWindow _ _ (fun r h => set_outside_old c z.2 z.1 0 0 σ h) hU]

private theorem children_lower_eq {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (f : c.Moved R) (σ : Times) (z : ShortOrderedZ) :
    (fun j => (f.T j).retimeClocks (c.set z.2 z.2 σ)) =
      fun j => (f.T j).retimeClocks (c.set 0 0 σ) := by
  funext j
  apply CompactTree.retime_congr_forkNodes
  intro r hr
  exact set_outside_old c z.2 z.2 0 0 σ (fun h =>
    f.frame.late r h (indexed_node f.T j hr))

private theorem rise_prefix_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) {R : ShortOrderedRoute} (f : c.Moved R) (σ : Times)
    (P V : Spine ChartName) (T : Fin f.m → CompactTree ChartName) {z : ShortOrderedZ}
    (hz : offWindow c R σ z)
    (hS : f.S.retimeClocks (c.set z.2 z.2 σ) = P.concat V)
    (hT : (fun j => (f.T j).retimeClocks (c.set z.2 z.2 σ)) = T)
    (hP : P.ordered 0) (hPV : (P.concat V).ordered 0)
    (hF : ∀ j ∈ usedChildren T (Finset.range a) markLeft markRight, ∀ ξ,
      armProduct d.D (P.concat V) T (Finset.range a) markLeft markRight (d.scaledPair R σ) j ξ =
        armProduct d.D P T (Finset.range a) markLeft markRight (d.scaledPair R σ) j (sidePrefix P V ξ)) :
    d.rise f z σ = d.cut^a * ∑ j ∈ usedChildren T (Finset.range a) markLeft markRight,
      ∑ ξ, armEnergy d.D (trialSideMass d.D P ξ) (T j)
        (armProduct d.D P T (Finset.range a) markLeft markRight (d.scaledPair R σ) j ξ) z.2 z.1 := by
  unfold ShortOrderedData.rise
  dsimp only
  unfold offWindow at hz
  rw [ite_eq_left hz, hS]
  let sum (B : Fin f.m → CompactTree ChartName) :=
    d.cut^a * ∑ j ∈ usedChildren B (Finset.range a) markLeft markRight,
      ∑ ξ, armEnergy d.D (trialSideMass d.D (P.concat V) ξ) (B j)
        (armProduct d.D (P.concat V) B (Finset.range a) markLeft markRight (d.scaledPair R σ) j ξ) z.2 z.1
  change sum (fun j => (f.T j).retimeClocks (c.set z.2 z.2 σ)) = _
  rw [hT]
  unfold sum
  apply congrArg (d.cut^a * ·)
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [hF j hj]
  exact arm_sum_prefix d.D P V hP hPV (T j) _ z.2 z.1

private theorem ordered_window_ae {s : ShortScope} {n k : ℕ} (d : ShortOrderedData s n)
    (hG : d.Geometry k) : ∀ᵐ z ∂d.χ, 0 < z.2 ∧ z.2 < z.1 := by
  have hdom : d.χ.map Prod.snd ≤ d.x.η := hG.dom false
  have h₀ : ∀ᵐ x ∂d.x.η, 0 < x := hG.carrier.mono (fun _ h => h.1.1.1)
  have h₁ := ae_of_ae_map measurable_snd.aemeasurable (ae_mono hdom h₀)
  have h₂ : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun _ h => h.1)
  exact h₁.and h₂

private theorem envelope_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (R : ShortOrderedRoute) (σ : Times) (ha : 3 ≤ a)
    (hFresh : ShortOrderedChart.fresh R (Finset.range a)) :
    d.envelope R (Finset.range a) 0 σ =
      d.cut^(a-2) * ∑ i ∈ Finset.range a, replicaMoment d.D (splitTime R σ i) 1 2 := by
  have h₁ : a ≠ 1 := by omega
  simp only [ShortOrderedData.envelope, Finset.card_range, ite_eq_right h₁]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [ite_eq_left (hFresh i hi)])

private theorem energy_at_slots {s : ShortScope} {n a k : ℕ} (d : ShortOrderedData s n)
    (hG : d.Geometry k) (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hfresh : c.allFresh R) (f : c.Moved R) (σ : Times) :
    ∃ F : Level → ℝ, Monotone F ∧ F 1 - F 0 ≤ k * d.envelope R (Finset.range a) 0 σ ∧
      ∀ᵐ z ∂d.χ, d.rise f z σ ≤ F z.1 - F z.2 := by
  obtain ⟨ha, hR, hLive, hFresh⟩ := hfresh
  obtain ⟨ha₃, ha₄⟩ := Finset.mem_Icc.mp ha
  let A := Finset.range a
  let M := ∑ i ∈ A, replicaMoment d.D (splitTime R σ i) 1 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => replica_square_nonneg d.D (splitTime R σ i)
  have hcut : 0 < d.cut := Real.rpow_pos_of_pos (radius_pos d.D.positiveSize) _
  have hEnv : d.envelope R A 0 σ = d.cut^(a-2) * M := envelope_eq d R σ ha₃ hFresh
  have hEnv₀ : 0 ≤ d.envelope R A 0 σ := hEnv ▸ mul_nonneg (pow_nonneg hcut.le _) hM
  have hAE := ordered_window_ae d hG
  let good (z : ShortOrderedZ) := 0 < z.2 ∧ z.2 < z.1
  by_cases hsome : ∃ z : ShortOrderedZ, good z ∧ offWindow c R σ z
  · obtain ⟨z₀, hz₀, hg₀⟩ := hsome
    have ho (z : ShortOrderedZ) (hz : good z) (hg : offWindow c R σ z) :
        StrictAt 0 (R.tree.retimeClocks (c.set z.2 z.1 σ)) :=
      route_order c hR σ hz.1 hz.2 hg.2.2

    obtain ⟨U, V, hUV, hU, hV⟩ := split_frame c hR f σ (ho z₀ hz₀ hg₀) hg₀.1 hz₀.2.le
    let τ₀ := c.set 0 0 σ
    let P := U.retimeClocks τ₀
    let V₀ (z : ShortOrderedZ) := V.retimeClocks (c.set z.2 z.1 σ)
    let S (z : ShortOrderedZ) := P.concat (V₀ z)
    let T (j : Fin f.m) := (f.T j).retimeClocks τ₀
    let J := usedChildren T A markLeft markRight
    let G (j : Fin f.m) := armProduct d.D P T A markLeft markRight (d.scaledPair R σ) j
    have hf : Frame R.tree c.p (oldTree c) (.inl (none,false)) (.inl (none,true)) (U.concat V) f.T :=
      hUV ▸ f.frame
    have hp : c.p ∈ (oldTree c).forkNodes := (mem_oldTree c _).mpr (Or.inr rfl)
    have hPlug (z : ShortOrderedZ) :
        R.tree.retimeClocks (c.set z.2 z.1 σ) = (S z).plug (.fork z.1 (indexedForest T)) := by
      have h := hf.retime hU (fun r hr => set_outside_old c z.2 z.1 0 0 σ hr)
      rw [set_later] at h
      exact h
    have hTreeOrder (z : ShortOrderedZ) (hz : good z) (hg : offWindow c R σ z) :
        ((S z).plug (.fork z.1 (indexedForest T))).orderedForks := hPlug z ▸ (ho z hz hg).2
    have hOrder (z : ShortOrderedZ) (hz : good z) (hg : offWindow c R σ z) :=
      physical_frame_order (S z) z.1 T (hTreeOrder z hz hg)
    have hBefore (z : ShortOrderedZ) (hz : good z) (hg : offWindow c R σ z) : P.cut 0 ≤ z.2 :=
      prefix_cut_le c hR f σ U V hUV hU (ho z hz hg) hg.1
    have hO₀ := hOrder z₀ hz₀ hg₀
    have hP : P.ordered 0 := (prefix_order_cut P (V₀ z₀) hO₀.1).1
    have hLabels : R.tree.labels = (active A).val := c.panel.route_labels hR
    have hLabels' (z : ShortOrderedZ) :
        ((S z).plug (.fork z.1 (indexedForest T))).labels = (active A).val := by
      rw [← hPlug z, CompactTree.retime_labels]
      exact hLabels
    have hN (z : ShortOrderedZ) : (S z).labels.Nodup := by
      have h : ((S z).plug (.fork z.1 (indexedForest T))).labels.Nodup :=
        hLabels' z ▸ (active A).nodup
      rw [Spine.plug_labels, Multiset.nodup_add] at h
      exact h.1
    have hRead (z : ShortOrderedZ) (j : Fin f.m) (ξ : SideOutcome d.D.N (S z)) :
        armProduct d.D (S z) T A markLeft markRight (d.scaledPair R σ) j ξ =
          G j (sidePrefix P (V₀ z) ξ) := by
      refine armProduct_eq_prefix d.D P (V₀ z) (hN z) T A markLeft markRight
        (d.scaledPair R σ) j ?_ ξ
      intro i hi
      obtain ⟨hiA, hij⟩ := Finset.mem_filter.mp hi
      exact hf.retimed_pairChild_prefix R.tree (oldTree c) U V f.T hp hV τ₀
        (z := markLeft i) (r := markRight i)
        (hLabels ▸ Finset.mem_def.mp ((active_mark A i false).mpr hiA))
        (hLabels ▸ Finset.mem_def.mp ((active_mark A i true).mpr hiA))
        (slot_not_old c hR (hFresh i hiA)) j hij
    have hTimes (i : ℕ) (hi : i ∈ A) :
        ((S z₀).plug (.fork z₀.1 (indexedForest T))).sharedLevel (markLeft i) (markRight i) =
          splitTime R σ i := by
      rw [← hPlug z₀, CompactTree.retime_sharedLevel _ (set_one c _ _ σ),
        set_on_slot c hR _ _ σ (hFresh i hi)]
    have hOff (i : ℕ) (hi : i ∈ A) : splitTime R σ i ≠ z₀.1 := by
      intro h
      refine hg₀.1 ⟨_, hFresh i hi, ?_⟩
      change splitTime R σ i ∈ Icc z₀.2 z₀.1
      rw [h]
      exact ⟨hz₀.2.le, le_rfl⟩
    have hLive' (i : ℕ) (hi : i ∈ A) :
        ¬((S z₀).plug (.fork z₀.1 (indexedForest T))).shareLeaf (markLeft i) (markRight i) := by
      rw [← hPlug z₀, CompactTree.retime_shareLeaf]
      exact hLive i hi
    have hPrice (j : Fin f.m) (hj : j ∈ J) :
        sideArmEnergy d.D (T j) (G j) (trialSideMass d.D P) z₀.1 ≤ M / d.cut^2 := by
      rw [sideArmEnergy_prefix d.D P (V₀ z₀) hP hO₀.1]
      simp_rw [← hRead z₀ j]
      exact side_square_le d hcut R σ (S z₀) T hO₀.1 hO₀.2.1 A j hj
        (hLabels' z₀) (hTreeOrder z₀ hz₀ hg₀) hTimes hOff hLive'
    have hEnergy (j : Fin f.m) := side_projection_norm d.D P hP (T j) (G j)
      ((hBefore z₀ hz₀ hg₀).trans hz₀.2.le) (hO₀.2.2 j)
    choose E hMono hBound hInc using hEnergy
    let F (t : Level) := d.cut^a * ∑ j ∈ J, E j t
    have hF : Monotone F := fun _ _ hxy =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hMono j hxy) (pow_nonneg hcut.le _)
    have hFinc (x y : Level) : F y - F x = d.cut^a * ∑ j ∈ J, (E j y - E j x) := by
      simp only [F, Finset.sum_sub_distrib, mul_sub]
    refine ⟨F, hF, ?_, ?_⟩
    · have hJ : (J.card : ℝ) ≤ 4 := by
        exact_mod_cast (usedChildren_card T A markLeft markRight).trans (by simpa only [A, Finset.card_range] using ha₄)
      have hSum : (∑ j ∈ J, (E j 1 - E j 0)) ≤ 4 * (M / d.cut^2) := by
        calc
          _ ≤ ∑ j ∈ J, M / d.cut^2 := Finset.sum_le_sum fun j hj => (hBound j).trans (hPrice j hj)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hJ (div_nonneg hM (sq_nonneg _))
      have hpow : d.cut^a = d.cut^(a-2) * d.cut^2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ a)]
      have hk : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k from by have := hG.large; omega)
      calc
        F 1 - F 0 ≤ d.cut^a * (4 * (M / d.cut^2)) := by
          rw [hFinc]
          exact mul_le_mul_of_nonneg_left hSum (pow_nonneg hcut.le _)
        _ = 4 * d.envelope R A 0 σ := by
          rw [hEnv, hpow]
          field_simp [hcut.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hk hEnv₀
    · filter_upwards [hAE] with z hz
      by_cases hg : offWindow c R σ z
      · have hO := hOrder z hz hg
        rw [rise_prefix_eq d c f σ P (V₀ z) T hg (spine_lower_eq c f σ U V hUV hU z)
          (children_lower_eq c f σ z) hP hO.1 (fun j _ => hRead z j), hFinc]
        apply le_of_eq
        apply congrArg (d.cut^a * ·)
        exact Finset.sum_congr rfl fun j _ => hInc j z.2 z.1 hz.2.le (hBefore z hz hg) (hO.2.2 j)
      · unfold offWindow at hg
        rw [ShortOrderedData.rise, ite_eq_right hg]
        exact sub_nonneg.mpr (hF hz.2.le)
  · refine ⟨fun _ => 0, monotone_const, ?_, ?_⟩
    · simpa only [sub_self] using mul_nonneg (Nat.cast_nonneg k) hEnv₀
    · filter_upwards [hAE] with z hz
      have hg : ¬offWindow c R σ z := fun h => hsome ⟨z, hz, h⟩
      unfold offWindow at hg
      simp only [ShortOrderedData.rise, ite_eq_right hg, sub_self, le_refl]

public theorem ShortOrderedEnergyBound : SKSharp.ShortOrderedEnergyBoundStatement := by
  intro s n d k hG a c R hFresh f
  refine SlotsAE.mono R.freeSlots id
    (SlotsAE.if_invariant R.freeSlots id (fun _ => True) trivial (fun _ _ _ _ _ => trivial))
    (fun σ _ => energy_at_slots d hG.geom c R hFresh f σ)

end

end SKSharp.Short.Proofs
