module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank SKSharp.Moving SKSharp.Thermal
open SKSharp.Heat.CompactTree SKSharp.Heat.Cubic SKSharp.Cavity SKSharp.Scalar SKSharp.Heat.Spine
open scoped Classical

private theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (∫ x, (f x)^2 ∂μ) + ∫ x, (g x)^2 ∂μ := by
  have hfi : Integrable (fun x => (f x)^2) μ := hf.integrable_sq
  have hgi : Integrable (fun x => (g x)^2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  rw [← integral_add hfi hgi]
  refine abs_integral_le_integral_abs.trans (integral_mono hfg.abs (hfi.add hgi) fun x => ?_)
  have h1 : |f x * g x| = |f x| * |g x| := abs_mul _ _
  have h2 := sq_nonneg (|f x| - |g x|)
  have h3 := sq_abs (f x)
  have h4 := sq_abs (g x)
  have h5 := mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))
  show |f x * g x| ≤ f x ^ 2 + g x ^ 2
  nlinarith

private theorem sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ a + b := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := sq_nonneg (Real.sqrt a - Real.sqrt b)
  have h4 := Real.sqrt_nonneg a
  have h5 := Real.sqrt_nonneg b
  nlinarith

private theorem forecast_memLp (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a b q : Level) :
    MemLp (forecastDiff hN ht a b q) 2 (SKSharp.Path.law D) := by
  have hm : Measurable (forecastDiff hN ht a b q) :=
    (forecastDiff_meas hN ht a b).comp (measurable_const.prodMk measurable_id)
  have htop : MemLp (forecastDiff hN ht a b q) ⊤ (SKSharp.Path.law D) :=
    MemLp.of_bound hm.aestronglyMeasurable 8
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (forecastDiff_bound hN ht a b q ω))
  exact htop.mono_exponent (by norm_num)

private theorem rawPrefix_one {O : Type} [Fintype O] (D : Trial) (S : Spine (Name O))
    (ω : SKSharp.Path.Point D) :
    rawPrefixRead D S (fun _ => (1 : ℝ)) ω = 1 := by
  have hP : IsProbabilityMeasure (S.trialSideKernel D ω) :=
    (S.trialSideKernel_markov D).isProbabilityMeasure ω
  unfold rawPrefixRead
  rw [integral_const, probReal_univ, one_smul]

section Cases
variable {O : Type} {k : ℕ} (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {lo hi : Level} {i j : ℕ} {r s : Fin k}

private theorem inside_bound [Fintype O] (E : MeanEnergy D hN ht) (hlh : lo ≤ hi)
    (ho : (physicalFork S lo T).orderedForks) (ho' : (physicalFork S hi T).orderedForks)
    (hn : (physicalFork S lo T).labels.Nodup) (h : BothInside T i j r s) :
    |productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S hi T) -
        productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S lo T)| ≤
      (meanPotential D hN ht (internalTime (T r) i) hi -
          meanPotential D hN ht (internalTime (T r) i) lo) +
      (meanPotential D hN ht (internalTime (T s) j) hi -
          meanPotential D hN ht (internalTime (T s) j) lo) := by
  have hG : SideTest D S (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  rw [productMoment_inside D hN ht hlh ho ho' hn _ hG h]
  have hu : hi ≤ internalTime (T r) i :=
    forward_sharedLevel_le (T r) hi ((physical_frame_order S hi T ho').2.2 r) _ _
  have hv : hi ≤ internalTime (T s) j :=
    forward_sharedLevel_le (T s) hi ((physical_frame_order S hi T ho').2.2 s) _ _
  rw [← E.internal _ lo hi hlh hu, ← E.internal _ lo hi hlh hv]
  unfold Sites.laterCovariance
  simp only [rawPrefix_one, one_mul]
  exact abs_integral_mul_le (forecast_memLp D hN ht lo hi _) (forecast_memLp D hN ht lo hi _)

private theorem mixed_bound [Fintype O] (E : MeanEnergy D hN ht) (hlh : lo ≤ hi)
    (ho : (physicalFork S lo T).orderedForks) (ho' : (physicalFork S hi T).orderedForks)
    (hn : (physicalFork S lo T).labels.Nodup) (hrs : r ≠ s) {x : Name O}
    (he : OutsideOne S T i r x) (hl : Inside T j s) :
    |productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S hi T) -
        productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S lo T)| ≤
      (meanPotential D hN ht (exteriorDeparture 0 S x) hi -
          meanPotential D hN ht (exteriorDeparture 0 S x) lo) +
      (meanPotential D hN ht (internalTime (T s) j) hi -
          meanPotential D hN ht (internalTime (T s) j) lo) := by
  have hG : SideTest D S (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have hL : ∀ ζ : O → Configuration D.N, |(fun _ : O → Configuration D.N => (1:ℝ)) ζ| ≤ 1 :=
    fun _ => by simp
  rw [productMoment_mixed D hN ht hlh ho ho' hn _ hG hL hrs he hl]
  have hord := physical_frame_order S lo T ho
  have hz : exteriorDeparture 0 S x ≤ lo := (exteriorDeparture_le_cut S hord.1 x).trans hord.2.1
  have hv : hi ≤ internalTime (T s) j :=
    forward_sharedLevel_le (T s) hi ((physical_frame_order S hi T ho').2.2 s) _ _
  have hWb : ∀ y, |sideExteriorWeight D S x
      (fun ζ => (fun _ => (1:ℝ)) (old (sideSpin D S ζ))) y| ≤ 1 :=
    sideExteriorWeight_abs_le D S x _ zero_le_one (fun _ => by simp)
  have hWm : Measurable (sideExteriorWeight D S x
      (fun ζ => (fun _ => (1:ℝ)) (old (sideSpin D S ζ)))) :=
    sideExteriorWeight_measurable D hN ht S hord.1 hord.2.1 x _
  have hZ := (averagedExteriorIncrement_memLp D hN ht (exteriorDeparture 0 S x) lo hi hWm
    hWb).mono_exponent (p := 2) le_top
  have hZ2 := averagedExteriorIncrement_sq_le D hN ht (exteriorDeparture 0 S x) lo hi hWb
  rw [E.external _ lo hi hz hlh, one_pow, one_mul] at hZ2
  rw [← E.internal _ lo hi hlh hv]
  unfold mixedArmPairing
  have hC := abs_integral_mul_le hZ (forecast_memLp D hN ht lo hi (internalTime (T s) j))
  linarith

private theorem exterior_bound [Fintype O] (E : MeanEnergy D hN ht) (hlh : lo ≤ hi)
    (ho : (physicalFork S lo T).orderedForks) (ho' : (physicalFork S hi T).orderedForks)
    (hn : (physicalFork S lo T).labels.Nodup) (hrs : r ≠ s) {x y : Name O}
    (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y) :
    |productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S hi T) -
        productMoment D ht (fun _ => (1:ℝ)) {i,j} (physicalFork S lo T)| ≤
      (meanPotential D hN ht (exteriorDeparture 0 S x) hi -
          meanPotential D hN ht (exteriorDeparture 0 S x) lo) +
      (meanPotential D hN ht (exteriorDeparture 0 S y) hi -
          meanPotential D hN ht (exteriorDeparture 0 S y) lo) := by
  have hG : SideTest D S (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have hL : ∀ ζ : O → Configuration D.N, |(fun _ : O → Configuration D.N => (1:ℝ)) ζ| ≤ 1 :=
    fun _ => by simp
  rw [productMoment_exterior D hN ht hlh ho ho' hn _ hG hL hrs he hl]
  have hord := physical_frame_order S lo T ho
  have hzx : exteriorDeparture 0 S x ≤ lo := (exteriorDeparture_le_cut S hord.1 x).trans hord.2.1
  have hzy : exteriorDeparture 0 S y ≤ lo := (exteriorDeparture_le_cut S hord.1 y).trans hord.2.1
  have hSide : S.sideOrdered := ((clockOrdered_plug S 0 _).mp
    (Sites.forward 0 (physicalFork S lo T) (Deletion.from_strict ho))).2.1
  have hP := exteriorBothIncrement_price D hN ht S hSide 0 x y (he.exterior_unique hn)
    (hl.exterior_unique hn) lo hi (fun _ => (1:ℝ)) zero_le_one (fun _ => by rw [abs_one])
  rw [E.external _ lo hi hzx hlh, E.external _ lo hi hzy hlh, one_mul] at hP
  exact hP.trans (sqrt_mul_le_add (sub_nonneg.mpr (E.mono _ hlh)) (sub_nonneg.mpr (E.mono _ hlh)))

end Cases

private theorem shared_departure {X : Type} (S : Spine X) (U : CompactTree X) (a : Level)
    (hn : (S.plug U).labels.Nodup) {x y : X} (hy : y ∈ U.labels) (hx : x ∈ S.labels)
    (hxU : x ∉ U.labels) :
    (S.plug U).sharedLevel y x = exteriorDeparture a S x := by
  induction S generalizing a with
  | hole => exact False.elim (Multiset.notMem_zero x hx)
  | fork p L S R ih =>
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup U hn hy
    have h₁ : ¬(y ∈ forestLabels L ∧ x ∈ forestLabels L) := fun h => hSide.1 h.1
    have h₂ : ¬(y ∈ forestLabels R ∧ x ∈ forestLabels R) := fun h => hSide.2.2 h.1
    have hn' := hn
    simp only [Spine.plug, CompactTree.labels, Spine.append_labels, forestLabels,
      Multiset.nodup_add] at hn'
    have hy' : y ∈ (S.plug U).labels := S.mem_plug U hy
    simp only [Spine.plug, sharedLevel, Rearranged.append_level, Rearranged.skip _ h₁,
      sharedLevelForest]
    simp only [Spine.labels, Multiset.mem_add] at hx
    split_ifs with h
    · have hxS : x ∈ S.labels := by
        have := h.2
        rw [Spine.plug_labels] at this
        exact (Multiset.mem_add.mp this).resolve_right hxU
      have hxL : x ∉ forestLabels L := fun hL =>
        Multiset.disjoint_left.mp hn'.2.2 hL (Multiset.mem_add.mpr (Or.inl h.2))
      have hxR : x ∉ forestLabels R := fun hR =>
        Multiset.disjoint_left.mp hn'.2.1.2.2 h.2 hR
      rw [ih p hn'.2.1.1 hxS, exteriorDeparture, ite_eq_right (by tauto)]
    · rw [Rearranged.skip _ h₂]
      have hxS : x ∉ (S.plug U).labels := fun hx' => h ⟨hy', hx'⟩
      have hxS' : x ∉ S.labels := fun hx' => hxS (by
        rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl hx'))
      rw [exteriorDeparture, ite_eq_left (by tauto)]

section Geometry
variable {O : Type} {k : ℕ} {R : MeanRoute} {p : Level} {A : CompactTree (Name (JointName 0))}
  {a b : Name (JointName 0)} {S : Spine (Name (JointName 0))}
  {T : Fin k → CompactTree (Name (JointName 0))} {m : ℕ} {r : Fin k}

private theorem inside_level (hf : Frame R.tree p A a b S T) (h : Inside T m r) (τ : Times) :
    τ (R.tree.sharedLevel (markLeft m) (markRight m)) =
      internalTime ((fun t => (T t).retimeClocks τ) r) m := by
  have hn : (S.plug (.fork p (indexedForest T))).labels.Nodup := hf.plug ▸ hf.names
  have hl := (h.level hn).1
  rw [hf.plug, hl]
  exact (h.clock τ).symm

private theorem outside_level (hf : Frame R.tree p A a b S T) {x : Name (JointName 0)}
    (h : OutsideOne S T m r x) (τ : Times) :
    τ (R.tree.sharedLevel (markLeft m) (markRight m)) =
      exteriorDeparture 0 (S.retimeClocks τ) x := by
  have hn : (S.plug (.fork p (indexedForest T))).labels.Nodup := hf.plug ▸ hf.names
  rw [exteriorDeparture_retime S τ 0 0 x h.exterior, hf.plug]
  congr 1
  have hxU : x ∉ (CompactTree.fork p (indexedForest T)).labels :=
    (activeChild_none T x).mp (h.inactive hn)
  rcases h.arms with ⟨hL, hY⟩ | ⟨hR, hY⟩
  · rw [hL, CompactTree.sharedLevel_comm]
    exact shared_departure S _ 0 hn ((mem_indexedForest_labels T _).mpr ⟨r, hY⟩) h.exterior hxU
  · rw [hR]
    exact shared_departure S _ 0 hn ((mem_indexedForest_labels T _).mpr ⟨r, hY⟩) h.exterior hxU

end Geometry

section Panel
variable {i j : ℕ}

private theorem atTime_apply (B : MeanPanel i j) (p : Level) (σ : Times) (q : ClockLevel) :
    B.atTime p σ q = if q = B.p then p else
      Function.update (Function.update σ 0 0) 1 1 q := by
  unfold MeanPanel.atTime rootPanelAt panelAt patchTimes
  have hpivot (q : ClockLevel) : q ∈ B.base.forkNodes ↔ q = B.p := by
    unfold MeanPanel.base
    rw [comb_forks]
    simp
  by_cases hq : q = B.p
  · subst q
    simp [hpivot]
  · have hf : q ∉ B.base.forkNodes := fun h => hq ((hpivot q).mp h)
    simp [hf, hq]

private theorem atTime_pivot (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ B.p = p := by
  rw [atTime_apply]
  simp

private theorem atTime_root (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ 0 = 0 := by
  have h0 : (0 : ClockLevel) ≠ B.p := by
    intro h
    have hpivot : B.p ∈ B.base.forkNodes := history_pivot
    rw [← h] at hpivot
    exact B.comb.root hpivot
  rw [atTime_apply, ite_eq_right h0]
  simp

private theorem atTime_update (B : MeanPanel i j) (p p' : Level) (σ : Times) :
    B.atTime p σ = Function.update (B.atTime p' σ) B.p p := by
  funext q
  by_cases hq : q = B.p
  · subst q
    simp [atTime_pivot]
  · rw [Function.update_of_ne hq, atTime_apply, atTime_apply]
    simp [hq]

private theorem atTime_free (B : MeanPanel i j) (p : Level) (σ : Times)
    {q : ClockLevel} (h0 : q ≠ 0) (h1 : q ≠ 1) (hp : q ≠ B.p) :
    B.atTime p σ q = σ q := by
  rw [atTime_apply, ite_eq_right hp, Function.update_of_ne h1, Function.update_of_ne h0]

private theorem free_facts (B : MeanPanel i j) {R : MeanRoute}
    (hR : R ∈ routes 0 B.slots B.base) {q : ClockLevel} (hq : q ∈ R.freeSlots) :
    q ≠ 0 ∧ q ≠ 1 ∧ q ≠ B.p := by
  have hU : Unused 0 B.base B.slots := B.comb.fresh
  have hd := freeSlots_disjoint hU hR hq
  have h1 : (1 : ClockLevel) ∉ R.freeSlots := B.comb.route_top hR
  refine ⟨fun h => hd (by rw [h]; exact Finset.mem_insert_self _ _),
    fun h => h1 (by rw [← h]; exact hq), ?_⟩
  intro h
  apply hd
  rw [h]
  have hpivot : B.p ∈ B.base.forkNodes := history_pivot
  exact Finset.mem_insert_of_mem hpivot

end Panel

private theorem valid_bound {P : Parameters} (X : Sample P) (hN : 2 ≤ X.D.N)
    (E : MeanEnergy X.D hN X.ht.1) {i j : ℕ} (B : MeanPanel i j) (stamp : MeanStamp X B)
    {R : MeanRoute} (hR : R ∈ B.list) {lo hi : Level} (hlh : lo ≤ hi) (σ : Times)
    (hv : B.valid R lo σ ∧ B.valid R hi σ) :
    |B.moment X R hi σ - B.moment X R lo σ| ≤
      (meanPotential X.D hN X.ht.1 (meanLevel R σ i) hi -
          meanPotential X.D hN X.ht.1 (meanLevel R σ i) lo) +
      (meanPotential X.D hN X.ht.1 (meanLevel R σ j) hi -
          meanPotential X.D hN X.ht.1 (meanLevel R σ j) lo) := by
  have hmem := List.mem_filter.mp hR
  have hRoute : R ∈ routes 0 B.slots B.base := hmem.1
  have hOff : OffPair R.tree B.p {i,j} := of_decide_eq_true hmem.2
  have hp : B.p ∈ B.base.forkNodes := history_pivot
  have h0 : B.atTime lo σ 0 = 0 := atTime_root B lo σ
  obtain ⟨S, k, T, hf⟩ := B.comb.frame hRoute (σ := B.atTime lo σ) (by rw [h0]; exact hv.1)
  have hlev (m : ℕ) (hm : m ∈ ({i,j} : Labels)) :
      meanLevel R σ m = B.atTime lo σ (R.tree.sharedLevel (markLeft m) (markRight m)) := by
    obtain ⟨q0, q1, qp⟩ := free_facts B hRoute (stamp.fresh R hR m hm)
    exact (atTime_free B lo σ q0 q1 qp).symm
  have hHi : B.atTime hi σ = Function.update (B.atTime lo σ) B.p hi := atTime_update B hi lo σ
  have hτp : B.atTime lo σ B.p = lo := atTime_pivot B lo σ
  have hNames : R.tree.labels = (active ({i,j} : Labels)).val := B.comb.route_labels hRoute
  have hG : SideTest X.D (S.retimeClocks (B.atTime lo σ)) (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  unfold MeanPanel.moment
  by_cases hUsed : ∃ r s, TwoUsed T markLeft markRight i j r s
  · obtain ⟨r, s, hrs⟩ := hUsed
    have eLo := frame_current_retime hf (B.atTime lo σ)
    rw [hτp] at eLo
    have eHi : R.tree.retimeClocks (B.atTime hi σ) = physicalFork
        (S.retimeClocks (B.atTime lo σ)) hi (fun m => (T m).retimeClocks (B.atTime lo σ)) := by
      rw [hHi]; exact hf.single_move hp _ hi
    have ho := eLo ▸ hv.1.2
    have ho' := eHi ▸ hv.2.2
    have hn : (physicalFork (S.retimeClocks (B.atTime lo σ)) lo
        (fun m => (T m).retimeClocks (B.atTime lo σ))).labels.Nodup := by
      rw [← eLo, CompactTree.retime_labels]; exact hf.names
    rw [eLo, eHi, hlev i (by simp), hlev j (by simp)]
    set τ := B.atTime lo σ
    rcases pair_slots_classify hNames hOff hf hrs with hb | ⟨x, he, hl⟩ | ⟨y, hl, he⟩ |
        ⟨x, y, he, hl⟩
    · rw [inside_level hf hb.left τ, inside_level hf hb.right τ]
      exact inside_bound X.D hN X.ht.1 E hlh ho ho' hn (hb.retime τ)
    · rw [outside_level hf he τ, inside_level hf hl τ]
      exact mixed_bound X.D hN X.ht.1 E hlh ho ho' hn hrs.diff (he.retime τ) (hl.retime τ)
    · rw [inside_level hf hl τ, outside_level hf he τ, Finset.pair_comm i j, add_comm]
      exact mixed_bound X.D hN X.ht.1 E hlh ho ho' hn hrs.diff.symm (he.retime τ) (hl.retime τ)
    · rw [outside_level hf he τ, outside_level hf hl τ]
      exact exterior_bound X.D hN X.ht.1 E hlh ho ho' hn hrs.diff (he.retime τ) (hl.retime τ)
  · have hA : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ R.tree.labels ∧ markRight m ∈ R.tree.labels := by
      intro m hm
      rw [hNames]
      exact ⟨Finset.mem_val.mpr ((active_mark _ _ false).mpr hm),
        Finset.mem_val.mpr ((active_mark _ _ true).mpr hm)⟩
    have hz := productMovement_inactive X.D X.ht.1 hf.names hf hp (by rw [hτp]; exact hlh)
      hv.1.2 (hHi ▸ hv.2.2) hG hA hOff hUsed
    rw [hHi, hz, abs_zero]
    exact add_nonneg (sub_nonneg.mpr (E.mono _ hlh)) (sub_nonneg.mpr (E.mono _ hlh))

public theorem MeanPhysical : SKSharp.Low.MeanPhysicalStatement := by
  intro P X hN E i j hij B stamp R hR z σ hzi
  have htot : meanTotal X hN i j R σ (meanHi z) - meanTotal X hN i j R σ (meanLo z) =
      (meanPotential X.D hN X.ht.1 (meanLevel R σ i) (meanHi z) -
          meanPotential X.D hN X.ht.1 (meanLevel R σ i) (meanLo z)) +
      (meanPotential X.D hN X.ht.1 (meanLevel R σ j) (meanHi z) -
          meanPotential X.D hN X.ht.1 (meanLevel R σ j) (meanLo z)) := by
    unfold meanTotal; ring
  rw [htot]
  unfold MeanPanel.motion
  split_ifs with hv
  · exact valid_bound X hN E B stamp hR hzi σ hv
  · rw [abs_zero]
    exact add_nonneg (sub_nonneg.mpr (E.mono _ hzi)) (sub_nonneg.mpr (E.mono _ hzi))

end SKSharp.Lower.Proofs
