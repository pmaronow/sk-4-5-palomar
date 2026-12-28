module
public import SX.Short.Statements.OrderedDelay
import HeatFarCover
import EnergyTrimNamed
import SpineWarp
import ShortMixedAnchorRetime
import ShortMixedSlotStamp
import PathUnrelated

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.Placement Heat.Sites Heat.Spine Heat.MarkedNames
open SKSharp.Path Thermal
open scoped Classical Topology

noncomputable section

private theorem pruningAllowsOpen {Z : Type*} [TopologicalSpace Z] {τ : Z → Times}
    (hτ : ∀ u, Continuous (fun z => τ z u)) (e : Draw) :
    IsOpen {z | e.Allows (τ z)} := by
  cases e with
  | stay => simp [Draw.Allows]
  | join => simp [Draw.Allows]
  | birth u l r =>
    cases r with
    | none =>
      have he : {z | (Draw.birth u l none).Allows (τ z)} = {z | τ z l < τ z u} := by
        ext z
        exact and_iff_left (τ z u).property.2
      rw [he]
      exact isOpen_lt (hτ l) (hτ u)
    | some r =>
      change IsOpen ({z | τ z l < τ z u} ∩ {z | τ z u < τ z r})
      exact (isOpen_lt (hτ l) (hτ u)).inter (isOpen_lt (hτ u) (hτ r))

private theorem pruningDrawsOpen {Z : Type*} [TopologicalSpace Z] {τ : Z → Times}
    (hτ : ∀ u, Continuous (fun z => τ z u)) (draws : List Draw) :
    IsOpen {z | ∀ e ∈ draws, e.Allows (τ z)} := by
  induction draws with
  | nil => simp
  | cons e es ih =>
    rw [show {z | ∀ d ∈ e :: es, d.Allows (τ z)} =
      {z | e.Allows (τ z)} ∩ {z | ∀ d ∈ es, d.Allows (τ z)} by
        ext z
        exact List.forall_mem_cons]
    exact (pruningAllowsOpen hτ e).inter ih

section Chart

variable {a : ℕ} (c : ShortOrderedChart a)

private theorem pruningSet_zero (q p : Level) (σ : Times) : c.set q p σ 0 = 0 := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne, zero_ne_one]

private theorem pruningSet_one (q p : Level) (σ : Times) : c.set q p σ 1 = 1 := by
  simp [ShortOrderedChart.set, (c.hp.trans c.ht).ne', c.ht.ne']

private theorem pruningSet_earlier (q p : Level) (σ : Times) : c.set q p σ c.q = q := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem pruningSet_current (q p : Level) (σ : Times) : c.set q p σ c.p = p := by
  simp [ShortOrderedChart.set]

private theorem pruningSet_continuous {Z : Type*} [TopologicalSpace Z] (σ : Times)
    {q p : Z → Level} (hq : Continuous q) (hp : Continuous p) (u : Level) :
    Continuous (fun z => c.set (q z) (p z) σ u) := by
  by_cases h₁ : u = c.p
  · simpa only [h₁, pruningSet_current] using hp
  by_cases h₂ : u = c.q
  · simpa only [h₂, pruningSet_earlier] using hq
  simp only [ShortOrderedChart.set, Function.update_of_ne h₁, Function.update_of_ne h₂]
  exact continuous_const

private theorem pruningBase_forks (q p : Level) :
    (jointTree (![q], p)).forkNodes = {q, p} := by
  ext u
  simp [jointTree, comb_forks, jointPast]

private theorem pruningBase_retime (q p : Level) (τ : Times) :
    (jointTree (![q], p)).retimeClocks τ = jointTree (![τ q], τ p) := by
  rfl

private theorem pruningBase_strict {q p : Level} (hq : 0 < q) (hp : q < p) :
    StrictAt 0 (jointTree (![q], p)) := by
  rw [jointTree, comb_order]
  simpa [jointPast, List.ofFn_succ, hq, hp] using hq.trans hp

variable {c} {R : ShortOrderedRoute}

private theorem pruningFree_fixed (hR : R ∈ c.panels) (q p : Level) (σ : Times)
    {u : Level} (hu : u ∈ R.freeSlots) : c.set q p σ u = σ u := by
  have hf := freeSlots_disjoint c.panel.fresh hR hu
  change u ∉ insert 0 (jointTree (![c.q], c.p)).forkNodes at hf
  rw [pruningBase_forks] at hf
  have h0 : u ≠ 0 := fun h => hf (h.symm ▸ Finset.mem_insert_self _ _)
  have h1 : u ≠ 1 := fun h => c.panel.route_top hR (h ▸ hu)
  have hq : u ≠ c.q := fun h => hf (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hp : u ≠ c.p := fun h => hf (h.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [ShortOrderedChart.set, Function.update_of_ne hp, Function.update_of_ne hq,
    Function.update_of_ne h1, Function.update_of_ne h0]

private theorem pruningFork_cases (hR : R ∈ c.panels) {u : Level} (hu : u ∈ R.tree.forkNodes) :
    u ∈ R.freeSlots ∨ u = c.q ∨ u = c.p := by
  simpa only [pruningBase_forks, Finset.mem_insert, Finset.mem_singleton] using
    (route_has_slot hR u).mp hu

private theorem pruningUpperNeighborhood (slots : List Level) (σ : Times) (p : Level) :
    ∀ᶠ v in 𝓝 p, ∀ u ∈ slots, p < σ u → v < σ u := by
  induction slots with
  | nil => simp
  | cons u us ih =>
    have hu : ∀ᶠ v in 𝓝 p, p < σ u → v < σ u := by
      by_cases h : p < σ u
      · have he : ∀ᶠ v in 𝓝 p, v < σ u := Iio_mem_nhds h
        exact he.mono (fun _ hv _ => hv)
      · exact .of_forall (fun _ hv => (h hv).elim)
    simpa only [List.forall_mem_cons] using hu.and ih

private theorem pruningStrictLift (hR : R ∈ c.panels) (σ : Times) {q p : Level}
    (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1) (hlegal : c.legal R q p σ) :
    ∃ (V : CompactTree (Name (JointName 1))) (φ : Times), V.orderedForks ∧ Monotone φ ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧
      V.retimeClocks φ = R.tree.retimeClocks (c.set q p σ) := by
  let τ (v : Level) := c.set q v σ
  have hopen : IsOpen {v | c.legal R q v σ} :=
    pruningDrawsOpen (τ := τ) (pruningSet_continuous c σ continuous_const continuous_id) R.draws
  have hnearLegal : ∀ᶠ v in 𝓝 p, c.legal R q v σ := hopen.mem_nhds hlegal
  have hnearTop : ∀ᶠ v in 𝓝 p, v < 1 := Iio_mem_nhds hp
  have hnear := (hnearLegal.and hnearTop).and (pruningUpperNeighborhood R.freeSlots σ p)
  have hmax : ¬ IsMax p := fun h => hp.not_ge (h hp.le)
  obtain ⟨v, ⟨⟨hvlegal, hvtop⟩, hvfree⟩, hpv⟩ := nonempty_nhds_inter_Ioi hnear hmax
  let φ (x : Level) := if x ≤ v then min x p else x
  have hφle (x : Level) : φ x ≤ x := by
    dsimp [φ]
    split
    · exact min_le_left _ _
    · exact le_rfl
  have hmono : Monotone φ := by
    intro x y hxy
    by_cases hy : y ≤ v
    · simpa only [φ, ite_eq_left hy, ite_eq_left (hxy.trans hy)] using min_le_min_right p hxy
    · simpa only [φ, ite_eq_right hy] using (hφle x).trans hxy
  have hfix (x : Level) (hx : x ≤ p) : φ x = x := by
    simp only [φ, ite_eq_left (hx.trans hpv.le), min_eq_left hx]
  have htop : φ 1 = 1 := ite_eq_right hvtop.not_ge
  have hvp : φ v = p :=
    (ite_eq_left (show v ≤ v from le_rfl)).trans (min_eq_right (show p ≤ v from hpv.le))
  have horig : StrictAt ((τ v) 0) ((jointTree (![c.q], c.p)).retimeClocks (τ v)) := by
    rw [pruningBase_retime, show τ v 0 = 0 from pruningSet_zero c q v σ,
      show τ v c.q = q from pruningSet_earlier c q v σ,
      show τ v c.p = v from pruningSet_current c q v σ]
    exact pruningBase_strict hq (hqp.trans_lt hpv)
  have hstrict := ((order_route (τ v) hR).mpr ⟨horig, hvlegal⟩).2
  refine ⟨R.tree.retimeClocks (τ v), φ, hstrict, hmono,
    hfix 0 p.property.1, htop, ?_⟩
  rw [CompactTree.retime_comp]
  apply CompactTree.retime_congr_forkNodes
  intro u hu
  change φ (c.set q v σ u) = c.set q p σ u
  rcases pruningFork_cases hR hu with h | rfl | rfl
  · rw [pruningFree_fixed hR q v σ h, pruningFree_fixed hR q p σ h]
    rcases le_or_gt (σ u) p with hle | hgt
    · exact hfix _ hle
    · exact ite_eq_right (hvfree u h hgt).not_ge
  · rw [pruningSet_earlier, pruningSet_earlier, hfix _ hqp]
  · rw [pruningSet_current, pruningSet_current, hvp]

end Chart

private theorem pruningLength_retime {X : Type} (g : Times) (P : CompactForest X) :
    (P.retimeClocks g).length = P.length := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T P _ ih => simp [CompactForest.retimeClocks, CompactForest.length, ih]

mutual
  private theorem pruningReduced_retime {X : Type} (g : Times) (T : CompactTree X)
      (h : T.Reduced) : (T.retimeClocks g).Reduced := by
    cases T with
    | leaf => exact h
    | fork q P =>
      exact ⟨(pruningLength_retime g P).symm ▸ h.1, pruningReducedForest_retime g P h.2⟩
  termination_by structural T

  private theorem pruningReducedForest_retime {X : Type} (g : Times) (P : CompactForest X)
      (h : ReducedForest P) : ReducedForest (P.retimeClocks g) := by
    cases P with
    | nil => trivial
    | cons T P =>
      exact ⟨pruningReduced_retime g T h.1, pruningReducedForest_retime g P h.2⟩
  termination_by structural P
end

private theorem pruningForward {X : Type} {V T : CompactTree X} {φ : Times}
    (hV : V.orderedForks) (hmono : Monotone φ) (hzero : φ 0 = 0)
    (he : V.retimeClocks φ = T) : T.forward 0 := by
  have h := V.forward_retime φ hmono 0 (Sites.forward 0 V (Deletion.from_strict hV))
  rwa [hzero, he] at h

private theorem pruningEndpointIntegral {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    (T : CompactTree X) (hT : T.forward 0) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ) :
    namedTrialEndpoint D hρ M F T =
      ∫ z, ∫ v, F (readNames M (shapeOf T).1 v)
        ∂kernel (trialCompleted D hρ) D.profile.val 0 (shapeOf T).1 (shapeOf T).2 z
        ∂anisotropicObservationInitialLaw (trialCompleted D hρ) D.profile.val D.s := by
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf T).1
  let _ := kernel_markov (trialCompleted D hρ) D.profile.val 0 (shapeOf T).1 (shapeOf T).2
  unfold namedTrialEndpoint endpointValue
  dsimp only
  rw [clip_eq _ _ _ hT, mapClocks_id, spinLaw, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.const_apply]

private theorem pruningEndpointTrim {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    (T U : CompactTree X) (hT : T.forward 0) (hU : U.forward 0) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ)
    (htrim : T.trimKeep (fun x => x ∈ M) = some U)
    (hMT : ∀ x ∈ M, T.labels.count x = 1) (hMU : ∀ x ∈ M, U.labels.count x = 1) :
    namedTrialEndpoint D hρ M F T = namedTrialEndpoint D hρ M F U := by
  rw [pruningEndpointIntegral D hρ T hT, pruningEndpointIntegral D hρ U hU]
  have hlabels (A : CompactTree X) : shapeLabels (shapeOf A).1 = A.labels := by
    rw [← labels_realize (shapeOf A).1 (shapeOf A).2, CompactShape.realize_shapeOf]
  exact integral_congr_ae (.of_forall fun z =>
    kernel_named_trim _ _ 0 T U hT M F htrim
      (fun x hx => by rw [hlabels]; exact hMT x hx)
      (fun x hx => by rw [hlabels]; exact hMU x hx) z)

private theorem pruningFarReadout {X : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {T V : CompactTree X} {φ : Times} (hV : V.orderedForks) (hmono : Monotone φ)
    (hzero : φ 0 = 0) (hone : φ 1 = 1) (he : V.retimeClocks φ = T)
    (hn : T.labels.Nodup) (M : Finset X) {x₀ x₁ y₀ y₁ : X}
    (hM : M.val = y₀ ::ₘ y₁ ::ₘ x₀ ::ₘ x₁ ::ₘ 0) (hm : ∀ x ∈ M, x ∈ T.labels)
    (hx : ¬T.shareLeaf x₀ x₁) (hy : ¬T.shareLeaf y₀ y₁)
    (hd : T.sharedLevel x₀ x₁ ≠ T.sharedLevel y₀ y₁) (w : ℝ) :
    let t := T.sharedLevel x₀ x₁
    let q := T.sharedLevel y₀ y₁
    ∃ u : Option Level, (∀ p ∈ u, p ∈ T.forkNodes) ∧
      namedTrialEndpoint D hρ M (productPairPayoff D t q w 2 2 x₀ x₁ y₀ y₁ M) T =
        ∫ ω, projectedLocal D t w 2 u ω * splitWeight D q ω ∂law D := by
  have mem (x : X) : x ∈ M ↔ x = y₀ ∨ x = y₁ ∨ x = x₀ ∨ x = x₁ := by
    change x ∈ M.val ↔ _
    simp [hM]
  have hx₀ : x₀ ∈ M := (mem _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hx₁ : x₁ ∈ M := (mem _).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hy₀ : y₀ ∈ M := (mem _).2 (Or.inl rfl)
  have hy₁ : y₁ ∈ M := (mem _).2 (Or.inr (Or.inl rfl))
  have hlabels : V.labels = T.labels :=
    (retime_labels φ V).symm.trans (congrArg CompactTree.labels he)
  have hVn : V.labels.Nodup := hlabels.symm ▸ hn
  have hVm (x) (hx : x ∈ M) : x ∈ V.labels := hlabels.symm ▸ hm x hx
  obtain ⟨B, hB, hBl, _, hBr, hBn⟩ := trim_selected hV hVn M ⟨x₀, hx₀⟩ hVm
  let U := B.retimeClocks φ
  have htrim : T.trimKeep (fun x => x ∈ M) = some U := by
    rw [← he, retime_trim, hB, Option.map_some]
  have hTl := pruningForward hV hmono hzero he
  have hUl := T.trimKeep_forward (fun x => x ∈ M) 0 hTl htrim
  have hUred : U.Reduced := pruningReduced_retime φ B hBr
  have hUlabs : U.labels = M.val := (retime_labels φ B).trans hBl
  have hUn : U.labels.Nodup := hUlabs.symm ▸ M.nodup
  have hMU (x) (hx : x ∈ M) : U.labels.count x = 1 :=
    count_eq_one_of_mem hUn (hUlabs.symm ▸ hx)
  have hgeom {x y : X} (hx : x ∈ M) (hy : y ∈ M) :
      (T.shareLeaf x y ↔ U.shareLeaf x y) ∧ T.sharedLevel x y = U.sharedLevel x y := by
    have h := V.trim_pair_geometry (fun z => z ∈ M) B hV hx hy
      (count_eq_one_of_mem hVn (hVm x hx)) (count_eq_one_of_mem hVn (hVm y hy)) hB
    rw [← he, show U = B.retimeClocks φ from rfl, retime_shareLeaf, retime_shareLeaf,
      retime_sharedLevel _ hone, retime_sharedLevel _ hone]
    exact ⟨h.1, congrArg φ h.2⟩
  have hxgeom := hgeom hx₀ hx₁
  have hygeom := hgeom hy₀ hy₁
  have hne : U.sharedLevel x₀ x₁ ≠ U.sharedLevel y₀ y₁ := by
    rwa [← hxgeom.2, ← hygeom.2]
  obtain ⟨u, hus, hu⟩ :=
    farPair_readout D hN hρ U hUred hUl hUn (hUlabs.trans hM)
      (mt hxgeom.1.mpr hx) (mt hygeom.1.mpr hy) hne w 2 2 M hx₀ hx₁ hy₀ hy₁ hMU
  have hsub : U.forkNodes ⊆ T.forkNodes := by
    rw [← he, show U = B.retimeClocks φ from rfl, fork_image, fork_image]
    exact Finset.image_subset_image hBn
  refine ⟨u, fun p hp => hsub (hus p hp), ?_⟩
  rw [pruningEndpointTrim D hρ T U hTl hUl M _ htrim
    (fun x hx => count_eq_one_of_mem hn (hm x hx)) hMU, hxgeom.2, hygeom.2]
  exact hu

private abbrev PruningName := Name (JointName 1)

private abbrev pruningSplit (T : CompactTree PruningName) (i : ℕ) : Level :=
  T.sharedLevel (mark i false) (mark i true)

private abbrev pruningPayoff (D : Trial) (p q : Level) (w : ℝ) (i j : ℕ)
    (M : Finset PruningName) :=
  productPairPayoff D p q w 2 2 (mark i false) (mark i true) (mark j false) (mark j true) M

private def pruningNames (i j : ℕ) (hij : i ≠ j) : Finset PruningName :=
  ⟨mark j false ::ₘ mark j true ::ₘ mark i false ::ₘ mark i true ::ₘ 0, by
    simp [mark, hij.symm]⟩

section Sections

variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
variable (c : ShortOrderedChart a) (R : ShortOrderedRoute) (i j : ℕ) (b : Bool) (σ : Times)

private theorem pruningEnd_continuous (b : Bool) :
    Continuous (shortOrderedEnd b : ShortOrderedZ → Level) := by
  cases b
  · exact continuous_snd
  · exact continuous_fst

private theorem pruningEnds (k : ℕ) (hg : d.Good k) :
    ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0 : Level) 1 ∧ z.1 ∈ Ioo (0 : Level) 1 ∧
      z.2 < z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ d.H := by
  have hi (e : Bool) : ∀ᵐ z ∂d.χ, shortOrderedEnd e z ∈ Ioo (0 : Level) 1 :=
    ae_of_ae_map (pruningEnd_continuous e).measurable.aemeasurable
      ((hg.geom.carrier.mono fun _ h => h.1.1).filter_mono (ae_mono (hg.geom.dom e)))
  have hord := d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)
  filter_upwards [hi false, hi true, hord] with z hq hp hz
  exact ⟨hq, hp, hz.1, hz.2.2.2.1⟩

private theorem pruningEnd_between (e : Bool) {z : ShortOrderedZ} (hz : z.2 ≤ z.1) :
    shortOrderedEnd e z ∈ Icc z.2 z.1 := by
  cases e
  · exact ⟨le_rfl, hz⟩
  · exact ⟨hz, le_rfl⟩

private theorem pruningSquare_endpoint (z : ShortOrderedZ) (w : ℝ) (hw : w ≠ 0)
    (M : Finset PruningName) (hMi : ∀ e, mark i e ∈ M) (hMj : ∀ e, mark j e ∈ M)
    (hi : ¬R.tree.shareLeaf (mark i false) (mark i true))
    (hj : ¬R.tree.shareLeaf (mark j false) (mark j true))
    (hl : c.legal R z.2 (shortOrderedEnd b z) σ)
    (hO : (R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)).forward 0) :
    let U := R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)
    d.mixedSquare c R i j b σ z = w^2 * namedTrialEndpoint d.D d.f.ht.1 M
      (pruningPayoff d.D (pruningSplit U i) (pruningSplit U j) w i j M) U := by
  let U := R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)
  have hUi : ¬U.shareLeaf (mark i false) (mark i true) := by
    simpa only [U, retime_shareLeaf] using hi
  have hUj : ¬U.shareLeaf (mark j false) (mark j true) := by
    simpa only [U, retime_shareLeaf] using hj
  simp only [ShortOrderedData.mixedSquare, ite_eq_left hl]
  change U.namedEval _ _ _ (fun v =>
    (markedFluctuation d.D i U v)^2 * (markedFluctuation d.D j U v)^2) =
    w^2 * namedTrialEndpoint d.D d.f.ht.1 M
      (pruningPayoff d.D (pruningSplit U i) (pruningSplit U j) w i j M) U
  unfold CompactTree.namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [clip_eq _ _ _ hO, mapClocks_id, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [pruningPayoff, productPairPayoff, localPower, markedFluctuation, ite_eq_right hUi,
    ite_eq_right hUj, atPair, read_mem _ (hMi false), read_mem _ (hMi true),
    read_mem _ (hMj false), read_mem _ (hMj true), readNames, pruningSplit, sq_abs, div_one, div_pow]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hw)]

private theorem pruningSquare_bound (z : ShortOrderedZ) :
    ‖d.mixedSquare c R i j b σ z‖ ≤ 16 := by
  simp only [ShortOrderedData.mixedSquare]
  split_ifs
  · let U := R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)
    let μ := spinLaw (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s
      (shapeOf U).1 (shapeOf U).2
    let _ : IsProbabilityMeasure μ := spinLaw_probability _ _ _ _ _
    let f (v : Outcome (Configuration d.D.N) (shapeOf U).1) :=
      (markedFluctuation d.D i U (readName (shapeOf U).1 v))^2 *
        (markedFluctuation d.D j U (readName (shapeOf U).1 v))^2
    change ‖∫ v, f v ∂μ‖ ≤ 16
    have hf : ∀ᵐ v ∂μ, ‖f v‖ ≤ 16 := .of_forall fun v => by
      let p := markedFluctuation d.D i U (readName (shapeOf U).1 v)
      let q := markedFluctuation d.D j U (readName (shapeOf U).1 v)
      have hpow (k : ℕ) : (markedFluctuation d.D k U (readName (shapeOf U).1 v))^2 ≤ 2^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (markedFluctuation_abs_le_two d.D U k _) 2
      change ‖p^2 * q^2‖ ≤ 16
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg p) (sq_nonneg q))]
      exact (mul_le_mul (hpow i) (hpow j) (sq_nonneg q) (by norm_num)).trans (by norm_num)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hf
  · norm_num

private def pruningSectionValue (M : Finset PruningName) (z : ShortOrderedZ) : ℝ :=
  let τ := c.set z.2 (shortOrderedEnd b z) σ
  if c.legal R z.2 (shortOrderedEnd b z) σ then
    namedTrialEndpoint d.D d.f.ht.1 M
      (pruningPayoff d.D (τ (pruningSplit R.tree i)) (τ (pruningSplit R.tree j)) 1 i j M)
      (R.tree.retimeClocks τ)
  else 0

end Sections

private theorem pruningRetimedClocks_continuous {X Z : Type} [TopologicalSpace Z]
    (t : CompactShape X) (q : clocks t) (τ : Z → Times)
    (hτ : ∀ u, Continuous (fun z => τ z u)) :
    Continuous (fun z => mapClocks (τ z) t q) :=
  continuous_iff_continuousAt.mpr fun z =>
    (clockTendsto_iff t _ (mapClocks (τ z) t q)).mp
      (treeClockTendsto_retime t q (fun u => (hτ u).continuousAt))

private theorem pruningPayoff_measurable {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (D : Trial) (hρ : 0 < D.ρ) (T : CompactTree PruningName) (i j : ℕ)
    (M : Finset PruningName) (τ : Z → Times) (hτ : ∀ u, Continuous (fun z => τ z u)) :
    Measurable (fun z => namedTrialEndpoint D hρ M
      (pruningPayoff D (τ z (pruningSplit T i)) (τ z (pruningSplit T j)) 1 i j M)
      (T.retimeClocks (τ z))) := by
  let F (z : Z) := pruningPayoff D (τ z (pruningSplit T i)) (τ z (pruningSplit T j)) 1 i j M
  have hF (w : Assignment (Configuration D.N) M) : Continuous (fun z => F z w) := by
    let wi : PairSpin D := (readAssignment w (mark i false), readAssignment w (mark i true))
    let wj : PairSpin D := (readAssignment w (mark j false), readAssignment w (mark j true))
    exact ((localPower_continuous D 1 2 wi).comp (hτ (pruningSplit T i))).mul
      ((localPower_continuous D 1 2 wj).comp (hτ (pruningSplit T j)))
  let t := (shapeOf T).1
  let q (z : Z) : clocks t := mapClocks (τ z) t (shapeOf T).2
  have hc : Continuous q := pruningRetimedClocks_continuous t (shapeOf T).2 τ hτ
  have h := namedTrialEndpoint_continuous D hρ M t q hc F hF
  have he (z : Z) : CompactShape.realize t (q z) = T.retimeClocks (τ z) := by
    change CompactShape.realize (shapeOf T).1 (mapClocks (τ z) (shapeOf T).1 (shapeOf T).2) = _
    rw [realize_mapClocks_retime, CompactShape.realize_shapeOf]
  simpa only [he] using h.measurable

section Sections

variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
variable (c : ShortOrderedChart a) (R : ShortOrderedRoute) (i j : ℕ) (b : Bool) (σ : Times)

private theorem pruningSectionValue_measurable (M : Finset PruningName) :
    Measurable (pruningSectionValue d c R i j b σ M) := by
  let τ (z : ShortOrderedZ) := c.set z.2 (shortOrderedEnd b z) σ
  have hτ (u : Level) : Continuous (fun z => τ z u) :=
    pruningSet_continuous c σ continuous_snd (pruningEnd_continuous b) u
  have hm := pruningPayoff_measurable d.D d.f.ht.1 R.tree i j M τ hτ
  have hL : IsOpen {z | c.legal R z.2 (shortOrderedEnd b z) σ} :=
    pruningDrawsOpen (τ := τ) hτ R.draws
  exact Measurable.ite hL.measurableSet hm measurable_const

private theorem pruningSectionValue_ae (k : ℕ) (hg : d.Good k) (hR : R ∈ c.panels)
    (hi : ¬R.tree.shareLeaf (mark i false) (mark i true))
    (hj : ¬R.tree.shareLeaf (mark j false) (mark j true))
    (M : Finset PruningName) (hMi : ∀ e, mark i e ∈ M) (hMj : ∀ e, mark j e ∈ M) :
    pruningSectionValue d c R i j b σ M =ᵐ[d.χ] d.mixedSquare c R i j b σ := by
  refine (pruningEnds d k hg).mono (fun z ⟨hq, hp, hz, _⟩ => ?_)
  by_cases hlegal : c.legal R z.2 (shortOrderedEnd b z) σ
  · have hbetween := pruningEnd_between b hz.le
    obtain ⟨V, φ, hV, hφ, h₀, _, he⟩ := pruningStrictLift hR σ hq.1 hbetween.1
      (hbetween.2.trans_lt hp.2) hlegal
    have hO := pruningForward hV hφ h₀ he
    have hs := pruningSquare_endpoint d c R i j b σ z 1 one_ne_zero
      M hMi hMj hi hj hlegal hO
    simp only [pruningSectionValue, ite_eq_left hlegal]
    simpa only [pruningSplit, one_pow, one_mul, retime_sharedLevel _ (pruningSet_one c _ _ _)]
      using hs.symm
  · simp only [pruningSectionValue, ShortOrderedData.mixedSquare, ite_eq_right hlegal]

private theorem pruningSection_integrable (k : ℕ) (hg : d.Good k) (hR : R ∈ c.panels)
    (hi : ¬R.tree.shareLeaf (mark i false) (mark i true))
    (hj : ¬R.tree.shareLeaf (mark j false) (mark j true))
    (M : Finset PruningName) (hMi : ∀ e, mark i e ∈ M) (hMj : ∀ e, mark j e ∈ M) :
    Integrable (d.mixedSquare c R i j b σ) d.χ := by
  let _ : IsFiniteMeasure d.χ := hg.geom.finite
  have hm := pruningSectionValue_measurable d c R i j b σ M
  have he := pruningSectionValue_ae d c R i j b σ k hg hR hi hj M hMi hMj
  exact (integrable_const (16 : ℝ)).mono' (hm.aestronglyMeasurable.congr he)
    (.of_forall (pruningSquare_bound d c R i j b σ))

end Sections

private theorem pruningWidth_pos {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    0 < d.x.W := by
  exact mul_pos (radius_pos d.D.positiveSize) (Real.rpow_pos_of_pos (zero_lt_one.trans_le d.x.one) _)

private theorem pruningSpan_le {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    d.H ≤ Real.sqrt d.x.r := by
  let r := d.x.r
  have hr : 0 < r := radius_pos d.D.positiveSize
  have hrn : r = radius n := congrArg radius d.x.time.1
  have hcap : d.x.A ≤ r ^ (-(7/20 : ℝ)) := by rw [hrn]; exact d.x.cap
  calc
    d.H = r * d.x.A ^ (1/250 : ℝ) := rfl
    _ ≤ r * (r ^ (-(7/20 : ℝ))) ^ (1/250 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_lt_one.trans_le d.x.one).le hcap (by norm_num)) hr.le
    _ = r ^ (1 + (-(7/20 : ℝ)) * (1/250 : ℝ)) := by
      rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_mul hr.le]
    _ ≤ Real.sqrt r := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le d.D.positiveSize) (by norm_num)

private theorem pruningMappedFork {a : ℕ} {c : ShortOrderedChart a} {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (σ : Times) (q p : Level) {u : Level}
    (hu : u ∈ (R.tree.retimeClocks (c.set q p σ)).forkNodes) :
    (∃ v ∈ R.freeSlots, u = σ v) ∨ u = q ∨ u = p := by
  rw [fork_image] at hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  rcases pruningFork_cases hR hv with h | rfl | rfl
  · exact Or.inl ⟨v, h, pruningFree_fixed hR q p σ h⟩
  · exact Or.inr (Or.inl (pruningSet_earlier c q p σ))
  · exact Or.inr (Or.inr (pruningSet_current c q p σ))

private theorem pruningProjection {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    {c : ShortOrderedChart a} {R : ShortOrderedRoute} (hR : R ∈ c.panels) (σ : Times)
    (b e : Bool) (z : ShortOrderedZ) (hz : z.2 ≤ z.1)
    (hspan : (z.1 : ℝ) - (z.2 : ℝ) ≤ d.H) (u : Option Level)
    (hu : ∀ p ∈ u, p ∈ (R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)).forkNodes) :
    let t := shortOrderedEnd e z
    ∃ r ∈ (0 :: R.freeSlots),
      Moving.Projected (law d.D) (oneLeaf d.D t d.x.W 2)
        (history d.D ((t : ℝ) - Real.sqrt d.x.r)) (history d.D ((t : ℝ) + Real.sqrt d.x.r))
        (past d.D (σ r)) (projectedLocal d.D t d.x.W 2 u) := by
  intro t
  cases u with
  | none => exact ⟨0, List.mem_cons_self .., Or.inl .rfl⟩
  | some p =>
    rcases pruningMappedFork hR σ z.2 (shortOrderedEnd b z) (hu p (Option.mem_some_self p)) with
      ⟨r, hr, rfl⟩ | hp
    · exact ⟨r, List.mem_cons_of_mem 0 hr, Or.inr (Or.inl .rfl)⟩
    have hmem : p ∈ Icc z.2 z.1 := by
      rcases hp with rfl | rfl
      · exact ⟨le_rfl, hz⟩
      · exact pruningEnd_between b hz
    have ht : t ∈ Icc z.2 z.1 := pruningEnd_between e hz
    have h := hspan.trans (pruningSpan_le d)
    have hlo : (t : ℝ) - Real.sqrt d.x.r ≤ (p : ℝ) := by
      linarith only [h, show (t : ℝ) ≤ (z.1 : ℝ) from ht.2,
        show (z.2 : ℝ) ≤ (p : ℝ) from hmem.1]
    have hhi : (p : ℝ) ≤ (t : ℝ) + Real.sqrt d.x.r := by
      linarith only [h, show (z.2 : ℝ) ≤ (t : ℝ) from ht.1,
        show (p : ℝ) ≤ (z.1 : ℝ) from hmem.2]
    exact ⟨0, List.mem_cons_self .., Or.inr (Or.inr ⟨past d.D p,
      pastMono d.D ((level_mono hlo).trans_eq (level_self p)),
      pastMono d.D ((level_self p).symm.trans_le (level_mono hhi)), .rfl⟩)⟩

private theorem pruningAvoidEnd {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hg : d.Good k) (b : Bool) (q : Level) :
    ∀ᵐ z ∂d.χ, shortOrderedEnd b z ≠ q := by
  have hatom : ∀ p, d.ν {p} = 0 :=
    actualFree_atomless d.x.geometry.2.1 d.x.geometry.2.2.1
  exact ae_of_ae_map (pruningEnd_continuous b).measurable.aemeasurable
    ((ae_time_ne hatom q).filter_mono (ae_mono ((hg.geom.dom b).trans hg.geom.νdom)))

private theorem pruningAllSlots {ν : Measure Level} {P : Times → Prop}
    (us : List Level) (σ : Times) (h : ∀ τ, P τ) : SlotsAE ν P us σ :=
  SlotsAE.if_invariant us σ P (h σ) (fun u _ τ q _ => h (Function.update τ u q))

set_option maxHeartbeats 800000 in
private theorem pruningPoint {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (hN : 2 ≤ d.D.N)
    {c : ShortOrderedChart a} {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {i j : ℕ} (hi : i ∈ Finset.range a) (hj : j ∈ Finset.range a)
    (hLive : shortOrderedLive R (Finset.range a))
    (hiLocal : ShortOrderedData.localSlot R i) (hjFree : pruningSplit R.tree j ∈ R.freeSlots)
    {M : Finset PruningName}
    (hM : M.val = mark j false ::ₘ mark j true ::ₘ mark i false ::ₘ mark i true ::ₘ 0)
    (hMi : ∀ e, mark i e ∈ M) (hMj : ∀ e, mark j e ∈ M)
    (b : Bool) (σ : Times) (z : ShortOrderedZ)
    (hq : 0 < z.2) (hp : z.1 < 1) (hz : z.2 ≤ z.1)
    (hspan : (z.1 : ℝ) - (z.2 : ℝ) ≤ d.H)
    (hyq : z.2 ≠ σ (pruningSplit R.tree j))
    (hyp : z.1 ≠ σ (pruningSplit R.tree j)) :
    let y := σ (pruningSplit R.tree j)
    d.mixedSquare c R i j b σ z = 0 ∨
      ∃ e : Bool, ∃ t ∈ (0 :: R.freeSlots), ∃ f : Point d.D → ℝ,
        Moving.Projected (law d.D) (oneLeaf d.D (shortOrderedEnd e z) d.x.W 2)
          (history d.D ((shortOrderedEnd e z : ℝ) - Real.sqrt d.x.r))
          (history d.D ((shortOrderedEnd e z : ℝ) + Real.sqrt d.x.r)) (past d.D (σ t)) f ∧
        Integrable (fun ω => f ω * splitWeight d.D y ω) (law d.D) ∧
        d.mixedSquare c R i j b σ z = d.x.W^2 * Delay.markTest (law d.D) (splitWeight d.D y) f := by
  intro y
  by_cases hl : c.legal R z.2 (shortOrderedEnd b z) σ
  · have hbetween := pruningEnd_between b hz
    obtain ⟨V, φ, hV, hφ, h₀, h₁, he⟩ := pruningStrictLift hR σ hq hbetween.1
      (hbetween.2.trans_lt hp) hl
    let τ := c.set z.2 (shortOrderedEnd b z) σ
    let U := R.tree.retimeClocks τ
    have hO : U.forward 0 := pruningForward hV hφ h₀ he
    have hLabels : R.tree.labels = (active (O := JointName 1) (Finset.range a)).val :=
      c.panel.route_labels hR
    have hn : R.tree.labels.Nodup := hLabels.symm ▸ (active (O := JointName 1) (Finset.range a)).nodup
    have hm (l : ℕ) (hh : l ∈ Finset.range a) (f : Bool) : mark l f ∈ R.tree.labels := by
      rw [hLabels]
      exact (active_mark (O := JointName 1) (Finset.range a) l f).mpr hh
    have hMsub (x : PruningName) (hx : x ∈ M) : x ∈ U.labels := by
      change x ∈ M.val at hx
      rw [hM] at hx
      simp only [mem_cons, notMem_zero, or_false] at hx
      rw [show U.labels = R.tree.labels from retime_labels τ R.tree]
      rcases hx with rfl | rfl | rfl | rfl
      · exact hm j hj false
      · exact hm j hj true
      · exact hm i hi false
      · exact hm i hi true
    have hshare (l : ℕ) (hh : l ∈ Finset.range a) :
        ¬U.shareLeaf (mark l false) (mark l true) := by
      simpa only [U, retime_shareLeaf] using hLive l hh
    have hStamp (l : ℕ) : pruningSplit U l = τ (pruningSplit R.tree l) :=
      retime_sharedLevel τ (pruningSet_one c _ _ _) _ _ R.tree
    have hnode := sharedLevel_mem hn (hm i hi false) (hm i hi true) (hLive i hi)
    have ht : ∃ e, pruningSplit U i = shortOrderedEnd e z := by
      rcases (pruningFork_cases hR hnode).resolve_left hiLocal with hq' | hp'
      · exact ⟨false, (hStamp i).trans ((congrArg τ hq').trans (pruningSet_earlier c _ _ _))⟩
      · exact ⟨b, (hStamp i).trans ((congrArg τ hp').trans (pruningSet_current c _ _ _))⟩
    obtain ⟨e, ht⟩ := ht
    have hy : pruningSplit U j = y := (hStamp j).trans (pruningFree_fixed hR _ _ _ hjFree)
    have hne : pruningSplit U i ≠ pruningSplit U j := by
      rw [ht, hy]
      cases e
      · exact hyq
      · exact hyp
    obtain ⟨u, hu, hread⟩ :=
      pruningFarReadout d.D hN d.f.ht.1 hV hφ h₀ h₁ he
        ((retime_labels τ R.tree).symm ▸ hn) M hM hMsub (hshare i hi) (hshare j hj) hne d.x.W
    obtain ⟨r, hr, hproj⟩ := pruningProjection d hR σ b e z hz hspan u hu
    let f := projectedLocal d.D (shortOrderedEnd e z) d.x.W 2 u
    refine Or.inr ⟨e, r, hr, f, hproj, ?_, ?_⟩
    · have hf := (hproj.bounded (Moving.oneLeaf_bounded d.D (shortOrderedEnd e z) d.x.W 2)
        (.of_forall fun ω => oneLeaf_nonneg d.D (shortOrderedEnd e z) d.x.W 2 ω)).1
      exact (Delay.bounded_mul hf (Moving.oneLeaf_bounded d.D y 1 2)).integrable le_top
    · have hs := pruningSquare_endpoint d c R i j b σ z d.x.W (pruningWidth_pos d).ne'
        M hMi hMj (hLive i hi) (hLive j hj) hl hO
      rw [hs, hread]
      change d.x.W^2 * (∫ ω, projectedLocal d.D (pruningSplit U i) d.x.W 2 u ω *
        splitWeight d.D (pruningSplit U j) ω ∂law d.D) = _
      simp only [ht, hy, f, Delay.markTest]
  · exact Or.inl (by simp only [ShortOrderedData.mixedSquare, ite_eq_right hl])

set_option maxHeartbeats 800000 in
private theorem pruningCase {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hg : d.Good k) : d.Pruning := by
  intro a c R i j hdouble b
  obtain ⟨_, hR, hLive, hi, hj, hlocal, hfresh⟩ := hdouble
  have hjFree : pruningSplit R.tree j ∈ R.freeSlots := not_not.mp hfresh
  have hij : i ≠ j := by
    rintro rfl
    exact hlocal hjFree
  let M := pruningNames i j hij
  have hMi (e : Bool) : mark i e ∈ M := by cases e <;> simp [M, pruningNames]
  have hMj (e : Bool) : mark j e ∈ M := by cases e <;> simp [M, pruningNames]
  have hN : 2 ≤ d.D.N := hg.geom.trial.1
  apply pruningAllSlots
  intro σ
  refine ⟨pruningSection_integrable d c R i j b σ k hg hR (hLive i hi) (hLive j hj) M hMi hMj, ?_⟩
  filter_upwards [pruningEnds d k hg, pruningAvoidEnd d k hg false (σ (pruningSplit R.tree j)),
    pruningAvoidEnd d k hg true (σ (pruningSplit R.tree j))] with z ⟨hq, hp, hz, hspan⟩ hyq hyp
  exact pruningPoint d hN hR hi hj hLive hlocal hjFree rfl hMi hMj b σ z hq.1 hp.2 hz.le hspan hyq hyp

public theorem ShortOrderedPruning : SKSharp.ShortOrderedPruningStatement := by
  intro s
  exact .of_forall fun k => .of_forall fun n d _ hg => pruningCase d k hg

end

end SKSharp.Short.Proofs
