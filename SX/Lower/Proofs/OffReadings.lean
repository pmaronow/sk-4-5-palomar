module
public import SX.Lower.Statements.Off
public import ShortMixedAnchorForkRead
public import ShortMixedForkWeighted
public import ShortMixedAnchorPriceRead
public import ShortMixedProjectionReadout
public import UQBothExteriorSites
public import UQMixedPair
public import UQPanelFrame
public import HeatTwoClassify
public import HeatCombPanel
public import UQMixedFresh

namespace SKSharp.Lower.Proofs
open SKSharp.Low
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000

section Core
variable {O : Type} (D : Trial) (ht : 0 < D.ρ)

private theorem map_compProd_left' {Ω Ω' T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T]
    (P : Measure Ω) [SFinite P] (f : Ω → Ω') (hf : Measurable f)
    (K : Kernel Ω' T) [IsSFiniteKernel K] :
    (P ⊗ₘ K.comap f hf).map (Prod.map f id) = P.map f ⊗ₘ K := by
  have hmap : Measurable (Prod.map f (id : T → T)) := hf.prodMap measurable_id
  ext E hE
  rw [Measure.map_apply hmap hE, Measure.compProd_apply (hE.preimage hmap), Measure.compProd_apply hE]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  exact lintegral_congr (fun _ => rfl)

private theorem forkLaw_transfer (S : Spine (Name O)) (hS : S.sideOrdered) (p : Level)
    (P : CompactForest (Name O)) (hP : forestClockOrdered p (forestShapeOf P).1 (forestShapeOf P).2)
    (f : Outcome (Configuration D.N) (S.continuationShape (.fork p P)) → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W)
    (W' : SKUpper.Sample D → ℝ) (hW' : Measurable W')
    (hWW : ∀ᵐ z ∂trialNativeLaw D ht, W z.1 = W' (standardSKMarkedCompression z)) :
    (∫ y, W y.1 * f (S.readFork p P y) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) =
      ∫ y, W' y.1 * f (S.readPhysicalFork D p P y) ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p P) := by
  let Pn := trialNativeLaw D ht
  let L := S.forkKernel (trialCompleted D ht) D.profile.val p P
  let K := S.trialForkKernel D p P
  let _ : IsProbabilityMeasure Pn := by unfold Pn; infer_instance
  let _ : IsMarkovKernel L := S.forkKernel_markov _ _ p P
  let _ : IsMarkovKernel K := S.trialForkKernel_markov D p P
  let fst' : AnisotropicDisorderBrownianSample D.N × Configuration D.N →
    AnisotropicDisorderBrownianSample D.N := Prod.fst
  have hf : Measurable fst' := measurable_fst
  let ν := Pn ⊗ₘ L.comap fst' hf
  have h1 : ν.map (Prod.map fst' id) = S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
    change (Pn ⊗ₘ L.comap fst' hf).map (Prod.map fst' id) = _
    rw [map_compProd_left', (measurePreserving_anisotropicMeasureSpinPathLaw_fst
       (trialCompleted D ht) D.profile.val D.s).map_eq]
    rfl
  have hK : L.comap fst' hf = K.comap standardSKMarkedCompression measurable_standardSKMarkedCompression := by
    ext1 z
    exact S.trialForkKernel_completed D ht hS p P hP z
  have h2 : ν.map (Prod.map standardSKMarkedCompression id) = physicalLaw D ⊗ₘ K := by
    change (Pn ⊗ₘ L.comap fst' hf).map _ = _
    rw [hK, map_compProd_left', trialNativeLaw_compression]
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p P))
  have hfm : Measurable f := measurable_of_finite _
  have hm₁ : Measurable (Prod.map fst' (id : SideOutcome D.N S × ForkOutcome D.N P → _)) :=
    measurable_fst.prodMap measurable_id
  have hm₂ := (measurable_standardSKMarkedCompression (n := D.N)).prodMap
    (measurable_id (α := SideOutcome D.N S × ForkOutcome D.N P))
  have e1 := integral_map (μ := ν) hm₁.aemeasurable
    (f := fun y => W y.1 * f (S.readFork p P y))
    ((hW.comp measurable_fst).mul (hfm.comp (S.readFork_measurable p P))).aestronglyMeasurable
  have e2 := integral_map (μ := ν) hm₂.aemeasurable
    (f := fun y => W' y.1 * f (S.readPhysicalFork D p P y))
    ((hW'.comp measurable_fst).mul (hfm.comp (S.readPhysicalFork_measurable D p P))).aestronglyMeasurable
  rw [← h1, ← h2, e1, e2]
  have hmp : MeasurePreserving Prod.fst ν Pn := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  apply integral_congr_ae
  filter_upwards [hmp.quasiMeasurePreserving.ae hWW] with y hy
  change W y.1.1 * f (y.2.1, y.2.2, ()) = W' (standardSKMarkedCompression y.1) * f (y.2.1, y.2.2, ())
  rw [hy]

private theorem weighted_indexed_read {k : ℕ} (S : Spine (Name O)) (p : Level)
    (T : Fin k → CompactTree (Name O))
    (W' : SKUpper.Sample D → ℝ) (hW' : Measurable W') {C : ℝ} (hC : ∀ ω, ‖W' ω‖ ≤ C)
    (H : SideOutcome D.N S → ℝ) (F : ∀ l, SideOutcome D.N S → ForkChild D (T l) → ℝ) :
    (∫ z, W' z.1 * (H z.2.1 * ∏ l, F l z.2.1 (forkChildOutcome D T z.2.2 l))
      ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p (indexedForest T))) =
      ∫ ω, W' ω * ∑ ζ, trialSideMass D S ζ ω * (H ζ * ∏ l, compactArm D p (T l) (F l ζ) ω)
        ∂physicalLaw D := by
  let P := indexedForest T
  let κ := S.trialSideKernel D
  let η := trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2
  let K := S.trialForkKernel D p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ : IsMarkovKernel K := S.trialForkKernel_markov D p P
  let _ : IsMarkovKernel κ := S.trialSideKernel_markov D
  let _ : IsMarkovKernel η := trialPathForest_markov D p _ _
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let f (z : SideOutcome D.N S × ForkOutcome D.N P) :=
    H z.1 * (∏ l, F l z.1 (forkChildOutcome D T z.2 l))
  obtain ⟨B, hB⟩ := (finite_range (fun z => ‖f z‖)).bddAbove
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary _))
  have hi : Integrable (fun z => W' z.1 * f z.2) (physicalLaw D ⊗ₘ K) :=
    Integrable.of_bound ((hW'.comp measurable_fst).mul
      ((measurable_of_finite f).comp measurable_snd)).aestronglyMeasurable (C * B)
      (.of_forall fun z => (norm_mul _ _).trans_le (mul_le_mul (hC _) (hB (mem_range_self z.2))
        (norm_nonneg _) hC0))
  change (∫ z, W' z.1 * f z.2 ∂(physicalLaw D ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ z, W' ω * f z ∂(κ ×ₖ η) ω) = _
  rw [integral_const_mul, Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  congr 1
  have h (ζ : SideOutcome D.N S) : (∫ y, f (ζ, y) ∂η ω) = H ζ * (∏ l, compactArm D p (T l) (F l ζ) ω) := by
    change (∫ y, H ζ * (∏ l, F l ζ (forkChildOutcome D T y l)) ∂η ω) = _
    rw [integral_const_mul]
    exact congrArg (H ζ * ·) (trialForkChildren_product D p T (fun l => F l ζ) ω)
  rw [integral_congr_ae (.of_forall h), integral_fintype Integrable.of_finite]
  rfl

private theorem clipped_physical {k : ℕ} (S : Spine (Name O)) (p : Level)
    (T : Fin k → CompactTree (Name O))
    (hU : (physicalFork S p T).orderedForks) (hn : (physicalFork S p T).labels.Nodup)
    (x0 : Name O) (hx0 : x0 ∈ forestLabels (indexedForest T))
    (M : Finset (Name O)) (hM : ∀ z ∈ M, z ∈ (physicalFork S p T).labels)
    (i j : ℕ) (hmk : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ M ∧ markRight m ∈ M)
    (hA : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ (physicalFork S p T).labels ∧
      markRight m ∈ (physicalFork S p T).labels)
    (hC : Compatible T {i,j} markLeft markRight)
    (G : (Name O → Configuration D.N) → ℝ) (E : Finset (Name O))
    (hG : ∀ u v : Name O → Configuration D.N, (∀ x ∈ E, u x = v x) → G u = G v)
    (hE : ∀ x ∈ E, x ∈ S.labels) (hEM : E ⊆ M)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] W) {C : ℝ}
    (hWC : ∀ ω, ‖W ω‖ ≤ C)
    (W' : SKUpper.Sample D → ℝ) (hW' : Measurable W') (hW'C : ∀ ω, ‖W' ω‖ ≤ C)
    (hWW : ∀ᵐ z ∂trialNativeLaw D ht, W z.1 = W' (standardSKMarkedCompression z)) :
    clippedAnchorNamed (trialCompleted D ht) D.profile.val D.s x0 (physicalFork S p T) M
      (fun z => G (readAssignment z) *
        ∏ m ∈ ({i,j} : Labels), markedFluctuation D m (physicalFork S p T) (readAssignment z)) W =
    ∫ ω, W' ω * ∑ ζ, trialSideMass D S ζ ω *
      (exteriorProduct D S T {i,j} markLeft markRight (sitePairPayoff D (physicalFork S p T)) G ζ *
        ∏ l, compactArm D p (T l) (armProduct D S T {i,j} markLeft markRight
          (sitePairPayoff D (physicalFork S p T)) l ζ) ω) ∂physicalLaw D := by
  have hfw : (physicalFork S p T).forward 0 := Sites.forward 0 _ (Deletion.from_strict hU)
  have hx0' : x0 ∈ (physicalFork S p T).labels := S.mem_plug _ hx0
  rw [clippedAnchorNamed_eq _ _ _ _ _ hfw _ _ _ hn hx0']
  have hcount : ∀ z ∈ M, @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z
      (S.plug (.fork p (indexedForest T))).labels = 1 := by
    intro z hz
    convert Multiset.count_eq_one_of_mem hn (hM z hz)
  rw [CompactTree.anchoredNamed_at_fork _ _ _ S p (indexedForest T) x0 hx0 hfw hn M _ hcount W hW hWC]
  have hcl := (S.clockOrdered_plug 0 (.fork p (indexedForest T))).mp hfw
  let V := S.continuationShape (.fork p (indexedForest T))
  let Fz : Assignment (Configuration D.N) M → ℝ := fun z => G (readAssignment z) *
    ∏ m ∈ ({i,j} : Labels), markedFluctuation D m (physicalFork S p T) (readAssignment z)
  rw [forkLaw_transfer D ht S hcl.2.1 p _ hcl.2.2.2 (fun o => Fz (readNames M V o)) W
    (hW.mono ((anisotropicBrownianFiltration D.N).le _) le_rfl) W' hW' hWW]
  rw [← weighted_indexed_read D S p T W' hW' hW'C]
  apply integral_congr_ae (.of_forall fun y => ?_)
  congr 1
  have hr : ∀ n ∈ M, readAssignment (readNames M V (S.readPhysicalFork D p (indexedForest T) y)) n =
      fullForkSpin D S p T y n := fun n hn => (read_mem _ hn).trans rfl
  refine Eq.trans ?_ (compatible_product_read D S p T hn {i,j} markLeft markRight
    (sitePairPayoff D (physicalFork S p T)) G E hG hE hA hC y)
  change G _ * _ = _
  rw [hG _ _ (fun x hx => hr x (hEM hx))]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  unfold markedFluctuation sitePairPayoff atPair
  rw [hr _ (hmk m hm).1, hr _ (hmk m hm).2]

private theorem weighted_change {k : ℕ} (S : Spine (Name O)) {p p' : Level}
    (hS : S.ordered 0) (hcut : S.cut 0 ≤ p) (hpp : p ≤ p') (T : Fin k → CompactTree (Name O))
    (hT : ∀ l, clockOrdered p (shapeOf (T l)).1 (shapeOf (T l)).2)
    (hT' : ∀ l, clockOrdered p' (shapeOf (T l)).1 (shapeOf (T l)).2)
    (i j : ℕ) (F : ℕ → Configuration D.N → Configuration D.N → ℝ)
    (H : SideOutcome D.N S → SKUpper.Sample D → ℝ)
    (hH : ∀ ζ, Measurable[brownianPast D p] (H ζ)) {L : ℝ} (hL : ∀ ζ ω, |H ζ ω| ≤ L) :
    let u (t : Level) (ζ : SideOutcome D.N S) (l : Fin k) :=
      compactArm D t (T l) (armProduct D S T {i,j} markLeft markRight F l ζ)
    (∫ ω, ∑ ζ, trialSideMass D S ζ ω * (H ζ ω * ∏ l, u p' ζ l ω) ∂physicalLaw D) -
      (∫ ω, ∑ ζ, trialSideMass D S ζ ω * (H ζ ω * ∏ l, u p ζ l ω) ∂physicalLaw D) =
    ∑ ζ, ∑ J ∈ (usedChildren T {i,j} markLeft markRight).powerset with 2 ≤ J.card,
      ∫ ω, (trialSideMass D S ζ ω * H ζ ω) *
        incrementProduct (usedChildren T {i,j} markLeft markRight) J (u p' ζ) (u p ζ) ω
        ∂physicalLaw D := by
  intro u
  let P := physicalLaw D
  let B := usedChildren T {i,j} markLeft markRight
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hWm (ζ : SideOutcome D.N S) :
      Measurable[brownianPast D p] (fun ω => trialSideMass D S ζ ω * H ζ ω) :=
    (trialSideMass_adapted D p S 0 hS hcut ζ).mul (hH ζ)
  have hWb (ζ : SideOutcome D.N S) : MemLp (fun ω => trialSideMass D S ζ ω * H ζ ω) ⊤ P := by
    refine MemLp.of_bound ((hWm ζ).mono (vectorSpinPast_le _ _) le_rfl).aestronglyMeasurable
      (1 * L) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (trialSideMass_nonneg D S ζ ω)]
    exact mul_le_mul (trialSideMass_le_one D S ζ ω) (hL ζ ω) (abs_nonneg _) zero_le_one
  have hx (t : Level) (ζ : SideOutcome D.N S) :
      Integrable (fun ω => trialSideMass D S ζ ω * (H ζ ω * ∏ l, u t ζ l ω)) P := by
    have hu := memLp_product_top (P := P) Finset.univ (fun l => u t ζ l)
      (fun l _ => armProjection_memLp D t _ _ _)
    have h := ((hWb ζ).fun_mul (r := ⊤) hu).integrable le_top
    refine h.congr (.of_forall fun ω => ?_)
    change _ * _ * _ = _
    ring
  rw [integral_finsetSum _ (fun ζ _ => hx p' ζ), integral_finsetSum _ (fun ζ _ => hx p ζ),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ζ _ => ?_)
  rw [← integral_sub (hx p' ζ) (hx p ζ)]
  have hc := conditional_product_change (mΩ := Prod.instMeasurableSpace) (m := brownianPast D p) (P := P)
    (vectorSpinPast_le _ _) B (u p' ζ) (u p ζ) (fun ω => trialSideMass D S ζ ω * H ζ ω)
    (fun l => armProjection_memLp D p' _ _ _) (fun l => armProjection_memLp D p _ _ _)
    (hWm ζ).stronglyMeasurable (hWb ζ)
    (fun l => (armProjection_adapted D p _ _ _).stronglyMeasurable)
    (fun l => armProjection_condExp_between D hpp _ _ (hT l) (hT' l) _)
  refine Eq.trans ?_ hc
  apply integral_congr_ae (.of_forall fun ω => ?_)
  have e1 := product_armProjection_used D S p' T {i,j} markLeft markRight F ζ ω
  have e2 := product_armProjection_used D S p T {i,j} markLeft markRight F ζ ω
  change trialSideMass D S ζ ω * (H ζ ω * ∏ l, u p' ζ l ω) -
      trialSideMass D S ζ ω * (H ζ ω * ∏ l, u p ζ l ω) = _
  simp only [u] at e1 e2 ⊢
  rw [e1, e2]
  ring

private theorem sideMass_memLp' {X : Type} (S : Spine X) (ζ : SideOutcome D.N S) :
    MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  refine MemLp.of_bound ((S.trialSideKernel D).measurable_coe
    (measurableSet_singleton ζ)).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  exact trialSideMass_le_one D S ζ ω

private theorem armSum_integrable {k : ℕ} (S : Spine (Name O)) (T : Fin k → CompactTree (Name O))
    (t : Level) (f : ∀ l, SideOutcome D.N S → ForkChild D (T l) → ℝ)
    (H : SideOutcome D.N S → SKUpper.Sample D → ℝ) (hHm : ∀ ζ, Measurable (H ζ)) {L : ℝ}
    (hHb : ∀ ζ ω, |H ζ ω| ≤ L) :
    Integrable (fun ω => ∑ ζ, trialSideMass D S ζ ω * (H ζ ω * ∏ l, compactArm D t (T l) (f l ζ) ω))
      (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  refine integrable_finsetSum _ (fun ζ _ => ?_)
  have hH : MemLp (H ζ) ⊤ (physicalLaw D) :=
    MemLp.of_bound (hHm ζ).aestronglyMeasurable L (.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hHb ζ ω)
  have hu := memLp_product_top (P := physicalLaw D) Finset.univ (fun l => compactArm D t (T l) (f l ζ))
    (fun l _ => armProjection_memLp D t _ _ _)
  exact ((sideMass_memLp' D S ζ).fun_mul (r := ⊤) (hH.fun_mul (r := ⊤) hu)).integrable le_top

end Core

section Order
variable {Y : Type}

mutual
  private theorem strict_lt {a z : ClockLevel} {T : CompactTree Y} (h : StrictAt a T)
      (hz : z ∈ T.forkNodes) : a < z := by
    cases T with
    | leaf M => simp [CompactTree.forkNodes] at hz
    | fork p cs =>
      rw [strict_fork] at h
      simp only [CompactTree.forkNodes, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact h.1
      · exact h.1.trans (forest_lt h.2 hz)
  termination_by structural T

  private theorem forest_lt {a z : ClockLevel} {cs : CompactForest Y} (h : orderedForest a cs)
      (hz : z ∈ CompactTree.forestForkNodes cs) : a < z := by
    cases cs with
    | nil => simp [CompactTree.forestForkNodes] at hz
    | cons T cs =>
      rw [ordered_cons] at h
      simp only [CompactTree.forestForkNodes, Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact strict_lt h.1 hz
      · exact forest_lt h.2 hz
  termination_by structural cs
end

private theorem plug_ordered (S : Spine Y) (T : CompactTree Y) (h : (S.plug T).orderedForks) :
    T.orderedForks := by
  induction S with
  | hole => exact h
  | fork q L S R ih =>
    apply ih
    have h' : orderedForest q (L.append (.cons (S.plug T) R)) := h
    have := (orderedForest_append_iff q L _).mp h'
    exact ((ordered_cons _ _ _).mp this.2).1.2

private theorem child_after {k : ℕ} (S : Spine Y) (p : ClockLevel) (T : Fin k → CompactTree Y)
    (h : (S.plug (.fork p (indexedForest T))).orderedForks) (t : Fin k) {z : ClockLevel}
    (hz : z ∈ (T t).forkNodes) : p < z :=
  forest_lt (plug_ordered S _ h) (indexed_node T t hz)

end Order

section Geometry
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} (B : OffPanel X s i j)

private abbrev hist := historyTree (offL s) (offR s) B.p (jointPast B.oldTime)

private theorem list_mem {R : OffRoute s} (h : R ∈ B.list) :
    R ∈ routes B.q B.names (hist B) ∧ OffPair R.tree B.p {i,j} := by
  unfold OffPanel.list at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, of_decide_eq_true h2⟩

private theorem q_not_fork {R : OffRoute s} (hr : R ∈ routes B.q B.names (hist B)) :
    B.q ∉ R.tree.forkNodes := by
  intro h
  rcases (route_has_slot hr B.q).mp h with h | h
  · obtain ⟨z, hz, he⟩ := List.mem_map.mp ((freeSlots_sub hr).subset h)
    exact (B.comb.fresh.2 z hz).1 he
  · exact B.comb.root h

private theorem frame_of_strict {R : OffRoute s} (h : R ∈ B.list) {τ : Times}
    (ho : StrictAt 0 (R.tree.retimeClocks τ)) :
    ∃ (k : ℕ) (S : Spine (OffName s)) (T : Fin k → OffTree s), B.frame R S T := by
  obtain ⟨hr, -⟩ := list_mem B h
  have hq := q_not_fork B hr
  have he : R.tree.retimeClocks (Function.update τ B.q 0) = R.tree.retimeClocks τ :=
    update_old τ 0 hq
  have ho' : StrictAt ((Function.update τ B.q 0) B.q)
      (R.tree.retimeClocks (Function.update τ B.q 0)) := by
    rw [he, Function.update_self]; exact ho
  obtain ⟨S, k, T, hf⟩ := B.comb.frame hr ho'
  exact ⟨k, S, T, hf⟩

variable {B}
variable {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private theorem frame_move (hf : B.frame R S T) (e : Bool) (x : ℝ) (σ : Times) :
    R.tree.retimeClocks (B.atEnd e x σ) =
      physicalFork (S.retimeClocks σ) (X.offEnd s e x) (fun m => (T m).retimeClocks σ) :=
  Frame.single_move hf history_pivot σ _

private theorem route_labels (h : R ∈ B.list) :
    R.tree.labels = (active (O := JointName (row s).length) ({i,j} : Labels)).val :=
  B.comb.route_labels (list_mem B h).1

private theorem fork_labels (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) (t : Level) :
    (physicalFork (S.retimeClocks σ) t (fun m => (T m).retimeClocks σ)).labels =
      (active (O := JointName (row s).length) ({i,j} : Labels)).val := by
  have e := Frame.single_move hf history_pivot σ t
  change ((S.retimeClocks σ).plug (.fork t (indexedForest fun m => (T m).retimeClocks σ))).labels = _
  rw [← e, CompactTree.retime_labels, route_labels h]

private theorem fork_nodup (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) (t : Level) :
    (physicalFork (S.retimeClocks σ) t (fun m => (T m).retimeClocks σ)).labels.Nodup := by
  rw [fork_labels h hf σ t]; exact Finset.nodup _

private theorem offL_child (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) :
    (Sum.inl (offL s) : OffName s) ∈ forestLabels (indexedForest (fun m => (T m).retimeClocks σ)) := by
  have hp := (B.comb.prune (list_mem B h).1 hf).2
  have hl := trimKeep_labels (fun z => z ∈ emptyNames (JointName (row s).length))
    (CompactTree.fork B.p (indexedForest T))
  rw [hp, Option.elim_some] at hl
  have hx : (Sum.inl (offL s) : OffName s) ∈
      (scalarPairTree (Sum.inl (offL s) : OffName s) (Sum.inl (offR s)) B.p).labels := by
    simp [scalarPairTree, CompactTree.labels, twig, forestLabels]
  have hx' : (Sum.inl (offL s) : OffName s) ∈ (CompactTree.fork B.p (indexedForest T)).labels := by
    rw [hl] at hx
    exact @Multiset.mem_of_mem_filter _ (fun z => z ∈ emptyNames (JointName (row s).length))
      (fun _ => Classical.propDecidable _) _ _ hx
  obtain ⟨r, hr⟩ := (mem_indexedForest_labels T _).mp hx'
  exact (mem_indexedForest_labels _ _).mpr ⟨r, by rw [CompactTree.retime_labels]; exact hr⟩

private theorem fork_compatible (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) :
    Compatible (fun m => (T m).retimeClocks σ) ({i,j} : Labels) markLeft markRight := by
  have hc := OffPair.compatible (list_mem B h).2 hf
  unfold Compatible at hc ⊢
  simp only [pairChild_retime, activeChild_retime]
  exact hc

private theorem jointPast_fst' {m : ℕ} (u : Fin m → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem base_fork {z : Level} (hz : z ∈ (hist B).forkNodes) :
    z ∈ Set.range B.oldTime ∨ z = B.p := by
  rcases (comb_forks z).mp hz with hz | hz
  · left
    rw [jointPast_fst'] at hz
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp hz
    exact ⟨a, ha⟩
  · exact Or.inr hz

private theorem old_base (a : OffIndex s) : B.oldTime a ∈ (hist B).forkNodes := by
  refine (comb_forks _).mpr (Or.inl ?_)
  rw [jointPast_fst']
  exact List.mem_ofFn.mpr ⟨a, rfl⟩

private theorem departure_available (h : R ∈ B.list) (hf : B.frame R S T) {u : OffName s}
    (hu : u ∈ S.labels) : B.available R (exteriorDeparture 0 S u) := by
  have hr := (list_mem B h).1
  have hA := exteriorDeparture_mem_outer S 0 u hu
  have hz : exteriorDeparture 0 S u ∈ R.tree.forkNodes := by
    have hm : exteriorDeparture 0 S u ∈ R.tree.windowForks univ := by
      rw [Frame.plug hf, plug_slots]; exact Multiset.mem_add.mpr (Or.inl hA)
    exact ((R.tree.mem_windowForks univ _).mp hm).2
  rcases (route_has_slot hr _).mp hz with hfree | hbase
  · exact Or.inr hfree
  · rcases base_fork hbase with hold | hp
    · exact Or.inl hold
    · exfalso
      have hn := Frame.levels hf
      rw [Frame.plug hf, plug_slots, Multiset.nodup_add] at hn
      apply Multiset.disjoint_left.mp hn.2.2 (hp ▸ hA)
      apply (CompactTree.mem_windowForks _ _ _).mpr
      exact ⟨Set.mem_univ _, Finset.mem_insert_self _ _⟩

private theorem single_struct (h : R ∈ B.list) {u : OffName s} {v : Level}
    (hs : B.single R S u v) :
    B.available R (exteriorDeparture 0 S u) ∧ v ∈ R.freeSlots ∧
      exteriorDeparture 0 S u ≠ v ∧ S.avoidsWindow {v} := by
  obtain ⟨k, T, r, t, hf, -, hc⟩ := hs
  have hr := (list_mem B h).1
  obtain ⟨m, he, hl, rfl⟩ : ∃ m, OutsideOne S T m r u ∧ Inside T (if m = i then j else i) t ∧
      internalTime (T t) (if m = i then j else i) = v := by
    rcases hc with ⟨he, hl, hv⟩ | ⟨he, hl, hv⟩
    · exact ⟨i, he, by simpa using hl, by simpa using hv⟩
    · by_cases hji : j = i
      · subst hji; exact ⟨j, he, by simpa using hl, by simpa using hv⟩
      · exact ⟨j, he, by simpa [hji] using hl, by simpa [hji] using hv⟩
  exact ⟨departure_available h hf he.exterior, Frame.slot hf hr (frame_slot hf hl),
    exteriorDeparture_ne_active_split hf he.exterior hl, frame_internal_avoids hf (frame_slot hf hl)⟩

private theorem inner_hits (hf : B.frame R S T) {r t : Fin k} (hb : BothInside T i j r t) :
    B.hits R = ∅ := by
  have hn : (S.plug (.fork B.p (indexedForest T))).labels.Nodup := by
    have := Frame.names hf; rwa [Frame.plug hf] at this
  have hsplit (m : ℕ) (l : Fin k) (hm : Inside T m l) (a : OffIndex s) :
      B.oldTime a ≠ offSplit R.tree m := by
    intro he
    have hlev := (Internal.level hm hn).1
    unfold offSplit at he
    rw [Frame.plug hf, hlev] at he
    have hmem := Internal.mem hm (Cubic.forest_nodup hn)
    rw [← he] at hmem
    exact Frame.late hf _ (old_base a) (indexed_node T l hmem)
  ext a
  simp only [OffPanel.hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_or]
  exact ⟨hsplit i r hb.left a, hsplit j t hb.right a⟩

end Geometry

section Weights
variable {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)

private def nw (a : OffIndex s) (ω : AnisotropicDisorderBrownianSample X.D.N) : ℝ :=
  anchorPredictor X.D X.ht.1 (X.offOld s x a) ω / X.widths (row s) a

private def pw (a : OffIndex s) (ω : SKUpper.Sample X.D) : ℝ :=
  pathPairRead X.D (X.offOld s x a) (centeredDrawOverlap X.D (X.offOld s x a)) ω /
    X.widths (row s) a

private theorem centeredDraw_bound (D : Trial) (q : Level) (z : Path.PairSpin D) :
    ‖centeredDrawOverlap D q z‖ ≤ 2 := by
  have h1 : |overlap D.N z.1 z.2| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize _ _
  have h2 := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) q
  rw [Real.norm_eq_abs]
  unfold centeredDrawOverlap expectedSelfOverlap
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h2.1, h2.2]

private theorem pathPairRead_past (D : Trial) (q : Level) (F : Path.PairSpin D → ℝ) :
    Measurable[brownianPast D q] (fun ω : SKUpper.Sample D => pathPairRead D q F ω) := by
  have h : Measurable[brownianPast D q]
      (fun ω : SKUpper.Sample D => statePairRead D q F (vectorTrialObservation D q ω.1)) :=
    (statePairRead_measurable D q F).comp ((vectorTrialObservation_adapted D q).comp
      (comap_measurable (Prod.fst : SKUpper.Sample D → _)))
  have e : (fun ω : SKUpper.Sample D => pathPairRead D q F ω) =
      fun ω : SKUpper.Sample D => statePairRead D q F (vectorTrialObservation D q ω.1) :=
    funext fun ω => pathPairRead_state D q F ω
  rw [e]
  exact h

private theorem pw_past (a : OffIndex s) {p : Level} (hp : X.offOld s x a ≤ p) :
    Measurable[brownianPast X.D p] (pw X s x a) :=
  ((pathPairRead_past X.D _ _).mono (vectorSpinPast_mono hp) le_rfl).div_const _

private theorem pw_bound (a : OffIndex s) (ω : SKUpper.Sample X.D) :
    ‖pw X s x a ω‖ ≤ 2 / |X.widths (row s) a| := by
  have e : pathPairRead X.D (X.offOld s x a) (centeredDrawOverlap X.D (X.offOld s x a)) ω =
      statePairRead X.D (X.offOld s x a) (centeredDrawOverlap X.D (X.offOld s x a))
        (vectorTrialObservation X.D (X.offOld s x a) ω.1) := pathPairRead_state X.D _ _ ω
  unfold pw
  rw [norm_div, Real.norm_eq_abs (X.widths _ _), e]
  exact div_le_div_of_nonneg_right (statePairRead_bound X.D _ _ (centeredDraw_bound X.D _) _)
    (abs_nonneg _)

private theorem nw_meas (a : OffIndex s) {p : Level} (hp : X.offOld s x a ≤ p) :
    Measurable[anisotropicBrownianFiltration X.D.N (p:ℝ).toNNReal] (nw X s x a) := by
  unfold nw anchorPredictor
  have h := adapted_anisotropicNativeObservation (trialCompleted X.D X.ht.1) X.D.profile.val
    (X.offOld s x a)
  exact (((nativePairRead_measurable X.D X.ht.1 _ _).comp h).mono
    ((anisotropicBrownianFiltration X.D.N).mono (Real.toNNReal_mono hp)) le_rfl).div_const _

private theorem nw_bound (a : OffIndex s) (ω : AnisotropicDisorderBrownianSample X.D.N) :
    ‖nw X s x a ω‖ ≤ 2 / |X.widths (row s) a| := by
  unfold nw
  rw [norm_div, Real.norm_eq_abs (X.widths _ _)]
  exact div_le_div_of_nonneg_right (anchorPredictor_bound X.D X.ht.1 _ _) (abs_nonneg _)

private theorem nw_pw_ae :
    ∀ᵐ z ∂trialNativeLaw X.D X.ht.1, ∀ a, nw X s x a z.1 = pw X s x a (standardSKMarkedCompression z) := by
  rw [ae_all_iff]
  intro a
  filter_upwards [nativePairRead_path_ae X.D X.ht.1 (X.offOld s x a)
    (centeredDrawOverlap X.D (X.offOld s x a))] with z hz
  unfold nw pw
  rw [← hz]
  rfl

variable {X s x}

private theorem end_mono : X.offEnd s false x ≤ X.offEnd s true x := by
  unfold Sample.offEnd Sample.mark translatedMark
  apply Path.level_mono
  have hr : 0 ≤ X.r := (radius_pos (by have := X.hn; omega)).le
  have key : ∀ t : History.Word, t ≠ [] → X.offset t false ≤ X.offset t true := by
    intro t ht
    obtain ⟨c, t', rfl⟩ := List.exists_cons_of_ne_nil ht
    have := shift_nonneg hr t'.length
    simp only [Sample.offset, Bool.false_eq_true, ite_false, ite_true]
    linarith
  have := key (row s) (by simp [row])
  linarith

private theorem old_lt_end (hC : X.Charts) (hs : s.length < X.d) (hx : x ∈ X.region)
    (a : OffIndex s) : X.offOld s x a < X.offEnd s false x := by
  have hd : depth (row s) ≤ X.d := by
    unfold depth row
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h := hC.strict (row s) hd false x hx
  exact (List.pairwise_append.mp h.1).2.2 _ (List.mem_ofFn.mpr ⟨a, rfl⟩) _ (List.mem_singleton_self _)

end Weights

section Value
variable {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)

private def oldNames : Finset (OffName s) :=
  Finset.univ.image (fun ab : OffIndex s × Bool => (Sum.inl (some ab.1, ab.2) : OffName s))

private def gC (A C : Finset (OffIndex s)) (w : OffName s → Configuration X.D.N) : ℝ :=
  X.offCoeff s x A (old w) * ∏ a ∈ A \ C, X.charge (row s) a x (old w)

private def wN (C : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) : ℝ :=
  ∏ a ∈ C, nw X s x a ω

private def wP (C : Finset (OffIndex s)) (ω : SKUpper.Sample X.D) : ℝ :=
  ∏ a ∈ C, pw X s x a ω

private def sideH {k : ℕ} (i j : ℕ) (A : Finset (OffIndex s)) (S : Spine (OffName s))
    (T : Fin k → OffTree s) (F : ℕ → Configuration X.D.N → Configuration X.D.N → ℝ)
    (ζ : SideOutcome X.D.N S) (ω : SKUpper.Sample X.D) : ℝ :=
  ∑ C ∈ A.powerset, (-1:ℝ)^C.card *
    (wP X s x C ω * exteriorProduct X.D S T {i,j} markLeft markRight F (gC X s x A C) ζ)

private theorem charge_congr {u v : OffName s → Configuration X.D.N}
    (h : ∀ z ∈ oldNames s, u z = v z) (a : OffIndex s) :
    X.charge (row s) a x (old u) = X.charge (row s) a x (old v) := by
  unfold Sample.charge
  have h1 := h (Sum.inl (some a, false)) (Finset.mem_image.mpr ⟨(a, false), Finset.mem_univ _, rfl⟩)
  have h2 := h (Sum.inl (some a, true)) (Finset.mem_image.mpr ⟨(a, true), Finset.mem_univ _, rfl⟩)
  simp only [old] at h1 h2 ⊢
  rw [h1, h2]

private theorem gC_reads (A C : Finset (OffIndex s)) (u v : OffName s → Configuration X.D.N)
    (h : ∀ z ∈ oldNames s, u z = v z) : gC X s x A C u = gC X s x A C v := by
  have hc := charge_congr X s x h
  unfold gC Sample.offCoeff
  simp only [hc]

private theorem prod_norm_le {ι α : Type*} (C : Finset ι) (f : ι → α → ℝ) (g : ι → ℝ)
    (h : ∀ a ω, ‖f a ω‖ ≤ g a) (ω : α) : ‖∏ a ∈ C, f a ω‖ ≤ ∏ a ∈ C, g a := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul]
    exact mul_le_mul (h a ω) ih (norm_nonneg _) ((norm_nonneg _).trans (h a ω))

private theorem wP_bound (C : Finset (OffIndex s)) (ω : SKUpper.Sample X.D) :
    ‖wP X s x C ω‖ ≤ ∏ a ∈ C, 2 / |X.widths (row s) a| :=
  prod_norm_le C (pw X s x) _ (pw_bound X s x) ω

private theorem wN_bound (C : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) :
    ‖wN X s x C ω‖ ≤ ∏ a ∈ C, 2 / |X.widths (row s) a| :=
  prod_norm_le C (nw X s x) _ (nw_bound X s x) ω

private theorem wP_past (C : Finset (OffIndex s)) {p : Level} (hp : ∀ a, X.offOld s x a ≤ p) :
    Measurable[brownianPast X.D p] (wP X s x C) :=
  Finset.measurable_prod C (fun a _ => pw_past X s x a (hp a))

private theorem wN_meas (C : Finset (OffIndex s)) {p : Level} (hp : ∀ a, X.offOld s x a ≤ p) :
    Measurable[anisotropicBrownianFiltration X.D.N (p:ℝ).toNNReal] (wN X s x C) :=
  Finset.measurable_prod C (fun a _ => nw_meas X s x a (hp a))

private theorem wN_wP_ae (C : Finset (OffIndex s)) :
    ∀ᵐ z ∂trialNativeLaw X.D X.ht.1, wN X s x C z.1 = wP X s x C (standardSKMarkedCompression z) := by
  filter_upwards [nw_pw_ae X s x] with z hz
  unfold wN wP
  simp only [hz]

end Value

section ValueEq
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s} {x : ℝ}

private theorem oldNames_side (hf : B.frame R S T) (σ : Times) :
    ∀ z ∈ oldNames s, z ∈ (S.retimeClocks σ).labels := by
  intro z hz
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hz
  rw [Spine.retime_labels]
  refine Frame.exterior hf _ ?_ (by simp [offL]) (by simp [offR])
  have hn := B.comb.names
  change _ ∈ (hist B).labels
  rw [hn]
  exact active_original _ _

private theorem ordered_fork (hf : B.frame R S T) {e : Bool} {σ : Times} (ho : B.ordered R e x σ) :
    StrictAt 0 (physicalFork (S.retimeClocks σ) (X.offEnd s e x) (fun m => (T m).retimeClocks σ)) := by
  have h := ho
  unfold OffPanel.ordered at h
  rwa [frame_move hf] at h

private theorem value_eq (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times) (e : Bool) (ho : B.ordered R e x σ) :
    B.value R e x σ = ∫ ω, ∑ ζ, trialSideMass X.D (S.retimeClocks σ) ζ ω *
       (sideH X s x i j (B.hits R) (S.retimeClocks σ) (fun m => (T m).retimeClocks σ)
          (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
            (fun m => (T m).retimeClocks σ))) ζ ω *
        ∏ l, compactArm X.D (X.offEnd s e x) ((T l).retimeClocks σ)
          (armProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j} markLeft markRight
            (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
              (fun m => (T m).retimeClocks σ))) l ζ) ω)
       ∂physicalLaw X.D := by
  have hU := (ordered_fork hf ho).2
  have hold : ∀ a, X.offOld s x a ≤ X.offEnd s e x := by
    intro a
    refine (old_lt_end hC hs hx a).le.trans ?_
    cases e
    · exact le_rfl
    · exact end_mono
  have hL := fork_labels h hf σ (X.offEnd s e x)
  have hM : ∀ z ∈ active (O := JointName (row s).length) ({i,j} : Labels),
      z ∈ (physicalFork (S.retimeClocks σ) (X.offEnd s e x) (fun m => (T m).retimeClocks σ)).labels := by
    intro z hz; rw [hL]; exact hz
  have hmk : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ active (O := JointName (row s).length) ({i,j} : Labels) ∧
      markRight m ∈ active (O := JointName (row s).length) ({i,j} : Labels) :=
    fun m hm => ⟨(active_mark _ m false).mpr hm, (active_mark _ m true).mpr hm⟩
  have hEM : oldNames s ⊆ active (O := JointName (row s).length) ({i,j} : Labels) := by
    intro z hz
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hz
    exact active_original _ _
  have hterm (C : Finset (OffIndex s)) := clipped_physical X.D X.ht.1 (S.retimeClocks σ) (X.offEnd s e x)
    (fun m => (T m).retimeClocks σ) hU (fork_nodup h hf σ _) _ (offL_child h hf σ) _ hM i j hmk
    (fun m hm => ⟨hM _ (hmk m hm).1, hM _ (hmk m hm).2⟩) (fork_compatible h hf σ)
    (gC X s x (B.hits R) C) (oldNames s) (gC_reads X s x _ C) (oldNames_side hf σ) hEM
    (wN X s x C) (wN_meas X s x C hold) (wN_bound X s x C) (wP X s x C)
    ((wP_past X s x C hold).mono (vectorSpinPast_le _ _) le_rfl) (wP_bound X s x C) (wN_wP_ae X s x C)
  unfold OffPanel.value Sample.offMoment
  rw [frame_move hf e x σ]
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (S.retimeClocks σ).sideShape
  have hint : ∀ C ∈ (B.hits R).powerset, Integrable (fun ω => (-1:ℝ)^C.card *
      (wP X s x C ω * ∑ ζ, trialSideMass X.D (S.retimeClocks σ) ζ ω *
        (exteriorProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j} markLeft markRight
          (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
            (fun m => (T m).retimeClocks σ))) (gC X s x (B.hits R) C) ζ *
        ∏ l, compactArm X.D (X.offEnd s e x) ((T l).retimeClocks σ)
          (armProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j} markLeft markRight
            (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
              (fun m => (T m).retimeClocks σ))) l ζ) ω))) (physicalLaw X.D) := by
    intro C _
    refine Integrable.const_mul ?_ _
    have hSum := armSum_integrable X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) (X.offEnd s e x)
      (fun l => armProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j} markLeft markRight
            (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
              (fun m => (T m).retimeClocks σ))) l)
      (fun ζ _ => exteriorProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j}
          markLeft markRight (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
            (fun m => (T m).retimeClocks σ))) (gC X s x (B.hits R) C) ζ)
      (fun _ => measurable_const)
      (L := ∑ ζ, |exteriorProduct X.D (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) {i,j}
          markLeft markRight (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
            (fun m => (T m).retimeClocks σ))) (gC X s x (B.hits R) C) ζ|)
      (fun ζ _ => Finset.single_le_sum (f := fun ζ => |exteriorProduct X.D (S.retimeClocks σ)
          (fun m => (T m).retimeClocks σ) {i,j}
          markLeft markRight (sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s e x)
            (fun m => (T m).retimeClocks σ))) (gC X s x (B.hits R) C) ζ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ζ))
    exact hSum.bdd_mul (((wP_past X s x C hold).mono (vectorSpinPast_le _ _) le_rfl).aestronglyMeasurable)
      (.of_forall (wP_bound X s x C))
  refine (Finset.sum_congr rfl (fun C _ => (congrArg ((-1:ℝ)^C.card * ·) (hterm C)).trans
    (integral_const_mul _ _).symm)).trans ?_
  rw [← integral_finsetSum _ hint]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sideH, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ζ _ => Finset.sum_congr rfl (fun C _ => ?_))
  ring

private theorem armProduct_congr {I Y : Type} {D : Trial} {k : ℕ} {S : Spine Y}
    {T : Fin k → CompactTree Y} {A : Finset I} {a b : I → Y}
    {F F' : I → Configuration D.N → Configuration D.N → ℝ} (hF : ∀ m ∈ A, F m = F' m) :
    armProduct D S T A a b F = armProduct D S T A a b F' := by
  funext l ζ v
  unfold armProduct
  exact Finset.prod_congr rfl (fun m hm => by rw [hF m (Finset.mem_filter.mp hm).1])

private theorem exteriorProduct_congr {I Y : Type} {D : Trial} {k : ℕ} {S : Spine Y}
    {T : Fin k → CompactTree Y} {A : Finset I} {a b : I → Y}
    {F F' : I → Configuration D.N → Configuration D.N → ℝ} (hF : ∀ m ∈ A, F m = F' m) :
    exteriorProduct D S T A a b F = exteriorProduct D S T A a b F' := by
  funext G ζ
  unfold exteriorProduct
  congr 1
  exact Finset.prod_congr rfl (fun m hm => by rw [hF m (Finset.mem_filter.mp hm).1])

private theorem payoff_same (h : R ∈ B.list) (hf : B.frame R S T) (σ : Times) (t t' : Level) :
    ∀ m ∈ ({i,j} : Labels),
      sitePairPayoff X.D (physicalFork (S.retimeClocks σ) t (fun l => (T l).retimeClocks σ)) m =
      sitePairPayoff X.D (physicalFork (S.retimeClocks σ) t' (fun l => (T l).retimeClocks σ)) m := by
  have hL := fork_labels h hf σ t
  refine compatible_payoff X.D (fork_nodup h hf σ t) (fun m hm => ?_) (fork_compatible h hf σ) t'
  rw [hL]
  exact ⟨(active_mark _ m false).mpr hm, (active_mark _ m true).mpr hm⟩

private theorem sideH_bound (A : Finset (OffIndex s)) (S' : Spine (OffName s))
    (T' : Fin k → OffTree s) (F : ℕ → Configuration X.D.N → Configuration X.D.N → ℝ) :
    ∃ L, ∀ ζ ω, |sideH X s x i j A S' T' F ζ ω| ≤ L := by
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) S'.sideShape
  let e (C : Finset (OffIndex s)) (ζ : SideOutcome X.D.N S') :=
    exteriorProduct X.D S' T' {i,j} markLeft markRight F (gC X s x A C) ζ
  refine ⟨∑ C ∈ A.powerset, (∏ a ∈ C, 2 / |X.widths (row s) a|) * ∑ ζ, |e C ζ|, fun ζ ω => ?_⟩
  unfold sideH
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using wP_bound X s x C ω)
    (Finset.single_le_sum (f := fun ζ => |e C ζ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ζ))
    (abs_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_two (abs_nonneg _))

private theorem sideH_past (A : Finset (OffIndex s)) (S' : Spine (OffName s))
    (T' : Fin k → OffTree s) (F : ℕ → Configuration X.D.N → Configuration X.D.N → ℝ)
    {p : Level} (hp : ∀ a, X.offOld s x a ≤ p) (ζ : SideOutcome X.D.N S') :
    Measurable[brownianPast X.D p] (sideH X s x i j A S' T' F ζ) := by
  unfold sideH
  exact Finset.measurable_sum _ (fun C _ =>
    ((wP_past X s x C hp).mul_const _).const_mul _)

private theorem value_diff (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times)
    (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) :
    let S' := S.retimeClocks σ
    let T' := fun m => (T m).retimeClocks σ
    let F := sitePairPayoff X.D (physicalFork S' (X.offEnd s false x) T')
    let u (t : Level) (ζ : SideOutcome X.D.N S') (l : Fin k) :=
      compactArm X.D t (T' l) (armProduct X.D S' T' {i,j} markLeft markRight F l ζ)
    B.value R true x σ - B.value R false x σ =
      ∑ ζ, ∑ J ∈ (usedChildren T' {i,j} markLeft markRight).powerset with 2 ≤ J.card,
        ∫ ω, (trialSideMass X.D S' ζ ω * sideH X s x i j (B.hits R) S' T' F ζ ω) *
          incrementProduct (usedChildren T' {i,j} markLeft markRight) J
            (u (X.offEnd s true x) ζ) (u (X.offEnd s false x) ζ) ω ∂physicalLaw X.D := by
  intro S' T' F u
  have hsame := payoff_same h hf σ (X.offEnd s true x) (X.offEnd s false x)
  have hH : sideH X s x i j (B.hits R) S' T'
      (sitePairPayoff X.D (physicalFork S' (X.offEnd s true x) T')) =
      sideH X s x i j (B.hits R) S' T' F := by
    funext ζ ω
    unfold sideH
    rw [exteriorProduct_congr hsame]
  rw [value_eq hC hs h hf hx σ true h1, value_eq hC hs h hf hx σ false h0,
    armProduct_congr hsame, hH]
  have hold : ∀ a, X.offOld s x a ≤ X.offEnd s false x := fun a => (old_lt_end hC hs hx a).le
  have o0 := physical_frame_order _ _ _ (ordered_fork hf h0).2
  have o1 := physical_frame_order _ _ _ (ordered_fork hf h1).2
  obtain ⟨L, hL⟩ := sideH_bound (X := X) (x := x) (i := i) (j := j) (B.hits R) S' T' F
  exact weighted_change X.D S' o0.1 o0.2.1 end_mono T' o0.2.2 o1.2.2 i j F
    (sideH X s x i j (B.hits R) S' T' F)
    (sideH_past (X := X) (x := x) (i := i) (j := j) (B.hits R) S' T' F hold) hL

end ValueEq

section Inner

private theorem test_eq_offPoly {P : Parameters} (X : Sample P) :
    ∀ (t : History.Word) (x : ℝ) (w : JointName t.length → Configuration X.D.N),
      X.test t x w = X.offPoly t x (fun a => X.charge t a x w)
  | [], _, _ => rfl
  | e :: t, x, w => by
    simp only [Sample.test, Sample.offPoly, Sample.extend]
    rw [test_eq_offPoly X t x (Sample.prev w)]
    congr 2
    · congr 1
      funext a
      simp only [Sample.charge, Sample.prev, Sample.past, Sample.offsets, Sample.widths,
        Fin.snoc_castSucc]
      rfl
    · simp only [Sample.charge, Sample.past, Sample.offsets, Sample.widths, Fin.snoc_last,
        Sample.mark]

variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {x : ℝ}

private theorem offCoeff_empty (w : JointName (row s).length → Configuration X.D.N) :
    X.offCoeff s x ∅ w = X.test (row s) x w := by
  unfold Sample.offCoeff
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
    pow_zero, one_mul, Finset.notMem_empty, ite_false]
  exact (test_eq_offPoly X (row s) x w).symm

private theorem value_inner (U : OffTree s) (hU : U.orderedForks)
    (hL : U.labels = (active (O := JointName (row s).length) ({i,j} : Labels)).val) :
    X.offMoment s x i j ∅ U = productMoment X.D X.ht.1 (X.test (row s) x) {i,j} U := by
  have hn : U.labels.Nodup := hL ▸ Finset.nodup _
  have hx : (Sum.inl (offL s) : OffName s) ∈ U.labels := by rw [hL]; exact active_original _ _
  have hVf : U.forward 0 := Sites.forward 0 U (Deletion.from_strict hU)
  have hcount : ∀ z ∈ active (O := JointName (row s).length) ({i,j} : Labels),
      @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) z U.labels = 1 := by
    intro z hz
    have hm : z ∈ U.labels := by rw [hL]; exact hz
    convert Multiset.count_eq_one_of_mem hn hm
  unfold Sample.offMoment
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
    Finset.prod_empty, Finset.sdiff_empty, mul_one]
  rw [clippedAnchorNamed_eq _ _ _ _ U hVf _ _ _ hn hx,
    CompactTree.anchoredNamed_one _ _ _ _ U hVf hn hx _ _ hcount]
  unfold productMoment CompactTree.namedEval
  apply integral_congr_ae (.of_forall fun σ => ?_)
  have hr : ∀ n ∈ active (O := JointName (row s).length) ({i,j} : Labels),
      readAssignment (readNames (active ({i,j} : Labels)) (shapeOf U).1 σ) n =
        (shapeOf U).1.readName σ n := fun n hn => (read_mem _ hn).trans rfl
  have hold : old (readAssignment (readNames (active ({i,j} : Labels)) (shapeOf U).1 σ)) =
      old ((shapeOf U).1.readName σ) := funext fun o => hr _ (active_original _ o)
  dsimp only
  rw [hold, offCoeff_empty]
  congr 1
  refine Finset.prod_congr rfl (fun m hm => ?_)
  unfold markedFluctuation atPair
  rw [hr _ ((active_mark _ m false).mpr hm), hr _ ((active_mark _ m true).mpr hm)]

private theorem inner_move (h : R ∈ B.list) (hin : B.inner R) (hx : x ∈ X.region) (σ : Times)
    (hal : B.aligned x σ) :
    B.move R x σ = pairMovement X.D X.ht.1 X.Q (offL s) (offR s) (X.test (row s) x)
      R i j B.p (X.offEnd s true x) σ := by
  obtain ⟨k, S, T, r, t, hf, hb⟩ := hin
  have hA : B.hits R = ∅ := inner_hits hf hb
  have hσp : σ B.p = X.offEnd s false x :=
    (hal B.p (Finset.mem_insert_of_mem history_pivot)).trans (B.now x hx)
  have h0 : B.atEnd false x σ = σ := by
    unfold OffPanel.atEnd; rw [← hσp, Function.update_eq_self]
  have hL (τ : Times) : (R.tree.retimeClocks τ).labels = (active ({i,j} : Labels)).val := by
    rw [CompactTree.retime_labels]; exact route_labels h
  unfold OffPanel.move pairMovement
  simp only [OffPanel.ordered, h0]
  rw [show B.atEnd true x σ = Function.update σ B.p (X.offEnd s true x) from rfl]
  by_cases hc : StrictAt 0 (R.tree.retimeClocks σ) ∧
      StrictAt 0 (R.tree.retimeClocks (Function.update σ B.p (X.offEnd s true x)))
  · rw [ite_eq_left hc, ite_eq_left hc]
    unfold OffPanel.factor OffPanel.value
    rw [hA, h0, show B.atEnd true x σ = Function.update σ B.p (X.offEnd s true x) from rfl,
      value_inner _ hc.1.2 (hL _), value_inner _ hc.2.2 (hL _)]
  · rw [ite_eq_right hc, ite_eq_right hc]

end Inner

section Used
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {x : ℝ} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private theorem twoUsed_retime (σ : Times) {r t : Fin k} :
    TwoUsed (fun m => (T m).retimeClocks σ) markLeft markRight i j r t ↔
      TwoUsed T markLeft markRight i j r t := by
  constructor <;> intro h
  · exact ⟨by simpa only [pairChild_retime] using h.left,
      by simpa only [pairChild_retime] using h.right, h.diff⟩
  · exact ⟨by simpa only [pairChild_retime] using h.left,
      by simpa only [pairChild_retime] using h.right, h.diff⟩

private theorem two_of_card {Y : Type} {m : ℕ} {U : Fin m → CompactTree Y} {a b : ℕ → Y} {i j : ℕ}
    (hn : ¬∃ r t, TwoUsed U a b i j r t) {J : Finset (Fin m)}
    (hJ : J ⊆ usedChildren U ({i,j} : Labels) a b) (h2 : 2 ≤ J.card) : False := by
  obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp h2
  have hr' := hJ hr
  have ht' := hJ ht
  simp only [usedChildren, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hr' ht'
  obtain ⟨m, hm, hmr⟩ := hr'
  obtain ⟨m', hm', hmt⟩ := ht'
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
  · exact hrt (Option.some.inj (hmr.symm.trans hmt))
  · exact hn ⟨r, t, hmr, hmt, hrt⟩
  · exact hn ⟨t, r, hmt, hmr, hrt.symm⟩
  · exact hrt (Option.some.inj (hmr.symm.trans hmt))

private theorem used_pair {Y : Type} {m : ℕ} {U : Fin m → CompactTree Y} {a b : ℕ → Y} {i j : ℕ}
    {r t : Fin m} (hu : TwoUsed U a b i j r t) : usedChildren U ({i,j} : Labels) a b = {r,t} := by
  ext l
  simp only [usedChildren, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, hml⟩
    rcases hm with rfl | rfl
    · exact Or.inl (Option.some.inj (hml.symm.trans hu.left))
    · exact Or.inr (Option.some.inj (hml.symm.trans hu.right))
  · rintro (rfl | rfl)
    · exact ⟨i, Or.inl rfl, hu.left⟩
    · exact ⟨j, Or.inr rfl, hu.right⟩

private theorem arm_first {Y : Type} {D : Trial} {S0 : Spine Y} {m : ℕ} {U : Fin m → CompactTree Y}
    {a b : ℕ → Y} {i j : ℕ} {r t : Fin m} (hu : TwoUsed U a b i j r t)
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ) (ζ : SideOutcome D.N S0) :
    armProduct D S0 U ({i,j} : Labels) a b F r ζ = armPair D S0 U r (a i) (b i) (F i) ζ := by
  have he : ({i,j} : Labels).filter (fun w => pairChild U (a w) (b w) = some r) = {i} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e | rfl, hl⟩
      · exact e
      exact (hu.diff (Option.some.inj (hl.symm.trans hu.right))).elim
    rintro rfl
    exact ⟨Or.inl rfl, hu.left⟩
  funext z
  rw [armProduct, he, Finset.prod_singleton]
  rfl

private theorem arm_second {Y : Type} {D : Trial} {S0 : Spine Y} {m : ℕ} {U : Fin m → CompactTree Y}
    {a b : ℕ → Y} {i j : ℕ} {r t : Fin m} (hu : TwoUsed U a b i j r t)
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ) (ζ : SideOutcome D.N S0) :
    armProduct D S0 U ({i,j} : Labels) a b F t ζ = armPair D S0 U t (a j) (b j) (F j) ζ := by
  rw [Finset.pair_comm]
  exact arm_first hu.swap F ζ

private theorem move_zero (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hx : x ∈ X.region)
    (hno : ∀ (k : ℕ) (S : Spine (OffName s)) (T : Fin k → OffTree s), B.frame R S T →
      ¬∃ r t, TwoUsed T markLeft markRight i j r t)
    (σ : Times) : B.move R x σ = 0 := by
  unfold OffPanel.move
  split_ifs with hc
  · obtain ⟨k, S, T, hf⟩ := frame_of_strict B h hc.1
    have hd := value_diff hC hs h hf hx σ hc.1 hc.2
    dsimp only at hd
    have hn : ¬∃ r t, TwoUsed (fun m => (T m).retimeClocks σ) markLeft markRight i j r t := by
      rintro ⟨r, t, ht⟩
      exact hno k S T hf ⟨r, t, (twoUsed_retime σ).mp ht⟩
    have hd' : B.value R true x σ - B.value R false x σ = 0 := by
      rw [hd]
      refine Finset.sum_eq_zero (fun ζ _ => Finset.sum_eq_zero (fun J hJ => ?_))
      have hJ' := Finset.mem_filter.mp hJ
      exact (two_of_card hn (Finset.mem_powerset.mp hJ'.1) hJ'.2).elim
    rw [hd', mul_zero]
  · rfl

private theorem integrateSlots_zero (ν : Measure ClockLevel) (l : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun _ => (0:ℝ)) l σ = 0 := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih => simp only [integrateSlots, ih, integral_zero]

private theorem vanish_of (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hno : ∀ (k : ℕ) (S : Spine (OffName s)) (T : Fin k → OffTree s), B.frame R S T →
      ¬∃ r t, TwoUsed T markLeft markRight i j r t) : B.vanish R := by
  unfold OffPanel.vanish
  have hm : MeasurableSet X.region := retainedRegion_measurable _ _ _ _ _ _
  change ∀ᵐ x ∂(volume.restrict X.region), _
  refine ae_restrict_of_forall_mem hm (fun x hx => ?_)
  unfold OffPanel.moving OffPanel.read
  have e : B.move R x = fun _ => 0 := funext (move_zero hC hs h hx hno)
  rw [e, integrateSlots_zero]

private theorem two_value (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times)
    (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) {r t : Fin k}
    (hu : TwoUsed T markLeft markRight i j r t) :
    let S' := S.retimeClocks σ
    let T' := fun m => (T m).retimeClocks σ
    let F := sitePairPayoff X.D (physicalFork S' (X.offEnd s false x) T')
    B.value R true x σ - B.value R false x σ =
      ∑ ζ, ∫ ω, (trialSideMass X.D S' ζ ω * sideH X s x i j (B.hits R) S' T' F ζ ω) *
        (armDelta X.D S' T' r (markLeft i) (markRight i) (F i) ζ (X.offEnd s false x)
            (X.offEnd s true x) ω *
          armDelta X.D S' T' t (markLeft j) (markRight j) (F j) ζ (X.offEnd s false x)
            (X.offEnd s true x) ω) ∂physicalLaw X.D := by
  intro S' T' F
  have hu' : TwoUsed (fun m => (T m).retimeClocks σ) markLeft markRight i j r t :=
    (twoUsed_retime σ).mpr hu
  rw [value_diff hC hs h hf hx σ h0 h1]
  dsimp only
  rw [used_pair hu']
  have hP : ({r,t} : Finset (Fin k)).powerset.filter (fun J => 2 ≤ J.card) = {{r,t}} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hJ, h2⟩
      exact Finset.eq_of_subset_of_card_le hJ (by rw [Finset.card_pair hu'.diff]; exact h2)
    · rintro rfl
      exact ⟨subset_rfl, by rw [Finset.card_pair hu'.diff]⟩
  rw [hP]
  simp only [Finset.sum_singleton]
  refine Finset.sum_congr rfl (fun ζ _ => integral_congr_ae (.of_forall fun ω => ?_))
  dsimp only
  rw [two_increments hu'.diff, arm_first hu' F ζ, arm_second hu' F ζ]
  rfl

end Used

section Side
variable {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)

private instance pathLaw_prob (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold Path.law
  infer_instance

private def cs (C : Finset (OffIndex s)) (ω : Path.Point X.D) : ℝ :=
  ∏ a ∈ C, centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a

private theorem exterior_two {Y : Type} {D : Trial} {S0 : Spine Y} {m : ℕ}
    {U : Fin m → CompactTree Y} {a b : ℕ → Y} {i j : ℕ} {r t : Fin m} (hu : TwoUsed U a b i j r t)
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ) (G : (Y → Configuration D.N) → ℝ)
    (ζ : SideOutcome D.N S0) :
    exteriorProduct D S0 U ({i,j} : Labels) a b F G ζ = G (sideSpin D S0 ζ) := by
  have he : ({i,j} : Labels).filter (fun w => pairChild U (a w) (b w) = none) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [hu.left]; simp
    · rw [Finset.mem_singleton.mp hw, hu.right]; simp
  rw [exteriorProduct, he, Finset.prod_empty, mul_one]

private theorem sideH_two {k : ℕ} {i j : ℕ} (A : Finset (OffIndex s)) (S' : Spine (OffName s))
    {T' : Fin k → OffTree s} {r t : Fin k} (hu : TwoUsed T' markLeft markRight i j r t)
    (F : ℕ → Configuration X.D.N → Configuration X.D.N → ℝ) (ζ : SideOutcome X.D.N S')
    (ω : SKUpper.Sample X.D) :
    sideH X s x i j A S' T' F ζ ω =
      ∑ C ∈ A.powerset, (-1:ℝ)^C.card * (wP X s x C ω * gC X s x A C (sideSpin X.D S' ζ)) := by
  unfold sideH
  simp only [exterior_two hu]

private theorem offSide_expand (A : Finset (OffIndex s)) (S' : Spine (OffName s))
    (ω : Path.Point X.D) (ζ : SideOutcome X.D.N S') :
    X.offSide s x A S' ω ζ =
      ∑ C ∈ A.powerset, (-1:ℝ)^C.card * (cs X s x C ω * gC X s x A C (sideSpin X.D S' ζ)) := by
  unfold Sample.offSide Sample.offNoise cs gC
  dsimp only
  have hp := Finset.prod_add
    (fun a => -(centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a))
    (fun a => X.charge (row s) a x (old (sideSpin X.D S' ζ))) A
  have hp' : (∏ a ∈ A, (X.charge (row s) a x (old (sideSpin X.D S' ζ)) -
      centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a)) =
      ∏ a ∈ A, (-(centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a) +
        X.charge (row s) a x (old (sideSpin X.D S' ζ))) :=
    Finset.prod_congr rfl (fun a _ => by ring)
  rw [hp', hp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  rw [Finset.prod_neg]
  ring

private theorem wP_cs_ae :
    ∀ᵐ ω ∂Path.law X.D, ∀ C : Finset (OffIndex s), wP X s x C ω = cs X s x C ω := by
  have h : ∀ᵐ ω ∂Path.law X.D, ∀ a : OffIndex s,
      pathPairRead X.D (X.offOld s x a) (centeredDrawOverlap X.D (X.offOld s x a)) ω =
        centeredSelf X.D (X.offOld s x a) ω := by
    rw [ae_all_iff]
    intro a
    exact pathPairRead_centered X.D X.ht.1 _
  filter_upwards [h] with ω hω C
  unfold wP cs pw
  exact Finset.prod_congr rfl (fun a _ => by rw [hω a])

private theorem ae_path {D : Trial} {p : Path.Point D → Prop} (h : ∀ᵐ ω ∂physicalLaw D, p ω) :
    ∀ᵐ ω ∂Path.law D, p ω := by
  change ∀ᵐ ω ∂(physicalLaw D).completion, p ω
  rw [Measure.ae_completion]
  exact h

private theorem mass_meas {Y : Type} (D : Trial) (S0 : Spine Y) (ζ : SideOutcome D.N S0) :
    Measurable (trialSideMass D S0 ζ) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S0.sideShape
  exact ((S0.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal

private theorem armDelta_regular {Y : Type} (D : Trial) {k : ℕ}
    (S : Spine Y) (T : Fin k → CompactTree Y) (r : Fin k) (a b : Y)
    (f : Configuration D.N → Configuration D.N → ℝ) (ζ : SideOutcome D.N S) (q p : Level) :
    Measurable (armDelta D S T r a b f ζ q p) ∧
      MemLp (armDelta D S T r a b f ζ q p) ⊤ (physicalLaw D) :=
  ⟨(armProjection_measurable D p _ _ _).sub (armProjection_measurable D q _ _ _),
    (armProjection_memLp D p _ _ _).sub (armProjection_memLp D q _ _ _)⟩

private theorem weighted_arm_reads {Y : Type} (D : Trial) (S : Spine Y)
    {H A B : SideOutcome D.N S → SKUpper.Sample D → ℝ}
    {E F : SideOutcome D.N S → Path.Point D → ℝ}
    (hH : ∀ ζ, Measurable (H ζ)) {L : ℝ} (hL : ∀ ζ ω, |H ζ ω| ≤ L)
    (hA : ∀ ζ, Measurable (A ζ) ∧ MemLp (A ζ) ⊤ (physicalLaw D))
    (hB : ∀ ζ, Measurable (B ζ) ∧ MemLp (B ζ) ⊤ (physicalLaw D))
    (hE : ∀ ζ, ∀ᵐ ω ∂physicalLaw D, A ζ ω = E ζ ω)
    (hF : ∀ ζ, ∀ᵐ ω ∂physicalLaw D, B ζ ω = F ζ ω) :
    (∑ ζ, ∫ ω, (trialSideMass D S ζ ω * H ζ ω) * (A ζ ω * B ζ ω) ∂physicalLaw D) =
      ∫ ω, ∑ ζ, (trialSideMass D S ζ ω * H ζ ω) * (E ζ ω * F ζ ω) ∂Path.law D := by
  let f (ζ : SideOutcome D.N S) (ω : SKUpper.Sample D) :=
    (trialSideMass D S ζ ω * H ζ ω) * (A ζ ω * B ζ ω)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hI (ζ) : Integrable (f ζ) (physicalLaw D) :=
    (Delay.bounded_mul (Delay.bounded_mul (sideMass_memLp' D S ζ)
      (MemLp.of_bound (hH ζ).aestronglyMeasurable L (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hL ζ ω)))
      (Delay.bounded_mul (hA ζ).2 (hB ζ).2)).integrable le_top
  have hfm : Measurable (fun ω => ∑ ζ, f ζ ω) :=
    Finset.measurable_sum _ fun ζ _ => ((mass_meas D S ζ).mul (hH ζ)).mul ((hA ζ).1.mul (hB ζ).1)
  change (∑ ζ, ∫ ω, f ζ ω ∂physicalLaw D) = _
  rw [← integral_finsetSum _ (fun ζ _ => hI ζ), ← Thermal.integralCompletion _ hfm]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun ζ => ae_path (hE ζ)),
    ae_all_iff.mpr (fun ζ => ae_path (hF ζ))] with ω hEω hFω
  exact Finset.sum_congr rfl (fun ζ _ => by unfold f; rw [hEω ζ, hFω ζ])

private theorem hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn

end Side

section Double
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {x : ℝ} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private theorem double_read (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times)
    (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) {r t : Fin k} (hrt : r ≠ t)
    {u v : OffName s} (he : OutsideOne S T i r u) (hl : OutsideOne S T j t v) :
    B.value R true x σ - B.value R false x σ =
      X.offTwo s x (B.hits R) (S.retimeClocks σ) u v := by
  have hn0 := fork_nodup h hf σ (X.offEnd s false x)
  have ho1 := (ordered_fork hf h1).2
  have he' := he.retime σ
  have hl' := hl.retime σ
  have hu' : TwoUsed (fun m => (T m).retimeClocks σ) markLeft markRight i j r t :=
    ⟨(he'.evidence hn0).1, (hl'.evidence hn0).1, hrt⟩
  have hu : TwoUsed T markLeft markRight i j r t := (twoUsed_retime σ).mp hu'
  rw [two_value hC hs h hf hx σ h0 h1 hu]
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (S.retimeClocks σ).sideShape
  have hold : ∀ a, X.offOld s x a ≤ X.offEnd s false x := fun a => (old_lt_end hC hs hx a).le
  set F := sitePairPayoff X.D (physicalFork (S.retimeClocks σ) (X.offEnd s false x)
    (fun m => (T m).retimeClocks σ))
  set H := sideH X s x i j (B.hits R) (S.retimeClocks σ) (fun m => (T m).retimeClocks σ) F
  obtain ⟨L, hL⟩ := sideH_bound (X := X) (x := x) (i := i) (j := j) (B.hits R) (S.retimeClocks σ)
    (fun m => (T m).retimeClocks σ) F
  have hHm (ζ : SideOutcome X.D.N (S.retimeClocks σ)) : Measurable (H ζ) :=
    (sideH_past (X := X) (x := x) (i := i) (j := j) (B.hits R) _ _ F hold ζ).mono
      (vectorSpinPast_le _ _) le_rfl
  rw [weighted_arm_reads X.D (S.retimeClocks σ) hHm hL
    (fun ζ => armDelta_regular X.D _ _ r _ _ (F i) ζ _ _)
    (fun ζ => armDelta_regular X.D _ _ t _ _ (F j) ζ _ _)
    (OutsideOne.armDelta X.D (hN2 X) X.ht.1 end_mono ho1 hn0 he')
    (OutsideOne.armDelta X.D (hN2 X) X.ht.1 end_mono ho1 hn0 hl')]
  unfold Sample.offTwo
  apply integral_congr_ae
  filter_upwards [wP_cs_ae X s x] with ω hω
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl (fun ζ _ => ?_)
  rw [smul_eq_mul, show ((exteriorSideKernel X.D (S.retimeClocks σ)) ω).real {ζ} =
    trialSideMass X.D (S.retimeClocks σ) ζ ω from rfl]
  unfold Sample.offInc
  rw [offSide_expand]
  have hω' : ∀ C : Finset (OffIndex s), wP X s x C ω = cs X s x C ω := hω
  simp only [H, sideH_two X s x (B.hits R) (S.retimeClocks σ) hu' F ζ ω]
  simp only [hω']
  ring

end Double

section Combo
variable {Y : Type}

private theorem combo_read (D : Trial) (hρ : 0 < D.ρ) (S0 : Spine Y) (hS : S0.sideOrdered) (u : Y)
    (hu : S0.labels.count u = 1) {ι : Type} (A : Finset ι) (c : ι → SKUpper.Sample D → ℝ)
    (g : ι → SideOutcome D.N S0 → ℝ) (q p : Level) :
    ∀ᵐ ω : Path.Point D ∂Path.law D,
      (∑ ζ, trialSideMass D S0 ζ ω * (∑ C ∈ A, c C ω * g C ζ) *
        terminalIncrement D q p (ω, sideSpin D S0 ζ u)) =
      averagedExteriorIncrement D (exteriorDeparture 0 S0 u) q p
        (fun y => ∑ C ∈ A, c C y.1 * sideExteriorWeight D S0 u (g C) y) ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S0.sideShape
  have hb (C : ι) : ∀ ζ, |g C ζ| ≤ ∑ ζ', |g C ζ'| := fun ζ =>
    Finset.single_le_sum (f := fun ζ' => |g C ζ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ζ)
  have hall : ∀ᵐ ω : Path.Point D ∂Path.law D, ∀ C ∈ A,
      (∑ ζ, trialSideMass D S0 ζ ω * g C ζ * terminalIncrement D q p (ω, sideSpin D S0 ζ u)) =
        averagedExteriorIncrement D (exteriorDeparture 0 S0 u) q p
          (sideExteriorWeight D S0 u (g C)) ω :=
    (Filter.eventually_all_finset A).mpr (fun C _ =>
      sideExteriorWeight_read_eq D hρ S0 hS 0 u hu (g C) (hb C) q p)
  filter_upwards [hall] with ω hω
  have hl : (∑ ζ, trialSideMass D S0 ζ ω * (∑ C ∈ A, c C ω * g C ζ) *
      terminalIncrement D q p (ω, sideSpin D S0 ζ u)) =
      ∑ C ∈ A, c C ω * ∑ ζ, trialSideMass D S0 ζ ω * g C ζ *
        terminalIncrement D q p (ω, sideSpin D S0 ζ u) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun ζ _ => ?_))
    ring
  rw [hl, Finset.sum_congr rfl (fun C hC => congrArg (c C ω * ·) (hω C hC))]
  unfold averagedExteriorIncrement
  simp only [Path.read_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun C _ => Finset.sum_congr rfl (fun σ _ => ?_))
  ring

end Combo

section Single
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} {B : OffPanel X s i j}
  {R : OffRoute s} {x : ℝ} {k : ℕ} {S : Spine (OffName s)} {T : Fin k → OffTree s}

private theorem single_value (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times)
    (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) {r t : Fin k} (hrt : r ≠ t)
    {u : OffName s} {mo mi : ℕ} (hmo : (mo = i ∧ mi = j) ∨ (mo = j ∧ mi = i))
    (he : OutsideOne S T mo r u) (hl : Inside T mi t) :
    let S' := S.retimeClocks σ
    let T' := fun m => (T m).retimeClocks σ
    let F := sitePairPayoff X.D (physicalFork S' (X.offEnd s false x) T')
    B.value R true x σ - B.value R false x σ =
      ∑ ζ, ∫ ω, (trialSideMass X.D S' ζ ω * sideH X s x i j (B.hits R) S' T' F ζ ω) *
        (armDelta X.D S' T' r (markLeft mo) (markRight mo) (F mo) ζ (X.offEnd s false x)
            (X.offEnd s true x) ω *
          armDelta X.D S' T' t (markLeft mi) (markRight mi) (F mi) ζ (X.offEnd s false x)
            (X.offEnd s true x) ω) ∂physicalLaw X.D := by
  intro S' T' F
  have hn0 := fork_nodup h hf σ (X.offEnd s false x)
  have he' := he.retime σ
  have hl' := hl.retime σ
  have hc := Internal.child hl' (Cubic.forest_nodup hn0)
  have hev := (he'.evidence hn0).1
  rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu' : TwoUsed T' markLeft markRight mo mi r t := ⟨hev, hc, hrt⟩
    exact two_value hC hs h hf hx σ h0 h1 ((twoUsed_retime σ).mp hu')
  · have hu' : TwoUsed T' markLeft markRight mi mo t r := ⟨hc, hev, hrt.symm⟩
    rw [two_value hC hs h hf hx σ h0 h1 ((twoUsed_retime σ).mp hu')]
    refine Finset.sum_congr rfl (fun ζ _ => integral_congr_ae (.of_forall fun ω => ?_))
    change _ * (_ * _) = _ * (_ * _)
    rw [mul_comm (armDelta X.D S' T' t _ _ _ ζ _ _ ω)]

private theorem single_read (hC : X.Charts) (hs : s.length < X.d) (h : R ∈ B.list)
    (hf : B.frame R S T) (hx : x ∈ X.region) (σ : Times)
    (h0 : B.ordered R false x σ) (h1 : B.ordered R true x σ) {r t : Fin k} (hrt : r ≠ t)
    {u : OffName s} {mo mi : ℕ} (hmo : (mo = i ∧ mi = j) ∨ (mo = j ∧ mi = i))
    (he : OutsideOne S T mo r u) (hl : Inside T mi t) :
    X.offEnd s true x < σ (internalTime (T t) mi) ∧
    MemLp (X.offOne s x (B.hits R) (S.retimeClocks σ) u) ⊤ (Path.law X.D) ∧
    (∫ ω, X.offOne s x (B.hits R) (S.retimeClocks σ) u ω ∂Path.law X.D) = 0 ∧
    B.value R true x σ - B.value R false x σ =
      ∫ ω, X.offOne s x (B.hits R) (S.retimeClocks σ) u ω *
        planted X.D (σ (internalTime (T t) mi)) ω ∂Path.law X.D := by
  have hN := hN2 X
  have ht := X.ht.1
  have hn0 := fork_nodup h hf σ (X.offEnd s false x)
  have ho0 := (ordered_fork hf h0).2
  have ho1 := (ordered_fork hf h1).2
  have he' := he.retime σ
  have hl' := hl.retime σ
  have hw : internalTime ((T t).retimeClocks σ) mi = σ (internalTime (T t) mi) := Internal.clock hl σ
  have hstrict : X.offEnd s true x < σ (internalTime (T t) mi) := by
    rw [← hw]
    exact child_after (S.retimeClocks σ) _ (fun m => (T m).retimeClocks σ) ho1 t
      (Internal.mem hl' (Cubic.forest_nodup (fork_nodup h hf σ (X.offEnd s true x))))
  have o0 := physical_frame_order _ _ _ ho0
  have hSide : (S.retimeClocks σ).sideOrdered :=
    ((Spine.clockOrdered_plug _ 0 _).mp (Sites.forward 0 _ (Deletion.from_strict ho0))).2.1
  have hcount : @Multiset.count _ (fun a b => Classical.propDecidable (a = b)) u
      (S.retimeClocks σ).labels = 1 := by
    convert he'.exterior_unique hn0
  have hCut : (S.retimeClocks σ).cut 0 < X.offEnd s false x :=
    (S.retimeClocks σ).cut_lt_of_strict_plug_fork 0 _ _ ho0 (fun hh => by
      have hmem := he'.exterior
      rw [hh] at hmem
      simp [Spine.labels] at hmem)
  have hzq : exteriorDeparture 0 (S.retimeClocks σ) u ≤ X.offEnd s false x :=
    ((exteriorDeparture_le_cut _ o0.1 u).trans_lt hCut).le
  have hold : ∀ a, X.offOld s x a ≤ X.offEnd s false x := fun a => (old_lt_end hC hs hx a).le
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (S.retimeClocks σ).sideShape
  let c (C : Finset (OffIndex s)) (ω : SKUpper.Sample X.D) : ℝ := (-1:ℝ)^C.card * wP X s x C ω
  let g (C : Finset (OffIndex s)) (ζ : SideOutcome X.D.N (S.retimeClocks σ)) : ℝ :=
    gC X s x (B.hits R) C (sideSpin X.D (S.retimeClocks σ) ζ)
  let G' : Path.Branch X.D → ℝ := fun y => ∑ C ∈ (B.hits R).powerset,
    c C y.1 * sideExteriorWeight X.D (S.retimeClocks σ) u (g C) y
  let Z := averagedExteriorIncrement X.D (exteriorDeparture 0 (S.retimeClocks σ) u)
    (X.offEnd s false x) (X.offEnd s true x) G'
  have hcm (C : Finset (OffIndex s)) : Measurable (c C) :=
    ((wP_past X s x C hold).mono (vectorSpinPast_le _ _) le_rfl).const_mul _
  have hGq : ∀ σ' : Configuration X.D.N,
      Measurable[Path.past X.D (X.offEnd s false x)] (fun ω => G' (ω, σ')) := by
    intro σ'
    refine Finset.measurable_sum _ (fun C _ => ?_)
    exact (((wP_past X s x C hold).mono (Energy.rawPast_le X.D hN ht _) le_rfl).const_mul _).mul
      (sideExteriorWeight_adapted X.D hN ht _ o0.1 o0.2.1 u (g C) σ')
  have hGm : Measurable G' := by
    refine Finset.measurable_sum _ (fun C _ => ?_)
    exact (((hcm C).comp (Path.measurable_sample X.D)).comp measurable_fst).mul
      (sideExteriorWeight_measurable X.D hN ht _ o0.1 o0.2.1 u (g C))
  have hgb (C : Finset (OffIndex s)) : ∀ ζ, |g C ζ| ≤ ∑ ζ', |g C ζ'| := fun ζ =>
    Finset.single_le_sum (f := fun ζ' => |g C ζ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ζ)
  have hGb : ∀ y, |G' y| ≤ ∑ C ∈ (B.hits R).powerset,
      (∏ a ∈ C, 2 / |X.widths (row s) a|) * ∑ ζ', |g C ζ'| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using wP_bound X s x C y.1)
      (sideExteriorWeight_abs_le X.D _ u (g C) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hgb C) y)
      (abs_nonneg _) (Finset.prod_nonneg fun _ _ => div_nonneg zero_le_two (abs_nonneg _))
  have hZ : MemLp Z ⊤ (Path.law X.D) := averagedExteriorIncrement_memLp X.D hN ht _ _ _ hGm hGb
  have hZp := averagedExteriorIncrement_known X.D hN ht hzq end_mono hGq
  have hZ0 := averagedExteriorIncrement_condExp_zero X.D hN ht hzq end_mono hGq hGb
  have hcombo := combo_read X.D ht (S.retimeClocks σ) hSide u hcount (B.hits R).powerset c g
    (X.offEnd s false x) (X.offEnd s true x)
  have hFZ : X.offOne s x (B.hits R) (S.retimeClocks σ) u =ᵐ[Path.law X.D] Z := by
    filter_upwards [hcombo, wP_cs_ae X s x] with ω e1 e2
    have e2' : ∀ C : Finset (OffIndex s), wP X s x C ω = cs X s x C ω := e2
    refine Eq.trans ?_ e1
    unfold Sample.offOne
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl (fun ζ _ => ?_)
    rw [smul_eq_mul, show ((exteriorSideKernel X.D (S.retimeClocks σ)) ω).real {ζ} =
      trialSideMass X.D (S.retimeClocks σ) ζ ω from rfl, offSide_expand]
    simp only [c, g, e2']
    unfold Sample.offInc
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun C _ => ?_)
    ring
  refine ⟨hstrict, (memLp_congr_ae hFZ).2 hZ, ?_, ?_⟩
  · rw [integral_congr_ae hFZ, ← integral_condExp (Path.pastLe hN ht (X.offEnd s false x))]
    exact integral_eq_zero_of_ae hZ0
  let S' := S.retimeClocks σ
  let T' := fun m => (T m).retimeClocks σ
  let F := sitePairPayoff X.D (physicalFork S' (X.offEnd s false x) T')
  let H := sideH X s x i j (B.hits R) S' T' F
  obtain ⟨L, hL⟩ := sideH_bound (i := i) (j := j) (X := X) (x := x) (B.hits R) S' T' F
  have hHm (ζ : SideOutcome X.D.N S') : Measurable (H ζ) :=
    (sideH_past (i := i) (j := j) (X := X) (x := x) (B.hits R) S' T' F hold ζ).mono
      (vectorSpinPast_le _ _) le_rfl
  have hu : TwoUsed T' markLeft markRight mo mi r t :=
    ⟨(he'.evidence hn0).1, hl'.child (Cubic.forest_nodup hn0), hrt⟩
  have hH (ζ : SideOutcome X.D.N S') (ω : SKUpper.Sample X.D) :
      H ζ ω = ∑ C ∈ (B.hits R).powerset, c C ω * g C ζ := by
    have hTwo : ∃ r' t', TwoUsed T' markLeft markRight i j r' t' := by
      rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r, t, hu⟩
      · exact ⟨t, r, hu.swap⟩
    obtain ⟨r', t', hu'⟩ := hTwo
    change sideH X s x i j (B.hits R) S' T' F ζ ω = _
    rw [sideH_two X s x (B.hits R) S' hu' F ζ ω]
    exact Finset.sum_congr rfl (fun C _ => (mul_assoc _ _ _).symm)
  have hLate (ζ : SideOutcome X.D.N S') :
      armDelta X.D S' T' t (markLeft mi) (markRight mi) (F mi) ζ (X.offEnd s false x)
        (X.offEnd s true x) =ᵐ[physicalLaw X.D]
      Moving.forecastDiff hN ht (X.offEnd s false x) (X.offEnd s true x) (σ (internalTime (T t) mi)) := by
    rw [← hw]
    exact inside_forecast X.D hN ht end_mono ho1 hn0 hl' ζ
  rw [single_value hC hs h hf hx σ h0 h1 hrt hmo he hl]
  change (∑ ζ, ∫ ω, (trialSideMass X.D S' ζ ω * H ζ ω) * _ ∂physicalLaw X.D) = _
  rw [weighted_arm_reads X.D S' hHm hL
    (fun ζ => armDelta_regular X.D S' T' r _ _ (F mo) ζ _ _)
    (fun ζ => armDelta_regular X.D S' T' t _ _ (F mi) ζ _ _)
    (OutsideOne.armDelta X.D hN ht end_mono ho1 hn0 he') hLate]
  calc
    _ = ∫ ω, Z ω * Moving.forecastDiff hN ht (X.offEnd s false x) (X.offEnd s true x)
        (σ (internalTime (T t) mi)) ω ∂Path.law X.D := by
      apply integral_congr_ae
      filter_upwards [hcombo] with ω hω
      change _ = Z ω at hω
      rw [← hω, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ζ _ => ?_)
      rw [hH ζ ω]
      exact (mul_assoc _ _ _).symm
    _ = ∫ ω, Z ω * planted X.D (σ (internalTime (T t) mi)) ω ∂Path.law X.D :=
      forecastDiff_pair_centered X.D hN ht _ hZ hZp hZ0
    _ = _ := integral_congr_ae (hFZ.symm.mono fun ω hω => congrArg (· * _) hω)

end Single

public theorem OffReadings : SKSharp.Low.OffReadingsStatement := by
  intro _ P g X _ hC s hs i j hij B R hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : ∃ (k : ℕ) (S : Spine (OffName s)) (T : Fin k → OffTree s) (r t : Fin k),
        B.frame R S T ∧ TwoUsed T markLeft markRight i j r t
    · obtain ⟨k, S, T, r, t, hf, hu⟩ := h
      rcases pair_slots_classify (route_labels hr) (list_mem B hr).2 hf hu with
        hb | ⟨u, he, hl⟩ | ⟨u, hl, he⟩ | ⟨u, v, he, he'⟩
      · exact Or.inr (Or.inl ⟨k, S, T, r, t, hf, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨S, u, _, k, T, r, t, hf, hu.diff, Or.inl ⟨he, hl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨S, u, _, k, T, t, r, hf, hu.diff.symm, Or.inr ⟨he, hl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨S, u, v, k, T, r, t, hf, hu.diff, he, he'⟩))
    · refine Or.inl (vanish_of hC hs hr (fun k S T hf => ?_))
      rintro ⟨r, t, hu⟩
      exact h ⟨k, S, T, r, t, hf, hu⟩
  · intro hi x hx σ ha
    exact inner_move hr hi hx σ ha
  · intro S u v h
    obtain ⟨hAvail, hFree, hNe, hAvoid⟩ := single_struct hr h
    refine ⟨hAvail, hFree, hNe, hAvoid, ?_⟩
    intro x hx σ hc
    obtain ⟨k, T, r, t, hf, hrt, hh⟩ := h
    rcases hh with ⟨he, hl, rfl⟩ | ⟨he, hl, rfl⟩
    · exact single_read hC hs hr hf hx σ hc.2.1 hc.2.2 hrt (Or.inl ⟨rfl, rfl⟩) he hl
    · exact single_read hC hs hr hf hx σ hc.2.1 hc.2.2 hrt (Or.inr ⟨rfl, rfl⟩) he hl
  · rintro S u v ⟨k, T, r, t, hf, hrt, he, hl⟩
    refine ⟨departure_available hr hf he.exterior, departure_available hr hf hl.exterior, ?_⟩
    intro x hx σ hc
    exact double_read hC hs hr hf hx σ hc.2.1 hc.2.2 hrt he hl

end

end SKSharp.Lower.Proofs
