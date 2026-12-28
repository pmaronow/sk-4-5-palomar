module
public import SX.Lower.Statements.Mixed

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

set_option maxHeartbeats 1000000

namespace SKSharp.Low.EqualAux
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.Placement LowerFork Cavity
open SKSharp.Thermal

section Geometry
variable {X : Type}

private theorem ord_append (lower : ClockLevel) (t : CompactTree X)
    (r : CompactForest X) (l : CompactForest X) :
    CompactTree.orderedForest lower (l.append (CompactForest.cons t r)) →
      (∀ q cs, t = CompactTree.fork q cs → lower < q) ∧ CompactTree.orderedForks t := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil =>
    intro h
    simp only [CompactForest.append, CompactTree.orderedForest] at h
    exact ⟨h.1, h.2.1⟩
  | cons u us _ ih =>
    intro h
    simp only [CompactForest.append, CompactTree.orderedForest] at h
    exact ih h.2.2

private theorem stem_before (z : ClockLevel) (cs : CompactForest X) (S : Spine X) :
    CompactTree.orderedForks (S.plug (CompactTree.fork z cs)) → S.stemBefore z := by
  induction S with
  | hole => intro _; trivial
  | fork r L S' R ih =>
    intro h
    have h1 : CompactTree.orderedForest r
        (L.append (CompactForest.cons (S'.plug (CompactTree.fork z cs)) R)) := h
    obtain ⟨hcond, hord'⟩ := ord_append r (S'.plug (CompactTree.fork z cs)) R L h1
    have hS' := ih hord'
    refine ⟨?_, hS'⟩
    cases S' with
    | hole => exact hcond z cs rfl
    | fork r' L' S'' R' =>
      have e := hcond r' (L'.append (CompactForest.cons (S''.plug (CompactTree.fork z cs)) R')) rfl
      exact e.trans hS'.1

private theorem plug_ordered (T : CompactTree X) (S : Spine X) :
    CompactTree.orderedForks (S.plug T) → CompactTree.orderedForks T := by
  induction S with
  | hole => exact id
  | fork r L S' R ih =>
    intro h
    have h1 : CompactTree.orderedForest r
        (L.append (CompactForest.cons (S'.plug T) R)) := h
    exact ih (ord_append r (S'.plug T) R L h1).2

mutual
  private theorem level_ge_tree (x y : X) (a : ClockLevel) (t : CompactTree X)
      (hb : ∀ q cs, t = CompactTree.fork q cs → a < q) (ho : CompactTree.orderedForks t) :
      a ≤ CompactTree.sharedLevel x y t := by
    cases t with
    | leaf A => exact a.property.2
    | fork q cs =>
      have h1 := hb q cs rfl
      have h2 := level_ge_forest x y q cs ho
      exact h1.le.trans h2
  termination_by structural t

  private theorem level_ge_forest (x y : X) (a : ClockLevel) (cs : CompactForest X)
      (ho : CompactTree.orderedForest a cs) :
      a ≤ CompactTree.sharedLevelForest x y a cs := by
    cases cs with
    | nil => exact le_refl _
    | cons t ts =>
      rw [CompactTree.sharedLevelForest]
      split_ifs
      · exact level_ge_tree x y a t ho.1 ho.2.1
      · exact level_ge_forest x y a ts ho.2.2
  termination_by structural cs
end

private theorem level_gt_of_not_sep (x y : X) (p : ClockLevel) (P : CompactForest X)
    (ho : CompactTree.orderedForest p P) (hs : ¬ Scalar.separatedAtFork x y P)
    (hl : ¬ CompactTree.shareLeafForest x y P) :
    p < CompactTree.sharedLevelForest x y p P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact absurd trivial hs
  | cons t ts _ ih =>
    rw [CompactTree.sharedLevelForest]
    split_ifs with hb
    · cases t with
      | leaf A =>
        exact absurd (Or.inl hb) hl
      | fork q cs =>
        have h1 := ho.1 q cs rfl
        have h2 := level_ge_forest x y q cs ho.2.1
        exact lt_of_lt_of_le h1 h2
    · refine ih ho.2.2 ?_ ?_
      · intro hs'
        exact hs ⟨hb, hs'⟩
      · intro hl'
        exact hl (Or.inr hl')

private theorem split_at_fork (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) (ho : (S.plug (.fork p P)).orderedForks)
    (x y : X) (hx : x ∈ (S.plug (.fork p P)).labels) (hy : y ∈ (S.plug (.fork p P)).labels)
    (hxy : x ∈ CompactTree.forestLabels P ∨ y ∈ CompactTree.forestLabels P)
    (hlev : (S.plug (.fork p P)).sharedLevel x y = p)
    (hoff : ¬ (S.plug (.fork p P)).shareLeaf x y) :
    x ∈ CompactTree.forestLabels P ∧ y ∈ CompactTree.forestLabels P ∧
      Scalar.separatedAtFork x y P := by
  have hstem := stem_before p P S ho
  have hlab : (S.plug (.fork p P)).labels = S.labels + CompactTree.forestLabels P := by
    rw [Spine.plug_labels]; rfl
  have hmem : x ∈ CompactTree.forestLabels P ∧ y ∈ CompactTree.forestLabels P := by
    rcases hxy with hxP | hyP
    · refine ⟨hxP, ?_⟩
      by_contra hyP
      have := S.sharedLevel_cross_lt (.fork p P) p hstem hn (x := x) (y := y) hxP hyP hy
      rw [hlev] at this
      exact lt_irrefl _ this
    · refine ⟨?_, hyP⟩
      by_contra hxP
      have := S.sharedLevel_cross_lt (.fork p P) p hstem hn (x := y) (y := x) hyP hxP hx
      rw [CompactTree.sharedLevel_comm, hlev] at this
      exact lt_irrefl _ this
  refine ⟨hmem.1, hmem.2, ?_⟩
  by_contra hsep
  have hom := S.omitsOutside_of_plug_nodup (.fork p P) hn (x := y) hmem.2
  have h1 := S.sharedLevel_plug (.fork p P) x y hmem.1 hmem.2 hom
  have h2 := (S.shareLeaf_plug (.fork p P) x y hom)
  have hoP : CompactTree.orderedForest p P := plug_ordered (.fork p P) S ho
  have hlt := level_gt_of_not_sep x y p P hoP hsep (fun h => hoff (h2.mpr h))
  have : (CompactTree.fork p P).sharedLevel x y = CompactTree.sharedLevelForest x y p P := rfl
  rw [h1, this] at hlev
  rw [hlev] at hlt
  exact lt_irrefl _ hlt

end Geometry

private theorem readName_eq_default {X S : Type} [Inhabited S] (t : CompactShape X)
    (z : Outcome S t) (x : X) (hx : x ∉ shapeLabels t) : readName t z x = default := by
  unfold readName
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact absurd (occurs_mem x s t z hs) hx
  · rfl

private theorem readAssignment_readNames_eq {X S : Type} [Inhabited S] (M : Finset X)
    (t : CompactShape X) (z : Outcome S t) (x : X) (h : x ∈ M ∨ x ∉ shapeLabels t) :
    readAssignment (readNames M t z) x = readName t z x := by
  by_cases hM : x ∈ M
  · exact (read_mem _ hM).trans rfl
  · have hx : x ∉ shapeLabels t := h.resolve_left hM
    rw [readName_eq_default t z x hx]
    unfold readAssignment
    simp [hM]

section Transfer
variable {X : Type} (D : Trial) (ht : 0 < D.ρ)

private theorem ap_adapted (p : Level) :
    Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] (anchorPredictor D ht p) :=
  (nativePairRead_measurable D ht p _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)

private theorem side_integrable (S : Spine X) (A : Multiset X) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ) (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable W) {K : ℝ} (hK : ∀ z, ‖W z‖ ≤ K) :
    Integrable (fun w : (AnisotropicDisorderBrownianSample D.N × Configuration D.N) ×
        Spine.SideOutcome D.N S =>
      W w.1.1 * F (readNames M (S.sideSpinShape A) (S.readSideSpin A w)))
      (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  let _ : IsProbabilityMeasure (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
    unfold Spine.sideSpinLaw
    infer_instance
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  have hJ : Measurable (fun y : Outcome (Configuration D.N) (S.sideSpinShape A) =>
      F (readNames M (S.sideSpinShape A) y)) := measurable_of_finite _
  refine Integrable.of_bound ((hW.comp measurable_fst.fst).mul
    (hJ.comp (S.readSideSpin_measurable A))).aestronglyMeasurable
    (K * ∑ y : Outcome (Configuration D.N) (S.sideSpinShape A), ‖F (readNames M (S.sideSpinShape A) y)‖)
    (.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _)
    (Finset.single_le_sum (fun y _ => norm_nonneg (F (readNames M (S.sideSpinShape A) y)))
      (Finset.mem_univ (S.readSideSpin A w)))
    (norm_nonneg _) ((norm_nonneg _).trans (hK w.1.1))

private theorem fork_integrable (S : Spine X) (p : Level) (P : CompactForest X) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ) (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable W) {K : ℝ} (hK : ∀ z, ‖W z‖ ≤ K) :
    Integrable (fun y => W y.1 *
        F (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)))
      (S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p P))
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  have hJ : Measurable (fun y : Outcome (Configuration D.N) (S.continuationShape (.fork p P)) =>
      F (readNames M (S.continuationShape (.fork p P)) y)) := measurable_of_finite _
  refine Integrable.of_bound ((hW.comp measurable_fst).mul
    (hJ.comp (S.readFork_measurable p P))).aestronglyMeasurable
    (K * ∑ y : Outcome (Configuration D.N) (S.continuationShape (.fork p P)),
      ‖F (readNames M (S.continuationShape (.fork p P)) y)‖)
    (.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _)
    (Finset.single_le_sum (fun y _ => norm_nonneg (F (readNames M (S.continuationShape (.fork p P)) y)))
      (Finset.mem_univ (S.readFork p P w)))
    (norm_nonneg _) ((norm_nonneg _).trans (hK w.1))

private theorem transfer (T : CompactTree X) (S0 : Spine X) (A : Multiset X) (x : X)
    (hfoc : T.focus x = some ⟨S0, A⟩) (S : Spine X) (p : Level) (P : CompactForest X)
    (hTe : T = S.plug (.fork p P)) (hx : x ∈ CompactTree.forestLabels P)
    (hTo : T.orderedForks) (hn : T.labels.Nodup) (M : Finset X) (hM : ∀ z ∈ M, z ∈ T.labels)
    (f : Assignment (Configuration D.N) M → ℝ) (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] W)
    {K : ℝ} (hK : ∀ ω, ‖W ω‖ ≤ K) :
    (∫ w, W w.1.1 * f (readNames M (S0.sideSpinShape A) (S0.readSideSpin A w))
        ∂S0.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) =
      ∫ y, W y.1 * f (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y))
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  have hWm : Measurable W := hW.mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  obtain ⟨hTeq, _⟩ := CompactTree.focus_facts x T ⟨S0, A⟩ hfoc
  have hc : ∀ z ∈ M, (S0.plug (.leaf A)).labels.count z = 1 := fun z hz => by
    have h1 : (S0.plug (.leaf A)) = T := hTeq.symm
    rw [h1]
    exact Multiset.count_eq_one_of_mem hn (hM z hz)
  rw [← S0.anchoredNamed_sideLaw _ _ _ A M f W hWm hK hc]
  have he : CompactTree.anchoredNamed (trialCompleted D ht) D.profile.val D.s x T M f W =
      S0.anchoredNamed (trialCompleted D ht) D.profile.val D.s A M f W := by
    unfold CompactTree.anchoredNamed
    rw [hfoc, Option.elim_some]
  rw [← he]
  subst hTe
  have hT : (S.plug (.fork p P)).forward 0 := Sites.forward 0 _ (Deletion.from_strict hTo)
  have hc' : ∀ z ∈ M, (S.plug (.fork p P)).labels.count z = 1 := fun z hz =>
    Multiset.count_eq_one_of_mem hn (hM z hz)
  exact CompactTree.anchoredNamed_at_fork _ _ _ S p P x hx hT hn M f hc' W hW hK

private theorem transfer3 (T : CompactTree X) (S0 : Spine X) (A : Multiset X) (x : X)
    (hfoc : T.focus x = some ⟨S0, A⟩) (S : Spine X) (p : Level) (P : CompactForest X)
    (hTe : T = S.plug (.fork p P)) (hx : x ∈ CompactTree.forestLabels P)
    (hTo : T.orderedForks) (hn : T.labels.Nodup) (M : Finset X) (hM : ∀ z ∈ M, z ∈ T.labels)
    (g0 g1 g2 : Assignment (Configuration D.N) M → ℝ) :
    (∫ w, (g0 (readNames M (S0.sideSpinShape A) (S0.readSideSpin A w)) +
        anchorPredictor D ht p w.1.1 * g1 (readNames M (S0.sideSpinShape A) (S0.readSideSpin A w)) +
        (anchorPredictor D ht p w.1.1 * anchorPredictor D ht p w.1.1) *
          g2 (readNames M (S0.sideSpinShape A) (S0.readSideSpin A w)))
        ∂S0.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) =
      ∫ y, (g0 (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)) +
        anchorPredictor D ht p y.1 * g1 (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)) +
        (anchorPredictor D ht p y.1 * anchorPredictor D ht p y.1) *
          g2 (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)))
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  have hA := ap_adapted D ht p
  have hAm : Measurable (anchorPredictor D ht p) := anchorPredictor_measurable D ht p
  have hAb := anchorPredictor_bound D ht p
  have hA2 : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal]
      (fun ω => anchorPredictor D ht p ω * anchorPredictor D ht p ω) := hA.mul hA
  have hA2m : Measurable (fun ω => anchorPredictor D ht p ω * anchorPredictor D ht p ω) := hAm.mul hAm
  have hA2b : ∀ ω, ‖anchorPredictor D ht p ω * anchorPredictor D ht p ω‖ ≤ 2 * 2 := fun ω => by
    rw [norm_mul]
    exact mul_le_mul (hAb ω) (hAb ω) (norm_nonneg _) (by norm_num)
  have h1 : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal]
      (fun _ : AnisotropicDisorderBrownianSample D.N => (1:ℝ)) := measurable_const
  have h1b : ∀ ω : AnisotropicDisorderBrownianSample D.N, ‖(fun _ => (1:ℝ)) ω‖ ≤ 1 := fun _ => by simp
  have t0 := transfer D ht T S0 A x hfoc S p P hTe hx hTo hn M hM g0 _ h1 h1b
  have t1 := transfer D ht T S0 A x hfoc S p P hTe hx hTo hn M hM g1 _ hA hAb
  have t2 := transfer D ht T S0 A x hfoc S p P hTe hx hTo hn M hM g2 _ hA2 hA2b
  simp only [one_mul] at t0
  have i0 := side_integrable D ht S0 A M g0 (fun _ => (1:ℝ)) measurable_const h1b
  have i1 := side_integrable D ht S0 A M g1 _ hAm hAb
  have i2 := side_integrable D ht S0 A M g2 _ hA2m hA2b
  have j0 := fork_integrable D ht S p P M g0 (fun _ => (1:ℝ)) measurable_const h1b
  have j1 := fork_integrable D ht S p P M g1 _ hAm hAb
  have j2 := fork_integrable D ht S p P M g2 _ hA2m hA2b
  simp only [one_mul] at i0 j0
  rw [integral_add ?_ i2, integral_add i0 i1, integral_add ?_ j2,
    integral_add j0 j1, t0, t1, t2]
  all_goals first | exact i0.add i1 | exact j0.add j1

end Transfer

section ForkSide
variable {X : Type} (D : Trial) (ht : 0 < D.ρ)

private def ovr (p : Level) (x y : X) (f : X → Configuration D.N) : ℝ :=
  overlap D.N (f x) (f y) - expectedSelfOverlap D p

private theorem fork_counts (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) (x : X) (hx : x ∈ CompactTree.forestLabels P) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  have he : forestShapeLabels (forestShapeOf P).1 = CompactTree.forestLabels P := by
    rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  rw [he]
  have hlab : (S.plug (.fork p P)).labels = S.labels + CompactTree.forestLabels P := by
    rw [Spine.plug_labels]; rfl
  rw [hlab] at hn
  exact Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp hn).2.1 hx

private theorem read_active (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) (M : Finset X)
    (x : X) (hxM : x ∈ M) (hx : x ∈ CompactTree.forestLabels P)
    (y : AnisotropicDisorderBrownianSample D.N × (Spine.SideOutcome D.N S × Spine.ForkOutcome D.N P)) :
    readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)) x =
      forestReadName (Configuration D.N) (forestShapeOf P).1 x y.2.2 := by
  have hc : (S.plug (.fork p P)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (S.mem_plug (.fork p P) hx)
  exact S.readFork_active p P M x hxM hx hc y

private theorem fork_zero (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) (hTo : (S.plug (.fork p P)).orderedForks)
    (M : Finset X) (hMS : ∀ z ∈ S.labels, z ∈ M)
    (x y : X) (hxM : x ∈ M) (hyM : y ∈ M) (hx : x ∈ CompactTree.forestLabels P)
    (hy : y ∈ CompactTree.forestLabels P) (hs : Scalar.separatedAtFork x y P)
    (G : (X → Configuration D.N) → ℝ)
    (hG : ∀ f g : X → Configuration D.N, (∀ z ∈ S.labels, f z = g z) → G f = G g) :
    (∫ v, ((0:ℝ) + anchorPredictor D ht p v.1 *
        (G (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v))) *
          ovr D p x y (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v)))) +
        (anchorPredictor D ht p v.1 * anchorPredictor D ht p v.1) *
          (-(G (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v))))))
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) = 0 := by
  have hT : (S.plug (.fork p P)).forward 0 := Sites.forward 0 _ (Deletion.from_strict hTo)
  have hClock := (S.clockOrdered_plug 0 (.fork p P)).mp hT
  have hP : P.forward p := hClock.2.2.2
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let Gs : Spine.SideOutcome D.N S → ℝ := fun side => G (fun z => S.readSide side z)
  let Fs : AnisotropicDisorderBrownianSample D.N × Spine.SideOutcome D.N S → ℝ :=
    fun v => anchorPredictor D ht p v.1 * Gs v.2
  have hFs : Measurable Fs :=
    ((anchorPredictor_measurable D ht p).comp measurable_fst).mul
      ((measurable_of_finite Gs).comp measurable_snd)
  let C := ∑ side : Spine.SideOutcome D.N S, ‖Gs side‖
  have hFb : ∀ v, ‖Fs v‖ ≤ 2 * C := fun v => by
    show ‖anchorPredictor D ht p v.1 * Gs v.2‖ ≤ 2 * C
    rw [norm_mul]
    exact mul_le_mul (anchorPredictor_bound D ht p v.1)
      (Finset.single_le_sum (fun z _ => norm_nonneg (Gs z)) (Finset.mem_univ v.2))
      (norm_nonneg _) (by norm_num)
  have hz := S.forkResidual_known_integral_zero D ht p P hP x y hs
    (fork_counts S p P hn x hx) (fork_counts S p P hn y hy) Fs hFs hFb
  refine (integral_congr_ae ?_).trans hz
  refine Filter.Eventually.of_forall fun v => ?_
  have hGv : G (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v))) =
      Gs v.2.1 := by
    apply hG
    intro z hz
    have hc : (S.plug (.fork p P)).labels.count z = 1 := by
      have hz' : z ∈ (S.plug (.fork p P)).labels := by
        rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl hz)
      exact Multiset.count_eq_one_of_mem hn hz'
    exact S.readFork_side p P M z (hMS z hz) hz hc v
  have hxv := read_active D S p P hn M x hxM hx v
  have hyv := read_active D S p P hn M y hyM hy v
  simp only [Fs, forkResidual, forkPairTest, centeredDrawOverlap, ovr]
  rw [hGv, hxv, hyv]
  ring

private theorem fork_square (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) (hTo : (S.plug (.fork p P)).orderedForks)
    (M : Finset X) (x y : X) (hxM : x ∈ M) (hyM : y ∈ M) (hx : x ∈ CompactTree.forestLabels P)
    (hy : y ∈ CompactTree.forestLabels P) (hs : Scalar.separatedAtFork x y P) :
    (∫ v, ((ovr D p x y (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v))))^2 +
        anchorPredictor D ht p v.1 *
          (-2 * ovr D p x y (readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P v)))) +
        (anchorPredictor D ht p v.1 * anchorPredictor D ht p v.1) * 1)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P) =
      physicalThermalSquare D p := by
  have hT : (S.plug (.fork p P)).forward 0 := Sites.forward 0 _ (Deletion.from_strict hTo)
  have hClock := (S.clockOrdered_plug 0 (.fork p P)).mp hT
  have hP : P.forward p := hClock.2.2.2
  have hSo : S.sideOrdered := hClock.2.1
  have hq := S.forkResidual_square_path D ht hSo p P hP x y hs
    (fork_counts S p P hn x hx) (fork_counts S p P hn y hy) (fun _ => (1:ℝ))
  dsimp only at hq
  simp only [one_mul] at hq
  let _ := S.trialSideKernel_markov D
  rw [← Energy.drawThermal_integral_eq]
  refine (integral_congr_ae ?_).trans (hq.trans (integral_congr_ae ?_))
  swap
  · refine Filter.Eventually.of_forall fun ω => ?_
    have : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
      (S.trialSideKernel_markov D).isProbabilityMeasure ω
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
  refine Filter.Eventually.of_forall fun v => ?_
  have hxv := read_active D S p P hn M x hxM hx v
  have hyv := read_active D S p P hn M y hyM hy v
  simp only [forkResidual, forkPairTest, centeredDrawOverlap, ovr]
  rw [hxv, hyv]
  ring

end ForkSide

private theorem isSome_of_ne_moving {j : ℕ} (o : JointName j) (h1 : o ≠ (none, false))
    (h2 : o ≠ (none, true)) : o.1.isSome = true := by
  rcases o with ⟨a, b⟩
  cases a with
  | none => cases b <;> simp_all
  | some i => simp

end
end SKSharp.Low.EqualAux

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites SKSharp.Heat.CompactShape
open SKSharp.Heat.Placement SKSharp.Low SKSharp.Low.EqualAux

public theorem MixedEqual : SKSharp.Low.MixedEqualStatement := by
  intro P c X hX hPD hFork hRead hReach s B C σ F hz
  have hV : C.Valid σ := (hPD s B C).2.2.2 σ F.live
  obtain ⟨S, D', hTe, hside, hthr, hcur, hsep⟩ := hFork s B C σ F.live
  have hn : (C.tree σ).labels.Nodup := hV.unique
  have hTo : (C.tree σ).orderedForks := hV.strict.2
  have hTeq : C.tree σ = F.stem.plug (.leaf F.last) :=
    (CompactTree.focus_facts F.label (C.tree σ) ⟨F.stem, F.last⟩ F.focus).1
  have hlabT : F.label ∈ (C.tree σ).labels := by
    rw [hTeq, Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inr
      (CompactTree.focus_facts F.label (C.tree σ) ⟨F.stem, F.last⟩ F.focus).2)
  have hlabD : F.label ∈ CompactTree.forestLabels D' := (hthr F.label hlabT).mp F.through
  have hmarks : ∀ b, mark B.i b ∈ (C.tree σ).labels := by
    intro b
    have h1 := route_names C.mem
    show mark B.i b ∈ (C.R.tree.retimeClocks σ).labels
    rw [CompactTree.retime_labels, h1, C.fresh]
    cases b <;> simp [marks]
  obtain ⟨b, hb⟩ := hReach s B C σ F.live
  have hbD : mark B.i b ∈ CompactTree.forestLabels D' := (hthr _ (hmarks b)).mp hb
  have hlev : (C.tree σ).sharedLevel (mark B.i false) (mark B.i true) = B.p := hz
  have hoff := hV.off
  have hn' : (S.plug (.fork B.p D')).labels.Nodup := by rw [← hTe]; exact hn
  have hTo' : (S.plug (.fork B.p D')).orderedForks := by rw [← hTe]; exact hTo
  obtain ⟨hi0, hi1, hisep⟩ := split_at_fork S B.p D' hn' hTo' (mark B.i false) (mark B.i true)
    (by rw [← hTe]; exact hmarks false) (by rw [← hTe]; exact hmarks true)
    (by cases b
        · exact Or.inl hbD
        · exact Or.inr hbD)
    (by rw [← hTe]; exact hlev) (by rw [← hTe]; exact hoff)
  let M : Finset (MixName s) := (C.tree σ).labels.toFinset
  have hM : ∀ z ∈ M, z ∈ (C.tree σ).labels := fun z hz => Multiset.mem_toFinset.mp hz
  have hMT : ∀ z ∈ (C.tree σ).labels, z ∈ M := fun z hz => Multiset.mem_toFinset.mpr hz
  have hMD : ∀ z ∈ CompactTree.forestLabels D', z ∈ M := fun z hz => hMT z (by
    rw [hTe]; exact S.mem_plug (.fork B.p D') hz)
  have hMS : ∀ z ∈ S.labels, z ∈ M := fun z hz => hMT z (by
    rw [hTe, Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl hz))
  have hsp : ∀ w : F.Ω, F.spins w =
      readAssignment (readNames M (F.stem.sideSpinShape F.last) (F.stem.readSideSpin F.last w)) := by
    intro w
    funext x
    show readName _ _ x = _
    rw [readAssignment_readNames_eq M _ _ x ?_]
    by_cases hxM : x ∈ M
    · exact Or.inl hxM
    · refine Or.inr fun hL => hxM (hMT x ?_)
      rw [F.stem.sideSpinShape_labels F.last, ← hTeq] at hL
      exact hL
  let _ := anchoredLaw_probability X.D X.ht.1 F.stem
  let Y : F.Ω → ℝ := fun w => anchorPredictor X.D X.ht.1 B.p w.1.1
  refine ⟨Y, ?_, ?_, ?_⟩
  · show MemLp Y 2 (anchoredLaw X.D X.ht.1 F.stem)
    exact MemLp.of_bound
      ((anchorPredictor_measurable X.D X.ht.1 B.p).comp measurable_fst.fst).aestronglyMeasurable 2
      (ae_of_all _ fun w => anchorPredictor_bound X.D X.ht.1 B.p w.1.1)
  · let G : (MixName s → Configuration X.D.N) → ℝ := fun f => X.mixG s B.x (old f)
    have hG : ∀ f g : MixName s → Configuration X.D.N, (∀ z ∈ S.labels, f z = g z) →
        G f = G g := by
      intro f g h
      apply hX.ignore s B.x
      intro o h1 h2
      apply h
      apply hside
      simp [mixSide, isSome_of_ne_moving o h1 h2]
    have e3 := transfer3 X.D X.ht.1 (C.tree σ) F.stem F.last F.label F.focus S B.p D' hTe hlabD
      hTo hn M hM (fun _ => (0:ℝ))
      (fun a => G (readAssignment a) *
        ovr X.D B.p (B.current false) (B.current true) (readAssignment a))
      (fun a => -G (readAssignment a))
    have ez := fork_zero X.D X.ht.1 S B.p D' hn' hTo' M hMS (B.current false) (B.current true)
      (hMD _ (hcur false)) (hMD _ (hcur true)) (hcur false) (hcur true) hsep G hG
    refine (?_ : _ = _).trans (e3.trans ez)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [MixFocus.H, Y, G, ovr]
    rw [hsp w]
    ring
  · apply le_of_eq
    have e3 := transfer3 X.D X.ht.1 (C.tree σ) F.stem F.last F.label F.focus S B.p D' hTe hlabD
      hTo hn M hM (fun a => (ovr X.D B.p (mark B.i false) (mark B.i true) (readAssignment a))^2)
      (fun a => -2 * ovr X.D B.p (mark B.i false) (mark B.i true) (readAssignment a))
      (fun _ => (1:ℝ))
    have esq := fork_square X.D X.ht.1 S B.p D' hn' hTo' M (mark B.i false) (mark B.i true)
      (hMD _ hi0) (hMD _ hi1) hi0 hi1 hisep
    refine (?_ : _ = _).trans (e3.trans esq)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [MixFocus.W, Y, ovr, markedFluctuation, hoff, ↓reduceIte, hlev, atPair]
    rw [hsp w]
    ring

end SKSharp.Lower.Proofs
