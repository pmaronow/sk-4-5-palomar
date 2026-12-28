module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set ProbabilityTheory
open SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal
open SKSharp.EL
open SKSharp.Heat SKSharp.Heat.Cubic SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.Spine Cavity
open SKSharp.Thermal CompactShape CompactTree

private theorem evr_jensen {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, (f z) ^ 2 ∂μ := by
  have hi : Integrable f μ := Integrable.of_finite
  have hi2 : Integrable (fun z => (f z) ^ 2) μ := Integrable.of_finite
  have h0 : 0 ≤ ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ = (∫ z, (f z) ^ 2 ∂μ) - (∫ w, f w ∂μ) ^ 2 := by
    have he : (fun z => (f z - ∫ w, f w ∂μ) ^ 2) =
        fun z => ((f z) ^ 2 - (2 * ∫ w, f w ∂μ) * f z) + (∫ w, f w ∂μ) ^ 2 :=
      funext fun z => by ring
    have i1 : Integrable (fun z => (f z) ^ 2 - (2 * ∫ w, f w ∂μ) * f z) μ :=
      hi2.sub (hi.const_mul _)
    rw [he, integral_add i1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  linarith

private theorem evr_arm_jensen (D : Trial) (p : Level) (T : CompactTree VName)
    (F : ForkChild D T → ℝ) (ω : Sample D) :
    (compactArm D p T F ω) ^ 2 ≤ compactArm D p T (fun z => (F z) ^ 2) ω := by
  have := outcomeSingleton (S := Configuration D.N) (shapeOf T).1
  have := trialTreeKernel_markov D p (shapeOf T).1 (shapeOf T).2
  exact evr_jensen (trialTreeKernel D p (shapeOf T).1 (shapeOf T).2 (vectorTrialObservation D p ω.1)) F

private theorem evr_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem evr_tsm_measurable (D : Trial) (S : Spine VName) (ζ : SideOutcome D.N S) :
    Measurable (fun ω : Sample D => trialSideMass D S ζ ω) := by
  have := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  unfold trialSideMass
  exact ((S.trialSideKernel D).measurable_coe (measurableSet_singleton ζ)).ennreal_toReal

private theorem evr_tsm_memLp (D : Trial) (S : Spine VName) (ζ : SideOutcome D.N S) :
    MemLp (fun ω : Sample D => trialSideMass D S ζ ω) ⊤ (physicalLaw D) := by
  have := evr_prob D
  refine MemLp.of_bound (evr_tsm_measurable D S ζ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  exact trialSideMass_le_one D S ζ ω

private theorem evr_tsm_integrable (D : Trial) (S : Spine VName) (ζ : SideOutcome D.N S)
    (v : Level) (T : CompactTree VName) (G : ForkChild D T → ℝ) :
    Integrable (fun ω : Sample D => trialSideMass D S ζ ω * compactArm D v T G ω) (physicalLaw D) := by
  have := evr_prob D
  exact ((evr_tsm_memLp D S ζ).fun_mul (r := ⊤)
    (armProjection_memLp D v (shapeOf T).1 (shapeOf T).2 G)).integrable le_top

private theorem evr_pair_squares (D : Trial) (ht : 0 < D.ρ) (S : Spine VName) (v : Level)
    {k : ℕ} (T : Fin k → CompactTree VName) (j : Fin k)
    (hN : (S.plug (.fork v (indexedForest T))).labels.Nodup)
    (hc : clockOrdered 0 (shapeOf (S.plug (.fork v (indexedForest T)))).1
      (shapeOf (S.plug (.fork v (indexedForest T)))).2)
    (A : Finset ℕ) (a b : ℕ → VName) (F : ℕ → Configuration D.N → Configuration D.N → ℝ)
    (hA : ∀ i ∈ A, a i ∈ (S.plug (.fork v (indexedForest T))).labels ∧
      b i ∈ (S.plug (.fork v (indexedForest T))).labels)
    (hC : Compatible T A a b) :
    ∑ ζ, ∫ ω, trialSideMass D S ζ ω * compactArm D v (T j) (fun z => (armProduct D S T A a b F j ζ z) ^ 2) ω
        ∂physicalLaw D
      = (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
          (fun w => ∏ i ∈ armPairSet T A a b j, (F i (w (a i)) (w (b i))) ^ 2) := by
  have := evr_prob D
  let B := armPairSet T A a b j
  let F₂ (i : ℕ) (x y : Configuration D.N) := (F i x y) ^ 2
  let G (_ : VName → Configuration D.N) := (1:ℝ)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hb (i : ℕ) (hi : i ∈ B) : pairChild T (a i) (b i) = some j := (Finset.mem_filter.mp hi).2
  have hL := compatible_namedEval_product D ht S v T hN hc B a b F₂ G ∅
    (fun _ _ _ => rfl) (fun x hx => False.elim (by simp only [Finset.notMem_empty] at hx))
    (fun i hi => hA i (hB hi)) (fun i hi => hC i (hB hi))
  change (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => G w * ∏ i ∈ B, F₂ i (w (a i)) (w (b i))) = _ at hL
  simp only [G, one_mul] at hL
  change _ = (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => ∏ i ∈ B, F₂ i (w (a i)) (w (b i)))
  rw [hL]
  have hExt (ζ : SideOutcome D.N S) : exteriorProduct D S T B a b F₂ G ζ = 1 := by
    unfold exteriorProduct
    rw [show B.filter (fun i => pairChild T (a i) (b i) = none) = ∅ by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      rw [hb i hi]
      exact Option.some_ne_none _]
    simp only [G, Finset.prod_empty, one_mul]
  have hArm (ζ : SideOutcome D.N S) :
      armProduct D S T B a b F₂ j ζ = (fun z => (armProduct D S T A a b F j ζ z) ^ 2) := by
    funext z
    unfold armProduct
    rw [Finset.filter_eq_self.mpr hb, Finset.prod_pow]
    rfl
  have hProd (ζ : SideOutcome D.N S) (ω : Sample D) :
      (∏ i, compactArm D v (T i) (armProduct D S T B a b F₂ i ζ) ω) =
      compactArm D v (T j) (fun z => (armProduct D S T A a b F j ζ z) ^ 2) ω := by
    rw [Finset.prod_eq_single j (fun i _ hij => ?_) (fun h => False.elim (h (Finset.mem_univ _))),
      hArm]
    have hE (l : ℕ) (hl : l ∈ B) : pairChild T (a l) (b l) ≠ some i := by
      rw [hb l hl]
      exact fun h => hij (Option.some_inj.mp h).symm
    have H := funext (armProduct_eq_one D S T B a b F₂ i hE ζ)
    rw [H, armProjection_one]
  let f (ζ : SideOutcome D.N S) (ω : Sample D) :=
    trialSideMass D S ζ ω * compactArm D v (T j) (fun z => (armProduct D S T A a b F j ζ z) ^ 2) ω
  symm
  calc
    _ = ∫ ω, ∑ ζ, f ζ ω ∂physicalLaw D := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      apply Finset.sum_congr rfl
      intro ζ _
      change trialSideMass D S ζ ω * (exteriorProduct D S T B a b F₂ G ζ *
        ∏ i, compactArm D v (T i) (armProduct D S T B a b F₂ i ζ) ω) = f ζ ω
      rw [hExt ζ, one_mul, hProd ζ ω]
    _ = _ := by
      rw [integral_finsetSum]
      intro ζ _
      exact evr_tsm_integrable D S ζ v (T j) (fun z => (armProduct D S T A a b F j ζ z) ^ 2)

private theorem evr_overlap_mean (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ p : Configuration D.N × Configuration D.N, overlap D.N p.1 p.2
      ∂(replicaLaw D q).map Prod.snd) = expectedSelfOverlap D q := by
  let μ := physicalLaw D
  let K := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel K := vectorConditionalTerminalSpinKernel_markov D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  let f := fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (K ×ₖ K)) := by
    apply (integrable_const (1 : ℝ)).mono' (hf.comp measurable_snd).aestronglyMeasurable
    exact .of_forall fun z => by
      simpa only [Function.comp_apply, f, Real.norm_eq_abs] using
        abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hmean : ∀ᵐ p ∂μ, ∀ i : Fin D.N, (∫ σ, Paper.spinSign (σ i) ∂K p) = spinMean D q p.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  change (∫ p, f p ∂(μ ⊗ₘ (K ×ₖ K)).map Prod.snd) = _
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, (f ∘ Prod.snd) p ∂(μ ⊗ₘ (K ×ₖ K))) = _
  have hself : (∫ p, selfOverlap D q p ∂μ) = expectedSelfOverlap D q :=
    integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  rw [Measure.integral_compProd hi, ← hself]
  apply integral_congr_ae
  filter_upwards [hmean] with p hp
  change (∫ z, f z ∂(K ×ₖ K) p) = selfOverlap D q p
  rw [Kernel.prod_apply, integral_overlap_spin_product]
  simp only [hp, selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
  ring

private theorem evr_replica_moment_le (D : Trial) (hρ : 0 < D.ρ) (z : Level) :
    SKSharp.Path.replicaMoment D z 1 2 ≤ singleForkReplicaDefectV4 D z := by
  have hP : IsProbabilityMeasure (replicaLaw D z) := by unfold replicaLaw; infer_instance
  have hν : IsProbabilityMeasure ((replicaLaw D z).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hmean := evr_overlap_mean D hρ z
  have hzero : (∫ p : Configuration D.N × Configuration D.N,
      (overlap D.N p.1 p.2 - expectedSelfOverlap D z) ∂((replicaLaw D z).map Prod.snd)) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), hmean]
    simp
  have hdiff : (∫ p : Configuration D.N × Configuration D.N,
      (overlap D.N p.1 p.2 - (z : ℝ)) ^ 2 ∂((replicaLaw D z).map Prod.snd)) =
      (∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - expectedSelfOverlap D z) ^ 2 ∂((replicaLaw D z).map Prod.snd)) +
      (expectedSelfOverlap D z - (z : ℝ)) ^ 2 := by
    have he : (fun p : Configuration D.N × Configuration D.N =>
        (overlap D.N p.1 p.2 - (z : ℝ)) ^ 2) =
        fun p => ((overlap D.N p.1 p.2 - expectedSelfOverlap D z) ^ 2 +
          (2 * (expectedSelfOverlap D z - (z : ℝ))) * (overlap D.N p.1 p.2 - expectedSelfOverlap D z)) +
          (expectedSelfOverlap D z - (z : ℝ)) ^ 2 :=
      funext fun _ => by ring
    rw [he, integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hzero]
    simp
  have hz : (∫ p : Configuration D.N × Configuration D.N,
      (overlap D.N p.1 p.2 - (z : ℝ)) ^ 2 ∂((replicaLaw D z).map Prod.snd)) =
      singleForkReplicaDefectV4 D z := by
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
        (overlap D.N p.1 p.2 - (z : ℝ)) ^ 2)).aestronglyMeasurable]
    rfl
  have hmom : SKSharp.Path.replicaMoment D z 1 2 =
      ∫ p : Configuration D.N × Configuration D.N,
        (overlap D.N p.1 p.2 - expectedSelfOverlap D z) ^ 2 ∂((replicaLaw D z).map Prod.snd) := by
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
        (overlap D.N p.1 p.2 - expectedSelfOverlap D z) ^ 2)).aestronglyMeasurable]
    unfold SKSharp.Path.replicaMoment
    congr 1
    funext q
    simp [div_one, sq_abs]
  rw [hmom, ← hz, hdiff]
  linarith [sq_nonneg (expectedSelfOverlap D z - (z : ℝ))]

private theorem evr_free_atom_zero (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem evr_square_nonneg (s : SKSharp.EL.Site) (rt : SKSharp.EL.VRoute) (σ : Times)
    (f : SKSharp.EL.VCut rt σ) (l : ℕ) (a : Fin f.k) (x : Level) : 0 ≤ f.square s l a x := by
  unfold SKSharp.EL.VCut.square
  exact Finset.sum_nonneg fun ζ _ =>
    integral_nonneg fun ω => mul_nonneg (trialSideMass_nonneg _ _ _ _) (sq_nonneg _)

private theorem evr_square_le (s : SKSharp.EL.Site) (rt : SKSharp.EL.VRoute) (hr : rt.Ready)
    (σ : Times) (f : SKSharp.EL.VCut rt σ) (x : Level) (hx : x ∈ rt.cell σ)
    (i j : ℕ) (a b : Fin f.k) (h : TwoUsed f.child markLeft markRight i j a b)
    (hi : i ∈ ({rt.i, rt.j} : Finset ℕ)) (hj : j ∈ ({rt.i, rt.j} : Finset ℕ)) :
    f.square s i a x ≤ singleForkReplicaDefectV4 s.D (σ (rt.slot i)) := by
  have hst : StrictAt 0 (rt.tree σ x) := hx.2
  have hU : rt.tree σ x = physicalFork f.stem x f.child := f.plug x hx
  have ho : (physicalFork f.stem x f.child).orderedForks := by
    rw [← hU]; exact hst.2
  have hlab : (physicalFork f.stem x f.child).labels = (active ({rt.i, rt.j} : Finset ℕ)).val := by
    rw [← hU]
    simp only [VRoute.tree, CompactTree.retime_labels]
    exact hr.labels
  have hN : (physicalFork f.stem x f.child).labels.Nodup := by
    rw [hlab]; exact (active _).nodup
  have hc : clockOrdered 0 (shapeOf (physicalFork f.stem x f.child)).1
      (shapeOf (physicalFork f.stem x f.child)).2 :=
    Sites.forward 0 _ (Deletion.from_strict ho)
  have hmem : ∀ m ∈ ({i, j} : Finset ℕ), m ∈ ({rt.i, rt.j} : Finset ℕ) := by
    intro m hm
    rcases Finset.mem_insert.mp hm with h1 | h1
    · rw [h1]; exact hi
    · rw [Finset.mem_singleton.mp h1]; exact hj
  have hA : ∀ m ∈ ({i, j} : Finset ℕ), markLeft m ∈ (physicalFork f.stem x f.child).labels ∧
      markRight m ∈ (physicalFork f.stem x f.child).labels := by
    intro m hm
    rw [hlab]
    exact ⟨Finset.mem_val.mpr ((active_mark _ m false).mpr (hmem m hm)),
      Finset.mem_val.mpr ((active_mark _ m true).mpr (hmem m hm))⟩
  have hC : Compatible f.child ({i, j} : Finset ℕ) markLeft markRight :=
    fun m hm jj hjj => f.compatible m (hmem m hm) jj hjj
  have hpair := evr_pair_squares s.D s.time.1 f.stem x f.child a hN hc ({i, j} : Finset ℕ)
    markLeft markRight (fun m => VCut.payoff (r := rt) (σ := σ) s m) hA hC
  have hfirst1 : ∀ ζ : SideOutcome s.D.N f.stem,
      armProduct s.D f.stem f.child ({i, j} : Finset ℕ) markLeft markRight
        (fun m => VCut.payoff (r := rt) (σ := σ) s m) a ζ =
      armPair s.D f.stem f.child a (markLeft i) (markRight i)
        (VCut.payoff (r := rt) (σ := σ) s i) ζ := by
    intro ζ
    convert h.first s.D (fun m => VCut.payoff (r := rt) (σ := σ) s m) ζ
  have hfirst : ∀ ζ : SideOutcome s.D.N f.stem,
      (fun z => (armProduct s.D f.stem f.child ({i, j} : Finset ℕ) markLeft markRight
        (fun m => VCut.payoff (r := rt) (σ := σ) s m) a ζ z) ^ 2) =
      (fun z => (armPair s.D f.stem f.child a (markLeft i) (markRight i)
        (VCut.payoff (r := rt) (σ := σ) s i) ζ z) ^ 2) := by
    intro ζ
    funext z
    rw [hfirst1 ζ]
  have hconv : (∑ ζ, ∫ ω, trialSideMass s.D f.stem ζ ω * compactArm s.D x (f.child a)
        (fun z => (armPair s.D f.stem f.child a (markLeft i) (markRight i)
          (VCut.payoff (r := rt) (σ := σ) s i) ζ z) ^ 2) ω ∂physicalLaw s.D) =
      ∑ ζ, ∫ ω, trialSideMass s.D f.stem ζ ω * compactArm s.D x (f.child a)
        (fun z => (armProduct s.D f.stem f.child ({i, j} : Finset ℕ) markLeft markRight
          (fun m => VCut.payoff (r := rt) (σ := σ) s m) a ζ z) ^ 2) ω ∂physicalLaw s.D :=
    Finset.sum_congr rfl fun ζ _ => by rw [hfirst ζ]
  have hsum : f.square s i a x ≤ ∑ ζ, ∫ ω, trialSideMass s.D f.stem ζ ω * compactArm s.D x (f.child a)
        (fun z => (armPair s.D f.stem f.child a (markLeft i) (markRight i)
          (VCut.payoff (r := rt) (σ := σ) s i) ζ z) ^ 2) ω ∂physicalLaw s.D := by
    unfold SKSharp.EL.VCut.square
    apply Finset.sum_le_sum
    intro ζ _
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun ω => mul_nonneg (trialSideMass_nonneg _ _ _ _) (sq_nonneg _)
    · exact evr_tsm_integrable s.D f.stem ζ x (f.child a) _
    · exact Filter.Eventually.of_forall fun ω =>
        mul_le_mul_of_nonneg_left (evr_arm_jensen s.D x (f.child a) _ ω)
          (trialSideMass_nonneg _ _ _ _)
  have hB : armPairSet f.child ({i, j} : Finset ℕ) markLeft markRight a = {i} := by
    ext m
    simp only [armPairSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm | hm, hp⟩
      · exact hm
      · subst hm
        exact absurd (Option.some.inj (hp.symm.trans h.right)) h.diff
    · rintro rfl
      exact ⟨Or.inl rfl, h.left⟩
  have hreads := hr.reads σ x i hi
  rw [hU] at hreads
  have hlev : (physicalFork f.stem x f.child).sharedLevel (mark i false) (mark i true) =
      σ (rt.slot i) := hreads.1
  have hsh : ¬ (physicalFork f.stem x f.child).shareLeaf (mark i false) (mark i true) := hreads.2
  have hpt : ∀ w : VName → Configuration s.D.N,
      (VCut.payoff (r := rt) (σ := σ) s i (w (markLeft i)) (w (markRight i))) ^ 2 =
        |markedFluctuation s.D i (physicalFork f.stem x f.child) w| ^ 2 := by
    intro w
    rw [sq_abs, ← sitePairPayoff_marked]
    unfold sitePairPayoff
    simp only [hsh, ↓reduceIte, hlev]
    rfl
  have hatom : ∀ q : Level, freeMeasure s.D {q} = 0 :=
    fun q => evr_free_atom_zero s.D s.clock s.transport q
  have hfl := fluctuationPower_read (n := s.m) s.D s.hm s.size s.time
    (WeakClock.of_upper s.clock) hatom (physicalFork f.stem x f.child) ho hlab hi (j := 2)
    (by norm_num)
  have hNE : (physicalFork f.stem x f.child).namedEval (trialCompleted s.D s.time.1)
      s.D.profile.val s.D.s
      (fun w => ∏ m ∈ armPairSet f.child ({i, j} : Finset ℕ) markLeft markRight a,
        (VCut.payoff (r := rt) (σ := σ) s m (w (markLeft m)) (w (markRight m))) ^ 2) =
      productReplicaPower s.D 2 (physicalFork f.stem x f.child) i := by
    rw [← hfl]
    congr 1
    funext w
    rw [hB, Finset.prod_singleton, hpt w]
  have hprod : productReplicaPower s.D 2 (physicalFork f.stem x f.child) i ≤
      singleForkReplicaDefectV4 s.D (σ (rt.slot i)) := by
    unfold productReplicaPower
    simp only [hsh, ↓reduceIte, hlev]
    exact evr_replica_moment_le s.D s.time.1 (σ (rt.slot i))
  have hfinal : f.square s i a x ≤ productReplicaPower s.D 2 (physicalFork f.stem x f.child) i := by
    rw [← hNE]
    exact hsum.trans (le_of_eq (hconv.trans hpair))
  exact hfinal.trans hprod

public theorem VariationTerminal : SKSharp.EL.VariationTerminalStatement := by
  intro s rt hr σ f a b hab x hx
  have hab' : TwoUsed f.child markLeft markRight rt.i rt.j a b := hab
  have hi : rt.i ∈ ({rt.i, rt.j} : Finset ℕ) := by simp
  have hj : rt.j ∈ ({rt.i, rt.j} : Finset ℕ) := by simp
  have h1 := evr_square_le s rt hr σ f x hx rt.i rt.j a b hab' hi hj
  have h2 := evr_square_le s rt hr σ f x hx rt.j rt.i b a hab'.swap hj hi
  have n1 := evr_square_nonneg s rt σ f rt.i a x
  have n2 := evr_square_nonneg s rt σ f rt.j b x
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · unfold SKSharp.EL.VCut.energy
    linarith
  · unfold SKSharp.EL.VCut.energy SKSharp.EL.VRoute.charge
    linarith

end SKSharp.EarlyLong.Proofs
