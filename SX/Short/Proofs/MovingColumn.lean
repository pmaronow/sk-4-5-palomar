module
public import SX.Short.Statements.MovingKernel
public import EnergySpineTrialRead
public import ShortThermalEarlyRead
public import ShortThermalPath
public import UShortLinearPin
public import UClippedPhysical
public import EnergyArmIntegral
public import ShortThermalWarpNames
public import ShortMixedInjectionCompare
public import KSitesImageClock
public import SitesCenter
public import KSpinePairWeight

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine Scalar UpperFlank

private theorem comb_ordered_cut {X : Type} :
    ∀ (L : Observations X) (a t : Level),
      List.Pairwise (· ≤ ·) (a :: (L.map Prod.fst ++ [t])) →
      (comb L).ordered a ∧ (comb L).cut a ≤ t
  | [], a, t, hp => by
      refine ⟨trivial, ?_⟩
      simp only [List.map_nil, List.nil_append, List.pairwise_cons, List.mem_singleton,
        forall_eq] at hp
      exact hp.1
  | (q, c, e) :: L, a, t, hp => by
      simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hp
      have ih := comb_ordered_cut L q t (List.pairwise_cons.mpr hp.2)
      exact ⟨⟨hp.1 q (List.mem_cons_self ..), ih.1⟩, ih.2⟩

private theorem jointPast_fst {j : ℕ} (u : Fin j → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem probe_spine {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) :
    (comb (jointPast d.v)).ordered 0 ∧ (comb (jointPast d.v)).cut 0 ≤ d.t := by
  apply comb_ordered_cut
  rw [jointPast_fst]
  refine List.pairwise_cons.mpr ⟨fun b _ => b.2.1, d.chart.1⟩

private theorem toPoint {D : Trial} {f : Sample D → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Path.Point D => f ω) :=
  hf.comp (fun _ h => h.nullMeasurableSet)

private theorem cs_joint (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  unfold centeredSelf
  exact (measurable_uncurry_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D)).sub ((continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst)

private theorem cs_meas (D : Trial) (q : Level) :
    Measurable (fun ω : Path.Point D => centeredSelf D q ω) := by
  apply toPoint
  unfold centeredSelf selfOverlap
  exact (measurable_vectorSelfOverlap _ _ _ _ _).sub_const _

private theorem side_bound (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Path.Point D) : |jointSideAverage D x G ω| ≤ ∑ y, |G y| := by
  unfold jointSideAverage
  dsimp only
  have hmk : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    hmk.isProbabilityMeasure ω
  have h := norm_integral_le_of_norm_le_const (μ := (comb (jointPast x.1)).trialSideKernel D ω)
    (C := ∑ y, |G y|) (f := fun y => G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)))
    (.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun y => |G y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _))
  simpa using h

private theorem path_adapted {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (u : Level) (hu : d.t ≤ u) :
    StronglyMeasurable[Path.past x.D u] d.path := by
  obtain ⟨ho, hc⟩ := probe_spine d
  exact (Spine.trialSideRead_adapted x.D u (comb (jointPast d.v)) 0 ho (hc.trans hu)
    (fun z => d.G (fun o => readSideName x.D (comb (jointPast d.v)) z (.inl o)))).stronglyMeasurable

private theorem two_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x) :
    2 ≤ x.D.N := by
  have := f.size; have := f.hm; omega

private theorem path_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) : Measurable d.path :=
  ((path_adapted d d.t le_rfl).mono (Path.pastLe (two_le f) f.ht.1 d.t)).measurable

private theorem path_memLp {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) : MemLp d.path 2 (Path.law x.D) :=
  MemLp.of_bound (path_meas d).aestronglyMeasurable (∑ y, |d.G y|)
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact side_bound x.D _ d.G ω)

private theorem path_sq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (hS : SpineReadoutStatement) :
    (∫ ω, (d.path ω)^2 ∂Path.law x.D) ≤ d.size^2 := by
  have hG2 : IgnoresMovingPair (D := x.D) (fun w => (d.G w)^2) (none,false) (none,true) :=
    fun z z' hz => by simp only [d.ignores z z' hz]
  obtain ⟨hI, hY, -⟩ := hS x.D f.ht (two_le f) f.hc x.geometry.2.2.1 h (d.v,d.t) d.chart _ hG2
  have hle : ∀ ω, (d.path ω)^2 ≤ jointSideAverage x.D (d.v,d.t) (fun w => (d.G w)^2) ω :=
    fun ω => Spine.trialSideRead_sq_le x.D (comb (jointPast d.v))
      (fun z => d.G (fun o => readSideName x.D (comb (jointPast d.v)) z (.inl o))) ω
  have hpi : Integrable (fun ω => (d.path ω)^2) (Path.law x.D) :=
    (path_memLp d).integrable_sq
  have h1 := integral_mono hpi hI hle
  have h0 : 0 ≤ ∫ ω, (d.path ω)^2 ∂Path.law x.D := integral_nonneg fun _ => sq_nonneg _
  unfold MovingProbe.size
  rw [Real.sq_sqrt (h0.trans (h1.trans_eq hY.symm))]
  exact h1.trans_eq hY.symm

private theorem pair_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (hS : SpineReadoutStatement) (y : Level) :
    |d.pair y| ≤ 2*d.size := by
  have hpi : Integrable (fun ω => (d.path ω)^2) (Path.law x.D) :=
    (path_memLp d).integrable_sq
  have hcs := Energy.integral_abs_le_sqrt_mul (μ := Path.law x.D)
    (f := fun ω => d.path ω * centeredSelf x.D y ω) (A := fun ω => (d.path ω)^2)
    (B := fun _ => (1:ℝ)) hpi (integrable_const _) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ => zero_le_one) (.of_forall fun ω => by
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_one, mul_one, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (actualCenteredSelf_abs_le x.D y ω))
  simp only [integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one] at hcs
  have hsz : 0 ≤ d.size := Real.sqrt_nonneg _
  have h2 : Real.sqrt (∫ ω, (d.path ω)^2 ∂Path.law x.D) ≤ d.size :=
    (Real.sqrt_le_sqrt (path_sq d hS)).trans_eq (Real.sqrt_sq hsz)
  unfold MovingProbe.pair
  refine (abs_integral_le_integral_abs).trans ?_
  linarith

private theorem pair_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) : Measurable d.pair := by
  have hid0 : Measurable (fun ω : Path.Point x.D => (show Sample x.D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hid : Measurable (fun p : Level × Path.Point x.D => (p.1, (show Sample x.D from p.2))) :=
    measurable_fst.prodMk (hid0.comp measurable_snd)
  have hF : Measurable (fun p : Level × Path.Point x.D => d.path p.2 * centeredSelf x.D p.1 p.2) :=
    ((path_meas d).comp measurable_snd).mul ((cs_joint x.D).comp hid)
  exact (StronglyMeasurable.integral_prod_right (f := fun (y : Level) (ω : Path.Point x.D) =>
    d.path ω * centeredSelf x.D y ω) hF.stronglyMeasurable).measurable

private theorem pair_raw {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (y : Level) (hy : d.t ≤ y) :
    d.pair y = ∫ ω, d.path ω * rawPlanted x.D y ω ∂Path.law x.D := by
  have hN := two_le f
  have hρ := f.ht.1
  have he : ∀ ω : Path.Point x.D, d.path ω * rawPlanted x.D y ω =
      d.path ω * centeredSelf x.D y ω +
        2 * (d.path ω * Thermal.longitudinalResidual x.D y ω) := by
    intro ω
    have h1 := rawPlanted_minus_prefix x.D y ω
    rw [Thermal.longitudinalResidual_eq_native]
    have h2 : rawPlanted x.D y ω = centeredSelf x.D y ω + 2 * centeredScore x.D y ω := by
      linarith
    rw [h2]; ring
  have hi1 : Integrable (fun ω => d.path ω * centeredSelf x.D y ω) (Path.law x.D) :=
    (path_memLp d).integrable_mul (Thermal.centeredSelf_memLp x.D y 2)
  have hi2 : Integrable (fun ω => d.path ω * Thermal.longitudinalResidual x.D y ω) (Path.law x.D) :=
    (path_memLp d).integrable_mul (Thermal.directionMemLp hN hρ y y 2)
  have hz := Thermal.longitudinal_pair_adapted_zero hN hρ (path_adapted d y hy) (path_memLp d)
  simp_rw [he]
  rw [integral_add hi1 (hi2.const_mul 2), integral_const_mul, hz, mul_zero, add_zero]
  rfl

private theorem comb_retime {X : Type} (g : ClockLevel → ClockLevel) (x y : X) (p : ClockLevel) :
    ∀ L : Observations X, (combTree x y p L).retimeClocks g =
      combTree x y (g p) (L.map fun z => (g z.1, z.2))
  | [] => by
      simp [comb_empty, scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
        CompactTree.twig]
  | (q, c, e) :: L => by
      rw [comb_cons, List.map_cons, comb_cons]
      simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.twig,
        comb_retime g x y p L]

private theorem comb_not_share {X : Type} (x y : X) (hxy : x ≠ y) (p : ClockLevel) :
    ∀ L : Observations X, ¬ (combTree x y p L).shareLeaf x y
  | [] => by
      simp [comb_empty, scalarPairTree, CompactTree.shareLeaf, CompactTree.shareLeafForest,
        CompactTree.twig, hxy, Ne.symm hxy]
  | (q, c, e) :: L => by
      have ih := comb_not_share x y hxy p L
      have hc : ∀ c : X, ¬ (x = c ∧ y = c) := fun c hh => hxy (hh.1.trans hh.2.symm)
      rw [comb_cons]
      simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, CompactTree.twig,
        Multiset.mem_cons, Multiset.notMem_zero, or_false, ih, hc, not_false_eq_true]

private theorem comb_shared {X : Type} (x y : X) (hxy : x ≠ y) (p : ClockLevel) :
    ∀ L : Observations X, (∀ z ∈ L, z.2.1 ≠ x ∧ z.2.2 ≠ x) →
      (combTree x y p L).sharedLevel x y = p
  | [], _ => by
      simp [comb_empty, scalarPairTree, CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.twig, CompactTree.labels, hxy, Ne.symm hxy]
  | (q, c, e) :: L, hL => by
      have h0 := hL (q, c, e) (List.mem_cons_self ..)
      have ih := comb_shared x y hxy p L (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      have hx : x ∈ (combTree x y p L).labels := by rw [comb_labels]; simp
      have hy : y ∈ (combTree x y p L).labels := by rw [comb_labels]; simp
      rw [comb_cons]
      simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
        CompactTree.labels, Multiset.mem_cons, Multiset.notMem_zero, or_false,
        Ne.symm h0.1, Ne.symm h0.2, false_and, ite_false, hx, hy, and_self, ite_true, ih]

private theorem joint_nodup {j : ℕ} (u : Fin j → Level) (x y : Name (JointName j))
    (p : ClockLevel) (hxy : x ≠ y) (hx : ∀ i c, x ≠ .inl (some i, c))
    (hy : ∀ i c, y ≠ .inl (some i, c)) :
    (combTree x y p (jointPast u)).labels.Nodup := by
  rw [comb_labels]
  unfold jointPast
  rw [Multiset.nodup_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.coe_nodup, List.nodup_flatMap]
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      simp
    · rw [List.pairwise_ofFn]
      intro i k hik
      have hne : i ≠ k := ne_of_lt hik
      simp [Function.onFun, Ne.symm hne]
  · simp [hxy]
  · rw [Multiset.disjoint_left]
    intro z hz1 hz2
    rw [Multiset.mem_coe, List.mem_flatMap] at hz1
    obtain ⟨w, hw, hz⟩ := hz1
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz2
    rcases hz with rfl | rfl <;> rcases hz2 with h | h
    · exact hx i false h.symm
    · exact hy i false h.symm
    · exact hx i true h.symm
    · exact hy i true h.symm

private theorem joint_ordered {j : ℕ} (u : Fin j → Level) (x y : Name (JointName j))
    (p : ClockLevel) (h : List.Pairwise (· < ·) (0 :: (List.ofFn u ++ [p]))) :
    (combTree x y p (jointPast u)).orderedForks := by
  have hS : StrictAt 0 (combTree x y p (jointPast u)) := by
    rw [comb_order, jointPast_fst]; exact h
  exact hS.2

private theorem namedEval_repr {D : Trial} (ht : 0 < D.ρ) {Z : Type} (T : CompactTree Z) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (Z → Configuration D.N)),
      ∀ F : (Z → Configuration D.N) → ℝ,
        T.namedEval (Thermal.trialCompleted D ht) D.profile.val D.s F = ∫ σ, F (Φ σ) ∂μ :=
  ⟨CompactShape.Outcome (Configuration D.N) (CompactShape.shapeOf T).1, inferInstance,
    inferInstance,
    CompactShape.outcomeSingleton (S := Configuration D.N) (CompactShape.shapeOf T).1,
    CompactShape.spinLaw (Thermal.trialCompleted D ht) D.profile.val D.s
      (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2,
    CompactShape.spinLaw_probability _ _ _ _ _, CompactShape.readName (CompactShape.shapeOf T).1,
    fun _ => rfl⟩

private theorem namedEval_lin {D : Trial} (ht : 0 < D.ρ) {Z : Type} (T : CompactTree Z)
    (A B : (Z → Configuration D.N) → ℝ) (c : ℝ) :
    T.namedEval (Thermal.trialCompleted D ht) D.profile.val D.s (fun w => A w - c * B w) =
      T.namedEval (Thermal.trialCompleted D ht) D.profile.val D.s A -
        c * T.namedEval (Thermal.trialCompleted D ht) D.profile.val D.s B := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hrepr⟩ := namedEval_repr ht T
  rw [hrepr, hrepr, hrepr, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul]

private theorem desc_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (hS : SpineReadoutStatement) (hs : d.strict) (y : Level)
    (hy : d.t < y) (hsupp : y ∈ freeSupport x.D) (hy1 : y < 1) :
    d.desc (varianceMap x.D y) = d.pair y := by
  let a : JointName h := (none,false)
  let b : JointName h := (none,true)
  let m0 : Name (JointName h) := mark 0 false
  let m1 : Name (JointName h) := mark 0 true
  let B := jointPast d.v
  let T := combTree m0 m1 y B
  have hmem : ∀ p ∈ List.ofFn d.v ++ [d.t], p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := d.chart.2
  have hpos : 0 < d.t := (hmem d.t (by simp)).1.1
  have hvt : ∀ i, d.v i ≤ d.t := fun i =>
    (List.pairwise_append.1 d.chart.1).2.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩) d.t
      (List.mem_singleton_self _)
  have hv0 : ∀ i, 0 < d.v i := fun i =>
    (hmem (d.v i) (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))).1.1
  have hstr : List.Pairwise (· < ·) (0 :: (List.ofFn d.v ++ [y])) := by
    refine List.pairwise_cons.2 ⟨fun c hc => ?_, List.pairwise_append.2
      ⟨hs, List.pairwise_singleton _ _, fun c hc e he => ?_⟩⟩
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
        exact hv0 i
      · rw [List.mem_singleton.1 hc]; exact hpos.trans hy
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      rw [List.mem_singleton.1 he]
      exact (hvt i).trans_lt hy
  have hdom : (d.v, y) ∈ jointDomain x.D h (· ≤ ·) := by
    refine ⟨(List.pairwise_cons.1 hstr).2.imp le_of_lt, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc' | hc'
    · exact hmem c (List.mem_append_left _ hc')
    · rw [List.mem_singleton.1 hc']
      exact ⟨⟨hpos.trans hy, hy1⟩, hsupp⟩
  have hm01 : m0 ≠ m1 := by simp [m0, m1, mark]
  have hTo : T.orderedForks := joint_ordered d.v m0 m1 y hstr
  have hTn : T.labels.Nodup := joint_nodup d.v m0 m1 y hm01
    (fun i c h => by simp [m0, mark] at h) (fun i c h => by simp [m1, mark] at h)

  have h1 : d.desc (varianceMap x.D y) =
      scalarClockResponse x.D f.hc f.ht.1 d.G 0 (T.retimeClocks (varianceMap x.D)) := by
    unfold MovingProbe.desc descendantPairWeight MovingProbe.spine
    rw [comb_retime]
    congr 2
    unfold B jointPast
    rw [List.map_ofFn]
    rfl
  have hns := comb_not_share m0 m1 hm01 y B
  rw [h1, scalarClockResponse_on_physical x.D f.hc f.ht.1 d.G 0 T hTo hTn]
  split_ifs with hsh
  · exact absurd hsh hns
  unfold Sites.response
  rw [comb_shared m0 m1 hm01 y B (fun z hz => by
    unfold B jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    simp [m0, mark])]

  let e : Name (JointName h) → Name (JointName h) :=
    fun z => Equiv.swap (Sum.inl a) m0 (Equiv.swap (Sum.inl b) m1 z)
  have he : Function.Injective e :=
    (Equiv.injective _).comp (Equiv.injective _)
  have hea : e (Sum.inl a) = m0 := by
    simp [e, a, b, m0, m1, mark, Equiv.swap_apply_of_ne_of_ne]
  have heb : e (Sum.inl b) = m1 := by
    simp [e, a, b, m0, m1, mark, Equiv.swap_apply_of_ne_of_ne]
  have heo : ∀ o : JointName h, o ≠ a → o ≠ b → e (Sum.inl o) = Sum.inl o := by
    intro o hoa hob
    simp [e, m0, m1, mark, Equiv.swap_apply_of_ne_of_ne, hoa, hob]
  have hren : renameObservations e B = B := by
    unfold B renameObservations jointPast
    rw [List.map_ofFn]
    congr 1
  let T₀ := jointTree (d.v, y)
  have hT : T = T₀.rename e := by
    change T = (combTree (Sum.inl a) (Sum.inl b) y B).rename e
    rw [combTree_rename, hea, heb, hren]
  have hT₀n : T₀.labels.Nodup := joint_nodup d.v (Sum.inl a) (Sum.inl b) y
    (by simp [a, b]) (fun i c h => by simp [a] at h) (fun i c h => by simp [b] at h)
  let F : (Name (JointName h) → Configuration x.D.N) → ℝ := fun w =>
    d.G (old w) * overlap x.D.N (w (Sum.inl a)) (w (Sum.inl b)) -
      expectedSelfOverlap x.D y * d.G (old w)
  have hF : (fun z : Name (JointName h) → Configuration x.D.N =>
      (atPair 0 z - expectedSelfOverlap x.D y) * d.G (old z)) = fun σ => F (σ ∘ e) := by
    funext σ
    have hG : d.G (old (σ ∘ e)) = d.G (old σ) := by
      apply d.ignores
      intro o hoa hob
      simp only [old, Function.comp_apply]
      rw [heo o hoa hob]
    simp only [F, Function.comp_apply, hea, heb, hG, atPair, m0, m1]
    ring
  rw [hF, hT, CompactTree.namedEval_rename_on_range _ _ _ T₀ e he hT₀n F]
  rw [show F = fun w => (fun w => timesOverlap d.G a b (old w)) w -
      expectedSelfOverlap x.D y * (fun w => d.G (old w)) w from rfl, namedEval_lin]
  obtain ⟨-, -, hX⟩ := hS x.D f.ht (two_le f) f.hc x.geometry.2.2.1 h (d.v, y) hdom d.G d.ignores
  exact hX

private theorem column {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}
    (d : MovingProbe f h) (hS : SpineReadoutStatement) (k : ℕ) : movingColumn d k := by
  refine ⟨pair_meas d, path_memLp d, path_sq d hS, pair_bound d hS,
    fun y hy => pair_raw d y (le_of_lt hy), ?_⟩
  intro hs y hy hsupp hy1
  exact desc_eq d hS hs y hy hsupp hy1

public theorem MovingColumn : SKSharp.MovingColumnStatement := by
  intro hS _ s
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x f h d
  exact column d hS k

end SKSharp.Short.Proofs
