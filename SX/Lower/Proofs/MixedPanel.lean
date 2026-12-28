module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape SKSharp.Cavity

noncomputable section

private theorem mix_jointPast_clocks {k : ℕ} (u : Fin k → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem mix_names_list_nodup {j : ℕ} (x : JointTimes j) :
    ((jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
      [(Sum.inl (none, false) : Name (JointName j)), Sum.inl (none, true)]).Nodup := by
  rw [List.nodup_append']
  refine ⟨?_, ?_, ?_⟩
  · unfold jointPast
    rw [List.nodup_flatMap]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [List.mem_ofFn] at hz
      obtain ⟨k, rfl⟩ := hz
      simp
    · rw [List.pairwise_ofFn]
      intro i k hik
      have hne : i ≠ k := ne_of_lt hik
      dsimp only [Function.onFun]
      refine List.disjoint_left.2 ?_
      intro a ha hb
      simp at ha hb
      rcases ha with rfl | rfl <;> simp [hne] at hb
  · simp
  · refine List.disjoint_left.2 ?_
    intro a ha hb
    simp [jointPast] at ha hb
    all_goals aesop

private theorem mix_names_list_inl {j : ℕ} (u : Fin j → Level) (k : ℕ) (b : Bool) :
    (Sum.inr (k, b) : Name (JointName j)) ∉
      (jointPast u).flatMap (fun z => [z.2.1, z.2.2]) ++
        [(Sum.inl (none, false) : Name (JointName j)), Sum.inl (none, true)] := by
  simp [jointPast]

private theorem mix_flat_rename_list {Y Z : Type} (f : Y → Z) (B : Observations Y) :
    (renameObservations f B).flatMap (fun z => [z.2.1, z.2.2]) =
      (B.flatMap (fun z => [z.2.1, z.2.2])).map f := by
  induction B with
  | nil => simp [renameObservations]
  | cons z B ih =>
      obtain ⟨q, c, d⟩ := z
      simp only [renameObservations] at ih ⊢
      simp [ih]

private theorem mix_rename_inj (s : History.Word) :
    Function.Injective (renameObserved (jointInclusion (JointName s.length))) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    simp [renameObserved, jointInclusion] at h <;> simp [h]

private theorem mix_root_labels {P : Parameters} {X : Sample P} {s : History.Word}
    (B : MixRow X s) :
    ∃ L : List (MixName s), B.root.labels = ↑L ∧ L.Nodup ∧
      ∀ k b, (mark k b : MixName s) ∉ L := by
  let f : Name (JointName s.length) → MixName s :=
    renameObserved (jointInclusion (JointName s.length))
  have hf : Function.Injective f := mix_rename_inj s
  let L0 : List (Name (JointName s.length)) :=
    (jointPast (X.past s B.x)).flatMap (fun z => [z.2.1, z.2.2]) ++
      [(Sum.inl (none, false) : Name (JointName s.length)), Sum.inl (none, true)]
  have hL0 : L0.Nodup := mix_names_list_nodup (X.past s B.x, B.q)
  have hL0m : ∀ k b, (Sum.inr (k, b) : Name (JointName s.length)) ∉ L0 :=
    mix_names_list_inl _
  have hmap : ∀ k b, (mark k b : MixName s) ∉ L0.map f := by
    intro k b h
    obtain ⟨z, hz, hze⟩ := List.mem_map.mp h
    rcases z with z | z
    · simp [f, renameObserved, mark] at hze
    · have : z = (k, b) := by simpa [f, renameObserved, mark] using hze
      subst this
      exact hL0m _ _ hz
  unfold MixRow.root Sample.mixRoot
  cases ha : B.aug
  · refine ⟨L0.map f, ?_, hL0.map hf, hmap⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [comb_labels, mix_flat_rename_list]
    simp only [L0, List.map_append, ← Multiset.coe_add]
    rfl
  · let ex : List (MixName s) := [.inl (.inr false), .inl (.inr true)]
    refine ⟨L0.map f ++ ex, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [comb_labels]
      unfold jointAugment
      rw [List.flatMap_append, mix_flat_rename_list]
      simp only [L0, List.map_append, ← Multiset.coe_add]
      rw [add_right_comm]
      rfl
    · rw [List.nodup_append']
      refine ⟨hL0.map hf, by simp [ex], ?_⟩
      refine List.disjoint_left.2 ?_
      intro a ha hb
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
      rcases z with z | z <;> simp [ex, f, renameObserved, jointInclusion] at hb
    · intro k b h
      rcases List.mem_append.mp h with h | h
      · exact hmap k b h
      · simp [ex, mark] at h

private theorem mix_root_forks {P : Parameters} {X : Sample P} {s : History.Word}
    (B : MixRow X s) (z : ClockLevel) (hz : z ∈ B.root.forkNodes) :
    (∃ k, z = X.past s B.x k) ∨ z = B.p ∨ z = B.q := by
  have hw : z ∈ B.root.windowForks univ := (B.root.mem_windowForks univ z).mpr ⟨trivial, hz⟩
  unfold MixRow.root Sample.mixRoot at hw
  rw [comb_clocks] at hw
  cases ha : B.aug
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, renameObservations_clocks,
      mix_jointPast_clocks] at hw
    simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_ofFn, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at hw
    rcases hw with ⟨k, rfl⟩ | rfl
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (Or.inr rfl)
  · simp only [ha, ↓reduceIte, jointAugment, List.map_append, renameObservations_clocks,
      mix_jointPast_clocks] at hw
    simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_append, List.mem_ofFn,
      List.map_cons, List.map_nil, List.mem_singleton, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at hw
    rcases hw with (⟨k, rfl⟩ | rfl) | rfl
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem mix_comb_occupied {Y : Type} (a b : Y) (p : ClockLevel) :
    ∀ obs : Observations Y, (combTree a b p obs).occupied
  | [] => by
      rw [comb_empty]
      simp [SKSharp.Scalar.scalarPairTree, CompactTree.occupied,
        CompactForest.occupied, CompactForest.length, CompactTree.twig]
  | (r, c, d) :: obs => by
      rw [comb_cons]
      have ih := mix_comb_occupied a b p obs
      simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length,
        CompactTree.twig, ih]

private theorem mix_root_strict {P : Parameters} (X : Sample P) (hc : X.Charts)
    (s : History.Word) (hs : depth s ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region)
    (aug : Bool) (q : Level)
    (htime : if aug then q ∈ Ioo (X.mark s e x) 1 else q = X.mark s e x) :
    StrictAt 0 (X.mixRoot s e x aug q) := by
  have hDom := hc.strict s hs e x hx
  have hpos : ∀ z ∈ List.ofFn (X.past s x) ++ [X.mark s e x], 0 < z := by
    intro z hz
    exact (hDom.2 z hz).1.1
  have hBase : StrictAt 0
      (combTree (.inl (mixMoving s false)) (.inl (mixMoving s true))
        (X.mark s e x)
        (renameObservations (renameObserved (jointInclusion (JointName s.length)))
          (jointPast (X.past s x)))) := by
    rw [comb_order, renameObservations_clocks, mix_jointPast_clocks]
    exact List.pairwise_cons.mpr ⟨hpos, hDom.1⟩
  by_cases ha : aug
  · have hlt : X.mark s e x < q := (Set.mem_Ioo.mp (by simpa [ha] using htime)).1
    simpa [Sample.mixRoot, ha, jointAugment] using
      augmentedComb_strict (.inl (mixMoving s false)) (.inl (mixMoving s true))
        (.inl (.inr false)) (.inl (.inr true))
        (renameObservations (renameObserved (jointInclusion (JointName s.length)))
          (jointPast (X.past s x))) hBase hlt
  · have hq : q = X.mark s e x := by simpa [ha] using htime
    simpa [Sample.mixRoot, ha, hq] using hBase

private theorem mix_root_occupied {P : Parameters} (X : Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) (aug : Bool) (q : Level) :
    (X.mixRoot s e x aug q).occupied := by
  unfold Sample.mixRoot
  exact mix_comb_occupied _ _ _ _

private theorem mix_clipped_zero {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (μ : Paper.ParisiMeasure) (G : (O → Configuration D.N) → ℝ) (A : Labels) (i : ℕ)
    (hi : i ∈ A) (T : CompactTree (Name O))
    (h : T.shareLeaf (mark i false) (mark i true)) :
    clippedProductMoment D ht μ G A T = 0 := by
  have hc : coincide (mark i false) (mark i true) (shapeOf T).1 := by
    have := (shareLeaf_realize (mark i false) (mark i true) (shapeOf T).1 (shapeOf T).2)
    rw [realize_shapeOf] at this
    exact this.mp h
  unfold clippedProductMoment endpointValue
  have hz : ∀ σ, jointPhysicalTest D G A (shapeOf T).1 (shapeOf T).2 σ = 0 := by
    intro σ
    unfold jointPhysicalTest
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hi (by simp only [hc, ↓reduceIte]))
  simp only [hz, integral_zero]

private theorem mix_projected_zero {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (p : Level) (a : O) (i : ℕ) (M : Finset (Name O))
    (T : CompactTree (Name O)) (h : T.shareLeaf (mark i false) (mark i true)) :
    mixedProjectedMoment D ht G p a i M T = 0 := by
  unfold mixedProjectedMoment clippedAnchorNamed mixedProjectedTest markedFluctuation
  simp [h]

private theorem mix_charge_zero {P : Parameters} (X : Sample P) (s : History.Word)
    (e : Bool) (x : ℝ) (i j : ℕ) (aug : Bool) (T : MixTree s)
    (h : T.shareLeaf (mark i false) (mark i true)) :
    X.mixCharge s e x i j aug T = 0 := by
  unfold Sample.mixCharge
  rw [mix_projected_zero _ _ _ _ _ _ _ _ h]
  cases aug
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mix_clipped_zero _ _ _ _ _ i (by simp) _ h]
    simp
  · simp only [↓reduceIte]
    rw [mix_clipped_zero _ _ _ _ _ i (by simp) _ h]
    simp

private theorem mix_gate_eq {Y : Type} (q : ClockLevel) (i j : ℕ) (T : CompactTree (Name Y)) :
    clockGateProduct (hardClockGate q) (mixedSplitGates i j) T =
      (1 - (if T.shareLeaf (mark i false) (mark i true) then 0 else
          hardClockGate q (T.sharedLevel (mark i false) (mark i true)))) *
        (if T.shareLeaf (mark j false) (mark j true) then 0 else
          hardClockGate q (T.sharedLevel (mark j false) (mark j true))) := by
  simp [clockGateProduct, mixedSplitGates, clockGateFactor]

private theorem mix_valid {P : Parameters} {X : Sample P} {s : History.Word}
    {B : MixRow X s} (C : MixPanel B) (σ : Times)
    (hStrict : StrictAt 0 B.root) (hOcc : B.root.occupied)
    (hlive : C.live σ) : C.Valid σ := by
  obtain ⟨⟨hfix, -, -⟩, hne⟩ := hlive
  have hσ0 : σ 0 = 0 := hfix 0 (by simp [MixPanel.fixed])
  have hσ1 : σ 1 = 1 := hfix 1 (by simp [MixPanel.fixed])
  have hroot : B.root.retimeClocks σ = B.root :=
    CompactTree.retime_eq_of_fixed σ _ (fun u hu => hfix u (by simp [MixPanel.fixed, hu]))

  have hne' : (C.R.factor (.ofFree X.D.s (freeMeasure X.D)) σ *
      (clockGateProduct (hardClockGate B.q) (mixedSplitGates B.i B.j) (C.tree σ) *
        projectedScalarFactor X.D (mixMoving s false) (mixMoving s true) B.i B.j (C.tree σ))) *
      X.mixCharge s B.e B.x B.i B.j B.aug (C.tree σ) ≠ 0 := hne
  have hfac : C.R.factor (.ofFree X.D.s (freeMeasure X.D)) σ ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hgate : clockGateProduct (hardClockGate B.q) (mixedSplitGates B.i B.j) (C.tree σ) ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hch : X.mixCharge s B.e B.x B.i B.j B.aug (C.tree σ) ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hall : C.R.allowed σ := by
    by_contra h
    exact hfac (by rw [C.R.factor_eq]; simp only [h, ↓reduceIte])
  have hstrict : StrictAt 0 (C.tree σ) := by
    have := (order_route σ C.mem).mpr ⟨by rw [hσ0, hroot]; exact hStrict, hall⟩
    rw [hσ0] at this
    exact this
  obtain ⟨-, -, hlab, -⟩ := route_realize σ C.mem hall (by rw [hroot]; exact hStrict.2)
    (by rw [hroot]; exact hOcc)
  rw [hroot, C.fresh] at hlab
  obtain ⟨L, hL, hLn, hLm⟩ := mix_root_labels B
  have hnodup : (C.tree σ).labels.Nodup := by
    change (C.R.tree.retimeClocks σ).labels.Nodup
    rw [hlab, hL, Multiset.coe_add, Multiset.coe_nodup, List.nodup_append']
    refine ⟨?_, hLn, ?_⟩
    · simp [marks, mark, B.ne]
    · refine List.disjoint_left.2 ?_
      intro a ha hb
      simp only [marks, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact hLm _ _ hb
  have hoff : ¬ (C.tree σ).shareLeaf (mark B.i false) (mark B.i true) :=
    fun h => hch (mix_charge_zero X s B.e B.x B.i B.j B.aug _ h)
  rw [mix_gate_eq] at hgate
  simp only [hoff, ↓reduceIte] at hgate
  have hjq : ¬ (C.tree σ).shareLeaf (mark B.j false) (mark B.j true) ∧
      (C.tree σ).sharedLevel (mark B.j false) (mark B.j true) = B.q := by
    by_cases h1 : (C.tree σ).shareLeaf (mark B.j false) (mark B.j true)
    · exact absurd (by simp only [h1, ↓reduceIte, mul_zero]) hgate
    · simp only [h1, ↓reduceIte] at hgate
      refine ⟨h1, ?_⟩
      by_contra h2
      exact hgate (by simp [hardClockGate, h2])
  have hiq : (C.tree σ).sharedLevel (mark B.i false) (mark B.i true) ≠ B.q := by
    intro h
    exact hgate (by simp [hardClockGate, h])
  have hsplit : B.z (C.tree σ) = σ C.pivot :=
    CompactTree.retime_sharedLevel σ hσ1 _ _ _
  refine ⟨hstrict, hnodup, hoff, hsplit, hjq.2, ?_⟩

  have hRnd : C.R.tree.labels.Nodup := by
    have := hnodup
    change (C.R.tree.retimeClocks σ).labels.Nodup at this
    rwa [CompactTree.retime_labels] at this
  have hmem : ∀ b, (mark B.i b : MixName s) ∈ C.R.tree.labels := by
    intro b
    rw [← CompactTree.retime_labels σ C.R.tree, hlab]
    refine Multiset.mem_add.mpr (Or.inl ?_)
    cases b <;> simp [marks]
  have hS : ¬ C.R.tree.shareLeaf (mark B.i false) (mark B.i true) := by
    intro h
    exact hoff ((CompactTree.retime_shareLeaf σ _ _ C.R.tree).mpr h)
  have hfork : C.pivot ∈ C.R.tree.forkNodes :=
    CompactTree.sharedLevel_mem hRnd (hmem false) (hmem true) hS
  rcases (route_has_slot C.mem C.pivot).mp hfork with hfree | hroot'
  · exact Or.inl hfree
  · rcases mix_root_forks B _ hroot' with ⟨k, hk⟩ | hp | hq
    · exact Or.inr (Or.inr ⟨k, hk⟩)
    · exact Or.inr (Or.inl hp)
    · exfalso
      apply hiq
      have h1 : σ C.pivot = C.pivot := hfix _ (by simp [MixPanel.fixed, hroot'])
      change B.z (C.tree σ) = B.q
      rw [hsplit, h1, hq]

private theorem mix_adm_mul {Y : Type} {F G : CompactTree Y → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U * G U) := by
  obtain ⟨C, hC, hFb⟩ := hF.bdd
  obtain ⟨E, hE, hGb⟩ := hG.bdd
  refine ⟨fun t => (hF.meas t).mul (hG.meas t), C * E, mul_nonneg hC hE, fun t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hFb t) (hGb t) (norm_nonneg _) hC

private theorem mix_adm_sub {Y : Type} {F G : CompactTree Y → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U - G U) := by
  obtain ⟨C, hC, hFb⟩ := hF.bdd
  obtain ⟨E, hE, hGb⟩ := hG.bdd
  refine ⟨fun t => (hF.meas t).sub (hG.meas t), C + E, add_nonneg hC hE, fun t => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hFb t) (hGb t))

private theorem mix_adm_branch {Y : Type} (aug : Bool) {F G : CompactTree Y → ℝ}
    (hF : Admissible F) (hG : Admissible G) :
    Admissible (fun U => if aug then F U else G U) := by
  cases aug
  · exact hG
  · exact hF

private theorem mix_adm_gate {Y : Type} (q : ClockLevel) (gs : List (ClockGate Y)) :
    Admissible (fun U => clockGateProduct (hardClockGate q) gs U) :=
  ⟨fun t => measurable_clockGateProduct (measurable_hardClockGate q) gs t,
    1, zero_le_one, fun t => norm_clockGateProduct_le_one (hardClockGate_range q) gs t⟩

private theorem mix_adm_scalar {Y : Type} (D : Trial) (clock : WeakClock D)
    (a b : Y) (i j : ℕ) : Admissible (projectedScalarFactor D a b i j) :=
  ⟨fun T => by
      let _ := clockBorel T
      exact (projectedScalarFactor_cont D clock a b i j T).measurable,
    6, by norm_num, fun T => projectedScalarFactor_bound D a b i j T⟩

private theorem mix_four_small {d N : ℕ} (hN : N ≤ 34 * (d + 1)) :
    (N : ℝ)^4 ≤ Sides.price d 136 := by
  have hS : Sides.Small d 34 (N : ℝ) := Sides.Small.of_nat hN
  have h4 : Sides.Small d 136 ((N : ℝ) * N * N * N) :=
    (((hS.mul hS).mul hS).mul hS)
  have e : (N : ℝ)^4 = (N : ℝ) * N * N * N := by ring
  rw [e]
  exact h4.2

public theorem MixedPanel : SKSharp.Low.MixedPanelStatement := by
  intro hNorm
  refine ⟨200, fun P X hCharts => ?_⟩
  unfold Sample.MixPanelData
  intro s B C
  let e := B.e
  let x := B.x
  let i := B.i
  let j := B.j
  let aug := B.aug
  let q := B.q
  let _ : IsFiniteMeasure (freeMeasure X.D) := parisiFreeMeasure_finite X.D.profile.val X.D.s
  let w : CompactWeights := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  have hw := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
  have hwL := CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D)
  have hwR := CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)
  have hMass : X.D.s + (freeMeasure X.D).real univ = 1 := by
    rw [measureReal_def,
      show freeMeasure X.D univ = ENNReal.ofReal (1 - X.D.s) from
        parisiFreeMeasure_univ X.D.profile.val X.D.s,
      ENNReal.toReal_ofReal (by linarith [X.D.floorRange.2])]
    ring
  obtain ⟨M, hM⟩ := hCharts.bounded s
  have hC0 : (0 : ℝ) ≤ |M| := abs_nonneg M
  have hG : ∀ v : MixOld s → Configuration X.D.N, ‖X.mixG s x v‖ ≤ |M| := by
    intro v
    rw [show ‖X.mixG s x v‖ = |X.mixG s x v| from Real.norm_eq_abs _]
    exact (hM x _).trans (le_abs_self M)
  have hJ : ∀ v : MixOld s → Configuration X.D.N, ‖X.mixJ s e x v‖ ≤ |M| * 2 := by
    intro v
    exact augmentedMixedTest_bound X.D (X.mixG s x) (X.mark s e x)
      (.inr false) (.inr true) hC0 hG v
  have hAG := clippedProductMoment_admissible X.D X.ht.1 X.D.profile.val
    (X.mixG s x) hC0 hG ({i, j} : Finset ℕ)
  have hAJ := clippedProductMoment_admissible X.D X.ht.1 X.D.profile.val
    (X.mixJ s e x) (by positivity) hJ ({i} : Finset ℕ)
  have hMP := mixedProjectedMoment_admissible X.D X.ht.1 (X.mixG s x)
    (X.mark s e x) (mixMoving s false) i (mixNames s i) hC0 hG
  have hCh : Admissible (fun U : MixTree s => X.mixCharge s e x i j aug U) :=
    mix_adm_sub (mix_adm_branch aug hAJ hAG) hMP
  have hFac : Admissible (fun U : MixTree s => X.mixFactor s i j q U) :=
    mix_adm_mul (mix_adm_gate q (mixedSplitGates i j))
      (mix_adm_scalar X.D X.hc (mixMoving s false) (mixMoving s true) i j)
  let f : MixTree s → ℝ := fun U => X.mixFactor s i j q U * X.mixCharge s e x i j aug U
  have hf : Admissible f := mix_adm_mul hFac hCh
  obtain ⟨F, hF, hFb⟩ := hf.bdd
  have hfMeas : TreeTestMeasurable (fun _ : Unit => f) :=
    fun t => (hf.meas t).comp measurable_snd
  have hCoefMeas : TreeTestMeasurable (fun _ : Unit => X.mixFactor s i j q) :=
    fun t => (hFac.meas t).comp measurable_snd
  have hCoefBound : ∀ T : MixTree s, ‖X.mixFactor s i j q T‖ ≤ 6 := by
    intro T
    unfold Sample.mixFactor
    rw [norm_mul]
    calc
      ‖clockGateProduct (hardClockGate q) (mixedSplitGates i j) T‖ *
          ‖projectedScalarFactor X.D (mixMoving s false) (mixMoving s true) i j T‖
          ≤ 1 * ‖projectedScalarFactor X.D (mixMoving s false) (mixMoving s true) i j T‖ :=
            mul_le_mul_of_nonneg_right
              (norm_clockGateProduct_le_one (hardClockGate_range q) (mixedSplitGates i j) T)
              (norm_nonneg _)
      _ ≤ 1 * 6 := mul_le_mul_of_nonneg_left
            (projectedScalarFactor_bound X.D (mixMoving s false) (mixMoving s true) i j T)
            (by norm_num)
      _ = 6 := by ring
  have hrootSize : B.root.size ≤ 3 * s.length + 6 := by
    unfold MixRow.root Sample.mixRoot
    rw [comb_size]
    have hpast : (SKSharp.jointPast (X.past s B.x)).length = s.length := by
      simp [SKSharp.jointPast]
    by_cases ha : B.aug
    · simp [ha, SKSharp.jointAugment, renameObservations, hpast]
      try omega
    · simp [ha, renameObservations, hpast]
      try omega
  have hcoefPoly : ∀ σ, |C.coeff σ| ≤ 6 * ((B.root.size + 10 : ℕ) : ℝ)^4 := by
    intro σ
    change |C.R.factor w σ * X.mixFactor s i j q (C.R.tree.retimeClocks σ)| ≤ _
    have hRoute := route_coeff_bound hw C.mem σ
    have hA : ‖X.D.s‖ + (freeMeasure X.D).real univ ≤ 1 := by
      rw [Real.norm_of_nonneg X.D.floorRange.1.le]
      linarith [hMass]
    have hMul : ‖C.R.multiplier w σ‖ ≤ ((B.root.size + 10 : ℕ) : ℝ)^4 := by
      have hl : (marks i ++ marks j : List (MixName s)).length = 4 := by simp [marks]
      have hRoute' : ‖C.R.multiplier w σ‖ ≤
          (1 + (1 + ((B.root.size + 8 : ℕ) : ℝ)) *
            (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ 4 := by
        have hlen : C.slots.length = 4 := by
          have h2 := congrArg List.length C.fresh
          rw [List.length_map] at h2
          rw [h2]; exact hl
        simpa [hlen] using hRoute
      have hmono : 1 + (1 + ((B.root.size + 8 : ℕ) : ℝ)) *
          (‖X.D.s‖ + (freeMeasure X.D).real univ) ≤ (B.root.size + 10 : ℝ) := by
        have h0 : (0:ℝ) ≤ ‖X.D.s‖ + (freeMeasure X.D).real univ := by positivity
        push_cast
        nlinarith [hA]
      exact hRoute'.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmono) 4)
    have hfact : |C.R.factor w σ| ≤ ‖C.R.multiplier w σ‖ := by
      rw [C.R.factor_eq]
      split
      · exact le_of_eq (Real.norm_eq_abs _).symm
      · simp
    have hmf : |X.mixFactor s i j q (C.R.tree.retimeClocks σ)| ≤ 6 := by
      rw [← Real.norm_eq_abs]
      exact hCoefBound _
    calc
      |C.R.factor w σ * X.mixFactor s i j q (C.R.tree.retimeClocks σ)| =
          |C.R.factor w σ| * |X.mixFactor s i j q (C.R.tree.retimeClocks σ)| := abs_mul _ _
      _ ≤ ‖C.R.multiplier w σ‖ * 6 :=
        mul_le_mul hfact hmf (abs_nonneg _) (norm_nonneg _)
      _ ≤ ((B.root.size + 10 : ℕ) : ℝ)^4 * 6 :=
        mul_le_mul_of_nonneg_right hMul (by norm_num)
      _ = 6 * ((B.root.size + 10 : ℕ) : ℝ)^4 := by ring
  have hcoefBound : ∀ σ, |C.coeff σ| ≤ Sides.price (depth s) 200 := by
    intro σ
    have hN : B.root.size + 10 ≤ 34 * (depth s + 1) := by
      have hsLen : s.length ≤ depth s + 1 := by unfold depth; omega
      omega
    have hpow := mix_four_small hN
    have h6 : (0 : ℝ) ≤ 6 := by norm_num
    calc
      |C.coeff σ| ≤ 6 * ((B.root.size + 10 : ℕ) : ℝ)^4 := hcoefPoly σ
      _ ≤ 6 * Sides.price (depth s) 136 := mul_le_mul_of_nonneg_left hpow h6
      _ ≤ Sides.price (depth s) 200 := by
        have hsix : Sides.Small (depth s) 6 (6 : ℝ) := Sides.Small.of_nat (by nlinarith)
        have hpr := hsix.mul (Sides.Small.paid (depth s) 136)
        exact hpr.2.trans (by
          unfold Sides.price
          apply pow_le_pow_right₀ (by norm_num)
          omega)
  have hdepth : depth s ≤ X.d := by unfold depth; have := B.hs; omega
  have hStrict : StrictAt 0 B.root :=
    mix_root_strict X hCharts s hdepth B.e B.x B.hx B.aug B.q B.time
  have hOcc : B.root.occupied := mix_root_occupied X s B.e B.x B.aug B.q
  refine ⟨?_, ?_, hcoefBound, fun σ hlive => mix_valid C σ hStrict hOcc hlive⟩
  · have hterm : C.term = C.R.panel w f := by
      funext τ
      change (C.R.factor w τ * X.mixFactor s i j q (C.R.tree.retimeClocks τ)) *
          X.mixCharge s e x i j aug (C.R.tree.retimeClocks τ) =
        C.R.factor w τ * f (C.R.tree.retimeClocks τ)
      simp only [f]
      ring
    rw [hterm]
    exact C.R.regular_panel hw hwL hwR hfMeas hF hFb C.mem
  · change Regular (fun σ => C.R.factor w σ *
      X.mixFactor s i j q (C.R.tree.retimeClocks σ))
    exact C.R.regular_panel hw hwL hwR hCoefMeas (by norm_num) hCoefBound C.mem

end
end SKSharp.Lower.Proofs
