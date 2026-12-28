module
public import SX.Short.Statements.Charges
import ShortMixedCombRight
import ShortThermalPrefixGates

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites Cavity

noncomputable section

set_option maxHeartbeats 700000

private theorem slotIntegral_tendsto {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    (ν : Measure Level) [IsFiniteMeasure ν] {P : Times → ℝ} (hP : Placement.Regular P)
    (slots : List Level) (σ : I → Times) (τ : Times)
    (hσ : ∀ q, Tendsto (fun k => σ k q) l (𝓝 (τ q)))
    (h : SlotsAE ν (fun t => ∀ σ' : I → Times,
      (∀ q, Tendsto (fun k => σ' k q) l (𝓝 (t q))) →
      Tendsto (fun k => P (σ' k)) l (𝓝 (P t))) slots τ) :
    Tendsto (fun k => integrateSlots ν P slots (σ k)) l (𝓝 (integrateSlots ν P slots τ)) := by
  induction slots generalizing σ τ with
  | nil => exact h σ hσ
  | cons u us ih =>
    obtain ⟨C, hC, hb⟩ := hP.bound
    let B := C * (ν.real univ) ^ us.length
    simp only [integrateSlots]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (.of_forall fun k =>
        ((hP.integrateSlots ν us).meas.comp (measurable_update (σ k))).aestronglyMeasurable)
      (.of_forall fun k => .of_forall fun r => ?_) (integrable_const B) ?_
    · dsimp only [B]
      rw [mul_comm C]
      exact integrateSlots_norm_le ν us P hC hb _
    · change ∀ᵐ r ∂ν, SlotsAE ν _ us (Function.update τ u r) at h
      refine h.mono fun r hr => ih (fun k => Function.update (σ k) u r)
        (Function.update τ u r) (fun q => ?_) hr
      by_cases hq : q = u
      · subst q
        simpa only [Function.update_self] using
          (tendsto_const_nhds : Tendsto (fun _ : I => r) l (𝓝 r))
      · simpa only [Function.update_of_ne hq] using hσ q

private theorem retimedTest_tendsto {X I : Type} {l : Filter I} (F : CompactTree X → ℝ)
    (hF : ∀ S : CompactShape X, Continuous (fun c : clocks S => F (CompactShape.realize S c)))
    (T : CompactTree X) (σ : I → Times) (τ : Times)
    (hσ : ∀ q, Tendsto (fun k => σ k q) l (𝓝 (τ q))) :
    Tendsto (fun k => F (T.retimeClocks (σ k))) l (𝓝 (F (T.retimeClocks τ))) := by
  let S := (shapeOf T).1
  let c := (shapeOf T).2
  have h (s : Times) : T.retimeClocks s = CompactShape.realize S (mapClocks s S c) := by
    rw [realize_mapClocks_retime, show CompactShape.realize S c = T from realize_shapeOf T]
  simp_rw [h]
  exact (hF S).continuousAt.tendsto.comp
    ((clockTendsto_iff S _ _).mp (treeClockTendsto_retime S c hσ))

private theorem stampedRun_continuous {X Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    (D : Trial) (hν : ∀ p, freeMeasure D {p} = 0)
    (T : CompactTree X) (slots : List (X × ClockLevel)) (hu : Unused 0 T slots)
    (u : ClockLevel) (gs : List (ClockGate X)) (F : CompactTree X → ℝ) (hF : Admissible F)
    (hFc : ∀ S : CompactShape X, Continuous (fun c : clocks S => F (CompactShape.realize S c)))
    (σ : Y → Times) (hσ : ∀ q, Continuous (fun y => σ y q)) :
    Continuous (fun y => stampedRun (.ofFree D.s (freeMeasure D)) 0 slots T (σ y) u gs F) := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := parisiFreeMeasure_finite D.profile.val D.s
  obtain ⟨hL, hR⟩ := ofFree_continuous D.s hν
  obtain ⟨C, hC, hb⟩ := hF.bdd
  let term (R : Route X) (y : Y) := clockGateProduct (hardClockGate u) gs R.tree *
    integrateSlots w.free (R.panel w F) R.freeSlots (σ y)
  have hterm (R : Route X) (hRt : R ∈ routes 0 slots T) : Continuous (term R) := by
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro y
    have hReg := R.regular_panel (CompactWeights.ofFree_bounded D.s (freeMeasure D))
      hL.measurable hR.measurable hF.scalar_treeMeasurable hC hb hRt
    refine slotIntegral_tendsto w.free hReg R.freeSlots σ (σ y)
      (fun q => (hσ q).continuousAt.tendsto) ?_
    refine SlotsAE.mono R.freeSlots (σ y)
      (R.slotsAE_separated hν (R.clean_draws hu hRt) (σ y)) ?_
    intro τ hsep σ' hσ'
    exact (R.factor_tendsto hL hR σ' τ hσ' hsep).mul
      (retimedTest_tendsto F hFc R.tree σ' τ hσ')
  have hsum (rs : List (Route X)) (hrs : ∀ R ∈ rs, R ∈ routes 0 slots T) :
      Continuous (fun y => (rs.map (fun R => term R y)).sum) := by
    induction rs with
    | nil => exact continuous_const
    | cons R rs ih =>
      exact (hterm R (hrs R List.mem_cons_self)).add
        (ih (fun V hV => hrs V (List.mem_cons_of_mem _ hV)))
  exact hsum _ (fun _ => id)

private abbrev ReplacementNames (h : ℕ) := Name (JointName h ⊕ Bool)

private def replacementPast {h : ℕ} (v : Fin h → Level) (p : Level) (aug : Bool) :
    Observations (ReplacementNames h) :=
  if aug then jointAugment (jointPast v) p
  else renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast v)

private def replacementTree {h : ℕ} (v : Fin h → Level) (p r : Level) (aug : Bool) :
    CompactTree (ReplacementNames h) :=
  combTree (.inl (.inl (none, false))) (.inl (.inl (none, true))) r (replacementPast v p aug)

private theorem replacementPast_clocks {h : ℕ} (v : Fin h → Level) (p : Level) (aug : Bool) :
    (replacementPast v p aug).map Prod.fst = List.ofFn v ++ (if aug then [p] else []) := by
  have hV : (jointPast v).map Prod.fst = List.ofFn v := by
    rw [jointPast, List.map_ofFn]
    rfl
  cases aug <;> simp [replacementPast, jointAugment, renameObservations_clocks, hV]

private theorem retime_comb {X : Type} (a b : X) (σ : Times) (r : Level) (B : Observations X) :
    (combTree a b r B).retimeClocks σ = combTree a b (σ r) (B.map fun z => (σ z.1, z.2)) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig, ih]

private theorem exists_clockSymbols (h : ℕ) :
    ∃ e : Fin h ⊕ Bool → Level, Function.Injective e ∧ ∀ k, e k ≠ 0 ∧ e k ≠ 1 := by
  let _ : Infinite Level := infinite_coe_iff.2 (Icc_infinite (by norm_num : (0 : ℝ) < 1))
  let S : Set Level := univ \ {0, 1}
  have hs : S.Infinite := Set.infinite_univ.sdiff (Set.toFinite _)
  let a := Fintype.equivFin (Fin h ⊕ Bool)
  let b := Set.Infinite.natEmbedding S hs
  let e (k : Fin h ⊕ Bool) := (b (a k).val).val
  refine ⟨e, fun k l hk => a.injective (Fin.ext (b.injective (Subtype.ext hk))), ?_⟩
  intro k
  simpa only [e, S, Set.mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, not_or] using
    (b (a k).val).property

private def replacementClocks {h : ℕ} (e : Fin h ⊕ Bool → Level) (p : Level)
    (z : JointTimes h) (q : Level) : Level :=
  if H : ∃ k, e k = q then
    Sum.elim z.1 (fun b => if b then z.2 else p) (Classical.choose H)
  else q

private theorem replacementClocks_at {h : ℕ} (e : Fin h ⊕ Bool → Level) (he : Function.Injective e)
    (p : Level) (z : JointTimes h) (k : Fin h ⊕ Bool) :
    replacementClocks e p z (e k) = Sum.elim z.1 (fun b => if b then z.2 else p) k := by
  have H : ∃ l, e l = e k := ⟨k, rfl⟩
  simp only [replacementClocks, dite_eq_left H, he (Classical.choose_spec H)]

private theorem replacementClocks_continuous {h : ℕ} (e : Fin h ⊕ Bool → Level) (p q : Level) :
    Continuous (fun z : JointTimes h => replacementClocks e p z q) := by
  unfold replacementClocks
  split
  · rename_i H
    cases Classical.choose H with
    | inl k => exact (continuous_apply k).comp continuous_fst
    | inr b => cases b <;> simp only [Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
        continuous_const, continuous_snd]
  · exact continuous_const

private theorem replacementTree_retime {h : ℕ} (e : Fin h ⊕ Bool → Level)
    (he : Function.Injective e) (z : JointTimes h) (p : Level) (aug : Bool) :
    (replacementTree (fun k => e (.inl k)) (e (.inr false)) (e (.inr true)) aug).retimeClocks
      (replacementClocks e p z) = replacementTree z.1 p z.2 aug := by
  have hold (k : Fin h) : replacementClocks e p z (e (.inl k)) = z.1 k :=
    replacementClocks_at e he p z (.inl k)
  have hadd : replacementClocks e p z (e (.inr false)) = p :=
    replacementClocks_at e he p z (.inr false)
  have hcurrent : replacementClocks e p z (e (.inr true)) = z.2 :=
    replacementClocks_at e he p z (.inr true)
  simp only [replacementTree, retime_comb, hcurrent]
  congr 1
  cases aug <;>
    simp [replacementPast, jointAugment, renameObservations, jointPast, List.map_ofFn, hold, hadd,
      Function.comp_def]

private def replacementRun {h : ℕ} (D : Trial) (t : JointTimes h) (r : Level) (aug : Bool)
    (i j : ℕ) (F : CompactTree (ReplacementNames h) → ℝ) : ℝ :=
  (replacementTree t.1 t.2 r aug).run (.ofFree D.s (freeMeasure D)) 0 (marks i ++ marks j)
    (fun U => clockGateProduct (hardClockGate r) (mixedSplitGates i j) U * F U)

private theorem exists_replacementTrace {h : ℕ} (D : Trial) (hν : ∀ p, freeMeasure D {p} = 0)
    (p : Level) (aug : Bool) (i j : ℕ) (F : CompactTree (ReplacementNames h) → ℝ)
    (hF : Admissible F)
    (hFc : ∀ S : CompactShape (ReplacementNames h),
      Continuous (fun c : clocks S => F (CompactShape.realize S c))) :
    ∃ L : JointTimes h → ℝ, Continuous L ∧
      ∀ z, z.2 ≠ 1 → (∀ k, z.1 k ≠ z.2) → (aug = true → p ≠ z.2) →
        replacementRun D (z.1, p) z.2 aug i j F = L z := by
  obtain ⟨e, he, hends⟩ := exists_clockSymbols h
  let u := e (.inr true)
  let T := replacementTree (fun k => e (.inl k)) (e (.inr false)) u aug
  let σ := replacementClocks e p
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := parisiFreeMeasure_finite D.profile.val D.s
  obtain ⟨slots, hnames, hnd, hout⟩ := exists_slots_outside
    (insert 0 (insert 1 T.forkNodes)) (marks i ++ marks j)
  have hslots : Unused 0 T slots :=
    ⟨hnd, fun z hz => ⟨fun h0 => hout z hz (h0.symm ▸ Finset.mem_insert_self _ _),
      fun hT => hout z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hT))⟩⟩
  have htop : (1 : Level) ∉ slots.map Prod.snd := by
    intro hs
    obtain ⟨z, hz, hz1⟩ := List.mem_map.mp hs
    exact hout z hz (hz1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨fun z => stampedRun w 0 slots T (σ z) u (mixedSplitGates i j) F,
    stampedRun_continuous D hν T slots hslots u _ F hF hFc σ
      (replacementClocks_continuous e p), ?_⟩
  intro z hr1 hOld hAdded
  have h0 : σ z 0 = 0 := by
    simp [σ, replacementClocks, show ¬ ∃ k, e k = 0 from fun ⟨k, hk⟩ => (hends k).1 hk]
  have h1 : σ z 1 = 1 := by
    simp [σ, replacementClocks, show ¬ ∃ k, e k = 1 from fun ⟨k, hk⟩ => (hends k).2 hk]
  have hr : σ z u = z.2 := replacementClocks_at e he p z (.inr true)
  have hfork : u ∈ T.forkNodes := (comb_forks u).mpr (Or.inr rfl)
  have hunique (q : Level) (hq : q ∈ insert 1 T.forkNodes) (hq' : q ≠ u) : σ z q ≠ σ z u := by
    rw [hr]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [h1]
      exact hr1.symm
    · rcases (comb_forks q).mp hq with hPast | heq
      · rw [replacementPast_clocks] at hPast
        rcases List.mem_append.mp hPast with hPast | hAug
        · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hPast
          change replacementClocks e p z (e (.inl k)) ≠ z.2
          rw [replacementClocks_at e he p z (.inl k)]
          exact hOld k
        · cases aug with
          | false => simp at hAug
          | true =>
            have heq : q = e (.inr false) := List.mem_singleton.mp hAug
            subst q
            change replacementClocks e p z (e (.inr false)) ≠ z.2
            rw [replacementClocks_at e he p z (.inr false)]
            exact hAdded rfl
      · exact (hq' heq).elim
  obtain ⟨hL, hR⟩ := ofFree_continuous D.s hν
  obtain ⟨C, hC, hb⟩ := hF.bdd
  have hs := run_eq_stamped w hν (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    hL.measurable hR.measurable 0 slots T hslots (σ z) h1 u hfork htop hunique
    (mixedSplitGates i j) F hF.scalar_treeMeasurable C hC hb
  rw [h0, hr, hnames, replacementTree_retime e he z p aug] at hs
  exact hs

private def replacementCharge {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (p : Level)
    (G : JointTest h x.D.N) (i j : ℕ) (aug : Bool) (U : CompactTree (ReplacementNames h)) : ℝ :=
  let e := jointInclusion (JointName h)
  let a := e (none, false)
  let b := e (none, true)
  let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
  let H := fun y : JointName h ⊕ Bool → Configuration x.D.N => G (y ∘ e)
  let V := if aug then augmentedMixedTest x.D H p (.inr false) (.inr true) else H
  let I : Labels := if aug then {i} else {i, j}
  mixedRowCharge x.D f.ht.1 V a b i j I U - mixedProjectedCharge x.D f.ht.1 H p a b i j M U

private theorem replacementCharge_continuous {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (p : Level) (G : JointTest h x.D.N) (i j : ℕ) (aug : Bool)
    (S : CompactShape (ReplacementNames h)) :
    Continuous (fun c : clocks S => replacementCharge f p G i j aug (CompactShape.realize S c)) := by
  unfold replacementCharge
  dsimp only
  exact (mixedRowCharge_cont x.D f.hc f.ht.1 _ _ _ i j _ S).sub
    (mixedProjectedCharge_cont x.D f.hc f.ht.1 _ p _ _ i j _ S)

private theorem replacementCharge_admissible {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (p : Level) (G : JointTest h x.D.N) (i j : ℕ) (aug : Bool) :
    Admissible (replacementCharge f p G i j aug) := by
  refine ⟨fun S => ?_, ?_⟩
  · let _ := clockBorel S
    exact (replacementCharge_continuous f p G i j aug S).measurable
  · let e := jointInclusion (JointName h)
    let a := e (none, false)
    let b := e (none, true)
    let H (y : JointName h ⊕ Bool → Configuration x.D.N) := G (y ∘ e)
    let V := if aug then augmentedMixedTest x.D H p (.inr false) (.inr true) else H
    let I : Labels := if aug then {i} else {i, j}
    let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
    have hH (y : JointName h ⊕ Bool → Configuration x.D.N) : ‖H y‖ ≤ ‖G‖ :=
      norm_le_pi_norm G (y ∘ e)
    have hV (y : JointName h ⊕ Bool → Configuration x.D.N) : ‖V y‖ ≤ ‖G‖ * 2 := by
      cases aug with
      | false =>
        change ‖H y‖ ≤ ‖G‖ * 2
        exact (hH y).trans (by linarith only [norm_nonneg G])
      | true => exact augmentedMixedTest_bound x.D H p (.inr false) (.inr true) (norm_nonneg G) hH y
    obtain ⟨A, hA, hrow⟩ := (mixedRowCharge_admissible x.D f.hc f.ht.1 V a b i j I
      (mul_nonneg (norm_nonneg G) zero_le_two) hV).bdd
    obtain ⟨B, hB, hproj⟩ := (mixedProjectedCharge_admissible x.D f.hc f.ht.1 H p a b i j M
      (norm_nonneg G) hH).bdd
    exact ⟨A + B, add_nonneg hA hB, fun U => (norm_sub_le _ _).trans (add_le_add (hrow U) (hproj U))⟩

private theorem measurable_shortClass_eq {h : ℕ} (t : JointTimes h) (c : ShortLocation) :
    MeasurableSet {q : Level | shortClass t q = c} := by
  let A : Set Level := {t.2}
  let B : Set Level := range t.1
  let C : Set Level := Iio t.2
  have ha : MeasurableSet A := measurableSet_singleton _
  have hb : MeasurableSet B := (Set.finite_range t.1).measurableSet
  have hc : MeasurableSet C := measurableSet_Iio
  let S : ShortLocation → Set Level
    | .prescribed => Aᶜ ∩ B
    | .freshBefore => Aᶜ ∩ Bᶜ ∩ C
    | .added => A
    | .after => Aᶜ ∩ Bᶜ ∩ Cᶜ
  have hS (d : ShortLocation) : MeasurableSet (S d) := by
    cases d
    · exact ha.compl.inter hb
    · exact (ha.compl.inter hb.compl).inter hc
    · exact ha
    · exact (ha.compl.inter hb.compl).inter hc.compl
  convert hS c using 1
  ext q
  cases c <;> simp only [S, A, B, C, shortClass, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
    mem_singleton_iff, mem_Iio, List.mem_ofFn, mem_range] <;> split_ifs <;> simp_all

private theorem add_admissible {X : Type} {F G : CompactTree X → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U + G U) := by
  obtain ⟨A, hA, hFb⟩ := hF.bdd
  obtain ⟨B, hB, hGb⟩ := hG.bdd
  exact ⟨fun S => (hF.meas S).add (hG.meas S), A + B, add_nonneg hA hB,
    fun U => (norm_add_le _ _).trans (add_le_add (hFb U) (hGb U))⟩

private theorem sum_replacements {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ) (aug : Bool) (r : Level) :
    shortResidualSum (fun c => shortReplacement f t G i j aug c r) =
      replacementRun x.D t r aug i j (replacementCharge f t.2 G i j aug) := by
  let T := replacementTree t.1 t.2 r aug
  let xs : List (ReplacementNames h) := marks i ++ marks j
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite x.D.profile.val x.D.s
  let F (U : CompactTree (ReplacementNames h)) :=
    clockGateProduct (hardClockGate r) (mixedSplitGates i j) U * replacementCharge f t.2 G i j aug U
  let J (c : ShortLocation) (U : CompactTree (ReplacementNames h)) :=
    if shortClass t (U.sharedLevel (mark i false) (mark i true)) = c then F U else 0
  have hF : Admissible F := pairClockGate_admissible r _ (replacementCharge_admissible f t.2 G i j aug)
  have hJ (c : ShortLocation) : Admissible (J c) := by
    constructor
    · intro S
      let _ := clockBorel S
      exact Measurable.ite ((measurable_shortClass_eq t c).preimage
        (continuous_sharedLevel (mark i false) (mark i true) S).measurable) (hF.meas S) measurable_const
    · obtain ⟨A, hA, hFb⟩ := hF.bdd
      refine ⟨A, hA, fun U => ?_⟩
      dsimp only [J]
      split_ifs
      · exact hFb U
      · exact norm_zero.trans_le hA
  change shortResidualSum (fun c => T.run (.ofFree x.D.s ν) 0 xs (J c)) =
    T.run (.ofFree x.D.s ν) 0 xs F
  let hp := hJ .prescribed
  let hf := hJ .freshBefore
  let ha := hJ .added
  let hh := hJ .after
  dsimp only [shortResidualSum]
  rw [← Thermal.admissible_run_add hp hf x.D.s ν 0 xs T,
    ← Thermal.admissible_run_add (add_admissible hp hf) ha x.D.s ν 0 xs T,
    ← Thermal.admissible_run_add (add_admissible (add_admissible hp hf) ha) hh x.D.s ν 0 xs T]
  congr 1
  funext U
  unfold J
  cases shortClass t (U.sharedLevel (mark i false) (mark i true)) <;> simp

private def replacementSlice (D : Trial) (h : ℕ) (p : Level) : Set (Fin h → Level) :=
  {v | (v, p) ∈ jointDomain D h (· ≤ ·) ∧ ∀ k, v k < p}

private theorem jointDomain_current {D : Trial} {h : ℕ} {rel : Level → Level → Prop}
    {t : JointTimes h} (ht : t ∈ jointDomain D h rel) : t.2 ∈ Ioo (0 : Level) 1 ∩ freeSupport D :=
  ht.2 _ (List.mem_append_right _ (List.mem_singleton_self _))

private theorem sum_residual_continuousOn {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (hlim : ShortReplacementLimitStatement) (f : ShortFrame x) (p : Level)
    (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G) (i j : ℕ)
    (hi : i ∈ shortTiePool) (hj : j ∈ shortTiePool) (hij : i ≠ j) (aug : Bool) :
    ContinuousOn (fun v => shortResidualSum (shortResidual f (v, p) G i j aug))
      (replacementSlice x.D h p) := by
  have hatom : ∀ q, freeMeasure x.D {q} = 0 := x.near.2.2.2.1
  obtain ⟨L, hL, he⟩ := exists_replacementTrace x.D hatom p aug i j (replacementCharge f p G i j aug)
    (replacementCharge_admissible f p G i j aug) (replacementCharge_continuous f p G i j aug)
  have hC : Continuous (fun v : Fin h → Level => L (v, p)) :=
    hL.comp (continuous_id.prodMk continuous_const)
  refine hC.continuousOn.congr ?_
  intro v hv
  have hp : p < 1 := (jointDomain_current hv.1).1.2
  cases aug with
  | false =>
    change shortResidualSum (fun c => shortReplacement f (v, p) G i j false c p) = L (v, p)
    rw [sum_replacements]
    exact he (v, p) hp.ne (fun k => (hv.2 k).ne) (by simp)
  | true =>
    have hRight : Tendsto (fun r => replacementRun x.D (v, p) r true i j
        (replacementCharge f p G i j true)) (𝓝[>] p) (𝓝 (L (v, p))) := by
      have h : ContinuousAt (fun r => L (v, r)) p :=
        (hL.comp (continuous_const.prodMk continuous_id)).continuousAt
      refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi p), eventually_ne_const_atRight p 1] with r hr hr1
      have hpr : p < r := hr
      exact (he (v, r) hr1.symm (fun k => ((hv.2 k).trans hpr).ne) (fun _ => ne_of_lt hpr)).symm
    have hloc := hlim f h (v, p) hv.1 hv.2 G hG i hi j hj hij
    have hsum := (((hloc .prescribed).add (hloc .freshBefore)).add (hloc .added)).add (hloc .after)
    change Tendsto (fun r => shortResidualSum (fun c => shortReplacement f (v, p) G i j true c r))
      (𝓝[>] p) (𝓝 (shortResidualSum (shortResidual f (v, p) G i j true))) at hsum
    simp_rw [sum_replacements] at hsum
    have : (𝓝[>] p).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hp⟩
    exact tendsto_nhds_unique hsum hRight

private theorem pool_residual_continuousOn {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (hlim : ShortReplacementLimitStatement) (f : ShortFrame x) (p : Level)
    (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G) :
    ContinuousOn (fun v => shortPoolResidual f.Q.alpha (shortResidual f (v, p) G))
      (replacementSlice x.D h p) := by
  have hdiff (i j : ℕ) (hi : i ∈ shortTiePool) (hj : j ∈ shortTiePool) (hij : i ≠ j) :
      ContinuousOn (fun v => shortResidualSum (shortResidual f (v, p) G i j false) -
        shortResidualSum (shortResidual f (v, p) G i j true)) (replacementSlice x.D h p) :=
    (sum_residual_continuousOn hlim f p G hG i j hi hj hij false).sub
      (sum_residual_continuousOn hlim f p G hG i j hi hj hij true)
  unfold shortPoolResidual poolAverage
  refine continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum _ ?_))
  intro A hA
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hne, hpair⟩ := combMark_pair hcard
  have hmem (k : ℕ) : k ∈ A ↔ k ∈ {combMark A, combMark (A.erase (combMark A))} :=
    Finset.ext_iff.mp hpair k
  have hi : combMark A ∈ shortTiePool := hsub ((hmem _).mpr (by simp))
  have hj : combMark (A.erase (combMark A)) ∈ shortTiePool := hsub ((hmem _).mpr (by simp))
  exact (hdiff _ _ hi hj hne).add (hdiff _ _ hj hi hne.symm)

private theorem strict_in_slice {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· < ·)) : t.1 ∈ replacementSlice D h t.2 := by
  exact ⟨⟨ht.1.imp (fun h => h.le), ht.2⟩, fun k =>
    (List.pairwise_append.mp ht.1).2.2 _ (List.mem_ofFn.mpr ⟨k, rfl⟩) _ (List.mem_singleton_self _)⟩

private theorem strict_keep_current {D : Trial} {h : ℕ} {z : JointTimes h} {p : Level}
    (hz : z ∈ jointDomain D h (· < ·)) (hp : p ∈ Ioo (0 : Level) 1 ∩ freeSupport D)
    (hold : ∀ k, z.1 k < p) : (z.1, p) ∈ jointDomain D h (· < ·) := by
  refine ⟨List.pairwise_append.mpr ⟨(List.pairwise_append.mp hz.1).1,
    List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    rw [List.mem_singleton.mp hb]
    exact hold k
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hz.2 q (List.mem_append_left _ hq)
    · exact (List.mem_singleton.mp hq).symm ▸ hp

public theorem ShortReplacementWeak : SKSharp.ShortReplacementWeakStatement := by
  intro hlim hidentity hmove s n x f h hh t ht hold G hG
  cases h with
  | zero => omega
  | succ j =>
    let U := jointDomain x.D (j + 1) (· < ·)
    let V := jointDomain x.D (j + 1) (· ≤ ·)
    let S := replacementSlice x.D (j + 1) t.2
    obtain ⟨hclosure, hterms, hmixed, _, _, hstrict, _, _, hready⟩ := f.ready j
    have hEq (z : JointTimes (j + 1)) (hz : z ∈ U) :
        shortTieError x.D f.T (j + 1) (z, G) = shortPoolResidual f.Q.alpha (shortResidual f z G) := by
      have hv := strict_in_slice hz
      have hW : 0 < x.W := by
        unfold ShortCase.W UpperFlank.width
        exact mul_pos (radius_pos x.D.positiveSize) (Real.rpow_pos_of_pos (one_pos.trans_le x.one) _)
      have hT := (hstrict z hz G).1
      have hMix := (hready z hv.1 G hG).2.2.1 x.W hW
      have hId := hidentity hmove f (j + 1) z hz G hG (hlim f (j + 1) z hv.1 hv.2 G hG)
      dsimp only at hId
      unfold shortTieError
      rw [hT, hMix, hId]
      ring
    have herr : ContinuousOn (fun v => shortTieError x.D f.T (j + 1) ((v, t.2), G)) S := by
      have h : ContinuousOn (shortTieError x.D f.T (j + 1)) (V ×ˢ univ) :=
        ((continuous_apply (4 : Fin 8)).comp_continuousOn hterms).sub (continuousOn_const.mul hmixed)
      exact h.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
        (fun _ hv => ⟨hv.1, mem_univ _⟩)
    have hres := pool_residual_continuousOn hlim f t.2 G hG
    have htS : t.1 ∈ S := ⟨ht, hold⟩
    have : (𝓝[U] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclosure ht)
    have htend : Tendsto (fun z : JointTimes (j + 1) => z.1) (𝓝[U] t) (𝓝 t.1) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hbelow : ∀ᶠ z : JointTimes (j + 1) in 𝓝[U] t, ∀ k, z.1 k < t.2 :=
      Filter.eventually_all.mpr fun k => ((continuous_apply k).continuousAt.tendsto.comp htend)
        (Iio_mem_nhds (hold k))
    have hstrict' : ∀ᶠ z in 𝓝[U] t, (z.1, t.2) ∈ U := by
      filter_upwards [self_mem_nhdsWithin, hbelow] with z hz hzbelow
      exact strict_keep_current hz (jointDomain_current ht) hzbelow
    have htendS : Tendsto (fun z : JointTimes (j + 1) => z.1) (𝓝[U] t) (𝓝[S] t.1) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, hstrict'.mono (fun _ hz => strict_in_slice hz)⟩
    have hleft := (herr t.1 htS).tendsto.comp htendS
    have hright := (hres t.1 htS).tendsto.comp htendS
    exact tendsto_nhds_unique (hleft.congr' (hstrict'.mono fun z hz => hEq (z.1, t.2) hz)) hright

end
end SKSharp.Short.Proofs
