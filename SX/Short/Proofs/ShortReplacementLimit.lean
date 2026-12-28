module
public import SX.Short.Statements.Charges
import ShortMixedCombComparison
import ShortMixedStampedRun
import KCompactClockGate
import HeatCompactMarks
import KScalarWindowCumulant

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology
open Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames
open scoped Classical

set_option maxHeartbeats 1000000

private noncomputable def gatedTest {X : Type} (P : ClockLevel → Prop) (x y : X)
    (Φ : CompactTree X → ℝ) (U : CompactTree X) : ℝ :=
  (if P (U.sharedLevel x y) then 1 else 0) * Φ U

private theorem gatedTest_admissible {X : Type} (P : ClockLevel → Prop)
    (hP : MeasurableSet {y | P y}) (x y : X) {Φ : CompactTree X → ℝ} (hΦ : Admissible Φ) :
    Admissible (gatedTest P x y Φ) := by
  obtain ⟨B, hB, hb⟩ := hΦ.bdd
  refine ⟨fun S => ?_, ⟨B, hB, fun U => ?_⟩⟩
  · let _ := clockBorel S
    have hs : MeasurableSet {c : clocks S | P ((CompactShape.realize S c).sharedLevel x y)} :=
      (continuous_sharedLevel x y S).measurable hP
    exact (Measurable.ite hs measurable_const measurable_const).mul (hΦ.meas S)
  · unfold gatedTest
    split_ifs
    · rw [one_mul]; exact hb U
    · rw [zero_mul, norm_zero]; exact hB

private theorem sub_admissible {X : Type} {F G : CompactTree X → ℝ}
    (hFc : ∀ S : CompactShape X, Continuous (fun c : clocks S => F (CompactShape.realize S c)))
    (hGc : ∀ S : CompactShape X, Continuous (fun c : clocks S => G (CompactShape.realize S c)))
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U - G U) := by
  obtain ⟨A, hA, ha⟩ := hF.bdd
  obtain ⟨B, hB, hb⟩ := hG.bdd
  refine ⟨fun S => ?_, ⟨A + B, add_nonneg hA hB, fun U => ?_⟩⟩
  · let _ := clockBorel S
    exact ((hFc S).sub (hGc S)).measurable
  · exact (norm_sub_le _ _).trans (add_le_add (ha U) (hb U))

private theorem gated_eventually_const {X : Type} (P : ClockLevel → Prop) (q : ClockLevel)
    (hP : (∀ᶠ k in 𝓝[>] q, P k) ∨ ∀ᶠ k in 𝓝[>] q, ¬P k) (x y : X) (T : CompactTree X)
    (τ : Times) (u : ClockLevel) (hu : (1:ClockLevel) ≠ u) (hτ : τ 1 = 1) :
    ∃ e : ℝ, ∀ᶠ k in 𝓝[>] q,
      (if P ((T.retimeClocks (Function.update τ u k)).sharedLevel x y) then (1:ℝ) else 0) = e := by
  have h1 (k : ClockLevel) : Function.update τ u k 1 = 1 := by
    rw [Function.update_of_ne hu]; exact hτ
  simp_rw [fun k => CompactTree.retime_sharedLevel (Function.update τ u k) (h1 k) x y T]
  by_cases hv : T.sharedLevel x y = u
  · rw [hv]
    simp only [Function.update_self]
    rcases hP with h | h
    · exact ⟨1, h.mono fun k hk => by simp [hk]⟩
    · exact ⟨0, h.mono fun k hk => by simp [hk]⟩
  · simp only [Function.update_of_ne hv]
    exact ⟨_, Eventually.of_forall fun _ => rfl⟩

private theorem route_limit {X : Type} {w : CompactWeights} [IsFiniteMeasure w.free]
    (hν : ∀ p, w.free {p} = 0) (hL : Continuous w.left) (hR : Continuous w.right)
    {b m : ℝ} (hw : w.Bounded b m)
    (R : Route X) (a : ClockLevel) (xs : List (X × ClockLevel)) (T : CompactTree X)
    (hu : Unused a T xs) (hRt : R ∈ routes a xs T) (u : ClockLevel) (huT : u ∈ T.forkNodes)
    (hu1 : (1:ClockLevel) ≠ u) (htop : (1:ClockLevel) ∉ xs.map Prod.snd) (σ : Times)
    (hσ : σ 1 = 1) (P : ClockLevel → Prop) (hPm : MeasurableSet {y | P y}) (q : ClockLevel)
    [(𝓝[>] q).NeBot] (hP : (∀ᶠ k in 𝓝[>] q, P k) ∨ ∀ᶠ k in 𝓝[>] q, ¬P k) (x y : X)
    (Φ : CompactTree X → ℝ)
    (hΦc : ∀ S : CompactShape X, Continuous (fun c : clocks S => Φ (CompactShape.realize S c)))
    (hΦ : Admissible Φ) :
    ∃ L, Tendsto (fun k => integrateSlots w.free (R.panel w (gatedTest P x y Φ)) R.freeSlots
      (Function.update σ u k)) (𝓝[>] q) (𝓝 L) := by
  have hF := gatedTest_admissible P hPm x y hΦ
  obtain ⟨C, hC, hCb⟩ := hF.bdd
  have hNo : u ∉ R.freeSlots := by
    intro he
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hRt).subset he)
    exact (hu.2 z hz).2 (hEq.symm ▸ huT)
  have hReg := R.regular_panel hw hL.measurable hR.measurable hF.scalar_treeMeasurable hC hCb hRt
  obtain ⟨B, _, hB⟩ := hReg.bound
  let Fk : ClockLevel → Times → ℝ := fun k τ =>
    R.panel w (gatedTest P x y Φ) (Function.update τ u k)
  have hEq (k : ClockLevel) : integrateSlots w.free (R.panel w (gatedTest P x y Φ)) R.freeSlots
      (Function.update σ u k) = integrateSlots w.free (Fk k) R.freeSlots σ :=
    integrateSlots_updateOutside w.free _ R.freeSlots σ u k hNo
  have hMeas (k : ClockLevel) : Measurable (Fk k) :=
    hReg.meas.comp ((measurable_update' (a := u)).comp (measurable_id.prodMk measurable_const))
  have hComm (Q : Times → Prop) :
      SlotsAE w.free Q R.freeSlots (Function.update σ u q) ↔
        SlotsAE w.free (fun τ => Q (Function.update τ u q)) R.freeSlots σ := by
    have hGen (ds : List ClockLevel) (hU : u ∉ ds) (τ : Times) :
        SlotsAE w.free Q ds (Function.update τ u q) ↔
          SlotsAE w.free (fun τ' => Q (Function.update τ' u q)) ds τ := by
      induction ds generalizing τ with
      | nil => rfl
      | cons h ds ih =>
        have hne : u ≠ h := fun he => hU (he.symm ▸ List.mem_cons_self)
        simp only [SlotsAE, Function.update_comm hne]
        exact Filter.eventually_congr (Filter.Eventually.of_forall fun z =>
          ih (fun h => hU (List.mem_cons_of_mem _ h)) (Function.update τ h z))
    exact hGen R.freeSlots hNo σ
  have hSep := (hComm (fun τ => ∀ d ∈ R.draws, d.Separated τ)).mp
    (R.slotsAE_separated hν (R.clean_draws hu hRt) (Function.update σ u q))
  have hTop : SlotsAE w.free (fun τ => τ 1 = 1) R.freeSlots σ := by
    apply SlotsAE.if_invariant R.freeSlots σ _ hσ
    intro v hv τ r hτ
    have hv1 : (1:ClockLevel) ≠ v := by
      intro e
      apply htop
      rw [e]
      exact (freeSlots_sub hRt).subset hv
    rw [Function.update_of_ne hv1]
    exact hτ
  have hAE : SlotsAE w.free (fun τ => Tendsto (fun k => Fk k τ) (𝓝[>] q)
      (𝓝 (limUnder (𝓝[>] q) (fun k => Fk k τ)))) R.freeSlots σ := by
    refine SlotsAE.mono R.freeSlots σ (SlotsAE.and R.freeSlots σ hSep hTop) ?_
    rintro τ ⟨hs, h1⟩
    apply tendsto_nhds_limUnder
    have hz (z : ClockLevel) : Tendsto (fun k => Function.update τ u k z) (𝓝[>] q)
        (𝓝 (Function.update τ u q z)) := by
      by_cases hz : z = u
      · subst z
        simp only [Function.update_self]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      · simp only [Function.update_of_ne hz]
        exact tendsto_const_nhds
    have hfac := R.factor_tendsto hL hR (fun k => Function.update τ u k) _ hz hs
    obtain ⟨e, he⟩ := gated_eventually_const P q hP x y R.tree τ u hu1 h1
    have hΦt : Tendsto (fun k => Φ (R.tree.retimeClocks (Function.update τ u k))) (𝓝[>] q)
        (𝓝 (Φ (R.tree.retimeClocks (Function.update τ u q)))) := by
      let S := (shapeOf R.tree).1
      let p := (shapeOf R.tree).2
      have hMap (r : Times) : Φ (R.tree.retimeClocks r) = Φ (CompactShape.realize S (mapClocks r S p)) := by
        rw [realize_mapClocks_retime, show CompactShape.realize S p = R.tree from realize_shapeOf R.tree]
      simp_rw [hMap]
      apply (hΦc S).continuousAt.tendsto.comp
      exact (clockTendsto_iff S _ _).mp (treeClockTendsto_retime S p hz)
    refine ⟨R.factor w (Function.update τ u q) *
      (e * Φ (R.tree.retimeClocks (Function.update τ u q))), ?_⟩
    apply (hfac.mul (tendsto_const_nhds.mul hΦt)).congr'
    filter_upwards [he] with k hk
    simp only [Fk, Route.panel, gatedTest]
    rw [hk]
  exact ⟨_, (tendsto_integrateSlots R.freeSlots σ Fk _ B hMeas (fun k τ => hB _) hAE).congr
    (fun k => (hEq k).symm)⟩

private theorem comb_limit {X : Type} (D : Trial) (hν : ∀ p, freeMeasure D {p} = 0)
    (a b : X) (B : Observations X) (xs : List X) (gs : List (ClockGate X))
    (P : ClockLevel → Prop) (hPm : MeasurableSet {y | P y}) (q : ClockLevel) [(𝓝[>] q).NeBot]
    (hP : (∀ᶠ k in 𝓝[>] q, P k) ∨ ∀ᶠ k in 𝓝[>] q, ¬P k) (x y : X)
    (Φ : CompactTree X → ℝ)
    (hΦc : ∀ S : CompactShape X, Continuous (fun c : clocks S => Φ (CompactShape.realize S c)))
    (hΦ : Admissible Φ) :
    ∃ L, Tendsto (fun r => (combTree a b r B).run (.ofFree D.s (freeMeasure D)) 0 xs (fun U =>
      if P (U.sharedLevel x y) then clockGateProduct (hardClockGate r) gs U * Φ U else 0))
      (𝓝[>] q) (𝓝 L) := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hW := ofFree_continuous D.s hν
  obtain ⟨K, hK, hKU⟩ := exists_comb_rightFrame a b B xs
  have hF := gatedTest_admissible P hPm x y hΦ
  have hEv : ∀ᶠ r in 𝓝[>] q, r ∉ B.map Prod.fst ∧ r ≠ 1 := by
    have h1 := eventually_ne_const_atRight q 1
    have h2 : ∀ᶠ r in 𝓝[>] q, ∀ z ∈ (B.map Prod.fst).toFinset, z ≠ r :=
      (Filter.eventually_all_finset _).mpr fun z _ => eventually_ne_const_atRight q z
    filter_upwards [h1, h2] with r hr1 hr2
    refine ⟨fun hm => hr2 r (List.mem_toFinset.mpr hm) rfl, fun e => hr1 e.symm⟩
  have hEq : ∀ᶠ r in 𝓝[>] q, (combTree a b r B).run (.ofFree D.s (freeMeasure D)) 0 xs (fun U =>
      if P (U.sharedLevel x y) then clockGateProduct (hardClockGate r) gs U * Φ U else 0) =
      K.stampedValue D r gs (gatedTest P x y Φ) := by
    filter_upwards [hEv] with r hr
    rw [← hK r, ← K.run_eq_stampedValue D hν r (hKU r hr.1 hr.2) gs _ hF]
    refine congrArg _ (funext fun U => ?_)
    unfold gatedTest
    split_ifs <;> ring
  have hS : ∃ L, Tendsto (fun r => K.stampedValue D r gs (gatedTest P x y Φ)) (𝓝[>] q) (𝓝 L) := by
    have hR : ∀ R ∈ routes K.entrance K.slots K.tree, ∃ L, Tendsto (fun r =>
        integrateSlots w.free (R.panel w (gatedTest P x y Φ)) R.freeSlots
          (Function.update K.clocks K.vertex r)) (𝓝[>] q) (𝓝 L) := fun R hR =>
      route_limit hν hW.1 hW.2 (CompactWeights.ofFree_bounded D.s ν) R K.entrance K.slots K.tree
        K.unused hR K.vertex K.point K.top_ne K.top_preserved K.clocks K.atTop P hPm q hP x y Φ hΦc hΦ
    have hT := tendsto_list_sum (x := 𝓝[>] q)
      (f := fun R r => clockGateProduct (hardClockGate K.vertex) gs R.tree *
        integrateSlots w.free (R.panel w (gatedTest P x y Φ)) R.freeSlots
          (Function.update K.clocks K.vertex r))
      (a := fun R => clockGateProduct (hardClockGate K.vertex) gs R.tree *
        limUnder (𝓝[>] q) (fun r => integrateSlots w.free (R.panel w (gatedTest P x y Φ)) R.freeSlots
          (Function.update K.clocks K.vertex r)))
      (routes K.entrance K.slots K.tree) (fun R hmem =>
      (tendsto_const_nhds (x := clockGateProduct (hardClockGate K.vertex) gs R.tree)).mul
        (tendsto_nhds_limUnder (hR R hmem)))
    exact ⟨_, hT⟩
  obtain ⟨L, hL⟩ := hS
  exact ⟨L, hL.congr' (hEq.mono fun r hr => hr.symm)⟩

private theorem shortClass_after {h : ℕ} (t : JointTimes h) (hlt : ∀ i, t.1 i < t.2) :
    ∀ᶠ k in 𝓝[>] t.2, shortClass t k = .after := by
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : t.2 < k := hk
  have h1 : k ≠ t.2 := ne_of_gt hk'
  have h3 : ¬k < t.2 := not_lt.mpr hk'.le
  have h2 : k ∉ List.ofFn t.1 := by
    intro hm
    rw [List.mem_ofFn] at hm
    obtain ⟨i, hi⟩ := hm
    have := (hlt i).trans hk'
    rw [hi] at this
    exact lt_irrefl _ this
  simp only [shortClass, h1, h2, h3, ↓reduceIte]

private theorem shortClass_measurable {h : ℕ} (t : JointTimes h) (c : ShortLocation) :
    MeasurableSet {y : Level | shortClass t y = c} := by
  let _ : MeasurableSpace ShortLocation := ⊤
  have hm : Measurable (shortClass t) := by
    unfold shortClass
    refine Measurable.ite (measurableSet_singleton _) measurable_const
      (Measurable.ite ?_ measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const))
    exact (List.finite_toSet _).measurableSet
  exact hm (MeasurableSpace.measurableSet_top (s := {c}))

public theorem ShortReplacementLimit : SKSharp.ShortReplacementLimitStatement := by
  intro s n x f h t _ hlt G _ i _ j _ _ c
  show Tendsto _ _ (𝓝 (limUnder (𝓝[>] t.2) (shortReplacement f t G i j true c)))
  by_cases hne : (𝓝[>] t.2).NeBot
  swap
  · rw [Filter.not_neBot] at hne
    rw [hne]
    exact tendsto_bot
  apply tendsto_nhds_limUnder
  have hν : ∀ p, freeMeasure x.D {p} = 0 := x.near.2.2.2.1
  let e := jointInclusion (JointName h)
  let H : (JointName h ⊕ Bool → Configuration x.D.N) → ℝ := fun y => G (y ∘ e)
  let CG : ℝ := ∑ z, ‖G z‖
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH : ∀ z, ‖H z‖ ≤ CG := fun z =>
    Finset.single_le_sum (f := fun z => ‖G z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have hV := augmentedMixedTest_bound x.D H t.2 (.inr false) (.inr true) hCG hH
  have hCG2 : 0 ≤ CG * 2 := by positivity
  let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
  let a := e (none, false)
  let b := e (none, true)
  let V := augmentedMixedTest x.D H t.2 (.inr false) (.inr true)
  have hP : (∀ᶠ k in 𝓝[>] t.2, shortClass t k = c) ∨ ∀ᶠ k in 𝓝[>] t.2, ¬shortClass t k = c := by
    by_cases hc : ShortLocation.after = c
    · exact .inl ((shortClass_after t hlt).mono fun k hk => hk.trans hc)
    · exact .inr ((shortClass_after t hlt).mono fun k hk he => hc (hk.symm.trans he))
  have hAdm := sub_admissible (mixedRowCharge_cont x.D f.hc f.ht.1 V a b i j {i})
    (mixedProjectedCharge_cont x.D f.hc f.ht.1 H t.2 a b i j M)
    (mixedRowCharge_admissible x.D f.hc f.ht.1 V a b i j {i} hCG2 hV)
    (mixedProjectedCharge_admissible x.D f.hc f.ht.1 H t.2 a b i j M hCG hH)
  exact comb_limit x.D hν (.inl a) (.inl b) (jointAugment (jointPast t.1) t.2) (marks i ++ marks j)
    (mixedSplitGates i j) (fun y => shortClass t y = c) (shortClass_measurable t c) t.2 hP
    (mark i false) (mark i true) _
    (fun S => (mixedRowCharge_cont x.D f.hc f.ht.1 V a b i j {i} S).sub
      (mixedProjectedCharge_cont x.D f.hc f.ht.1 H t.2 a b i j M S)) hAdm

end SKSharp.Short.Proofs
