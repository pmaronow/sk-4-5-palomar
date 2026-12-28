module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper
open QuantitativePaper
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Heat.MarkedNames SKSharp.Cavity SKSharp.Low
open scoped Classical

private instance p02_levelInfinite : Infinite SKUpper.Level :=
  (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).to_subtype

private theorem p02_exists_levels (S : Finset SKUpper.Level) (n : ℕ) :
    ∃ cs : List SKUpper.Level, cs.length = n ∧ cs.Nodup ∧ ∀ c ∈ cs, c ∉ S := by
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
  | succ n ih =>
    obtain ⟨cs, hlen, hnd, hout⟩ := ih
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S ∪ cs.toFinset)
    refine ⟨c :: cs, by simp [hlen], ?_, ?_⟩
    · exact List.nodup_cons.mpr
        ⟨fun hm => hc (Finset.mem_union_right _ (List.mem_toFinset.mpr hm)), hnd⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fun h => hc (Finset.mem_union_left _ h)
      · exact hout x hx'

private theorem p02_jointPast_fst {j : ℕ} (u : Fin j → SKUpper.Level) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem p02_joint_fork_iff {j : ℕ} (y : SKSharp.JointTimes j) (q : SKUpper.Level) :
    q ∈ (SKSharp.jointTree y).forkNodes ↔ (∃ i : Fin j, y.1 i = q) ∨ y.2 = q := by
  unfold SKSharp.jointTree
  rw [comb_forks]
  simp [SKSharp.jointPast, List.map_ofFn, eq_comm]

private noncomputable def p02_safeTest {P : Parameters} (X : Sample P) (s : History.Word)
    (e : Bool) (x : ℝ) (A : Labels) (U : CompactTree (Name (SKSharp.JointName s.length))) : ℝ :=
  if X.pHit s e x A U then
    endpointCubicTest X.D X.ht.1 X.Q id (X.test s x)
      (pair ((none, false) : SKSharp.JointName s.length)
        ((none, true) : SKSharp.JointName s.length)) A U
  else 0

private theorem p02_pTest_eq_safeTest {P : Parameters} (X : Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (U : CompactTree (Name (SKSharp.JointName s.length)))
    (hU : U.orderedForks) : X.pTest s e x A U = p02_safeTest X s e x A U := by
  unfold Sample.pTest p02_safeTest
  split_ifs with h
  · unfold endpointCubicTest
    rw [endpointProductMoment_ordered X.D X.ht.1 id (X.test s x) A U hU]
    rfl
  · rfl

private theorem p02_safeTest_measurable {P : Parameters} (X : Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) :
    TreeTestMeasurable (fun _ : Unit => p02_safeTest X s e x A) := by
  intro t
  let _ := CompactShape.clockBorel t
  let _ := CompactShape.clockSecondCountable t
  have hsl (i : ℕ) : Measurable (fun p : Unit × CompactShape.clocks t =>
      (CompactShape.realize t p.2).sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) :=
    (CompactShape.continuous_sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) t).measurable
      |>.comp measurable_snd
  have hNoEq : {p : Unit × CompactShape.clocks t |
      ∀ i ∈ A, (CompactShape.realize t p.2).sharedLevel
        (MarkedNames.mark i false) (MarkedNames.mark i true) ∉ (X.initial s e x).forkNodes} =
      ⋂ i ∈ A, (fun p : Unit × CompactShape.clocks t =>
        (CompactShape.realize t p.2).sharedLevel
          (MarkedNames.mark i false) (MarkedNames.mark i true)) ⁻¹'
            ((X.initial s e x).forkNodes : Set SKUpper.Level)ᶜ := by
    ext p
    simp
  have hNo : MeasurableSet {p : Unit × CompactShape.clocks t |
      ∀ i ∈ A, (CompactShape.realize t p.2).sharedLevel
        (MarkedNames.mark i false) (MarkedNames.mark i true) ∉ (X.initial s e x).forkNodes} := by
    rw [hNoEq]
    exact Finset.measurableSet_biInter A fun i _ =>
      hsl i (X.initial s e x).forkNodes.finite_toSet.measurableSet.compl
  have hHitEq : {p : Unit × CompactShape.clocks t |
      X.pHit s e x A (CompactShape.realize t p.2)} =
      {p | ∀ i ∈ A, (CompactShape.realize t p.2).sharedLevel
        (MarkedNames.mark i false) (MarkedNames.mark i true) ∉ (X.initial s e x).forkNodes}ᶜ := by
    ext p
    simp [Sample.pHit]
  have hHit : MeasurableSet {p : Unit × CompactShape.clocks t |
      X.pHit s e x A (CompactShape.realize t p.2)} := by
    rw [hHitEq]
    exact hNo.compl
  have hEnd := endpointCubicTest_measurable X.D X.ht.1 X.Q id measurable_id
    (fun _ : Unit => X.test s x) (fun _ => measurable_const)
    (pair ((none, false) : SKSharp.JointName s.length)
      ((none, true) : SKSharp.JointName s.length))
    (fun w => (Sites.pair_abs _ _ w).le) A
  change Measurable (fun p : Unit × CompactShape.clocks t =>
    if X.pHit s e x A (CompactShape.realize t p.2) then
      endpointCubicTest X.D X.ht.1 X.Q id (X.test s x)
        (pair ((none, false) : SKSharp.JointName s.length)
          ((none, true) : SKSharp.JointName s.length)) A (CompactShape.realize t p.2)
    else 0)
  exact Measurable.ite hHit (hEnd t) measurable_const

private theorem p02_assigned_measurable (L : List SKUpper.Level) :
    Measurable (fun σ : Times => assigned L σ) := by
  apply Measurable.of_eval
  intro q
  by_cases hq : q ∈ L
  · simp [assigned, hq]
    exact measurable_pi_apply q
  · simp [assigned, hq]

private theorem p02_integrateSlots_congr_supported {ν : Measure SKUpper.Level}
    (L : List SKUpper.Level) (I : Finset SKUpper.Level) (F G : Times → ℝ) (σ : Times)
    (hL : ∀ q ∈ L, q ∈ I) (hσ : ∀ q, q ∉ I → σ q = q)
    (hFG : ∀ τ, (∀ q, q ∉ I → τ q = q) → F τ = G τ) :
    integrateSlots ν F L σ = integrateSlots ν G L σ := by
  induction L generalizing σ with
  | nil =>
    simp only [integrateSlots]
    exact hFG σ hσ
  | cons q L ih =>
    simp only [integrateSlots]
    apply integral_congr_ae (.of_forall fun r => ?_)
    apply ih (Function.update σ q r) (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    · intro z hz
      have hq : q ∈ I := hL q List.mem_cons_self
      have hne : z ≠ q := fun he => hz (he ▸ hq)
      rw [Function.update_of_ne hne]
      exact hσ z hz

private theorem p02_count_power (n : ℕ) :
    (6 * n + 30) ^ 6 ≤ 2 ^ (70000 * ((n - 1) + 1) ^ 2) := by
  have hlinear : ∀ k : ℕ, 6 * k + 30 ≤ 2 ^ (k + 6) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hsmall : 6 * (k + 1) + 30 ≤ 2 * (6 * k + 30) := by omega
      calc 6 * (k + 1) + 30 ≤ 2 * (6 * k + 30) := hsmall
        _ ≤ 2 * 2 ^ (k + 6) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ ((k + 6) + 1) := by simp [pow_succ, Nat.mul_comm]
        _ = 2 ^ ((k + 1) + 6) := by ring
  have hpow : (6 * n + 30) ^ 6 ≤ 2 ^ (6 * (n + 6)) := by
    calc (6 * n + 30) ^ 6 ≤ (2 ^ (n + 6)) ^ 6 := Nat.pow_le_pow_left (hlinear n) 6
      _ = 2 ^ (6 * (n + 6)) := by rw [← pow_mul, Nat.mul_comm]
  have hexp : 6 * (n + 6) ≤ 70000 * ((n - 1) + 1) ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [Nat.sub_add_cancel hn']
      nlinarith
  exact hpow.trans (Nat.pow_le_pow_right (by norm_num) hexp)

private theorem p02_route_regular {P : Parameters} (X : Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) (A : Labels)
    (l : PList s) (H : X.pPanel s e x A l) (R : Route (PName s))
    (hR : R ∈ routes 0 l (X.initial s e x)) (hBase : StrictAt 0 (X.initial s e x))
    (hM : ∃ M : ℝ, ∀ z w, |X.test s z w| ≤ M) : Regular (X.pRoute s e x A R) := by
  classical
  have : IsFiniteMeasure (freeMeasure X.D) := freeMeasure_finite_reserve X.D
  let w := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  let I := R.freeSlots.toFinset
  obtain ⟨_, hfresh⟩ := H.fresh
  have hslotBase : ∀ q ∈ R.freeSlots, q ∉ (X.initial s e x).forkNodes := by
    intro q hq
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
    rw [← hEq]
    exact (hfresh z hz).2
  have hslotZero : ∀ q ∈ R.freeSlots, q ≠ (0 : SKUpper.Level) := by
    intro q hq
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
    rw [← hEq]
    exact (hfresh z hz).1
  have hslotOne : ∀ q ∈ R.freeSlots, q ≠ (1 : SKUpper.Level) := by
    intro q hq
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
    rw [← hEq]
    exact H.slots_top z hz
  have hZero : (0 : SKUpper.Level) ∉ R.freeSlots := fun h => hslotZero 0 h rfl
  have hOne : (1 : SKUpper.Level) ∉ R.freeSlots := fun h => hslotOne 1 h rfl
  have hTauZero (σ : Times) : assigned R.freeSlots σ 0 = 0 := by
    simp [assigned, hZero]
  have hTauOne (σ : Times) : assigned R.freeSlots σ 1 = 1 := by
    simp [assigned, hOne]
  have hFix (σ : Times) : ∀ q ∈ (X.initial s e x).forkNodes,
      assigned R.freeSlots σ q = q := by
    intro q hq
    have hqn : q ∉ R.freeSlots := fun hm => hslotBase q hm hq
    simp [assigned, hqn]
  have hSafeMeas := p02_safeTest_measurable X s e x A
  obtain ⟨M, hM⟩ := hM
  let M₀ := max M 0
  have htest (z : ℝ) (v : JointName s.length → Configuration X.D.N) :
      |X.test s z v| ≤ M₀ := (hM z v).trans (le_max_left M 0)
  have hEndBound (U : CompactTree (Name (JointName s.length))) :
      ‖p02_safeTest X s e x A U‖ ≤ cumulantBound A * (M₀ * 2 ^ A.card) := by
    have hb := endpointCubicTest_bound X.D X.ht.1 X.Q id zero_le_two (le_max_right M 0)
      (fun z hz => hz) (X.test s x) (fun v => htest x v)
      (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length))
      (fun v => (Sites.pair_abs _ _ v).le) A U
    unfold p02_safeTest M₀
    split_ifs <;> simp_all
  have hMeasAssigned : Measurable (fun σ : Times => assigned R.freeSlots σ) :=
    p02_assigned_measurable R.freeSlots
  have hStrictSet : MeasurableSet {σ : Times |
      StrictAt (assigned R.freeSlots σ 0)
        (R.tree.retimeClocks (assigned R.freeSlots σ))} := by
    have hpre := (measurableSet_strict_zero R.tree).preimage hMeasAssigned
    have hEq : {σ : Times | StrictAt (assigned R.freeSlots σ 0)
        (R.tree.retimeClocks (assigned R.freeSlots σ))} =
        {σ : Times | StrictAt 0 (R.tree.retimeClocks (assigned R.freeSlots σ))} := by
      ext σ
      change StrictAt (assigned R.freeSlots σ 0) _ ↔ StrictAt 0 _
      rw [hTauZero σ]
    rw [hEq]
    exact hpre
  have hMultMeas : Measurable (fun σ : Times => R.multiplier w (assigned R.freeSlots σ)) :=
    (Route.multiplier_meas (CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D))
      (CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)) R).comp hMeasAssigned
  have hEvalMeas : Measurable (fun σ : Times =>
      p02_safeTest X s e x A (R.tree.retimeClocks (assigned R.freeSlots σ))) :=
    (times_eval (p02_safeTest X s e x A) hSafeMeas R.tree).comp hMeasAssigned
  have hEq (σ : Times) : X.pRoute s e x A R σ =
        if StrictAt 0 (R.tree.retimeClocks (assigned R.freeSlots σ)) then
          R.multiplier w (assigned R.freeSlots σ) *
            p02_safeTest X s e x A (R.tree.retimeClocks (assigned R.freeSlots σ)) else 0 := by
      let τ := assigned R.freeSlots σ
      have hτ0 : τ 0 = 0 := hTauZero σ
      have hτfix : ∀ q ∈ (X.initial s e x).forkNodes, τ q = q := hFix σ
      have hBaseτ : StrictAt (τ 0) ((X.initial s e x).retimeClocks τ) := by
        rw [hτ0, CompactTree.retime_eq_of_fixed _ _ hτfix]
        exact hBase
      change R.panel w (X.pTest s e x A) τ = _
      rw [panel_eq w (X.pTest s e x A) hR τ hBaseτ]
      rw [hτ0]
      split_ifs with hOrd
      · rw [p02_pTest_eq_safeTest X s e x A _ hOrd.2]
      · rfl
  have hRhs : Measurable (fun σ : Times =>
        if StrictAt 0 (R.tree.retimeClocks (assigned R.freeSlots σ)) then
          R.multiplier w (assigned R.freeSlots σ) *
            p02_safeTest X s e x A (R.tree.retimeClocks (assigned R.freeSlots σ)) else 0) :=
      Measurable.ite (by
        have he : {σ : Times | StrictAt 0 (R.tree.retimeClocks (assigned R.freeSlots σ))} =
            {σ : Times | StrictAt (assigned R.freeSlots σ 0)
              (R.tree.retimeClocks (assigned R.freeSlots σ))} := by
          ext σ
          change StrictAt 0 _ ↔ StrictAt (assigned R.freeSlots σ 0) _
          rw [hTauZero σ]
        rw [he]
        exact hStrictSet) (hMultMeas.mul hEvalMeas) measurable_const
  have hMeas : Measurable (X.pRoute s e x A R) := by
    rw [show X.pRoute s e x A R = _ from funext hEq]
    exact hRhs
  let K := (1 + (1 + (((X.initial s e x).size + 2 * l.length : ℕ) : ℝ)) *
      (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ l.length
  let B := cumulantBound A * (M₀ * 2 ^ A.card)
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : 0 ≤ B := by unfold B M₀; positivity [cumulantBound]
  have hBound (σ : Times) : ‖X.pRoute s e x A R σ‖ ≤ K * B := by
    rw [hEq σ]
    split_ifs with hOrd
    · rw [norm_mul]
      have hcoef := route_coeff_bound (CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)) hR
        (assigned R.freeSlots σ)
      have htest' := hEndBound (R.tree.retimeClocks (assigned R.freeSlots σ))
      rw [show (1 + (1 + (((X.initial s e x).size + 2 * l.length : ℕ) : ℝ)) *
          (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ l.length = K from rfl] at hcoef
      rw [show cumulantBound A * (M₀ * 2 ^ A.card) = B from rfl] at htest'
      exact mul_le_mul hcoef htest' (norm_nonneg _) hK
    · simpa [B] using mul_nonneg hK hB
  exact ⟨hMeas, K * B, mul_nonneg hK hB, hBound⟩

public theorem PrescribedRoute : SKSharp.Low.PrescribedRouteStatement := by
  unfold SKSharp.Low.PrescribedRouteStatement
  intro hInputs P
  refine ⟨70000, ?_⟩
  have hCharts := hInputs.charts P
  unfold SKSharp.Low.Along at hCharts ⊢
  filter_upwards [hCharts] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn
  have hX : Sample.Charts X := hn X hXb hXn
  intro s hs e x hx A hA
  classical
  have hdep : depth s ≤ X.d := by unfold depth; omega
  have hdom := hX.strict s hdep e x hx
  obtain ⟨hPW, hInterior⟩ := id hdom
  have hPastFst : (jointPast (X.past s x)).map Prod.fst = List.ofFn (X.past s x) :=
    p02_jointPast_fst _
  have hPastNodup : (List.ofFn (X.past s x) ++ [X.mark s e x]).Nodup := hPW.nodup
  have hPastOnly : (List.ofFn (X.past s x)).Nodup := (List.nodup_append.mp hPastNodup).1
  have hDisjoint := (List.nodup_append.mp hPastNodup).2.2
  have hMarkNot : X.mark s e x ∉ List.ofFn (X.past s x) := by
    intro hm
    exact (hDisjoint (X.mark s e x) hm (X.mark s e x) (by simp)) rfl
  have hUnique : (X.mark s e x :: (jointPast (X.past s x)).map Prod.fst).Nodup := by
    rw [hPastFst]
    exact List.nodup_cons.mpr ⟨hMarkNot, hPastOnly⟩
  let T := X.initial s e x
  have hExp := hInputs.shared.expand.2.2.2.1 X.D (X.n - 1)
    (by have := X.hn; omega)
    (by rw [X.hN]; have := X.hn; omega)
    X.ht X.hc X.mass s.length 3 (Finset.range 4) (by omega) (by simp)
    (X.times s e x) hdom (fun _ => 0) (X.atSize (X.n - 1 + 1) s x) (X.test s x)
    (hX.cast s x).1 (hX.cast s x).2 (hX.ignore s x)
  have hTNames : T.labels = (emptyNames (JointName s.length)).val := hExp.2.2.1
  have hTStrict : StrictAt 0 T := by
    refine (comb_order (Sum.inl (none, false)) (Sum.inl (none, true))
      (jointPast (X.past s x)) (0 : SKUpper.Level) (X.mark s e x)).mpr ?_
    rw [hPastFst]
    have hpos : ∀ q ∈ List.ofFn (X.past s x) ++ [X.mark s e x], 0 < q := by
      intro q hq
      exact ((hInterior q hq).1).1
    exact List.pairwise_cons.mpr ⟨fun q hq => hpos q hq, hPW⟩
  have hTop : (1 : SKUpper.Level) ∉ T.forkNodes := by
    intro hq
    have hq' : 1 ∈ (jointTree (X.times s e x)).forkNodes := by
      simpa [T, Sample.initial] using hq
    have hfork := (p02_joint_fork_iff (X.times s e x) 1).mp hq'
    rcases hfork with ⟨i, h⟩ | h
    · have h' : X.past s x i = 1 := by simpa [Sample.times] using h
      have hi := (hInterior (X.past s x i) (by simp [Sample.times])).1.2
      exact hi.ne h'
    · have h' : X.mark s e x = 1 := by simpa [Sample.times] using h
      have hi := (hInterior (X.mark s e x) (by simp [Sample.times])).1.2
      exact hi.ne h'
  have hRoot : (0 : SKUpper.Level) ∉ T.forkNodes := by
    intro hq
    have hq' : 0 ∈ (jointTree (X.times s e x)).forkNodes := by
      simpa [T, Sample.initial] using hq
    have hfork := (p02_joint_fork_iff (X.times s e x) 0).mp hq'
    rcases hfork with ⟨i, h⟩ | h
    · have h' : X.past s x i = 0 := by simpa [Sample.times] using h
      have hi := (hInterior (X.past s x i) (by simp [Sample.times])).1.1
      exact hi.ne h'.symm
    · have h' : X.mark s e x = 0 := by simpa [Sample.times] using h
      have hi := (hInterior (X.mark s e x) (by simp [Sample.times])).1.1
      exact hi.ne h'.symm
  have hOutside : ∀ q ∈ T.forkNodes, q ≠ 1 ∧ q ≠ 0 := by
    intro q hq
    constructor
    · intro heq
      apply hTop
      simpa [heq] using hq
    · intro heq
      apply hRoot
      simpa [heq] using hq
  obtain ⟨cs, hcsLen, hcsNodup, hcsOut⟩ :=
    p02_exists_levels (insert (0 : SKUpper.Level) (insert 1 T.forkNodes)) 6
  have hcsFresh (c : SKUpper.Level) (hc : c ∈ cs) :
      c ≠ 0 ∧ c ≠ 1 ∧ c ∉ T.forkNodes := by
    have h := hcsOut c hc
    simp only [Finset.mem_insert, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  let tagList : List (PName s) := tags (marks (O := JointName s.length)) A
  have htagLen : tagList.length = 6 := by
    dsimp [tagList]
    rw [SKSharp.Heat.CompactRow.tags_card, hA]
  let l : PList s := tagList.zip cs
  have hmapFst : l.map Prod.fst = tagList := by
    dsimp [l]
    exact List.map_fst_zip (by omega)
  have hmapSnd : l.map Prod.snd = cs := by
    dsimp [l]
    exact List.map_snd_zip (by omega)
  have hlen : l.length = 6 := by
    dsimp [l]
    simp [List.length_zip, htagLen, hcsLen]
  have hmemCs : ∀ z ∈ l, z.2 ∈ cs := fun z hz => (List.of_mem_zip hz).2
  have hUnused : Unused 0 T l := by
    unfold Unused
    refine ⟨?_, ?_⟩
    · rw [hmapSnd]
      exact hcsNodup
    · intro z hz
      have hc := hcsFresh z.2 (hmemCs z hz)
      exact ⟨hc.1, hc.2.2⟩
  have hComb : CombPanel (none, false) (none, true) (X.mark s e x) 0
      (jointPast (X.past s x)) l A := by
    refine ⟨hTNames, hUnique, ?_, ?_, hTop, hUnused, ?_, ?_⟩
    · exact hRoot
    · norm_num
    · rw [hmapFst]
    · intro z hz
      exact (hcsFresh z.2 (hmemCs z hz)).2.1
  refine ⟨l, hComb, ?_, ?_, ?_⟩
  · let rs := routes 0 l T
    have hsize : T.size = 3 * s.length + 3 := by
      dsimp [T, Sample.initial, SKSharp.jointTree]
      rw [comb_size]
      simp [jointPast]
    have hcountN : rs.length ≤ (6 * s.length + 30) ^ 6 := by
      have hc := route_count (0 : SKUpper.Level) l T
      rw [hlen, hsize] at hc
      have he : 2 * (3 * s.length + 3 + 2 * 6) = 6 * s.length + 30 := by omega
      simpa [he] using hc
    have hcast : (rs.length : ℝ) ≤ ((6 * s.length + 30) ^ 6 : ℝ) := by exact_mod_cast hcountN
    have hprice : ((6 * s.length + 30) ^ 6 : ℝ) ≤ Sides.price (depth s) 70000 := by
      have hp := p02_count_power s.length
      have hd : depth s = s.length - 1 := rfl
      rw [hd]
      unfold Sides.price
      exact_mod_cast hp
    exact hcast.trans hprice
  · intro R hR
    have hreg := p02_route_regular X s e x A l hComb R hR hTStrict
      ⟨Classical.choose (hX.bounded s), Classical.choose_spec (hX.bounded s)⟩
    have hslots : R.freeSlots.length ≤ 6 := by
      have hh := (freeSlots_sub hR).length_le
      rw [List.length_map, hlen] at hh
      exact hh
    have hnd : R.freeSlots.Nodup := freeSlots_unique hComb.fresh hR
    exact ⟨hslots, hnd, hreg⟩
  · have hSafeMeas := p02_safeTest_measurable X s e x A
    obtain ⟨M, hM⟩ := hX.bounded s
    have hM₀ : 0 ≤ max M 0 := le_max_right _ _
    have hG (U : CompactTree (Name (JointName s.length))) :
        ‖p02_safeTest X s e x A U‖ ≤ cumulantBound A * (max M 0 * 2 ^ A.card) := by
      have hb := endpointCubicTest_bound X.D X.ht.1 X.Q id zero_le_two hM₀
        (fun z hz => hz) (X.test s x) (fun v => (hM x v).trans (le_max_left M 0))
        (pair ((none, false) : JointName s.length) ((none, true) : JointName s.length))
        (fun v => (Sites.pair_abs _ _ v).le) A U
      unfold p02_safeTest
      split_ifs <;> simp_all
    let w : CompactWeights := CompactWeights.ofFree X.D.s (freeMeasure X.D)
    have hfin : IsFiniteMeasure (freeMeasure X.D) := freeMeasure_finite_reserve X.D
    have hfinW : IsFiniteMeasure w.free := hfin
    have hw := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
    have hLw := CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D)
    have hRw := CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)
    have hrun := run_panels (w := w) hw hLw hRw hSafeMeas
      (show 0 ≤ cumulantBound A * (max M 0 * 2 ^ A.card) by positivity [cumulantBound])
      hG hComb.fresh id
    have hcongr := Sites.run_congr (keep := fun _ => False) w (xs := tags marks A)
      (by intro z hz; simp) 0 T hTStrict.2
      (X.pTest s e x A) (p02_safeTest X s e x A)
      (by
        intro U hU _ _
        exact p02_pTest_eq_safeTest X s e x A U hU)
    rw [hmapFst, CompactTree.retime_eq_of_fixed id _ (fun _ _ => rfl)] at hrun
    have hrun' : T.run w 0 (tags marks A) (p02_safeTest X s e x A) =
        ((routes 0 l T).map fun R =>
          integrateSlots (freeMeasure X.D) (R.panel w (p02_safeTest X s e x A)) R.freeSlots id).sum :=
      hrun
    have hassign {R : Route (PName s)} (hR : R ∈ routes 0 l T) :
        integrateSlots (freeMeasure X.D) (R.panel w (p02_safeTest X s e x A)) R.freeSlots id =
          integrateSlots (freeMeasure X.D) (X.pRoute s e x A R) R.freeSlots id := by
      let I := R.freeSlots.toFinset
      apply p02_integrateSlots_congr_supported R.freeSlots I _ _ id
        (fun q hq => List.mem_toFinset.mpr hq)
        (fun _ _ => rfl)
      intro τ houtside
      have hassigned : assigned R.freeSlots τ = τ := by
        funext q
        by_cases hq : q ∈ R.freeSlots
        · simp [assigned, hq]
        · simp [assigned, hq, houtside q (by simpa [I] using hq)]
      have hslotsOld : ∀ q ∈ R.freeSlots, q ∉ T.forkNodes := by
        intro q hq
        obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
        rw [← hEq]
        exact (hComb.fresh.2 z hz).2
      have hzero : 0 ∉ R.freeSlots := by
        intro hh
        obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hh)
        exact (hComb.fresh.2 z hz).1 hEq
      have hbase : StrictAt (τ 0) (T.retimeClocks τ) := by
        have hout : ∀ q ∈ T.forkNodes, τ q = q := by
          intro q hq
          have hqnot : q ∉ R.freeSlots := fun h => hslotsOld q h hq
          exact houtside q (by simpa [I] using hqnot)
        have hτ0 : τ 0 = 0 := houtside 0 (by simpa [I] using hzero)
        rw [hτ0, CompactTree.retime_eq_of_fixed _ _ hout]
        exact hTStrict
      have hpanelEq : R.panel w (p02_safeTest X s e x A) τ =
          X.pRoute s e x A R τ := by
        change _ = R.panel w (X.pTest s e x A) (assigned R.freeSlots τ)
        rw [hassigned, panel_eq w _ hR τ hbase, panel_eq w _ hR τ hbase]
        split_ifs with hOrd
        · rw [p02_pTest_eq_safeTest X s e x A _ hOrd.2]
        · rfl
      exact hpanelEq
    have hsum :
        ((routes 0 l T).map fun R => integrateSlots (freeMeasure X.D)
          (R.panel w (p02_safeTest X s e x A)) R.freeSlots id).sum =
        ((routes 0 l T).map fun R => integrateSlots (freeMeasure X.D)
          (X.pRoute s e x A R) R.freeSlots id).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro R hR
      exact hassign hR
    have hpRun : X.pRun s e x A = T.run w 0 (tags marks A) (X.pTest s e x A) := rfl
    calc X.pRun s e x A = T.run w 0 (tags marks A) (X.pTest s e x A) := hpRun
      _ = T.run w 0 (tags marks A) (p02_safeTest X s e x A) := hcongr
      _ = ((routes 0 l T).map fun R =>
          integrateSlots (freeMeasure X.D) (R.panel w (p02_safeTest X s e x A)) R.freeSlots id).sum := hrun'
      _ = ((routes 0 l T).map fun R =>
          integrateSlots (freeMeasure X.D) (X.pRoute s e x A R) R.freeSlots id).sum := hsum

end SKSharp.Lower.Proofs
