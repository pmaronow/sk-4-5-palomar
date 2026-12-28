module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape SKSharp.Cavity

noncomputable section

private theorem abs_sum_le_const (K : ℝ) :
    ∀ l : List ℝ, (∀ x ∈ l, |x| ≤ K) → |l.sum| ≤ (l.length : ℝ) * K
  | [], _ => by simp
  | x :: l, h => by
    have h1 : |x| ≤ K := h x (by simp)
    have h2 := abs_sum_le_const K l (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, List.length_cons]
    calc |x + l.sum| ≤ |x| + |l.sum| := abs_add_le _ _
      _ ≤ K + (l.length : ℝ) * K := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * K := by push_cast; ring

private theorem adm_mul {X : Type} {F G : CompactTree X → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U * G U) := by
  obtain ⟨C, hC, hFb⟩ := hF.bdd
  obtain ⟨E, hE, hGb⟩ := hG.bdd
  refine ⟨fun t => (hF.meas t).mul (hG.meas t), C * E, mul_nonneg hC hE, fun t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hFb t) (hGb t) (norm_nonneg _) hC

private theorem adm_sub {X : Type} {F G : CompactTree X → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun U => F U - G U) := by
  obtain ⟨C, hC, hFb⟩ := hF.bdd
  obtain ⟨E, hE, hGb⟩ := hG.bdd
  refine ⟨fun t => (hF.meas t).sub (hG.meas t), C + E, add_nonneg hC hE, fun t => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hFb t) (hGb t))

private theorem adm_branch {X : Type} (aug : Bool) {A B' : CompactTree X → ℝ}
    (hA : Admissible A) (hB : Admissible B') :
    Admissible (fun U => if aug then A U else B' U) := by
  cases aug
  · exact hB
  · exact hA

private theorem adm_gate {X : Type} (q : ClockLevel) (gs : List (ClockGate X)) :
    Admissible (fun U => clockGateProduct (hardClockGate q) gs U) :=
  ⟨fun t => measurable_clockGateProduct (measurable_hardClockGate q) gs t,
    1, zero_le_one, fun t => norm_clockGateProduct_le_one (hardClockGate_range q) gs t⟩

private theorem adm_scalar {O : Type} (D : Trial) (clock : WeakClock D) (a b : O) (i j : ℕ) :
    Admissible (projectedScalarFactor D a b i j) :=
  ⟨fun T => by
      let _ := clockBorel T
      exact (projectedScalarFactor_cont D clock a b i j T).measurable,
    6, by norm_num, fun T => projectedScalarFactor_bound D a b i j T⟩

private theorem four_small {d N : ℕ} (hN : N ≤ 34 * (d + 1)) :
    ((N : ℝ)) ^ 4 ≤ SKSharp.Sides.price d 136 := by
  have hS : SKSharp.Sides.Small d 34 (N : ℝ) := SKSharp.Sides.Small.of_nat hN
  have h4 : SKSharp.Sides.Small d 136 ((N : ℝ) * N * N * N) :=
    (((hS.mul hS).mul hS).mul hS)
  have e : (N : ℝ) ^ 4 = (N : ℝ) * N * N * N := by ring
  rw [e]
  exact h4.2

public theorem MixedCount : SKSharp.Low.MixedCountStatement := by
  intro _hN
  refine ⟨136, fun P X hX => ?_⟩
  unfold SKSharp.Low.Sample.MixCount
  intro s B K hK0 hP

  have hνFin : IsFiniteMeasure (freeMeasure X.D) := by
    unfold freeMeasure
    infer_instance
  have hwFin : IsFiniteMeasure (CompactWeights.ofFree X.D.s (freeMeasure X.D)).free := hνFin
  have hwB := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
  have hL := CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D)
  have hRm := CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)

  obtain ⟨M, hM⟩ := hX.bounded s
  have hC0 : (0:ℝ) ≤ |M| := abs_nonneg M
  have hG : ∀ v : MixOld s → Configuration X.D.N, ‖X.mixG s B.x v‖ ≤ |M| := by
    intro v
    rw [Real.norm_eq_abs]
    exact (hM B.x _).trans (le_abs_self M)
  have hJ : ∀ v : MixOld s → Configuration X.D.N, ‖X.mixJ s B.e B.x v‖ ≤ |M| * 2 :=
    fun v => augmentedMixedTest_bound X.D (X.mixG s B.x) (X.mark s B.e B.x)
      (.inr false) (.inr true) hC0 hG v

  have hAG := clippedProductMoment_admissible X.D X.ht.1 X.D.profile.val (X.mixG s B.x)
    hC0 hG ({B.i, B.j} : Finset ℕ)
  have hAJ := clippedProductMoment_admissible X.D X.ht.1 X.D.profile.val (X.mixJ s B.e B.x)
    (by positivity) hJ ({B.i} : Finset ℕ)
  have hMP := mixedProjectedMoment_admissible X.D X.ht.1 (X.mixG s B.x) (X.mark s B.e B.x)
    (mixMoving s false) B.i (mixNames s B.i) hC0 hG
  have hCh : Admissible (fun U : MixTree s => X.mixCharge s B.e B.x B.i B.j B.aug U) :=
    adm_sub (adm_branch B.aug hAJ hAG) hMP
  have hFac : Admissible (fun U : MixTree s => X.mixFactor s B.i B.j B.q U) :=
    adm_mul (adm_gate B.q (mixedSplitGates B.i B.j))
      (adm_scalar X.D X.hc (mixMoving s false) (mixMoving s true) B.i B.j)
  let f : MixTree s → ℝ := fun U => X.mixFactor s B.i B.j B.q U * X.mixCharge s B.e B.x B.i B.j B.aug U
  have hf : Admissible f := adm_mul hFac hCh
  obtain ⟨C, hC, hCb⟩ := hf.bdd
  have hfM : TreeTestMeasurable (fun _ : Unit => f) := fun t => (hf.meas t).comp measurable_snd

  obtain ⟨k, hk, hnd, hout⟩ := exists_slots_outside
    (insert 0 (insert 1 B.root.forkNodes)) (marks B.i ++ marks B.j : List (MixName s))
  have hU : Unused 0 B.root k :=
    ⟨hnd, fun z hz => ⟨fun h => hout z hz (Finset.mem_insert.mpr (Or.inl h)),
      fun h => hout z hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr h))))⟩⟩
  have htop : (1:ClockLevel) ∉ k.map Prod.snd := by
    intro h
    obtain ⟨z, hz, e⟩ := List.mem_map.mp h
    exact hout z hz (by rw [e]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _)))

  let w : CompactWeights := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  have hpanel : ∀ R ∈ routes 0 k B.root,
      |integrateSlots w.free (R.panel w f) R.freeSlots id| ≤ K := by
    intro R hR
    let Cp : MixPanel B := { slots := k, fresh := hk, unused := hU, top := htop, R := R, mem := hR }
    have hterm : Cp.term = R.panel w f := by
      funext σ
      show (R.factor w σ * X.mixFactor s B.i B.j B.q (R.tree.retimeClocks σ)) *
          X.mixCharge s B.e B.x B.i B.j B.aug (R.tree.retimeClocks σ) =
        R.factor w σ * (X.mixFactor s B.i B.j B.q (R.tree.retimeClocks σ) *
          X.mixCharge s B.e B.x B.i B.j B.aug (R.tree.retimeClocks σ))
      exact mul_assoc _ _ _
    have hprice : Cp.price = integrateSlots w.free (R.panel w f) R.freeSlots id := by
      show integrateSlots (freeMeasure X.D) Cp.term R.freeSlots id = _
      rw [hterm]
      rfl
    have h := hP Cp
    rw [hprice] at h
    exact h

  have hrun : B.run = ((routes 0 k B.root).map
      fun R => integrateSlots w.free (R.panel w f) R.freeSlots id).sum := by
    have key := run_panels hwB hL hRm hfM hC hCb hU id
    rw [CompactTree.retime_eq_of_fixed id B.root (fun _ _ => rfl), hk] at key
    exact key

  have hlen : k.length = 4 := by
    have h := congrArg List.length hk
    simp only [List.length_map, List.length_append, marks, List.length_cons,
      List.length_nil] at h
    omega
  have hpast : (SKSharp.jointPast (X.past s B.x)).length = s.length := by
    simp [SKSharp.jointPast]
  have hsz : ∀ a : Bool, (X.mixRoot s B.e B.x a B.q).size ≤ 3 * s.length + 6 := by
    intro a
    unfold SKSharp.Low.Sample.mixRoot
    rw [comb_size]
    cases a
    · simp [renameObservations, hpast]
      try omega
    · simp [SKSharp.jointAugment, renameObservations, hpast]
      try omega
  have hsB : B.root.size ≤ 3 * s.length + 6 := hsz B.aug
  have hN : 2 * (B.root.size + 2 * 4) ≤ 34 * (SKSharp.Low.depth s + 1) := by
    have h2 : s.length ≤ SKSharp.Low.depth s + 1 := by
      unfold SKSharp.Low.depth
      omega
    omega
  have hprice : ((routes 0 k B.root).length : ℝ) ≤ SKSharp.Sides.price (SKSharp.Low.depth s) 136 := by
    have hcount := route_count 0 k B.root
    rw [hlen] at hcount
    refine le_trans ?_ (four_small (d := SKSharp.Low.depth s) hN)
    exact_mod_cast hcount

  rw [hrun]
  refine (abs_sum_le_const K _ ?_).trans ?_
  · intro x hx
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hx
    exact hpanel R hR
  · rw [List.length_map]
    exact mul_le_mul_of_nonneg_right hprice hK0

end

end SKSharp.Lower.Proofs
