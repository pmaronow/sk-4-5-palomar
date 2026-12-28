module
public import SX.Long.Statements.SpineRoutes

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal Topology
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.CompactShape
open Thermal UpperFlank Scalar Cavity
open SKSharp.Long

private def relabelMark {O : Type} (π : Equiv.Perm ℕ) : Name O → Name O :=
  Sum.map id (Prod.map π id)

private lemma relabelMark_injective {O : Type} (π : Equiv.Perm ℕ) :
    Function.Injective (relabelMark (O := O) π) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr b => cases h
  | inr a =>
    cases y with
    | inl b => cases h
    | inr b =>
      have hp : a = b := by
        apply Prod.ext
        · exact π.injective (by simpa using congrArg Prod.fst (Sum.inr.inj h))
        · exact by simpa using congrArg Prod.snd (Sum.inr.inj h)
      exact congrArg Sum.inr hp

private lemma markedFluctuation_relabel {O : Type} (D : Trial) (π : Equiv.Perm ℕ)
    (i : ℕ) (T : CompactTree (Name O)) (w : Name O → Configuration D.N) :
    markedFluctuation D (π i) (T.rename (relabelMark (O := O) π)) w =
      markedFluctuation D i T (w ∘ relabelMark (O := O) π) := by
  let e := relabelMark (O := O) π
  have he := relabelMark_injective (O := O) π
  have hs := T.shareLeaf_rename e he (mark i false) (mark i true)
  have hl := T.sharedLevel_rename e he (mark i false) (mark i true)
  have hs' : (T.rename e).shareLeaf (mark (π i) false) (mark (π i) true) ↔
      T.shareLeaf (mark i false) (mark i true) := by
    simpa [e, relabelMark, mark] using hs
  have hl' : (T.rename e).sharedLevel (mark (π i) false) (mark (π i) true) =
      T.sharedLevel (mark i false) (mark i true) := by
    simpa [e, relabelMark, mark] using hl
  unfold markedFluctuation
  rw [hs', hl']
  simp [atPair, relabelMark, mark]

private lemma productMoment_relabel {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (π : Equiv.Perm ℕ) (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (hij : i ≠ j)
    (T : CompactTree (Name O)) (hT : T.labels.Nodup) :
    productMoment D ht G {π i, π j} (T.rename (relabelMark (O := O) π)) =
      productMoment D ht G {i,j} T := by
  let e := relabelMark (O := O) π
  have he := relabelMark_injective (O := O) π
  have hprod (w : Name O → Configuration D.N) :
      (∏ k ∈ ({π i, π j} : Finset ℕ), markedFluctuation D k (T.rename e) w) =
        ∏ k ∈ ({i,j} : Finset ℕ), markedFluctuation D k T (w ∘ e) := by
    have hji : π i ≠ π j := fun h => hij (π.injective h)
    rw [show ({π i, π j} : Finset ℕ) = insert (π i) {π j} by ext k; simp]
    rw [Finset.prod_insert (by simp [hji]), Finset.prod_singleton]
    rw [show ({i,j} : Finset ℕ) = insert i {j} by ext k; simp]
    rw [Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
    rw [markedFluctuation_relabel D π i T w, markedFluctuation_relabel D π j T w]
  unfold productMoment
  change (T.rename e).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => G (old w) * ∏ k ∈ ({π i, π j} : Finset ℕ),
        markedFluctuation D k (T.rename e) w) = _
  rw [show (fun w : Name O → Configuration D.N => G (old w) *
        ∏ k ∈ ({π i, π j} : Finset ℕ), markedFluctuation D k (T.rename e) w) =
      (fun w : Name O → Configuration D.N => (fun w : Name O → Configuration D.N =>
        G (old w) * ∏ k ∈ ({i,j} : Finset ℕ), markedFluctuation D k T w) (w ∘ e)) from by
        funext w
        rw [hprod]
        rfl]
  exact CompactTree.namedEval_rename_on_range (trialCompleted D ht) D.profile.val D.s T e he hT
    (fun w : Name O → Configuration D.N =>
      G (old w) * ∏ k ∈ ({i,j} : Finset ℕ), markedFluctuation D k T w)

private lemma projectedScalarFactor_relabel {O : Type} (D : Trial) (a b : O)
    (π : Equiv.Perm ℕ) (i j : ℕ) (T : CompactTree (Name O)) :
    projectedScalarFactor D a b (π i) (π j) (T.rename (relabelMark (O := O) π)) =
      projectedScalarFactor D a b i j T := by
  let e := relabelMark (O := O) π
  have he := relabelMark_injective (O := O) π
  have hab := keepPair_rename e he (.inl a) (.inl b)
  have hi := keepPair_rename e he (mark i false) (mark i true)
  have hj := keepPair_rename e he (mark j false) (mark j true)
  have hab' : keepPair (.inl a) (.inl b) ∘ e = keepPair (.inl a) (.inl b) := by
    simpa [e, relabelMark, mark] using hab
  have hi' : keepPair (mark (π i) false) (mark (π i) true) ∘ e =
      keepPair (mark i false) (mark i true) := by
    simpa [e, relabelMark, mark] using hi
  have hj' : keepPair (mark (π j) false) (mark (π j) true) ∘ e =
      keepPair (mark j false) (mark j true) := by
    simpa [e, relabelMark, mark] using hj
  unfold projectedScalarFactor
  rw [CompactTree.restore_rename, scalarThreeConnected_rename]
  rw [hab', hi', hj']

mutual
  private lemma orderedForks_relabel {O Y : Type} (e : O → Y) (T : CompactTree O)
      (hT : T.orderedForks) : (T.rename e).orderedForks := by
    cases T with
    | leaf A => simp [CompactTree.orderedForks, CompactTree.rename]
    | fork q cs =>
      change CompactTree.orderedForest q cs at hT
      change CompactTree.orderedForest q (cs.rename e)
      exact orderedForest_relabel e q cs hT
  private lemma orderedForest_relabel {O Y : Type} (e : O → Y) (q : ClockLevel)
      (cs : CompactForest O) (hT : CompactTree.orderedForest q cs) :
      CompactTree.orderedForest q (cs.rename e) := by
    cases cs with
    | nil => simp [CompactForest.rename, CompactTree.orderedForest]
    | cons t ts =>
      simp only [CompactForest.rename, CompactTree.orderedForest] at hT ⊢
      rcases hT with ⟨hbelow, ht, hts⟩
      have hbelow' : ∀ r ds, t.rename e = CompactTree.fork r ds → q < r := by
        intro r ds hr
        cases t with
        | leaf A => simp [CompactTree.rename] at hr
        | fork r' ds' =>
          simp only [CompactTree.rename, CompactTree.fork.injEq] at hr
          rw [← hr.1]
          exact hbelow r' ds' rfl
      exact ⟨hbelow', orderedForks_relabel e t ht, orderedForest_relabel e q ts hts⟩
end

private lemma active_relabelMark {O : Type} [Fintype O] (π : Equiv.Perm ℕ) (i j : ℕ) :
    Finset.map ⟨relabelMark (O := O) π, relabelMark_injective (O := O) π⟩
        (active (O := O) {i,j}) = active {π i, π j} := by
  ext x
  rcases x with o | ⟨k, b⟩
  · simp [active, relabelMark, Finset.mem_map, eq_comm]
  · cases b <;> simp [active, relabelMark, mark, Finset.mem_map, eq_comm]

private lemma ordered_of_jointDomain {D : Trial} {j : ℕ} (u : JointTimes j)
    (hu : u ∈ jointDomain D j (· < ·)) : (jointTree u).orderedForks := by
  simp only [jointDomain, Set.mem_ofPred_eq] at hu
  obtain ⟨hpw, hmem⟩ := hu
  have hlist : (jointPast u.1).map Prod.fst ++ [u.2] = List.ofFn u.1 ++ [u.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hS : StrictAt 0 (jointTree u) := by
    unfold jointTree
    rw [comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
    exact (hmem b hb).1.1
  exact hS.2

private lemma jointTree_labels_empty (u : JointTimes 1) :
    (jointTree u).labels = (active (O := JointName 1) ∅).val := by
  unfold jointTree
  rw [comb_labels]
  simp [jointPast, active, List.ofFn_succ]
  decide

private lemma combGateResponse_relabel {O : Type} [Fintype O] (D : Trial)
    (n : ℕ) (hn : 0 < n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a ≠ b)
    (T : CompactTree (Name O)) (p : Level) (hT : T.orderedForks)
    (hNames : T.labels = (active (O := O) ∅).val)
    (i j : ℕ) (hij : i ≠ j) (π : Equiv.Perm ℕ) :
    ∀ x y : Bool,
      combGateResponse D hρ.1 (CompactRow.ofTrial D hn hρ clock) a b G T p
          (π i) (π j) x y =
        combGateResponse D hρ.1 (CompactRow.ofTrial D hn hρ clock) a b G T p i j x y := by
  intro x y
  let e := relabelMark (O := O) π
  let Q := CompactRow.ofTrial D hn hρ clock
  let L : List (Name O) := if x && !y then marks j ++ marks i else marks i ++ marks j
  let L' : List (Name O) := if x && !y then marks (π j) ++ marks (π i) else marks (π i) ++ marks (π j)
  let gs := [pairClockGate (O := O) (π i) x, pairClockGate (O := O) (π j) y]
  let gs' := [pairClockGate (O := O) i x, pairClockGate (O := O) j y]
  have he := relabelMark_injective (O := O) π
  have hMap : L' = L.map e := by
    cases x <;> cases y <;> simp [L, L', marks, e, relabelMark, mark]
  have hTree : T.rename e = T := by
    apply T.rename_eq_self e
    intro z hz
    rw [hNames] at hz
    rcases z with z | ⟨k, bit⟩
    · rfl
    · simp [active] at hz
  have hGateFactor (U : CompactTree (Name O)) (k : ℕ) (bit : Bool) :
      clockGateFactor (hardClockGate p) (pairClockGate (π k) bit) (U.rename e) =
        clockGateFactor (hardClockGate p) (pairClockGate k bit) U := by
    have hs := U.shareLeaf_rename e he (mark k false) (mark k true)
    have hl := U.sharedLevel_rename e he (mark k false) (mark k true)
    have hs' : (U.rename e).shareLeaf (mark (π k) false) (mark (π k) true) ↔
        U.shareLeaf (mark k false) (mark k true) := by
      simpa [e, relabelMark, mark] using hs
    have hl' : (U.rename e).sharedLevel (mark (π k) false) (mark (π k) true) =
        U.sharedLevel (mark k false) (mark k true) := by
      simpa [e, relabelMark, mark] using hl
    unfold clockGateFactor pairClockGate
    rw [hs', hl']
  have hGateProd : ∀ U : CompactTree (Name O),
      clockGateProduct (hardClockGate p) gs (U.rename e) =
        clockGateProduct (hardClockGate p) gs' U := by
    intro U
    simp only [clockGateProduct, gs, gs', List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    rw [hGateFactor U i x, hGateFactor U j y]
  unfold combGateResponse gatedProductRun
  change T.run (.ofFree D.s (freeMeasure D)) 0 L'
      (fun U => clockGateProduct (hardClockGate p) gs U *
        (scalarFactor Q D.profile.val (pair a b) {π i, π j} U *
          productMoment D hρ.1 G {π i, π j} U)) = _
  rw [hMap]
  calc
    _ = (T.rename e).run (.ofFree D.s (freeMeasure D)) 0 (L.map e) _ := by
      exact congrArg (fun V : CompactTree (Name O) =>
        V.run (.ofFree D.s (freeMeasure D)) 0 (L.map e) _) hTree.symm
    _ = T.run (.ofFree D.s (freeMeasure D)) 0 L
          (fun U => clockGateProduct (hardClockGate p) gs (U.rename e) *
            (scalarFactor Q D.profile.val (pair a b) {π i, π j} (U.rename e) *
              productMoment D hρ.1 G {π i, π j} (U.rename e))) := by
      exact CompactTree.run_rename e (.ofFree D.s (freeMeasure D)) 0 L T _
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 L hT
  intro U hU
  have hUL : U.labels = (active (O := O) {i,j}).val := by
    have hpairs := tags_pair_perm (O := O) i j hij
    have hLM : (↑L : Multiset (Name O)) =
        (↑(tags (marks (O := O)) ({i,j} : Finset ℕ)) : Multiset (Name O)) := by
      have hperm : (tags (marks (O := O)) ({i,j} : Finset ℕ)).Perm L := by
        change (tags (marks (O := O)) ({i,j} : Finset ℕ)).Perm
          (if x && !y then marks j ++ marks i else marks i ++ marks j)
        by_cases hxy : x = true ∧ y = false
        · rcases hxy with ⟨rfl, rfl⟩
          simpa [L] using hpairs.trans List.perm_append_comm
        · simpa [L, hxy] using hpairs
      exact (Multiset.coe_eq_coe.mpr hperm).symm
    rw [hU.2.2.1, hNames]
    calc
      _ = (↑(tags (marks (O := O)) ({i,j} : Finset ℕ)) : Multiset (Name O)) +
            (active (O := O) ∅).val := by rw [hLM]
      _ = (active (O := O) {i,j}).val := tags_labels _
  have hULN : U.labels.Nodup := hUL.symm ▸ (active {i,j}).nodup
  have hAct := active_relabelMark (O := O) π i j
  have hUL' : (U.rename e).labels = (active (O := O) {π i,π j}).val := by
    rw [CompactTree.rename_labels, hUL]
    simpa [e, relabelMark] using congrArg Finset.val hAct
  have hOrd' : (U.rename e).orderedForks := orderedForks_relabel e U hU.1
  have hScalar := projectedScalarFactor_actual D hn hN hρ clock a b hab (π i) (π j)
    (π.injective.ne hij)
    (U.rename e) hOrd' hUL'
  have hScalar' := projectedScalarFactor_actual D hn hN hρ clock a b hab i j hij U hU.1 hUL
  rw [← hScalar, ← hScalar']
  have hs := projectedScalarFactor_relabel D a b π i j U
  have hm := productMoment_relabel D hρ.1 π G i j hij U hULN
  rw [hGateProd, hs, hm]

private lemma strictArgs {d : SKSharp.Long.Row} {z : LongList} (hz :
    SKSharp.Long.Spine.Strict d z) :
    (SKSharp.Long.args d.D d.H z).1 ∈ jointDomain d.D 1 (· < ·) := by
  exact hz

public theorem SpineOrders : SKSharp.Long.Spine.OrdersStatement := by
  intro _ _ d _ z hz
  let x := SKSharp.Long.args d.D d.H z
  have hx : x.1 ∈ jointDomain d.D 1 (· < ·) := strictArgs hz
  have hTerm := congrFun (d.strict x.1 hx x.2) (4 : Fin 8)
  change d.T x (4 : Fin 8) = _
  rw [hTerm]
  let Q := CompactRow.ofTrial d.D d.hm d.ht d.hc
  let T := jointTree x.1
  have hT : T.orderedForks := ordered_of_jointDomain x.1 hx
  have hNames : T.labels = (active (O := JointName 1) ∅).val := jointTree_labels_empty x.1
  have hGate (i j : ℕ) (hij : i ≠ j) :
      combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 i j false true =
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 0 1 false true := by
    let σ := Equiv.swap i 0
    let τ := Equiv.swap (σ j) 1
    let π := σ.trans τ
    have hs : σ j ≠ 0 := by
      intro h
      have : j = i := σ.injective (by simpa [σ] using h)
      exact hij this.symm
    have hi : π i = 0 := by
      change τ (σ i) = 0
      rw [show σ i = 0 from Equiv.swap_apply_left i 0]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hs) (by norm_num)
    have hj : π j = 1 := by
      change τ (σ j) = 1
      exact Equiv.swap_apply_left _ _
    have hrel := combGateResponse_relabel d.D d.m d.hm d.size d.ht d.hc x.2
      (none,false) (none,true) (by simp) T z.1 hT hNames i j hij π false true
    rw [hi, hj] at hrel
    exact hrel.symm
  have hRev (i j : ℕ) (hij : i ≠ j) :
      combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 i j true false =
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 0 1 false true := by
    calc
      _ = combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 j i false true := by
        unfold combGateResponse gatedProductRun
        rw [show ({i,j} : Finset ℕ) = {j,i} from Finset.pair_comm i j]
        congr 1
        funext U
        simp only [clockGateProduct, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        rw [mul_comm (clockGateFactor _ _ _)]
      _ = combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 0 1 false true :=
        hGate j i (Ne.symm hij)
  have hpavg : poolAverage SKSharp.Long.pool 2
      (fun A =>
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1
            (combMark A) (combMark (A.erase (combMark A))) false true +
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1
            (combMark A) (combMark (A.erase (combMark A))) true false) =
      2 * combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 0 1 false true := by
    refine (combPool_congr SKSharp.Long.pool 2 ?_).trans
      (poolAverage_const SKSharp.Long.pool (by decide) _)
    intro A hCard
    obtain ⟨hne, _⟩ := combMark_pair hCard
    rw [hGate _ _ hne, hRev _ _ hne]
    ring
  change Q.alpha^2/8 * poolAverage SKSharp.Long.pool 2
      (fun A =>
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1
            (combMark A) (combMark (A.erase (combMark A))) false true +
        combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1
            (combMark A) (combMark (A.erase (combMark A))) true false) =
    Q.alpha^2/4 * combGateResponse d.D d.ht.1 Q (none,false) (none,true) x.2 T z.1 0 1 false true
  rw [hpavg]
  ring

end SKSharp.Long.Proofs
