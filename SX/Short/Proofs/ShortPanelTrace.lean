module
public import SX.Short.Statements.Panel
import ShortMixedObservable
import SitesNative
import SpineOrder
import HeatCompactRunLimit
import UNearMaskReceipts

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Short.Proofs

open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites Cavity

private theorem run_congr_ordered {X : Type} (w : CompactWeights) (xs : List X)
    (F G : CompactTree X → ℝ) (agree : ∀ U, Deletion.Ordered 0 U → F U = G U)
    (T : CompactTree X) (ho : Deletion.Ordered 0 T) :
    T.run w 0 xs F = T.run w 0 xs G := by
  induction xs generalizing T with
  | nil => exact agree T ho
  | cons x xs ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x 0 T ho _ _ ih

private theorem productResponse_tendsto {s n} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (G : JointTest h x.D.N) (A : Labels) (S : CompactShape (Name (JointName h)))
    (c : ℕ → clocks S) (b : clocks S) (hc : clockTendsto atTop S c b)
    (ho : ∀ i, Deletion.Ordered 0 (S.realize (c i))) (hb : Deletion.Ordered 0 (S.realize b)) :
    let L := pair (none,false) (none,true) (O := JointName h)
    let R := fun U => productResponse x.D f.ht.1 f.Q G L U A
    Tendsto (fun i => R (S.realize (c i))) atTop (𝓝 (R (S.realize b))) := by
  intro L R
  let : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hFree := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  obtain ⟨C, hC, hG⟩ := Sites.finite_bound G
  have hNorm : ∀ w, ‖G w‖ ≤ C := by simpa only [Real.norm_eq_abs] using hG
  have hPair : ∀ w, |L w| ≤ 1 := fun w => (pair_abs _ _ w).le
  have hProfile : Tendsto (fun _ : ℕ => x.D.profile.val) atTop (𝓝 x.D.profile.val) :=
    tendsto_const_nhds
  let E := productEndpointTests x.D f.ht.1 f.Q hProfile G hC hNorm L hPair A
  let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  let xs := tags (marks (O := JointName h)) A

  have hRun (T : CompactTree (Name (JointName h))) (ht : Deletion.Ordered 0 T) :
      T.run w 0 xs E.limit = R T := by
    apply run_congr_ordered w xs _ _ _ T ht
    intro U hu
    rw [show E.limit U = _ from productEndpointTests_limit _ _ _ hProfile G hC hNorm L hPair A U,
      clippedProductMoment_eq _ _ _ _ U (Sites.forward 0 U hu)]
  have hLim := E.run_converge hFree (fun _ => id) (fun _ => measurable_id)
    (fun _ => tendsto_const_nhds) x.D.s 0 xs S hc
  simp only [Measure.map_id] at hLim
  rw [← hRun _ hb]

  exact hLim.congr' (Eventually.of_forall fun i => hRun _ (ho i))

private theorem comb_ordered {X : Type} (x y : X) (p : Level) (B : Observations X)
    (a : Level) (h : (a :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·)) :
    Deletion.Ordered a (combTree x y p B) := by
  induction B generalizing a with
  | nil =>
    have hp : a ≤ p := (List.pairwise_cons.mp h).1 p (List.mem_singleton_self _)
    rw [Placement.comb_empty]
    exact ⟨hp, trivial, trivial, trivial⟩
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    have h' : (a :: q :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·) := h
    obtain ⟨ha, hTail⟩ := List.pairwise_cons_cons_iff_of_trans.mp h'
    rw [Placement.comb_cons]
    exact ⟨ha, trivial, trivial, ih q hTail, trivial⟩

private theorem jointTree_ordered {h : ℕ} {t : JointTimes h} {D : Trial}
    (ht : t ∈ jointDomain D h (· ≤ ·)) : Deletion.Ordered 0 (jointTree t) := by
  unfold jointTree
  apply comb_ordered
  have h : ((0 : Level) :: (List.ofFn t.1 ++ [t.2])).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩
  simpa only [jointPast, List.map_ofFn, Function.comp_def] using h

private theorem jointTree_clockLimit {h : ℕ} {u : ℕ → JointTimes h} {t : JointTimes h}
    (hu : Tendsto u atTop (𝓝 t)) :
    ∃ (S : CompactShape (Name (JointName h))) (c : JointTimes h → clocks S),
      (∀ v, S.realize (c v) = jointTree v) ∧
      clockTendsto atTop S (fun i => c (u i)) (c t) := by

  let observation (v : JointTimes h) (i : Fin h) : Level × Name (JointName h) × Name (JointName h) :=
    (v.1 i, .inl (some i,false), .inl (some i,true))
  have hCurrent : Tendsto (fun k => (u k).2) atTop (𝓝 t.2) :=
    (continuous_snd.tendsto t).comp hu
  have hEarlier (i : Fin h) : Tendsto (fun k => (u k).1 i) atTop (𝓝 (t.1 i)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto t).comp hu) i
  have hComb (B : List (Fin h)) :
      ∃ (S : CompactShape (Name (JointName h))) (c : JointTimes h → clocks S),
        (∀ v, S.realize (c v) =
          combTree (.inl (none,false)) (.inl (none,true)) v.2 (B.map (observation v))) ∧
        clockTendsto atTop S (fun i => c (u i)) (c t) := by
    induction B with
    | nil =>
      refine ⟨.fork (.cons (.leaf {Sum.inl (none,false)}) (.cons (.leaf {Sum.inl (none,true)}) .nil)),
        fun v => (v.2, (), (), ()), ?_, ?_⟩
      · intro v
        rw [List.map_nil, Placement.comb_empty]
        rfl
      · exact ⟨hCurrent, trivial, trivial, trivial⟩
    | cons i B ih =>
      obtain ⟨S, c, hRealize, hClocks⟩ := ih
      refine ⟨.fork (.cons (.leaf {Sum.inl (some i,false)})
        (.cons (.leaf {Sum.inl (some i,true)}) (.cons S .nil))),
        fun v => (v.1 i, (), (), c v, ()), ?_, ?_⟩
      · intro v
        simp only [List.map_cons, observation, Placement.comb_cons]
        change CompactTree.fork (v.1 i) (.cons (.twig (.inl (some i,false)))
          (.cons (.twig (.inl (some i,true))) (.cons (S.realize (c v)) .nil))) = _
        rw [hRealize v]
      · exact ⟨hEarlier i, trivial, trivial, hClocks, trivial⟩
  obtain ⟨S, c, hRealize, hClocks⟩ := hComb (List.finRange h)
  refine ⟨S, c, fun v => ?_, hClocks⟩
  simpa only [jointTree, jointPast, List.ofFn_eq_map, observation] using hRealize v

private theorem jointTaylor_tendsto {s n} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (G : JointTest h x.D.N) (a : ℕ) {u : ℕ → JointTimes h} {t : JointTimes h}
    (hu : Tendsto u atTop (𝓝 t)) (hWeak : ∀ i, u i ∈ jointDomain x.D h (· ≤ ·))
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) :
    Tendsto (fun i => combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G
      (jointTree (u i)) shortTiePool a) atTop
      (𝓝 (combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G
        (jointTree t) shortTiePool a)) := by
  obtain ⟨S, c, hRealize, hClocks⟩ := jointTree_clockLimit hu
  have hOrder (v : JointTimes h) (hv : v ∈ jointDomain x.D h (· ≤ ·)) :
      Deletion.Ordered 0 (S.realize (c v)) := by
    rw [hRealize]
    exact jointTree_ordered hv
  have hResponse (A : Labels) :
      Tendsto (fun i => productResponse x.D f.ht.1 f.Q G (pair (none,false) (none,true))
        (jointTree (u i)) A) atTop
        (𝓝 (productResponse x.D f.ht.1 f.Q G (pair (none,false) (none,true)) (jointTree t) A)) := by
    simpa only [hRealize] using
      productResponse_tendsto f G A S (fun i => c (u i)) (c t) hClocks
        (fun i => hOrder _ (hWeak i)) (hOrder _ ht)
  unfold combTaylorTerm poolAverage
  apply Tendsto.div_const
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun A _ => tendsto_const_nhds.mul (hResponse A))

private theorem jointTerms_atTaylor {s n} {x : ShortCase s n} (f : ShortFrame x)
    {h a : ℕ} (ha : a ∈ Finset.Icc 3 4) (t : JointTimes h) (G : JointTest h x.D.N) :
    jointTerms x.D f.ht.1 f.Q shortTiePool 4 t G (if a = 3 then 6 else 7) =
      combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) shortTiePool a := by
  have hBounds := Finset.mem_Icc.mp ha
  have hOrder : a = 3 ∨ a = 4 := by omega
  rcases hOrder with rfl | rfl
  · rfl
  · change combHigherResponse x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) shortTiePool 4 = _
    simp only [combHigherResponse, show 4 - 3 = 1 by rfl, Finset.sum_range_one, Nat.add_zero]

public theorem ShortPanelTrace : SKSharp.ShortPanelTraceStatement := by
  intro s n x f h hPos a ha t ht G
  cases h with
  | zero => exact (Nat.not_lt_zero _ hPos).elim
  | succ j =>
    obtain ⟨hClosure, hTerms, _, _, _, hStrict, _⟩ := f.ready j
    obtain ⟨u, hu, hLimit⟩ := mem_closure_iff_seq_limit.mp (hClosure ht)
    have hWeak (i : ℕ) : u i ∈ jointDomain x.D (j+1) (· ≤ ·) :=
      ⟨(hu i).1.imp (fun hlt => hlt.le), (hu i).2⟩
    let k : Fin 8 := if a = 3 then 6 else 7
    have hEntry (i : ℕ) : f.T.terms (j+1) (u i,G) k =
        combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree (u i)) shortTiePool a := by
      rw [(hStrict _ (hu i) G).1]
      exact jointTerms_atTaylor f ha (u i) G
    let V := jointDomain x.D (j+1) (· ≤ ·) ×ˢ (univ : Set (JointTest (j+1) x.D.N))
    have hWithin : Tendsto (fun i => (u i,G)) atTop (𝓝[V] (t,G)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hLimit.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun i => ⟨hWeak i, mem_univ _⟩⟩
    have hAt : (t,G) ∈ V := ⟨ht, mem_univ _⟩
    have hChart := tendsto_pi_nhds.mp ((hTerms (t,G) hAt).tendsto.comp hWithin) k
    exact tendsto_nhds_unique (hChart.congr' (Eventually.of_forall hEntry))
      (jointTaylor_tendsto f G a hLimit hWeak ht)

end SKSharp.Short.Proofs
