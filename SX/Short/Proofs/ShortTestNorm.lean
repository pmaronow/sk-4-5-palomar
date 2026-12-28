module
public import SX.Short.Statements.Weights
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import HeatCubicPanelIntegrate
import HeatFarFubini
import Mathlib.Analysis.Convex.Integral

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity History Thermal BudgetScale UpperFlank SKSharp.Path
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 800000

private theorem jointPast_levels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem retime_comb {X : Type} (g : Times) (x y : X) (p : Level) (L : Observations X) :
    (combTree x y p L).retimeClocks g = combTree x y (g p) (L.map fun z => (g z.1, z.2)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨q, a, b⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih]

private theorem comb_ordered_weak {X : Type} (x y : X) (p : Level) (L : Observations X) (q : Level)
    (h : List.Pairwise (· ≤ ·) (q :: (L.map Prod.fst ++ [p]))) :
    Deletion.Ordered q (combTree x y p L) := by
  induction L generalizing q with
  | nil => simpa [comb_empty, Scalar.scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest] using h
  | cons z L ih =>
    obtain ⟨r, a, b⟩ := z
    rw [comb_cons]
    exact ⟨(List.pairwise_cons.mp h).1 r (by simp), trivial, trivial,
      ih r (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_ordered_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) :
    Deletion.Ordered 0 (jointTree t) := by
  unfold jointTree
  apply comb_ordered_weak
  rw [jointPast_levels]
  exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩

private theorem fold_clock_fixed {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem fold_clock_read {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (hv : Function.Injective v) (L : List (Fin h)) (σ : Times) (i : Fin h) (hi : i ∈ L) :
    (L.foldl (fun τ j => Function.update τ (v j) (t.1 j)) σ) (v i) = t.1 i := by
  induction L generalizing σ with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.foldl_cons]
    by_cases hi' : i ∈ L
    · exact ih _ hi'
    · have he := (List.mem_cons.mp hi).resolve_right hi'
      subst j
      rw [fold_clock_fixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem panel_clocks {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (∀ i, c.clock t σ (c.v i) = t.1 i) ∧ c.clock t σ c.p = t.2 ∧
      c.clock t σ 0 = 0 ∧ c.clock t σ 1 = 1 := by
  have hv : Function.Injective c.v := List.nodup_ofFn.mp
    ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)
  have hlt (i : Fin h) : c.v i < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (by simp)
  have hvi (i : Fin h) : c.v i ∈ Ioo (0 : Level) 1 :=
    c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h01 : (0 : Level) ≠ 1 := by
    intro e
    have he := congrArg (fun p : Level => (p : ℝ)) e
    norm_num at he
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simp only [ShortPanel.clock, Function.update_of_ne (hvi i).2.ne,
      Function.update_of_ne (hvi i).1.ne', Function.update_of_ne (hlt i).ne]
    exact fold_clock_read c.v t hv _ _ _ (by simp)
  · simp only [ShortPanel.clock, Function.update_of_ne hp.2.ne,
      Function.update_of_ne hp.1.ne', Function.update_self]
  · simp only [ShortPanel.clock, Function.update_of_ne h01, Function.update_self]
  · simp only [ShortPanel.clock, Function.update_self]

private theorem panel_base_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  obtain ⟨hv,hp,_,_⟩ := panel_clocks c t σ
  unfold jointTree
  rw [retime_comb, hp]
  congr 1
  rw [jointPast, List.map_ofFn, jointPast]
  congr 1
  funext i
  simp [hv i]

mutual
  private theorem weak_step {X : Type} (γ : Times) (x : X) (u q : Level) (T : CompactTree X)
      {e : Step (CompactTree X)} (he : e ∈ steps x u q T)
      (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.Ordered (γ q) (e.result.retimeClocks γ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have hu : γ q < γ u := hE.1
        exact ⟨hu.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest γ x u p P he hT.2 hE⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have hu : γ q < γ u ∧ γ u < γ p := hE
        exact ⟨hu.1.le, ⟨hu.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest {X : Type} (γ : Times) (x : X) (u q : Level) (P : CompactForest X)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u q P)
      (hP : Deletion.OrderedForest (γ q) (P.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.OrderedForest (γ q) (e.result.retimeClocks γ) := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨weak_step γ x u q T he hP.1 hE, hP.2⟩
      · exact ⟨hP.1, weak_forest γ x u q P he hP.2 hE⟩
  termination_by structural P
end

private theorem weak_route {X : Type} (γ : Times) {q : Level} {L : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes q L T)
    (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hA : R.allowed γ) :
    Deletion.Ordered (γ q) (R.tree.retimeClocks γ) := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z L ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
    exact ih (R := S) hS (weak_step γ x v q T he hT (hA _ List.mem_cons_self))
      (fun d hd => hA d (List.mem_cons_of_mem _ hd))

private theorem panel_forward {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) {σ : Times}
    (hL : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    rw [(panel_clocks c t σ).2.2.1, panel_base_retime]
    exact joint_ordered_weak ht
  have h := weak_route (c.clock t σ) hR hb hL
  rwa [(panel_clocks c t σ).2.2.1] at h

private theorem panel_trim_old {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) :
    (c.tree R t σ).trimKeep (fun z => z ∈ emptyNames (JointName h)) = some (jointTree t) := by
  let M := emptyNames (JointName h)
  have hbase : (jointTree (c.v,c.p)).trimKeep (fun z => z ∈ M) =
      some (jointTree (c.v,c.p)) := by
    apply CompactTree.trimKeep_all_reduced _ _ (comb_reduced _ _ _ _)
    intro z hz
    change z ∈ M.val
    change z ∈ (jointTree (c.v,c.p)).labels at hz
    rwa [← c.valid.names]
  have hnew : ∀ z ∈ c.tags, z.1 ∉ M := by
    intro z hz
    apply avoids_old (Finset.range a)
    rw [← c.valid.tags_eq]
    exact List.mem_map_of_mem hz
  have he := (route_prune hnew hR).trans hbase
  change (R.tree.retimeClocks (c.clock t σ)).trimKeep (fun z => z ∈ M) = _
  rw [CompactTree.retime_trim, he, Option.map_some, panel_base_retime]

private theorem shape_count {X : Type} (T : CompactTree X) (x : X) :
    (shapeLabels (shapeOf T).1).count x = T.labels.count x := by
  rw [← labels_realize _ (shapeOf T).2, realize_shapeOf]

private theorem named_trim_forward {X : Type} {D : Trial} (ht : 0 < D.ρ)
    (T U : CompactTree X) (ho : T.forward 0) (M : Finset X)
    (hn : T.labels.Nodup) (hT : ∀ x ∈ M, x ∈ T.labels) (hU : U.labels = M.val)
    (he : T.trimKeep (fun x => x ∈ M) = some U)
    (F : Assignment (Configuration D.N) M → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) =
      U.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) := by
  let B := trialCompleted D ht
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let u := (shapeOf U).1
  let r := (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ := outcomeSingleton (S := Configuration D.N) u
  let _ := kernel_markov B D.profile.val 0 t q
  let _ := kernel_markov B D.profile.val 0 u r
  change (∫ y, F (readNames M t y) ∂spinLaw B D.profile.val D.s t q) =
    ∫ y, F (readNames M u y) ∂spinLaw B D.profile.val D.s u r
  rw [spinLaw, spinLaw, Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.integral_comp Integrable.of_finite]
  exact integral_congr_ae (.of_forall (kernel_named_trim B D.profile.val 0 T U ho M F he
    (fun x hx => (shape_count T x).trans (Multiset.count_eq_one_of_mem hn (hT x hx)))
    (fun x hx => (shape_count U x).trans
      (hU.symm ▸ Multiset.count_eq_one_of_mem M.nodup hx))))

private theorem panel_old_marginal {D : Trial} {h a : ℕ} (ht : 0 < D.ρ)
    (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ho : (c.tree R t σ).forward 0) (G : JointTest h D.N) :
    jointExpect D ht (c.tree R t σ) G = jointExpect D ht (jointTree t) G := by
  let M := emptyNames (JointName h)
  have hRlabels : (c.tree R t σ).labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hOld : (jointTree t).labels = M.val := by
    rw [← panel_base_retime c t σ, retime_labels]
    exact c.valid.names
  exact named_trim_forward ht _ _ ho M (hRlabels.symm ▸ (active _).nodup)
    (fun z hz => hRlabels.symm ▸ active_mono (Finset.empty_subset _) hz)
    hOld (panel_trim_old c hR t σ)
    (fun v => G (fun o => v ⟨Sum.inl o, active_original ∅ o⟩))

private theorem panel_clock_measurable {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) {t : Z → JointTimes h} (ht : Measurable t) :
    Measurable (fun z : Z × Times => c.clock (t z.1) z.2) := by
  have hf (L : List (Fin h)) (γ : Z × Times → Times) (hγ : Measurable γ) :
      Measurable (fun z : Z × Times => L.foldl
        (fun τ i => Function.update τ (c.v i) ((t z.1).1 i)) (γ z)) := by
    induction L generalizing γ with
    | nil => exact hγ
    | cons i L ih =>
      exact ih _ ((measurable_update' (a := c.v i)).comp (hγ.prodMk
        ((measurable_pi_apply i).comp (ht.fst.comp measurable_fst))))
  unfold ShortPanel.clock
  exact (measurable_update' (a := 1)).comp
    (((measurable_update' (a := 0)).comp
      (((measurable_update' (a := c.p)).comp
        ((hf _ Prod.snd measurable_snd).prodMk (ht.snd.comp measurable_fst))).prodMk
        measurable_const)).prodMk measurable_const)

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay => exact MeasurableSet.univ
    | join => exact MeasurableSet.univ
    | birth u a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply u))
  have he : {γ : Times | R.allowed γ} = ⋂ d ∈ R.draws.toFinset, {γ : Times | d.Allows γ} := by
    ext γ
    simp [Route.allowed]
  rw [he]
  exact Finset.measurableSet_biInter _ (fun d _ => hd d)

private theorem trim_joint_list {h : ℕ} (t : JointTimes h) (j : Fin h)
    (L : List (Fin h)) (hL : L.Nodup) :
    (combTree (.inl (none, false)) (.inl (none, true)) t.2
      (L.map fun i => (t.1 i, .inl (some i, false), .inl (some i, true)))).trimKeep
      (fun z => z ∈ ({.inl (some j, false), .inl (some j, true)} : Finset (Name (JointName h)))) =
    if j ∈ L then some (Heat.Spine.pairSlot (t.1 j)
      (.inl (some j, false)) (.inl (some j, true))) else none := by
  induction L with
  | nil =>
    simp [comb_empty, Scalar.scalarPairTree, twig, CompactTree.trimKeep, CompactForest.trimKeep]
  | cons i L ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, comb_cons]
    simp only [twig, CompactTree.trimKeep, CompactForest.trimKeep, ih hn]
    by_cases hij : i = j
    · subst i
      simp [hi, Heat.Spine.pairSlot, Heat.Spine.two, twig]
    · have hji := Ne.symm hij
      by_cases hj : j ∈ L <;> simp [hij, hji, hj]

private theorem joint_side_pair {D : Trial} (ht : 0 < D.ρ) {h : ℕ} (t : JointTimes h)
    (ho : (jointTree t).forward 0) (hl : (jointTree t).labels = (emptyNames (JointName h)).val)
    (j : Fin h) (F : PairSpin D → ℝ) :
    jointExpect D ht (jointTree t) (fun y => F (y (some j, false), y (some j, true))) =
      ∫ y, F y.2 ∂replicaLaw D (t.1 j) := by
  let x : Name (JointName h) := .inl (some j, false)
  let y : Name (JointName h) := .inl (some j, true)
  let M : Finset (Name (JointName h)) := {x, y}
  let P := Heat.Spine.pairSlot (t.1 j) x y
  have hxy : x ≠ y := by simp [x,y]
  have hx : x ∈ M := Finset.mem_insert_self ..
  have hy : y ∈ M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hP : P.labels = M.val := by
    change (Scalar.scalarPairTree x y (t.1 j)).labels = M.val
    rw [Scalar.scalarPairTree_labels]
    simp [M, hxy]
  have hm (z : Name (JointName h)) (hz : z ∈ M) : z ∈ (jointTree t).labels := by
    rw [hl]
    change z ∈ emptyNames (JointName h)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact active_original ∅ _
    · rw [Finset.mem_singleton.mp hz]
      exact active_original ∅ _
  have htrim : (jointTree t).trimKeep (fun z => z ∈ M) = some P := by
    unfold jointTree jointPast
    rw [List.ofFn_eq_map]
    simpa only [List.mem_finRange, ite_true] using trim_joint_list t j (List.finRange h)
      (List.nodup_finRange h)
  let G (v : Assignment (Configuration D.N) M) := F (v ⟨x,hx⟩, v ⟨y,hy⟩)
  have he := named_trim_forward ht (jointTree t) P ho M (hl.symm ▸ (emptyNames _).nodup)
    hm hP htrim G
  have hFork := Heat.Spine.trialNamedEndpoint_pairFork D ht (t.1 j) hxy M hx hy F
  rw [Heat.Spine.namedTrialEndpoint, endpointValue] at hFork
  rw [CompactShape.clip_eq _ _ _
    (Heat.Spine.pairSlot_ordered (show (0 : Level) ≤ t.1 j from bot_le) x y), mapClocks_id] at hFork
  exact he.trans (by
    simpa only [CompactTree.namedEval, P, G, read_mem _ hx, read_mem _ hy] using hFork)

private def twigPower : ℝ := 97/32

private def twigConstant (a : ℕ) : ℝ := ((2:ℝ)^(a+1))^twigPower

private theorem twig_pointwise {a : ℕ} {S Θ G A B : ℝ}
    (hS : 0 < S) (hΘ : 0 ≤ Θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : S * |G| ≤ (2:ℝ)^a * Θ * (A+B)) :
    |G|^twigPower ≤ twigConstant a * (Θ/S)^twigPower * (A^twigPower+B^twigPower) := by
  let K := (2:ℝ)^(a+1) * (Θ/S)
  have hK : 0 ≤ K := by positivity
  have hp : 0 ≤ twigPower := by norm_num [twigPower]
  have h : |G| ≤ K * max A B := by
    have he : |G| ≤ (2:ℝ)^a * (Θ/S) * (A+B) := by
      have hh := (le_div_iff₀ hS).mpr (by simpa only [mul_comm S |G|] using hG)
      convert hh using 1
      ring
    calc
      _ ≤ (2:ℝ)^a * (Θ/S) * (A+B) := he
      _ ≤ (2:ℝ)^a * (Θ/S) * (max A B + max A B) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) (by positivity)
      _ = K * max A B := by dsimp [K]; rw [pow_succ]; ring
  have hm : (max A B)^twigPower ≤ A^twigPower+B^twigPower := by
    rcases le_total A B with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hA _)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hB _)
  calc
    _ ≤ (K * max A B)^twigPower := Real.rpow_le_rpow (abs_nonneg _) h hp
    _ = twigConstant a * (Θ/S)^twigPower * (max A B)^twigPower := by
      rw [Real.mul_rpow hK (hA.trans (le_max_left _ _))]
      congr 1
      exact Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))

private theorem shell_moment_nonneg {s n} (x : ShortCase s n) (q : Level) :
    0 ≤ x.rMoment twigPower q :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem twig_old_bound {s n} (x : ShortCase s n) (ht : 0 < x.D.ρ)
    {h a : ℕ} (t : JointTimes h) (ho : (jointTree t).forward 0)
    (hl : (jointTree t).labels = (emptyNames (JointName h)).val)
    (G : JointTest h x.D.N) {W S Θ : ℝ} (hS : 0 < S) (hΘ : 0 ≤ Θ)
    (hG : shortTwigTest x.D t.1 G 0 a W S Θ) :
    jointExpect x.D ht (jointTree t) (fun y => |G y|^twigPower) ≤
      (2 * twigConstant a) * (Θ/S)^twigPower * ∑ j, x.rMoment twigPower (t.1 j) := by
  obtain ⟨j, hj⟩ := hG.2.2 rfl
  let T := jointTree t
  let sh := (shapeOf T).1
  let ν := spinLaw (trialCompleted x.D ht) x.D.profile.val x.D.s sh (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration x.D.N) sh
  let _ : IsProbabilityMeasure ν := spinLaw_probability _ _ _ _ _
  let F (y : PairSpin x.D) := |overlap x.D.N y.1 y.2 - expectedSelfOverlap x.D (t.1 j)|
  let A (y : Outcome (Configuration x.D.N) sh) :=
    F (readName sh y (.inl (some j, false)), readName sh y (.inl (some j, true)))
  let B := replicaMoment x.D (t.1 j) 1 1
  have hB : 0 ≤ B := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hMean : (∫ y, A y ∂ν) = B := by
    simpa only [A, ν, sh, T, jointExpect, CompactTree.namedEval, old, B, replicaMoment,
      div_one, pow_one, F] using joint_side_pair ht t ho hl j F
  have hPower : (∫ y, (A y)^twigPower ∂ν) = x.rMoment twigPower (t.1 j) := by
    simpa only [A, ν, sh, T, jointExpect, CompactTree.namedEval, old, ShortCase.rMoment,
      centeredOverlap, F] using joint_side_pair ht t ho hl j (fun p => (F p)^twigPower)
  have hp : 1 ≤ twigPower := by norm_num [twigPower]
  have hJensen := (convexOn_rpow hp).map_integral_le (μ := ν)
    (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
    (.of_forall fun y => show 0 ≤ A y from abs_nonneg _)
    Integrable.of_finite Integrable.of_finite
  change (∫ y, A y ∂ν)^twigPower ≤ (∫ y, (A y)^twigPower ∂ν) at hJensen
  rw [hMean, hPower] at hJensen
  let K := twigConstant a * (Θ/S)^twigPower
  have hK : 0 ≤ K := by unfold K twigConstant; positivity
  have hI := integral_mono (μ := ν)
    (f := fun y => |G (old (readName sh y))|^twigPower)
    (g := fun y => K * ((A y)^twigPower + B^twigPower))
    Integrable.of_finite Integrable.of_finite (fun y =>
      twig_pointwise hS hΘ (abs_nonneg _) hB (hj (old (readName sh y))))
  simp only [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    hPower, integral_const, probReal_univ, one_smul] at hI
  have hsum := Finset.single_le_sum (f := fun i => x.rMoment twigPower (t.1 i))
    (fun i _ => shell_moment_nonneg x (t.1 i)) (Finset.mem_univ j)
  change (∫ y, |G (old (readName sh y))|^twigPower ∂ν) ≤ _
  calc
    _ ≤ K * (x.rMoment twigPower (t.1 j) + B^twigPower) := hI
    _ ≤ K * (x.rMoment twigPower (t.1 j) + x.rMoment twigPower (t.1 j)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hJensen) hK
    _ = (2 * K) * x.rMoment twigPower (t.1 j) := by ring
    _ ≤ (2 * K) * ∑ i, x.rMoment twigPower (t.1 i) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hK)
    _ = _ := by dsimp [K]; ring

private theorem jointExpect_measurable {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    {D : Trial} (hρ : 0 < D.ρ) {h : ℕ} (c : ShortPanel h 2)
    (t : Z → JointTimes h) (G : Z → JointTest h D.N) (ht : Measurable t)
    (hDomain : ∀ᵐ z ∂χ, t z ∈ jointDomain D h (· ≤ ·))
    (hG : ∀ y, AEStronglyMeasurable (fun z => G z y) χ) :
    AEStronglyMeasurable (fun z => jointExpect D hρ (jointTree (t z)) (G z)) χ := by
  let Gm (z : Z) (y : JointName h → Configuration D.N) := (hG y).mk (fun z => G z y) z
  have hm (y : JointName h → Configuration D.N) : Measurable (fun z => Gm z y) :=
    (hG y).measurable_mk
  have he : ∀ᵐ z ∂χ, G z = Gm z :=
    (ae_all_iff.mpr (fun y => (hG y).ae_eq_mk)).mono (fun _ hz => funext hz)
  let F (z : Z) : EndpointObservable D.N (Name (JointName h)) :=
    fun sh _ y => Gm z (old (readName sh y))
  let E (z : Z) := endpointValue (trialCompleted D hρ) D.profile.val D.s id (F z)
  have hE : TreeTestMeasurable E := by
    apply endpointValue_family_measurable
    intro sh y
    exact (hm (old (readName sh y))).comp measurable_fst
  let γ (z : Z) := c.clock (t z) id
  have hγ : Measurable γ := (panel_clock_measurable c ht).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))
  have hM := (times_family_eval E hE (jointTree (c.v,c.p))).comp (measurable_id.prodMk hγ)
  refine hM.aestronglyMeasurable.congr ?_
  filter_upwards [hDomain, he] with z hz hg
  change E z ((jointTree (c.v,c.p)).retimeClocks (c.clock (t z) id)) =
    jointExpect D hρ (jointTree (t z)) (G z)
  rw [panel_base_retime, hg]
  have ho := Sites.forward 0 _ (joint_ordered_weak hz)
  unfold E endpointValue jointExpect CompactTree.namedEval
  dsimp only
  rw [CompactShape.clip_eq _ _ _ ho, mapClocks_id]

section Runs

variable {Z : Type} [MeasurableSpace Z] {s : ShortScope} {n : ℕ} {x : ShortCase s n}

private def oldMoment (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
    (fun y => |u.centered f w z y|^(u.testExp w))

private theorem oldMoment_nonneg (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (b : Bool) (z : Z) : 0 ≤ oldMoment u f w b z :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem oldMoment_measurable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (b : Bool) (ht : Measurable (u.upper w b))
    (hDomain : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hG : ∀ y, AEStronglyMeasurable (fun z => u.centered f w z y) u.χ) :
    AEStronglyMeasurable (oldMoment u f w b) u.χ := by
  have hp : 0 ≤ u.testExp w := by
    unfold ShortRun.testExp
    split <;> norm_num
  exact jointExpect_measurable u.χ f.ht.1 c (u.upper w b)
    (fun z y => |u.centered f w z y|^(u.testExp w)) ht hDomain
    (fun y => ((Real.continuous_rpow_const hp).comp continuous_abs).comp_aestronglyMeasurable (hG y))

private def maskedWeight (u : ShortRun x Z) (w : Word) (c : ShortPanel (u.len w) 2)
    (R : ShortRoute (u.len w)) (o : Option Level) (b : Bool) (z : Z) (σ : Times) :=
  if c.legal R (u.upper w b z) σ then u.Weight w o z σ else 0

private theorem weight_measurable (u : ShortRun x Z) (w : Word) (o : Option Level)
    (hStage : u.Stage w) (hc : WeakClock x.D) :
    Measurable (fun p : Z × Times => u.Weight w o p.1 p.2) := by
  cases o with
  | none => exact measurable_const
  | some q =>
    have hL := (hStage.1 false).1
    have hU := (hStage.1 true).1
    have hφ : Measurable (fun q : Level => (varianceMap x.D q : ℝ)) :=
      measurable_subtype_coe.comp hc.2.2.2.2.1.monotone.measurable
    have hGap (z : Z) : u.δ w.length z =
        (varianceMap x.D (u.p w.length true z) : ℝ) - (varianceMap x.D (u.p w.length false z) : ℝ) := by
      simp [shortClockGap, ShortRun.p, upperChoiceShift]
    have hδ : Measurable (u.δ w.length) := by
      have he : u.δ w.length = fun z =>
          (varianceMap x.D (u.p w.length true z) : ℝ) -
            (varianceMap x.D (u.p w.length false z) : ℝ) := funext hGap
      rw [he]
      exact (hφ.comp hU).sub (hφ.comp hL)
    have hq : Measurable (fun p : Z × Times => (p.2 q : ℝ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply q).comp measurable_snd)
    have hLower : Measurable (fun p : Z × Times => (u.p w.length false p.1 : ℝ)) :=
      measurable_subtype_coe.comp (hL.comp measurable_fst)
    have hUpper : Measurable (fun p : Z × Times => (u.p w.length true p.1 : ℝ)) :=
      measurable_subtype_coe.comp (hU.comp measurable_fst)
    have hwin : MeasurableSet {p : Z × Times | p.2 q ∈ u.window w p.1} :=
      (measurableSet_le hLower hq).inter (measurableSet_le hq hUpper)
    change Measurable (fun p : Z × Times =>
      if p.2 q ∈ u.window w p.1 then (u.δ w.length p.1)⁻¹ else 0)
    exact Measurable.ite hwin (hδ.comp measurable_fst).inv measurable_const

private theorem mask_measurable (u : ShortRun x Z) (w : Word) (c : ShortPanel (u.len w) 2)
    (R : ShortRoute (u.len w)) (o : Option Level) (b : Bool)
    (ht : Measurable (u.upper w b))
    (hW : Measurable (fun p : Z × Times => u.Weight w o p.1 p.2)) :
    Measurable (fun p : Z × Times => maskedWeight u w c R o b p.1 p.2) :=
  Measurable.ite ((measurable_allowed R).preimage (panel_clock_measurable c ht))
    hW measurable_const

private theorem mask_bound (u : ShortRun x Z) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (o : Option Level) (b : Bool)
    (hR : R ∈ c.rs) (hAllowed : u.allowed w R o) (hd : 0 ≤ x.density)
    (z : Z) (hδ : 0 < u.δ w.length z)
    (hMass : (freeMeasure x.D).real (u.window w z) / u.δ w.length z ≤ 2*x.density) :
    let A := integrateSlots (freeMeasure x.D) (maskedWeight u w c R o b z) R.freeSlots id
    0 ≤ A ∧ A ≤ 2*x.density := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  have hν : ν.real univ ≤ 1 := Heat.Spine.freeReal_mass x.D le_rfl
  have hδ' : 0 ≤ (u.δ w.length z)⁻¹ := inv_nonneg.mpr hδ.le
  have hNonneg (σ : Times) : 0 ≤ u.Weight w o z σ := by
    cases o with
    | none => exact hd
    | some q =>
      change 0 ≤ if σ q ∈ u.window w z then (u.δ w.length z)⁻¹ else 0
      split
      · exact hδ'
      · exact le_rfl
  have hMeas : Measurable (u.Weight w o z) := by
    cases o with
    | none => exact measurable_const
    | some q =>
      change Measurable (fun σ : Times =>
        if σ q ∈ u.window w z then (u.δ w.length z)⁻¹ else 0)
      exact Measurable.ite (measurableSet_Icc.preimage (measurable_pi_apply q))
        measurable_const measurable_const
  have hReg : Regular (u.Weight w o z) := by
    refine ⟨hMeas, ?_⟩
    refine ⟨x.density + (u.δ w.length z)⁻¹, add_nonneg hd hδ', ?_⟩
    intro σ
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg σ)]
    cases o with
    | none => exact le_add_of_nonneg_right hδ'
    | some q =>
      change (if σ q ∈ u.window w z then (u.δ w.length z)⁻¹ else 0) ≤ _
      split
      · exact le_add_of_nonneg_left hd
      · exact add_nonneg hd hδ'
  have hMask (σ : Times) : 0 ≤ maskedWeight u w c R o b z σ ∧
      maskedWeight u w c R o b z σ ≤ u.Weight w o z σ := by
    unfold maskedWeight
    split
    · exact ⟨hNonneg σ, le_rfl⟩
    · exact ⟨le_rfl, hNonneg σ⟩
  refine ⟨integrateSlots_nonneg ν _ _ (fun σ => (hMask σ).1) _,
    (integrateSlots_mono ν _ _ _ (fun σ => (hMask σ).1) hReg
      (fun σ => (hMask σ).2) _).trans ?_⟩
  cases o with
  | none =>
    change integrateSlots ν (fun _ => x.density) R.freeSlots id ≤ _
    rw [integrateSlots_constant]
    exact (mul_le_of_le_one_left hd (pow_le_one₀ measureReal_nonneg hν)).trans (by linarith)
  | some q =>
    let F := (u.window w z).indicator (fun _ => (u.δ w.length z)⁻¹)
    have hF : Integrable F ν := (integrable_const _).indicator measurableSet_Icc
    have hF₀ (r : Level) : 0 ≤ F r := Set.indicator_nonneg (fun _ _ => hδ') r
    have he : u.Weight w (some q) z = fun σ => F (σ q) := by
      funext σ
      change (if σ q ∈ u.window w z then (u.δ w.length z)⁻¹ else 0) = F (σ q)
      by_cases hm : σ q ∈ u.window w z <;> simp [F, hm]
    rw [he]
    refine (integrateSlots_pay_slot ν hν _ (freeSlots_unique c.valid.fresh hR) q
      (hAllowed q (by simp)) F hF₀ hF _).trans ?_
    have hEval : (∫ r, F r ∂ν) = ν.real (u.window w z) / u.δ w.length z := by
      change (∫ r, (u.window w z).indicator (fun _ => (u.δ w.length z)⁻¹) r ∂ν) = _
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, div_eq_mul_inv]
    rw [hEval]
    exact hMass

private theorem slots_factor_old (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (o : Option Level) (b : Bool)
    (hR : R ∈ c.rs) (z : Z) (hz : u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·)) :
    integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ * u.testOnly f w c R b z σ)
      R.freeSlots id = oldMoment u f w b z *
        integrateSlots (freeMeasure x.D) (maskedWeight u w c R o b z) R.freeSlots id := by
  have he (σ : Times) : u.Weight w o z σ * u.testOnly f w c R b z σ =
      oldMoment u f w b z * maskedWeight u w c R o b z σ := by
    by_cases hL : c.legal R (u.upper w b z) σ
    · simp only [ShortRun.testOnly, maskedWeight, hL, ite_true]
      have ho := Sites.forward 0 _ (panel_forward c hR hz hL)
      have hm := panel_old_marginal f.ht.1 c hR (u.upper w b z) σ ho
        (fun y => |u.centered f w z y|^(u.testExp w))
      change u.Weight w o z σ *
        jointExpect x.D f.ht.1 (c.tree R (u.upper w b z) σ)
          (fun y => |u.centered f w z y|^(u.testExp w)) = _
      rw [hm]
      exact mul_comm _ _
    · simp only [ShortRun.testOnly, maskedWeight, hL, ite_false, mul_zero]
  simp_rw [he]
  exact integrateSlots_factor _ _ (fun _ => oldMoment u f w b z) _ (fun _ _ _ _ => rfl) _

private theorem band_mass (D : Trial) (i : ℕ) :
    ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2*bandValue D.s i := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < bandValue D.s i := mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) _) D.floorRange.1
  have hband : MeasurableSet (cdfBand D i) :=
    (show (cdfBand D i).OrdConnected from ⟨Geometry.cdfBand_interval D i⟩).measurableSet
  have hq := parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq hband, Measure.restrict_apply (hq hband)]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) hv.le)
  rw [← sub_zero (2*bandValue D.s i), ← Real.volume_Ioo]
  apply measure_mono
  rintro r ⟨hBand, hFree⟩
  have hr := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + r ≤ cdf D (freeQuantile D r) at hr
  have hqBand : freeQuantile D r ∈ cdfBand D i := hBand
  have hu : cdf D (freeQuantile D r) < 2*bandValue D.s i := by
    rcases hqBand.2.2 with h | ⟨h, he⟩
    · exact h
    · rwa [he]
  exact ⟨hFree.1, by linarith only [hr, hu, D.floorRange.1]⟩

private theorem list_mass_le {χ : Measure Z} {t : Z → Level} (ht : Measurable t)
    (hχ : χ.map t ≤ x.η₀) : χ.real univ ≤ 2*x.v := by
  let _ := freeMeasure_finite_reserve x.D
  let ν := (freeMeasure x.D).restrict (cdfBand x.D x.i)
  have hη : x.η₀ ≤ ν := x.geometry.2.2.2.2.2.1.trans
    (Measure.restrict_mono (fun _ h => h.1.1) le_rfl)
  have h := ENNReal.toReal_mono (measure_ne_top ν univ) ((hχ.trans hη) univ)
  rw [Measure.map_apply ht MeasurableSet.univ, preimage_univ] at h
  exact h.trans (band_mass x.D x.i)

private theorem shell_pullback {χ : Measure Z} {p : Z → Level} (hp : Measurable p)
    (hDom : χ.map p ≤ x.η₀) {B : ℝ} (hShell : ShortBill x.η₀ (x.rMoment twigPower) B) :
    Integrable (fun z => x.rMoment twigPower (p z)) χ ∧
      (∫ z, x.rMoment twigPower (p z) ∂χ) ≤ B := by
  have hI := hShell.1.mono_measure hDom
  refine ⟨hI.comp_measurable hp, ?_⟩
  rw [← integral_map hp.aemeasurable hI.aestronglyMeasurable]
  apply (integral_mono_measure hDom (.of_forall (shell_moment_nonneg x)) hShell.1).trans
  simpa only [listAbs, abs_of_nonneg (shell_moment_nonneg x _)] using hShell.2

private theorem oldMoment_positive {a k : ℕ}
    (u : ShortRun x Z) [IsFiniteMeasure u.χ] (f : ShortFrame x) (w : Word) (b : Bool)
    (hw : w.length ≠ 0) (hM : AEStronglyMeasurable (oldMoment u f w b) u.χ)
    (hFourth : ∀ᵐ z ∂u.χ, jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
      (fun y => (u.centered f w z y)^4) ≤ Sides.price w.length a)
    (hMass : u.χ.real univ ≤ 2*x.v) (hk : 2*Sides.price w.length a ≤ Sides.price w.length k) :
    Integrable (oldMoment u f w b) u.χ ∧
      (∫ z, oldMoment u f w b z ∂u.χ) ≤ Sides.price w.length k*x.v*u.testSize w := by
  have habs (r : ℝ) : |r|^(4:ℝ) = r^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  have hB : ∀ᵐ z ∂u.χ, oldMoment u f w b z ≤ Sides.price w.length a := by
    filter_upwards [hFourth] with z hz
    simpa only [oldMoment, ShortRun.testExp, ite_eq_right hw, habs] using hz
  have hNonneg : ∀ᵐ z ∂u.χ, 0 ≤ oldMoment u f w b z :=
    Filter.Eventually.of_forall (oldMoment_nonneg u f w b)
  have hI : Integrable (fun _ : Z => Sides.price w.length a) u.χ := integrable_const _
  refine ⟨hI.mono_nonneg hM hNonneg hB, ?_⟩
  have h := integral_mono_of_nonneg hNonneg hI hB
  rw [integral_const, smul_eq_mul] at h
  calc
    _ ≤ u.χ.real univ * Sides.price w.length a := h
    _ ≤ (2 * x.v) * Sides.price w.length a :=
      mul_le_mul_of_nonneg_right hMass (Sides.price_pos _ _).le
    _ = (2 * Sides.price w.length a) * x.v := by ring
    _ ≤ _ := by
      simp only [ShortRun.testSize, ite_eq_right hw, mul_one]
      exact mul_le_mul_of_nonneg_right hk (Geometry.bandValue_pos x.D x.i).le

private theorem oldMoment_zero {a k : ℕ} (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : Word) (c : ShortPanel (u.len w) 2) (b : Bool)
    (hw : w.length = 0) (hMarks : u.Marks w)
    (hD : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hM : AEStronglyMeasurable (oldMoment u f w b) u.χ)
    (hTwig : ∀ᵐ z ∂u.χ, shortTwigTest x.D (u.past w z) (u.centered f w z) w.length a x.W u.S u.Θ)
    (hShell : u.Shell w a) (hk : 4*twigConstant a*(a:ℝ) ≤ Sides.price w.length k) :
    Integrable (oldMoment u f w b) u.χ ∧
      (∫ z, oldMoment u f w b z ∂u.χ) ≤ Sides.price w.length k*x.v*u.testSize w := by
  let _ : IsFiniteMeasure u.ζ := hu.finite
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hv : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hH : 0 < x.H := by change 0 < rankWidth x.r x.A; unfold rankWidth; positivity
  have hW : 0 < x.W := by change 0 < UpperFlank.width x.r x.A; unfold UpperFlank.width; positivity
  have hS : 0 < u.S := by
    unfold ShortRun.S
    split
    · exact mul_pos hH hW
    · split <;> assumption
  have hΘ : 0 ≤ u.Θ := by unfold ShortRun.Θ; split <;> positivity
  have hrad : 0 ≤ x.radiusV := by unfold ShortCase.radiusV; positivity
  obtain ⟨_, hCaps⟩ := hu.caps
  let B := (a:ℝ)*x.v*x.radiusV^twigPower*x.A^(1/5:ℝ)
  let K := (2*twigConstant a)*(u.Θ/u.S)^twigPower
  let H (j : Fin (u.len w)) (z : Z) := x.rMoment twigPower (u.past w z j)
  have hK : 0 ≤ K := by unfold K twigConstant; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hEach (j : Fin (u.len w)) :
      Integrable (H j) u.χ ∧ (∫ z, H j z ∂u.χ) ≤ B := by
    have hj := rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom
      (hMarks.1 j)
    exact shell_pullback (hMarks.2.2.1 j) (hj.trans hCaps.sub) hShell.1
  have hSum : Integrable (fun z => ∑ j, H j z) u.χ :=
    integrable_finsetSum _ (fun j _ => (hEach j).1)
  have hBound : ∀ᵐ z ∂u.χ, oldMoment u f w b z ≤ K * ∑ j, H j z := by
    filter_upwards [hD, hTwig] with z hz hG
    let t := u.upper w b z
    have hFwd : (jointTree t).forward 0 := Sites.forward 0 _ (joint_ordered_weak hz)
    have hLabels : (jointTree t).labels = (emptyNames (JointName (u.len w))).val := by
      rw [← panel_base_retime c t id, retime_labels]
      exact c.valid.names
    have hTest : shortTwigTest x.D t.1 (u.centered f w z) 0 a x.W u.S u.Θ := by
      change shortTwigTest x.D (u.past w z) (u.centered f w z) 0 a x.W u.S u.Θ
      simpa only [hw] using hG
    simpa only [oldMoment, ShortRun.testExp, ite_eq_left hw, twigPower, K, H, t, ShortRun.upper] using
      twig_old_bound x f.ht.1 t hFwd hLabels (u.centered f w z) hS hΘ hTest
  have hNonneg : ∀ᵐ z ∂u.χ, 0 ≤ oldMoment u f w b z :=
    Filter.Eventually.of_forall (oldMoment_nonneg u f w b)
  have hI := hSum.const_mul K
  refine ⟨hI.mono_nonneg hM hNonneg hBound, ?_⟩
  have h := integral_mono_of_nonneg hNonneg hI hBound
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hEach j).1)] at h
  have hLen : u.len w ≤ 2 := by
    unfold ShortRun.len ShortRun.seed
    rw [hw, zero_add]
    split <;> omega
  have hSumB : (∑ j : Fin (u.len w), ∫ z, H j z ∂u.χ) ≤ 2*B := by
    calc
      _ ≤ ∑ _j : Fin (u.len w), B := Finset.sum_le_sum fun j _ => (hEach j).2
      _ = (u.len w:ℝ)*B := by simp
      _ ≤ 2*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hB
  have hSize : u.testSize w = (u.Θ/u.S*x.radiusV)^twigPower*x.A^(1/5:ℝ) := by
    simp only [ShortRun.testSize, ite_eq_left hw, ShortRun.testExp, twigPower]
  have hSize₀ : 0 ≤ u.testSize w := by rw [hSize]; positivity
  calc
    _ ≤ K * ∑ j, ∫ z, H j z ∂u.χ := h
    _ ≤ K * (2*B) := mul_le_mul_of_nonneg_left hSumB hK
    _ = (4*twigConstant a*(a:ℝ))*x.v*u.testSize w := by
      rw [hSize, Real.mul_rpow (div_nonneg hΘ hS.le) hrad]
      dsimp [K, B]
      ring
    _ ≤ Sides.price w.length k*x.v*u.testSize w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hv.le) hSize₀

private theorem measurable_slots_at_id (ν : Measure Level) [IsFiniteMeasure ν]
    (l : List Level) (F : Z × Times → ℝ) (hF : Measurable F) :
    Measurable (fun z => integrateSlots ν (fun σ => F (z,σ)) l id) :=
  (measurable_integrateSlots_family ν l F hF).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))

private theorem pay_from_moment {k : ℕ} (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (o : Option Level) (b : Bool)
    (hR : R ∈ c.rs) (hAllowed : u.allowed w R o)
    (ht : Measurable (u.upper w b)) (hStage : u.Stage w)
    (hD : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hBoth : u.BothMass w) (hδ : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z)
    (hMom : Integrable (oldMoment u f w b) u.χ ∧
      (∫ z, oldMoment u f w b z ∂u.χ) ≤ Sides.price w.length k*x.v*u.testSize w) :
    u.payAt w R o (u.testOnly f w c R b) (u.rateBase w k*x.v*u.testSize w) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  let P (z : Z) := integrateSlots ν (fun σ => u.Weight w o z σ * u.testOnly f w c R b z σ)
    R.freeSlots id
  let J (z : Z) := integrateSlots ν (maskedWeight u w c R o b z) R.freeSlots id
  have hd : 0 ≤ x.density := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans x.one) _)
    (Real.sqrt_nonneg _)
  have hW := weight_measurable u w o hStage f.hc
  have hJ : Measurable J := measurable_slots_at_id ν R.freeSlots
    (fun p => maskedWeight u w c R o b p.1 p.2) (mask_measurable u w c R o b ht hW)
  have he : (fun z => oldMoment u f w b z * J z) =ᵐ[u.χ] P :=
    hD.mono (fun z hz => (slots_factor_old u f w c R o b hR z hz).symm)
  have hBounds : ∀ᵐ z ∂u.χ, 0 ≤ P z ∧ P z ≤ (2*x.density)*oldMoment u f w b z := by
    filter_upwards [he, hδ, hBoth.2.1] with z hz hGap hMass
    obtain ⟨hJ₀, hJB⟩ := mask_bound u w c R o b hR hAllowed hd z hGap hMass
    rw [← hz]
    exact ⟨mul_nonneg (oldMoment_nonneg u f w b z) hJ₀,
      (mul_le_mul_of_nonneg_left hJB (oldMoment_nonneg u f w b z)).trans_eq (mul_comm _ _)⟩
  have hInt := hMom.1.const_mul (2*x.density)
  have hNonneg := hBounds.mono (fun _ h => h.1)
  have hIntP : Integrable P u.χ :=
    hInt.mono_nonneg ((hMom.1.aestronglyMeasurable.mul hJ.aestronglyMeasurable).congr he)
      hNonneg (hBounds.mono fun _ h => h.2)
  have hDepth : 2 ≤ u.depthLoss w := by
    have hJLog : 0 ≤ Real.log ((u.j:ℝ)+1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) u.j])
    unfold ShortRun.depthLoss
    linarith only [Real.log_nonneg x.one, hJLog, Nat.cast_nonneg (α := ℝ) w.length]
  let C := Sides.price w.length k*x.v*u.testSize w
  have hC : 0 ≤ C := (integral_nonneg (oldMoment_nonneg u f w b)).trans hMom.2
  change u.Cost P (u.rateBase w k*x.v*u.testSize w)
  refine ⟨hIntP, ?_⟩
  calc
    listAbs u.χ P = ∫ z, P z ∂u.χ := integral_congr_ae (hNonneg.mono fun _ h => abs_of_nonneg h)
    _ ≤ ∫ z, (2*x.density)*oldMoment u f w b z ∂u.χ :=
      integral_mono_of_nonneg hNonneg hInt (hBounds.mono fun _ h => h.2)
    _ = (2*x.density)*(∫ z, oldMoment u f w b z ∂u.χ) := integral_const_mul _ _
    _ ≤ (2*x.density)*C := mul_le_mul_of_nonneg_left hMom.2 (mul_nonneg (by norm_num) hd)
    _ = 2*(x.density*C) := by ring
    _ ≤ u.depthLoss w*(x.density*C) := mul_le_mul_of_nonneg_right hDepth (mul_nonneg hd hC)
    _ = u.rateBase w k*x.v*u.testSize w := by unfold ShortRun.rateBase C; ring

private theorem test_norm {a k : ℕ} (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (hLocal : u.Local f w a) (hBoth : u.BothMass w) (hShell : u.Shell w a)
    (hk : 2*Sides.price w.length a ≤ Sides.price w.length k)
    (hk₀ : 4*twigConstant a*(a:ℝ) ≤ Sides.price w.length k) :
    u.TestNorm f w k := by
  obtain ⟨hMarks, hStage, _, hG, hTwig, hFourth⟩ := hLocal
  obtain ⟨_, hCaps⟩ := hu.caps
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hδ : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z :=
    hStage.2.2.mono (fun _ hz => (upperShift_pos hr hA w.length).trans_le hz.1)
  intro c R hR o hAllowed b
  have ht : Measurable (u.upper w b) :=
    (measurable_pi_iff.mpr hMarks.2.2.1).prodMk (hStage.1 b).1
  have hD : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hStage.2.2.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  have hM := oldMoment_measurable u f w c b ht hD hG
  apply pay_from_moment u f w c R o b hR.1 hAllowed ht hStage hD hBoth hδ
  by_cases hw : w.length = 0
  · exact oldMoment_zero u hu f w c b hw hMarks hD hM hTwig hShell hk₀
  · exact oldMoment_positive u f w b hw hM ((hFourth b).mono fun _ hz => hz.1)
      (list_mass_le (hStage.1 b).1 ((hStage.1 b).2.trans hCaps.sub)) hk

end Runs

public theorem ShortTestNorm : SKSharp.ShortTestNormStatement := by
  unfold ShortTestNormStatement ShortThen
  intro Z _ s a
  obtain ⟨K,hK⟩ := exists_nat_ge (4*twigConstant a*(a:ℝ))
  filter_upwards [eventually_ge_atTop (a+1), eventually_ge_atTop K] with k hk hKk
  refine Filter.Eventually.of_forall ?_
  intro n x _ u hu f w _ hData
  have hPrice : 2*Sides.price w.length a ≤ Sides.price w.length k := by
    refine ((Sides.Small.two w.length).mul (Sides.Small.paid w.length a)).2.trans ?_
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hZero : 4*twigConstant a*(a:ℝ) ≤ Sides.price w.length k :=
    hK.trans (Sides.Small.of_nat (d := w.length)
      (hKk.trans (Nat.le_mul_of_pos_right k (Nat.succ_pos _)))).2
  exact test_norm u hu f w hData.1 hData.2.1 hData.2.2 hPrice hZero

end
end SKSharp.Short.Proofs
