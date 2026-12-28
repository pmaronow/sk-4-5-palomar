module
public import SX.Short.Statements.ShiftWindows
import KSitesPlacementPrice
import HeatTwoCoefficient
import PlacementMultiplicity
import HeatCubicAssignment
import PlacementDomain
import HeatCombPanel
import SitesPrices
import KPlacementRectangleWeight

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity
open SKSharp.Moving (clampLevel clampLevel_mem clampLevel_eq)
open scoped Classical

noncomputable section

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

private theorem panel_fork {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ i, c.v i = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, jointPast_levels, List.mem_ofFn]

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

private theorem fold_update_comm {h : ℕ} (v : Fin h → Level) (tt : JointTimes h)
    (L : List (Fin h)) (σ : Times) (t q : Level) (hv : ∀ i ∈ L, v i ≠ t) :
    L.foldl (fun τ i => Function.update τ (v i) (tt.1 i)) (Function.update σ t q) =
      Function.update (L.foldl (fun τ i => Function.update τ (v i) (tt.1 i)) σ) t q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [Function.update_comm (hv i List.mem_cons_self).symm]
    exact ih _ (fun j hj => hv j (List.mem_cons_of_mem _ hj))

private theorem clock_update {h a : ℕ} (c : ShortPanel h a) (tt : JointTimes h) (σ : Times)
    (t q : Level) (hv : ∀ i, c.v i ≠ t) (hp : t ≠ c.p) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    c.clock tt (Function.update σ t q) = Function.update (c.clock tt σ) t q := by
  unfold ShortPanel.clock
  simp only
  rw [fold_update_comm c.v tt _ σ t q (fun i _ => hv i), Function.update_comm hp,
    Function.update_comm h0, Function.update_comm h1]

private theorem change_mul {L : StieltjesFunction Level} {B C : ℝ}
    {f g : Level → ℝ} (hf : Moving.Change L B f) (hg : Moving.Change L C g) :
    Moving.Change L (2 * B * C) (fun x => f x * g x) := by
  have hB := hf.pos
  have hC := hg.pos
  refine ⟨by positivity, fun x => ?_, fun x y hxy => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hf.size x) (hg.size x) (abs_nonneg _) hB).trans
      (by nlinarith [mul_nonneg hB hC])
  · rw [show f y * g y - f x * g x = f y * (g y - g x) + (f y - f x) * g x by ring]
    calc
      |f y * (g y - g x) + (f y - f x) * g x|
          ≤ |f y * (g y - g x)| + |(f y - f x) * g x| := abs_add_le _ _
      _ = |f y| * |g y - g x| + |f y - f x| * |g x| := by rw [abs_mul, abs_mul]
      _ ≤ B * (C * (L y - L x)) + (B * (L y - L x)) * C := by
        have hL : 0 ≤ L y - L x := sub_nonneg.mpr (L.mono hxy)
        exact add_le_add
          (mul_le_mul (hf.size y) (hg.inc x y hxy) (abs_nonneg _) hB)
          (mul_le_mul (hf.inc x y hxy) (hg.size x) (abs_nonneg _) (mul_nonneg hB hL))
      _ = 2 * B * C * (L y - L x) := by ring

private theorem change_mono {L : StieltjesFunction Level} {B C : ℝ} {f : Level → ℝ}
    (hf : Moving.Change L B f) (hBC : B ≤ C) : Moving.Change L C f :=
  ⟨hf.pos.trans hBC, fun x => (hf.size x).trans hBC, fun x y hxy =>
    (hf.inc x y hxy).trans (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr (L.mono hxy)))⟩

private theorem slopeCap_mono_beta {b c : ℝ} (h : b^2 ≤ c^2) (n m : ℕ) :
    Scalar.scalarMovingSlopeCap b n m ≤ Scalar.scalarMovingSlopeCap c n m := by
  unfold Scalar.scalarMovingSlopeCap Scalar.scalarTreeSlopeCap
  have he : Real.exp (b^2) ≤ Real.exp (c^2) := Real.exp_le_exp.mpr h
  gcongr

private theorem coefficientCap_le {N : ℕ} (d : Draw) (hd : d.degree ≤ N) :
    0 ≤ d.coefficientCap ∧ d.coefficientCap ≤ 3*(N:ℝ)+3 := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  cases d with
  | stay => simp only [Draw.coefficientCap]; constructor <;> linarith
  | birth u a b => simp only [Draw.coefficientCap]; constructor <;> linarith
  | join p k =>
    simp only [Draw.coefficientCap]
    have hk : (k:ℝ) ≤ N := by exact_mod_cast hd
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have ha : |(1:ℝ)-k| ≤ 1+k := by rw [abs_le]; constructor <;> linarith
    exact ⟨le_max_of_le_left zero_le_one, max_le (by linarith) (by linarith)⟩

private theorem caps_prod_le {L : List Draw} {M : ℝ}
    (h : ∀ d ∈ L, 0 ≤ d.coefficientCap ∧ d.coefficientCap ≤ M) (hM : 0 ≤ M) :
    0 ≤ (L.map Draw.coefficientCap).prod ∧ (L.map Draw.coefficientCap).prod ≤ M ^ L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    obtain ⟨h0, h1⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨d0, d1⟩ := h d List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact ⟨mul_nonneg d0 h0, mul_le_mul d1 h1 h0 hM⟩

private def drawCap (h : ℕ) : ℝ := (4:ℝ)^4 * (3*((3*h+11:ℕ):ℝ)+3)^4

private def scalarCap (β : ℝ) (h : ℕ) : ℝ :=
  max (cumulantBound (Finset.range 2))
    (cumulantMoveCap 2 * (Scalar.scalarMovingSlopeCap β (3*h+11) (3*h+11) * 3))

private def lineCap (β : ℝ) (h : ℕ) : ℝ := 2 * drawCap h * scalarCap β h

set_option maxHeartbeats 1000000 in
private theorem line_change {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (c : ShortPanel h 2) (R : ShortRoute h) (hR : R ∈ c.rs) (tt : JointTimes h)
    (htt : tt ∈ jointDomain x.D h (· ≤ ·)) (σ : Times) (t : Level) (ht : t ∈ R.freeSlots)
    (l r : Level) (hlr : l < r)
    (hleg : ∀ q ∈ Ioo l r, c.legal R tt (Function.update σ t q)) :
    ∃ g, Moving.Change (ShortRun.upperClock f) (lineCap s.β h) g ∧
      ∀ q ∈ Ioo l r, g q = c.coeff f R tt (Function.update σ t q) := by
  have H := c.valid
  have hdis := freeSlots_disjoint H.fresh hR ht
  have h0 : t ≠ 0 := fun e => hdis (Finset.mem_insert.mpr (Or.inl e))
  have hfk : t ∉ (jointTree (c.v,c.p)).forkNodes := fun e => hdis (Finset.mem_insert_of_mem e)
  have hv : ∀ i, c.v i ≠ t := fun i e => hfk ((panel_fork c t).mpr (Or.inl ⟨i, e⟩))
  have hp : t ≠ c.p := fun e => hfk ((panel_fork c t).mpr (Or.inr e))
  have h1 : t ≠ 1 := fun e => H.route_top hR (e ▸ ht)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = c.clock tt σ := ⟨_, rfl⟩
  have hcl : ∀ q, c.clock tt (Function.update σ t q) = Function.update τ t q :=
    fun q => hτ ▸ clock_update c tt σ t q hv hp h0 h1
  let hφ := CompactRow.trialVarianceClock_properties x.D f.hc
  let mass := x.geometry.2.2.1
  let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)

  have hD := (draws_coeff_rectangle x.D hφ.1 hφ.2.1 mass τ t 0 l r (τ 0) (τ 0) R.draws).slice 0
  have hfix : ∀ X : Level, Function.update (Function.update τ t X) 0 (clampLevel (τ 0) (τ 0) 0) =
      Function.update τ t X := by
    intro X
    have hm := clampLevel_mem (le_refl (τ 0)) 0
    rw [show clampLevel (τ 0) (τ 0) 0 = τ 0 from le_antisymm hm.2 hm.1,
      Function.update_eq_self_iff, Function.update_of_ne h0.symm]
  have hD' : Moving.Change (ShortRun.upperClock f)
      ((4:ℝ)^R.draws.length*(R.draws.map Draw.coefficientCap).prod)
      (fun q => R.multiplier w (Function.update τ t (clampLevel l r q))) := by
    have e : (fun q => R.multiplier w (Function.update τ t (clampLevel l r q))) =
        fun X => (R.draws.map (fun P => P.coeff w (Function.update (Function.update τ t
          (clampLevel l r X)) 0 (clampLevel (τ 0) (τ 0) 0)))).prod := by
      funext X
      rw [hfix]
      rfl
    rw [e]
    exact hD

  have hT : ((jointTree (c.v,c.p)).windowForks univ).Nodup := by
    unfold jointTree
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact H.unique
  have hU : R.tree.windowForks {t} = t ::ₘ 0 :=
    unique_slot (route_unique_clocks H.fresh hR hT) ((route_has_slot hR t).mpr (Or.inl ht))
  have hL : R.tree.labels = (active (Finset.range 2)).val := H.route_labels hR
  have hclosed : IsClosed {q : Level |
      Deletion.Ordered 0 (R.tree.retimeClocks (Function.update τ t q))} := by
    have hc : Continuous (fun q : Level => Function.update τ t q) := by
      apply continuous_pi
      intro v'
      by_cases hv' : v' = t
      · subst v'
        simp only [Function.update_self]
        exact continuous_id
      · simp only [Function.update_of_ne hv', continuous_const]
    exact closed_ordered R.tree _ (fun _ => 0) hc continuous_const
  have hOrd : ∀ q ∈ Icc l r,
      Deletion.Ordered 0 (R.tree.retimeClocks (Function.update τ t q)) := by
    intro q hq
    rw [← closure_Ioo hlr.ne] at hq
    refine closure_minimal (fun q' hq' => ?_) hclosed hq
    have hq'' := panel_forward c hR htt (hleg q' hq')
    unfold ShortPanel.tree at hq''
    rw [hcl] at hq''
    exact hq''
  have hS := scalarFactor_trialSymbolicSlot_change x.D f.hm f.ht f.hc mass
    ((none,false) : JointName h) (none,true) (by simp) (Finset.range 2) R.tree τ t hU hL l r
    hlr.le hOrd
  refine ⟨fun q => R.multiplier w (Function.update τ t (clampLevel l r q)) *
      scalarFactor f.Q x.D.profile.val (pair ((none,false) : JointName h) (none,true))
        (Finset.range 2) (R.tree.retimeClocks (Function.update τ t (clampLevel l r q))),
      change_mono (change_mul hD' hS) ?_, ?_⟩
  ·
    obtain ⟨hsz, hlen0, hdeg⟩ := route_size hR
    have htags : c.tags.length = 4 := by
      have e := congrArg List.length H.tags_eq
      rw [List.length_map] at e
      rw [e, tags_len (fun i => rfl)]
      simp
    have hTs : (jointTree (c.v,c.p)).size = 3*h+3 := by
      unfold jointTree
      rw [comb_size]
      simp [jointPast]
    rw [hTs, htags] at hsz hdeg
    have hsz' : R.tree.size ≤ 3*h+11 := by omega
    have hdeg' : ∀ d ∈ R.draws, d.degree ≤ 3*h+11 := fun d hd => by
      have := hdeg d hd
      omega
    have hlen : R.draws.length = 4 := hlen0.trans htags
    have hcaps := caps_prod_le (L := R.draws) (M := 3*((3*h+11:ℕ):ℝ)+3)
      (fun d hd => coefficientCap_le d (hdeg' d hd)) (by positivity)
    rw [hlen] at hcaps
    have hBd : (4:ℝ)^R.draws.length*(R.draws.map Draw.coefficientCap).prod ≤ drawCap h := by
      unfold drawCap
      rw [hlen]
      exact mul_le_mul_of_nonneg_left hcaps.2 (by positivity)
    have hrate := scalarRate_le (CompactRow.ofTrial x.D f.hm f.ht f.hc)
    have hβ : (CompactRow.ofTrial x.D f.hm f.ht f.hc).beta = s.β := x.time.2.1
    have hsq : (Real.sqrt (CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate)^2 ≤ s.β^2 := by
      rw [Real.sq_sqrt (CompactRow.scalarRate_pos _).le, ← hβ]
      exact hrate
    have hSM := (Scalar.scalarMovingSlopeCap_mono
      (Real.sqrt (CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate) hsz' hsz').trans
      (slopeCap_mono_beta hsq _ _)
    have hBs : max (cumulantBound (Finset.range 2)) (cumulantMoveCap (Finset.range 2).card *
        (Scalar.scalarMovingSlopeCap (Real.sqrt (CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate)
          R.tree.size R.tree.size * 3)) ≤ scalarCap s.β h := by
      unfold scalarCap
      rw [Finset.card_range]
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSM (by norm_num)) (cumulantMoveCap_nonneg 2))
    unfold lineCap
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hBs ?_ ?_
    · exact hBd
    · exact hS.pos
    · unfold drawCap; positivity
  · intro q hq
    have hcq : clampLevel l r q = q := clampLevel_eq ⟨hq.1.le, hq.2.le⟩
    have hA : R.allowed (Function.update τ t q) := by
      have hq' := hleg q hq
      unfold ShortPanel.legal at hq'
      rw [hcl] at hq'
      exact hq'
    simp only [hcq]
    unfold ShortPanel.coeff ShortPanel.tree
    rw [hcl, Route.factor_eq]
    simp only [hA, ↓reduceIte]
    rfl

private theorem nat_succ_le_two_pow (N : ℕ) : (N:ℝ) + 1 ≤ (2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    push_cast
    rw [pow_succ]
    have : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
    linarith

private theorem lineCap_le (β : ℝ) (h : ℕ) :
    lineCap β h ≤ (2*(256*81)*(cumulantBound (Finset.range 2) +
        3*cumulantMoveCap 2*(β^2*Real.exp (β^2)^2))) * (256*Real.exp (β^2)^2)^(3*h+11) := by
  unfold lineCap drawCap scalarCap Scalar.scalarMovingSlopeCap Scalar.scalarTreeSlopeCap
  generalize 3*h+11 = N
  have hG : 1 ≤ Real.exp (β^2) := Real.one_le_exp (sq_nonneg β)
  generalize Real.exp (β^2) = G at hG ⊢
  have hP := nat_succ_le_two_pow N
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hC0 : 0 ≤ cumulantBound (Finset.range 2) := by unfold cumulantBound; positivity
  have hC1 := cumulantMoveCap_nonneg 2
  generalize cumulantBound (Finset.range 2) = C0 at hC0 ⊢
  generalize cumulantMoveCap 2 = C1 at hC1 ⊢
  generalize hPdef : (2:ℝ)^N = P at hP
  have hP1 : 1 ≤ P := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hGN : 1 ≤ G^N := one_le_pow₀ hG
  have hG2N : 1 ≤ (G^2)^N := one_le_pow₀ (by nlinarith)
  have hb : 0 ≤ β^2 := sq_nonneg β
  have hX : 1 ≤ P^4*(G^2)^N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hG2N
  have hd : (4:ℝ)^4*(3*(N:ℝ)+3)^4 ≤ 256*81*P^4 := by
    have : 3*(N:ℝ)+3 ≤ 3*P := by linarith
    calc (4:ℝ)^4*(3*(N:ℝ)+3)^4 ≤ (4:ℝ)^4*(3*P)^4 := by gcongr
      _ = 256*81*P^4 := by ring
  have hsm : β^2/2*((N:ℝ)^2*((N:ℝ)*G^N*G)^2) ≤ β^2*G^2*(P^4*(G^2)^N) := by
    have hNP : (N:ℝ) ≤ P := by linarith
    calc β^2/2*((N:ℝ)^2*((N:ℝ)*G^N*G)^2) ≤ β^2*(P^2*(P*G^N*G)^2) := by
          gcongr
          linarith
      _ = β^2*G^2*(P^4*(G^2)^N) := by rw [← pow_mul, mul_comm 2 N, pow_mul]; ring
  have hs : max C0 (C1*(β^2/2*((N:ℝ)^2*((N:ℝ)*G^N*G)^2)*3)) ≤
      (C0 + 3*C1*(β^2*G^2))*(P^4*(G^2)^N) := by
    apply max_le
    · have hY0 : 0 ≤ 3*C1*(β^2*G^2) := by positivity
      calc C0 ≤ C0*(P^4*(G^2)^N) := le_mul_of_one_le_right hC0 hX
        _ ≤ (C0 + 3*C1*(β^2*G^2))*(P^4*(G^2)^N) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have h3 := mul_le_mul_of_nonneg_left hsm hC1
      have hY : 0 ≤ β^2*G^2 := mul_nonneg hb (sq_nonneg G)
      nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hX), mul_nonneg hC1 hY]
  have hpow : (256*G^2)^N = P^4*(P^4*(G^2)^N) := by
    rw [mul_pow, ← hPdef, ← mul_assoc, ← pow_add, ← pow_mul, show (256:ℝ) = 2^8 by norm_num,
      ← pow_mul]
    ring_nf
  rw [hpow]
  have hs0 : 0 ≤ max C0 (C1*(β^2/2*((N:ℝ)^2*((N:ℝ)*G^N*G)^2)*3)) := le_max_of_le_left hC0
  calc 2*((4:ℝ)^4*(3*(N:ℝ)+3)^4)*max C0 (C1*(β^2/2*((N:ℝ)^2*((N:ℝ)*G^N*G)^2)*3))
      ≤ 2*(256*81*P^4)*((C0 + 3*C1*(β^2*G^2))*(P^4*(G^2)^N)) := by gcongr
    _ = _ := by ring

private theorem lineCap_growth (β : ℝ) : ∃ J : ℕ, ∀ m h : ℕ, h ≤ m + 2 →
    lineCap β h ≤ (2:ℝ)^(J*(m+1)) := by
  set A := 2*(256*81)*(cumulantBound (Finset.range 2) +
    3*cumulantMoveCap 2*(β^2*Real.exp (β^2)^2)) with hAdef
  set B := 256*Real.exp (β^2)^2 with hBdef
  have hA0 : 0 ≤ A := by
    have hC0 : 0 ≤ cumulantBound (Finset.range 2) := by unfold cumulantBound; positivity
    have hC1 := cumulantMoveCap_nonneg 2
    positivity
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max A B) (by norm_num : (1:ℝ) < 2)
  refine ⟨18*J, fun m h hh => (lineCap_le β h).trans ?_⟩
  have hA : A ≤ 2^J := (le_max_left _ _).trans hJ.le
  have hB : B ≤ 2^J := (le_max_right _ _).trans hJ.le
  calc A * B^(3*h+11) ≤ 2^J * (2^J)^(3*h+11) :=
        mul_le_mul hA (pow_le_pow_left₀ hB0 hB _) (by positivity) (by positivity)
    _ = (2:ℝ)^(J*(3*h+11+1)) := by rw [← pow_succ', ← pow_mul]
    _ ≤ (2:ℝ)^(18*J*(m+1)) := by
        apply pow_le_pow_right₀ (by norm_num)
        have : 3*h+11+1 ≤ 18*(m+1) := by omega
        calc J*(3*h+11+1) ≤ J*(18*(m+1)) := Nat.mul_le_mul_left J this
          _ = 18*J*(m+1) := by ring

end

public theorem ShortShiftLineCoeff : SKSharp.ShortShiftLineCoeffStatement := by
  intro _hN Z _ s a
  obtain ⟨J, hJ⟩ := lineCap_growth s.β
  refine Filter.eventually_atTop.2 ⟨J, fun k hk => Filter.Eventually.of_forall
    (fun n x _hA u _hu f w _hw hloc => ?_)⟩
  intro d R hreg
  obtain ⟨_, _, hae⟩ := hloc.2.1
  filter_upwards [hae] with z hz σ t ht l r hlr hopen
  have htt : u.upper w true z ∈ jointDomain x.D (u.len w) (· ≤ ·) := hz.2.2.2.2.2.2.2 true
  obtain ⟨g, hg, hgq⟩ := line_change f d.c R hreg.1.1 (u.upper w true z) htt σ t ht l r hlr
    (fun q hq => (hopen q hq).2 true)
  refine ⟨g, change_mono hg ?_, hgq⟩
  have hlen : u.len w ≤ w.length + 2 := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  refine (hJ w.length (u.len w) hlen).trans ?_
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul hk (Nat.le_self_pow two_ne_zero _))

end SKSharp.Short.Proofs
