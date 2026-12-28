module
public import SX.Short.Statements.Weights
public import KNamedScalarCumulantMove
public import HeatCubicMultiplier
public import HeatCubicWeightGlue
public import PlacementWeight
public import PlacementOrder
public import PlacementMultiplicity
public import PlacementWindow
public import HeatCombPanel
public import HeatTrialExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.CompactShape

mutual
  private theorem wstep {X : Type} (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioc] at hA
        exact ⟨hA.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, wforest σ x u p cs hd hT.2 hA⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioo] at hA
        exact ⟨hA.1.le, ⟨hA.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem wforest {X : Type} (σ : Times) (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact ⟨wstep σ x u a T hd hT.1 hA, hT.2⟩
      · exact ⟨hT.1, wforest σ x u a cs hd hT.2 hA⟩
  termination_by structural cs
end

private theorem wroute {X : Type} {a : ClockLevel} {l : List (X × ClockLevel)} {T : CompactTree X}
    {R : Route X} (σ : Times) (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    have hA' : ∀ d ∈ r.draws, d.Allows σ := fun d hd => hA d (List.mem_cons_of_mem _ hd)
    have h0 : s.draw.Allows σ := hA s.draw List.mem_cons_self
    exact ih (R := r) hr (wstep σ x u a T hs hT h0) hA'

private theorem comb_weak {X : Type} (x y : X) (p : ClockLevel) (σ : Times) :
    ∀ (b : Observations X) (a : ClockLevel),
      List.Pairwise (· ≤ ·) (a :: (b.map (fun z => σ z.1) ++ [σ p])) →
      Deletion.Ordered a ((combTree x y p b).retimeClocks σ)
  | [], a, h => by
    simp only [List.map_nil, List.nil_append, List.pairwise_cons, List.mem_singleton,
      forall_eq] at h
    exact ⟨h.1, trivial, trivial, trivial⟩
  | z :: b, a, h => by
    obtain ⟨q, c, d⟩ := z
    rw [comb_cons]
    simp only [List.map_cons, List.cons_append, List.pairwise_cons] at h
    refine ⟨h.1 _ List.mem_cons_self, trivial, trivial,
      comb_weak x y p σ b (σ q) ?_, trivial⟩
    exact List.pairwise_cons.mpr ⟨h.2.1, h.2.2⟩

private theorem foldl_eval {h : ℕ} (v : Fin h → ClockLevel) (hv : Function.Injective v)
    (t : Fin h → ClockLevel) (j : Fin h) :
    ∀ (l : List (Fin h)) (σ : Times),
      (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) (v j) =
        if j ∈ l then t j else σ (v j)
  | [], σ => by simp
  | i :: l, σ => by
    rw [List.foldl_cons, foldl_eval v hv t j l]
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hi : j = i
      · subst hi; simp [hj]
      · have hne : v j ≠ v i := fun e => hi (hv e)
        simp [hj, hi, Function.update_of_ne hne]

private theorem panel_v_inj {h a : ℕ} (c : ShortPanel h a) : StrictMono c.v := by
  have h1 := (List.pairwise_append.mp c.ordered).1
  intro i j hij
  exact List.pairwise_ofFn.mp h1 hij

private theorem panel_mem {h a : ℕ} (c : ShortPanel h a) {q : Level}
    (hq : q ∈ List.ofFn c.v ++ [c.p]) : q ≠ 0 ∧ q ≠ 1 := by
  have := c.interior q hq
  exact ⟨fun e => by rw [e] at this; exact lt_irrefl _ this.1,
    fun e => by rw [e] at this; exact lt_irrefl _ this.2⟩

private theorem panel_p {h a : ℕ} (c : ShortPanel h a) : c.p ≠ 0 ∧ c.p ≠ 1 :=
  panel_mem c (List.mem_append_right _ (List.mem_singleton_self _))

private theorem panel_vp {h a : ℕ} (c : ShortPanel h a) (i : Fin h) :
    c.v i ≠ 0 ∧ c.v i ≠ 1 ∧ c.v i ≠ c.p := by
  refine ⟨(panel_mem c (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).1,
    (panel_mem c (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).2, ?_⟩
  have h2 := (List.pairwise_append.mp c.ordered).2.2
  exact (h2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_singleton_self _)).ne

private theorem clock_move {h a : ℕ} (c : ShortPanel h a) (τ : Fin h → Level) (q q' : Level)
    (σ : Times) : c.clock (τ, q') σ = Function.update (c.clock (τ, q) σ) c.p q' := by
  obtain ⟨h0, h1⟩ := panel_p c
  funext r
  simp only [ShortPanel.clock, Function.update_apply]
  by_cases r1 : r = 1
  · subst r1; simp [Ne.symm h1]
  by_cases r0 : r = 0
  · subst r0; simp [Ne.symm h0]
  by_cases rp : r = c.p <;> simp [r1, r0, rp, h0, h1]

private theorem clock_p {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  obtain ⟨h0, h1⟩ := panel_p c
  simp [ShortPanel.clock, h0, h1]

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  simp [ShortPanel.clock]

private theorem clock_v {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) (i : Fin h) :
    c.clock t σ (c.v i) = t.1 i := by
  obtain ⟨h0, h1, hp⟩ := panel_vp c i
  simp only [ShortPanel.clock, Function.update_apply, h0, h1, hp, ite_false]
  rw [foldl_eval c.v (panel_v_inj c).injective t.1 i]
  simp

private theorem base_ordered {h a : ℕ} (c : ShortPanel h a) (τ : Fin h → Level) (q : Level)
    (σ : Times) (hτ : List.Pairwise (· ≤ ·) (List.ofFn τ)) (hq : ∀ i, τ i ≤ q) :
    Deletion.Ordered (c.clock (τ, q) σ 0)
      ((jointTree (c.v, c.p)).retimeClocks (c.clock (τ, q) σ)) := by
  apply comb_weak
  rw [clock_zero]
  refine List.pairwise_cons.mpr ⟨fun z _ => bot_le, ?_⟩
  have hmap : (jointPast c.v).map (fun z => c.clock (τ, q) σ z.1) = List.ofFn τ := by
    simp only [jointPast, List.map_ofFn]
    congr 1
    funext i
    exact clock_v c (τ, q) σ i
  rw [hmap, clock_p]
  refine List.pairwise_append.mpr ⟨hτ, List.pairwise_singleton _ _, ?_⟩
  intro z hz y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  rw [List.mem_singleton.mp hy]
  exact hq i

private theorem mass_move (ν : Measure ClockLevel) [IsFiniteMeasure ν] {a b : ClockLevel}
    (S : ClockLevel → Set ClockLevel) (hS : S a ⊆ S b) (hsub : S b ⊆ S a ∪ Icc a b) :
    |ν.real (S a) - ν.real (S b)| ≤ ν.real (Icc a b) := by
  have h1 : ν.real (S a) ≤ ν.real (S b) := measureReal_mono hS
  have h2 : ν.real (S b) ≤ ν.real (S a) + ν.real (Icc a b) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

private theorem freeMass_le (D : SKUpper.Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [freeMeasure_real_univ_reserve]
  linarith [D.floorRange.1]

private theorem freeFinite (D : SKUpper.Trial) : IsFiniteMeasure (freeMeasure D) :=
  ⟨freeMeasure_univ_lt_top D⟩

private theorem core {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}
    (c : ShortPanel h 2) (R : ShortRoute h) (hR : R ∈ c.rs) (τ : Fin h → Level)
    (pf pt : Level) (σ : Times)
    (hτ : List.Pairwise (· ≤ ·) (List.ofFn τ)) (hq : ∀ i, τ i ≤ pf) (hp : pf ≤ pt)
    (hlf : c.legal R (τ, pf) σ) (hlt : c.legal R (τ, pt) σ) :
    |c.coeff f R (τ, pt) σ - c.coeff f R (τ, pf) σ| ≤
      Heat.Sites.cumulantBound (Finset.range 2) *
        (4 * ((1 + ((3*h+3+2*4 : ℕ) : ℝ)) * (freeMeasure x.D).real (Icc pf pt)) *
          (1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * (‖x.D.s‖ + (freeMeasure x.D).real univ))^4) +
      (1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * (‖x.D.s‖ + (freeMeasure x.D).real univ))^4 *
        (Cavity.cumulantMoveCap 2 *
          (Scalar.scalarMovingSlopeCap (Real.sqrt f.Q.scalarRate) R.tree.size R.tree.size *
            ((varianceMap x.D pt : ℝ) - varianceMap x.D pf))) := by
  have hfin := freeFinite x.D
  let ν := freeMeasure x.D
  let w := CompactWeights.ofFree x.D.s ν
  have hw := CompactWeights.ofFree_bounded x.D.s ν
  have hlen : c.tags.length = 4 := by
    have h1 := congrArg List.length c.valid.tags_eq
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, Finset.card_range] at h1
    exact h1
  have hsize : (jointTree (c.v, c.p)).size = 3*h+3 := by
    simp only [jointTree, jointPast, comb_size, List.length_ofFn]
  let σf := c.clock (τ, pf) σ
  let σt := c.clock (τ, pt) σ
  have hmove : σt = Function.update σf c.p pt := clock_move c τ pf pt σ
  have hσp : σf c.p = pf := clock_p c (τ, pf) σ

  have hFf : R.factor w σf = R.multiplier w σf := by
    rw [Route.factor_eq]; exact ite_eq_left (show R.allowed σf from hlf)
  have hFt : R.factor w σt = R.multiplier w σt := by
    rw [Route.factor_eq]; exact ite_eq_left (show R.allowed σt from hlt)

  have hordf : Deletion.Ordered 0 (R.tree.retimeClocks σf) := by
    exact (wroute (a := 0) σf hR (base_ordered c τ pf σ hτ hq) hlf).mono bot_le
  have hordt : Deletion.Ordered 0 (R.tree.retimeClocks σt) := by
    exact (wroute (a := 0) σt hR
      (base_ordered c τ pt σ hτ (fun i => (hq i).trans hp)) hlt).mono bot_le

  have hnod : ((jointTree (c.v, c.p)).windowForks univ).Nodup := by
    simp only [jointTree]
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact c.valid.unique
  have hU : R.tree.windowForks {c.p} = c.p ::ₘ 0 :=
    unique_slot (route_unique_clocks c.valid.fresh hR hnod)
      ((route_has_slot hR c.p).mpr (Or.inr Heat.Sites.history_pivot))
  have hL := c.valid.route_labels hR
  have hab : ((none, false) : JointName h) ≠ (none, true) := by simp
  have hS := Heat.Sites.scalarFactor_symbolicSlot_lipschitz f.Q x.D.profile.val
    ((none, false) : JointName h) (none, true) hab (Finset.range 2) R.tree σf c.p pf pt hU hL
    (by rw [← hσp, Function.update_eq_self]; exact hordf)
    (by rw [← hmove]; exact hordt)
  dsimp only at hS
  rw [← hσp, Function.update_eq_self, ← hmove, hσp, Finset.card_range,
    SKSharp.Heat.CompactRow.ofTrial_levelClock] at hS
  have hvm : (varianceMap x.D pf : ℝ) ≤ varianceMap x.D pt :=
    (SKSharp.Heat.CompactRow.trialVarianceClock_properties x.D f.hc).2.1.monotone hp
  rw [abs_of_nonneg (sub_nonneg.mpr hvm)] at hS

  have hε : 0 ≤ ν.real (Icc pf pt) := measureReal_nonneg
  have hLeft : ∀ q, |w.left (σf q) - w.left (σt q)| ≤ ν.real (Icc pf pt) := by
    intro q
    by_cases hqp : q = c.p
    · subst hqp
      rw [hmove, Function.update_self, hσp]
      change |(x.D.s + ν.real (Iio pf)) - (x.D.s + ν.real (Iio pt))| ≤ _
      rw [add_sub_add_left_eq_sub]
      refine mass_move ν (fun r => Iio r) (Iio_subset_Iio hp) ?_
      intro r hr
      by_cases hr' : r < pf
      · exact Or.inl hr'
      · exact Or.inr ⟨not_lt.mp hr', (show r < pt from hr).le⟩
    · rw [hmove, Function.update_of_ne hqp, sub_self, abs_zero]
      exact hε
  have hRight : ∀ q, |w.right (σf q) - w.right (σt q)| ≤ ν.real (Icc pf pt) := by
    intro q
    by_cases hqp : q = c.p
    · subst hqp
      rw [hmove, Function.update_self, hσp]
      change |(x.D.s + ν.real (Iic pf)) - (x.D.s + ν.real (Iic pt))| ≤ _
      rw [add_sub_add_left_eq_sub]
      refine mass_move ν (fun r => Iic r) (Iic_subset_Iic.mpr hp) ?_
      intro r hr
      by_cases hr' : r ≤ pf
      · exact Or.inl hr'
      · exact Or.inr ⟨(not_le.mp hr').le, (show r ≤ pt from hr)⟩
    · rw [hmove, Function.update_of_ne hqp, sub_self, abs_zero]
      exact hε
  have hD := route_multiplier_move 0 c.tags (jointTree (c.v, c.p)) R hR w hw hε σf σt
    hLeft hRight
  dsimp only at hD
  rw [hsize, hlen] at hD
  have hW := route_coeff_bound hw hR σf
  rw [hsize, hlen, Real.norm_eq_abs] at hW
  have hC : |Heat.Sites.scalarFactor f.Q x.D.profile.val (Heat.Sites.pair (none,false) (none,true))
      (Finset.range 2) (R.tree.retimeClocks σt)| ≤ Heat.Sites.cumulantBound (Finset.range 2) :=
    Heat.Sites.abs_scalarFactor f.Q x.D.profile.val _
      (fun z => (Heat.Sites.pair_abs _ _ z).le) (Finset.range 2) _
  have hmain := Heat.Cubic.attachedCoefficient_move (by positivity) (by positivity) hW hC
    ((abs_sub_comm _ _).le.trans hD) hS
  unfold ShortPanel.coeff ShortPanel.tree
  change |R.factor w σt * _ - R.factor w σf * _| ≤ _
  rw [hFf, hFt]
  push_cast at hmain ⊢
  exact hmain

private theorem nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem K_bound (h : ℕ) :
    1 + ((3*h+3+2*4 : ℕ) : ℝ) ≤ 2^(12*(h+1)) := by
  have e : 1 + ((3*h+3+2*4 : ℕ) : ℝ) = ((3*h+12 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact (nat_le_two_pow_real _).trans (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem W_bound (h : ℕ) (A : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 2) :
    (1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * A)^4 ≤ 2^(100*(h+1)) := by
  have e : 1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * 2 = ((6*h+25 : ℕ) : ℝ) := by push_cast; ring
  have h1 : 1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * A ≤ 2^(25*(h+1)) := by
    calc 1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * A ≤ 1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * 2 := by
          gcongr
      _ = ((6*h+25 : ℕ) : ℝ) := e
      _ ≤ 2^(6*h+25) := nat_le_two_pow_real _
      _ ≤ 2^(25*(h+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : 0 ≤ 1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * A := by positivity
  calc (1 + (1 + ((3*h+3+2*4 : ℕ) : ℝ)) * A)^4 ≤ ((2:ℝ)^(25*(h+1)))^4 := by gcongr
    _ = 2^(100*(h+1)) := by rw [← pow_mul]; ring_nf

private theorem cap_bound (rate : ℝ) (L N M : ℕ) (hr0 : 0 ≤ rate) (hr : rate ≤ 2^L)
    (he : Real.exp rate ≤ 2^L) (hN : N ≤ 11*M) (hM : 1 ≤ M) :
    Scalar.scalarMovingSlopeCap (Real.sqrt rate) N N ≤ 2^(11*(5*L+4)*M) := by
  unfold Scalar.scalarMovingSlopeCap Scalar.scalarTreeSlopeCap
  rw [Real.sq_sqrt hr0]
  have hN' := nat_le_two_pow_real N
  have hE0 : 0 ≤ Real.exp rate := (Real.exp_pos _).le
  calc rate/2*((N:ℝ)^2*((N:ℝ)*(Real.exp rate)^N*Real.exp rate)^2)
      ≤ 2^L*(((2:ℝ)^N)^2*((2:ℝ)^N*((2:ℝ)^L)^N*2^L)^2) := by
        gcongr
        linarith
    _ = 2^(L + 2*N + 2*(N + L*N + L)) := by ring
    _ ≤ 2^(11*(5*L+4)*M) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem rate_bound {m : ℕ} (Q : CompactRow m) : Q.scalarRate ≤ 2*Q.beta^2 := by
  have ht := Q.time_range
  have hb : 0 ≤ Q.beta^2 := sq_nonneg _
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have h1 : (m:ℝ)*(Q.time*(Q.beta^2/((m:ℝ)+1))) ≤ Q.beta^2 := by
    have e : (m:ℝ)*(Q.time*(Q.beta^2/((m:ℝ)+1))) = Q.time*Q.beta^2*((m:ℝ)/((m:ℝ)+1)) := by
      field_simp
    rw [e]
    have hd : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one hm).mpr (by linarith)
    have hd0 : 0 ≤ (m:ℝ)/((m:ℝ)+1) := by positivity
    calc Q.time*Q.beta^2*((m:ℝ)/((m:ℝ)+1)) ≤ Q.time*Q.beta^2*1 := by
          gcongr
          exact mul_nonneg ht.1.le hb
      _ ≤ Q.beta^2 := by nlinarith [ht.2]
  have h2 : (1-Q.time)*Q.beta^2 ≤ Q.beta^2 := by nlinarith [ht.1]
  unfold CompactRow.scalarRate CompactRow.fieldRate CompactRow.alpha
  linarith

private theorem rate_nonneg {m : ℕ} (Q : CompactRow m) : 0 ≤ Q.scalarRate := by
  have ht := Q.time_range
  unfold CompactRow.scalarRate CompactRow.fieldRate CompactRow.alpha
  have : 0 ≤ (1-Q.time)*Q.beta^2 := mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
  have : 0 ≤ (m:ℝ)*(Q.time*(Q.beta^2/((m:ℝ)+1))) := by
    have := ht.1
    positivity
  linarith

private theorem density_ge {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 1 ≤ x.density := by
  have hA : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hv : x.A^(-(501/500:ℝ)) ≤ x.v := x.high
  have hv0 : 0 ≤ x.v := le_trans (Real.rpow_nonneg hA0.le _) hv
  have hAv : x.A^(-(1/500:ℝ)) ≤ x.A * x.v := by
    have e : x.A^(-(1/500:ℝ)) = x.A * x.A^(-(501/500:ℝ)) := by
      rw [← Real.rpow_one_add' hA0.le (by norm_num)]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left hv hA0.le
  have key : 1 ≤ x.A^(1/25:ℝ) * (x.A * x.v) := by
    have e : x.A^(1/25:ℝ) * x.A^(-(1/500:ℝ)) = x.A^(19/500:ℝ) := by
      rw [← Real.rpow_add hA0]; norm_num
    have h1 : 1 ≤ x.A^(19/500:ℝ) := Real.one_le_rpow hA (by norm_num)
    calc (1:ℝ) ≤ x.A^(1/25:ℝ) * x.A^(-(1/500:ℝ)) := by rw [e]; exact h1
      _ ≤ x.A^(1/25:ℝ) * (x.A * x.v) :=
        mul_le_mul_of_nonneg_left hAv (Real.rpow_nonneg hA0.le _)
  have hsq : (x.A^(1/50:ℝ) * Real.sqrt (x.A * x.v))^2 = x.A^(1/25:ℝ) * (x.A * x.v) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0.le hv0), ← Real.rpow_natCast,
      ← Real.rpow_mul hA0.le]
    norm_num
  have hy0 : 0 ≤ x.A^(1/50:ℝ) * Real.sqrt (x.A * x.v) :=
    mul_nonneg (Real.rpow_nonneg hA0.le _) (Real.sqrt_nonneg _)
  change 1 ≤ UpperFlank.upperSlope x.A x.v
  unfold UpperFlank.upperSlope
  by_contra hc
  push Not at hc
  nlinarith

private theorem delta_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (m : ℕ) (z : Z) :
    u.δ m z = (varianceMap x.D (u.p m true z) : ℝ) - varianceMap x.D (u.p m false z) := by
  simp [ShortRun.δ, shortClockGap, ShortRun.p, UpperFlank.upperChoiceShift]

private theorem combine (L M : ℕ) (hM : 1 ≤ M) (Kx W cm cap ε δ D : ℝ)
    (hK : Kx ≤ 2^(12*M)) (hW0 : 0 ≤ W) (hW : W ≤ 2^(100*M))
    (hc0 : 0 ≤ cm) (hc : cm ≤ 2^7) (hp0 : 0 ≤ cap) (hp : cap ≤ 2^(11*(5*L+4)*M))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 2*D*δ) (hδ : 0 ≤ δ) (hD : 1 ≤ D) :
    2^9 * (4*(Kx*ε)*W) + W*(cm*(cap*δ)) ≤ 2^((55*L+152)*M) * D * δ := by
  have hX : 0 ≤ D*δ := mul_nonneg (by linarith) hδ
  have hεX : ε ≤ 2*(D*δ) := by linarith
  have hδX : δ ≤ D*δ := by nlinarith
  have t1 : (2:ℝ)^9 * (4*(Kx*ε)*W) ≤ 2^(12 + 112*M) * (D*δ) := by
    calc (2:ℝ)^9 * (4*(Kx*ε)*W) ≤ 2^9 * (4*((2:ℝ)^(12*M)*(2*(D*δ)))*2^(100*M)) := by
          gcongr
      _ = 2^(12 + 112*M) * (D*δ) := by ring
  have t2 : W*(cm*(cap*δ)) ≤ 2^(100*M + 7 + 11*(5*L+4)*M) * (D*δ) := by
    calc W*(cm*(cap*δ)) ≤ (2:ℝ)^(100*M)*(2^7*(2^(11*(5*L+4)*M)*(D*δ))) := by
          gcongr
      _ = 2^(100*M + 7 + 11*(5*L+4)*M) * (D*δ) := by ring
  have e1 : (2:ℝ)^(12 + 112*M) ≤ 2^((55*L+151)*M) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have e2 : (2:ℝ)^(100*M + 7 + 11*(5*L+4)*M) ≤ 2^((55*L+151)*M) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have e3 : (2:ℝ)^((55*L+151)*M) * 2 ≤ 2^((55*L+152)*M) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc (2:ℝ)^9 * (4*(Kx*ε)*W) + W*(cm*(cap*δ))
      ≤ 2^((55*L+151)*M) * (D*δ) + 2^((55*L+151)*M) * (D*δ) :=
        add_le_add (t1.trans (mul_le_mul_of_nonneg_right e1 hX))
          (t2.trans (mul_le_mul_of_nonneg_right e2 hX))
    _ = (2^((55*L+151)*M) * 2) * (D*δ) := by ring
    _ ≤ 2^((55*L+152)*M) * (D*δ) := mul_le_mul_of_nonneg_right e3 hX
    _ = 2^((55*L+152)*M) * D * δ := by ring

private theorem route_tree_size {h : ℕ} (c : ShortPanel h 2) {R : ShortRoute h} (hR : R ∈ c.rs) :
    R.tree.size ≤ 11*(h+1) := by
  have hlen : c.tags.length = 4 := by
    have h1 := congrArg List.length c.valid.tags_eq
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, Finset.card_range] at h1
    exact h1
  have hsize : (jointTree (c.v, c.p)).size = 3*h+3 := by
    simp only [jointTree, jointPast, comb_size, List.length_ofFn]
  have := (route_size hR).1
  rw [hsize, hlen] at this
  omega

public theorem ShortCoefficient : SKSharp.ShortCoefficientStatement := by
  unfold SKSharp.ShortCoefficientStatement SKSharp.ShortThen
  intro _norm _count Z _ s a
  set G : ℝ := Real.exp (2*s.β^2) with hG
  set L : ℕ := ⌈G⌉₊ with hL
  refine Filter.eventually_atTop.2 ⟨3*(55*L+152), fun k hk => ?_⟩
  refine Filter.Eventually.of_forall fun n => ?_
  intro x _hx u _hu f w _hw hdata
  obtain ⟨hlocal, hmass⟩ := hdata
  unfold SKSharp.shortCoefficient ShortRun.Coefficient
  intro d T hoff
  have hmarks := hlocal.1.2.2.2.2
  have hstage := hlocal.2.1.2.2
  have hwin := hmass.2.1
  filter_upwards [hmarks, hstage, hwin] with z hM hS hB
  intro σ hout
  let τ := u.past w z
  let pf := u.p w.length false z
  let pt := u.p w.length true z
  have hτ : List.Pairwise (· ≤ ·) (List.ofFn τ) :=
    hM.1.1.sublist (List.sublist_append_left _ _)
  have hq : ∀ i, τ i ≤ pf := fun i => (hM.2.2 i).trans hS.2.1.le
  have hp : pf ≤ pt := hS.2.2.1.le
  have hc := core f d T hoff.1 τ pf pt σ hτ hq hp (hout.2 false) (hout.2 true)
  change |d.coeff f T (τ, pt) σ - d.coeff f T (τ, pf) σ| ≤ _
  refine hc.trans ?_

  have hA0 : 0 < x.A := by linarith [x.one]
  have hr0 : 0 < x.r := SKSharp.radius_pos (by rw [f.size]; omega)
  have hδ : 0 < u.δ w.length z :=
    lt_of_lt_of_le (UpperFlank.upperShift_pos hr0 hA0 w.length) hS.1
  have hε : (freeMeasure x.D).real (Icc pf pt) ≤ 2*x.density*u.δ w.length z :=
    (div_le_iff₀ hδ).mp hB
  rw [← delta_eq]

  have hfin := freeFinite x.D
  have hs := Set.mem_Ioc.mp x.D.floorRange
  have hA : ‖x.D.s‖ + (freeMeasure x.D).real univ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos hs.1]
    linarith [hs.2, freeMass_le x.D]
  have hA' : 0 ≤ ‖x.D.s‖ + (freeMeasure x.D).real univ := by positivity
  have hcb : Heat.Sites.cumulantBound (Finset.range 2) = 2^9 := by
    simp [Heat.Sites.cumulantBound]
  have hcm : Cavity.cumulantMoveCap 2 = 93 := by
    norm_num [Cavity.cumulantMoveCap]
  have hβ : f.Q.beta = s.β := x.time.2.1
  have hrate0 := rate_nonneg f.Q
  have hrate : f.Q.scalarRate ≤ 2*s.β^2 := hβ ▸ rate_bound f.Q
  have hGe : 2*s.β^2 ≤ G := by
    have := Real.add_one_le_exp (2*s.β^2)
    rw [hG]; linarith
  have hGL : G ≤ 2^L := (Nat.le_ceil G).trans (nat_le_two_pow_real L)
  have hexp : Real.exp f.Q.scalarRate ≤ 2^L :=
    (Real.exp_le_exp.mpr hrate).trans hGL
  have hcap := (Scalar.scalarMovingSlopeCap_mono (Real.sqrt f.Q.scalarRate)
    (route_tree_size d hoff.1) (route_tree_size d hoff.1)).trans
    (cap_bound f.Q.scalarRate L (11*(u.len w+1)) (u.len w+1) hrate0 (by linarith) hexp le_rfl
      (by omega))
  rw [hcb]
  have hfinal := combine L (u.len w+1) (by omega) (1 + ((3*(u.len w)+3+2*4 : ℕ) : ℝ))
    ((1 + (1 + ((3*(u.len w)+3+2*4 : ℕ) : ℝ)) * (‖x.D.s‖ + (freeMeasure x.D).real univ))^4)
    (Cavity.cumulantMoveCap 2)
    (Scalar.scalarMovingSlopeCap (Real.sqrt f.Q.scalarRate) T.tree.size T.tree.size)
    ((freeMeasure x.D).real (Icc pf pt)) (u.δ w.length z) x.density
    (K_bound (u.len w)) (by positivity) (W_bound (u.len w) _ hA' hA)
    (by rw [hcm]; norm_num) (by rw [hcm]; norm_num)
    (Scalar.scalarMovingSlopeCap_nonneg _ _ _) hcap measureReal_nonneg hε hδ.le (density_ge x)
  refine hfinal.trans ?_
  have hseed : u.seed ≤ 2 := by
    unfold ShortRun.seed; split <;> omega
  have hexp2 : (55*L+152)*(u.len w+1) ≤ k*(w.length+1)^2 := by
    have h1 : u.len w + 1 ≤ 3*(w.length+1) := by unfold ShortRun.len; omega
    have h2 : (w.length+1) ≤ (w.length+1)^2 := Nat.le_self_pow (by norm_num) _
    calc (55*L+152)*(u.len w+1) ≤ (55*L+152)*(3*(w.length+1)) := Nat.mul_le_mul_left _ h1
      _ = 3*(55*L+152)*(w.length+1) := by ring
      _ ≤ k*(w.length+1)^2 := Nat.mul_le_mul hk h2
  have hD0 : 0 ≤ x.density := by linarith [density_ge x]
  have hpow : (2:ℝ)^((55*L+152)*(u.len w+1)) ≤ Sides.price w.length k :=
    pow_le_pow_right₀ (by norm_num) hexp2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hD0) hδ.le

end SKSharp.Short.Proofs
