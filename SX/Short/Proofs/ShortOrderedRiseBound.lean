module
public import SX.Short.Statements.OrderedFresh
import HeatCubicTemplateMove
import KClockKnot
import KNamedScalarCumulantMove

namespace SKSharp.Short.Proofs

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.Cubic Heat.Spine Heat.Placement
open Heat.MarkedNames Heat.Sites Thermal UpperFlank Cavity
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 1000000

private theorem clip_measurable (b : ℝ) : Measurable (SKUpper.clip b) :=
  (continuous_const.max (continuous_const.min continuous_id) : Continuous (SKUpper.clip b)).measurable

private theorem cut_pos {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) : 0 < d.cut :=
  Real.rpow_pos_of_pos (radius_pos (by rw [d.f.size]; omega)) _

private theorem height_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) : 0 ≤ d.H :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (le_trans zero_le_one d.x.one) _)

private theorem set_measurable {a : ℕ} (c : ShortOrderedChart a) (σ : Times)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun z : ShortOrderedZ => c.set z.2 (p z) σ) := by
  unfold ShortOrderedChart.set
  have hq : Measurable (fun z : ShortOrderedZ =>
      Function.update (Function.update (Function.update σ 0 0) 1 1) c.q z.2) :=
    (measurable_update (a := c.q) _).comp measurable_snd
  exact (measurable_update' (a := c.p)).comp (hq.prodMk hp)

private theorem legal_measurable {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (σ : Times) {p : ShortOrderedZ → Level} (hp : Measurable p) :
    MeasurableSet {z : ShortOrderedZ | c.legal R z.2 (p z) σ} := by
  have h (e : Draw) : MeasurableSet {τ : Times | e.Allows τ} := by
    cases e with
    | stay | join => simp [Draw.Allows]
    | birth u l r =>
      exact (Draw.measurableDomain l r).preimage (measurable_id.prodMk (measurable_pi_apply u))
  unfold ShortOrderedChart.legal
  induction R.draws with
  | nil => simp
  | cons e es ih =>
    have he : MeasurableSet {z : ShortOrderedZ | e.Allows (c.set z.2 (p z) σ)} :=
      (h e).preimage (set_measurable c σ hp)
    simpa only [List.forall_mem_cons, Set.ofPred_and] using he.inter ih

private theorem hit_measurable (R : ShortOrderedRoute) (σ : Times) :
    MeasurableSet {z : ShortOrderedZ | ShortOrderedChart.hit R z σ} := by
  unfold ShortOrderedChart.hit
  induction R.freeSlots with
  | nil => simp
  | cons u us ih =>
    have hu : MeasurableSet {z : ShortOrderedZ | σ u ∈ Icc z.2 z.1} :=
      (measurableSet_le (f := fun z : ShortOrderedZ => z.2) measurable_snd
        (measurable_const (a := σ u))).inter
        (measurableSet_le (g := fun z : ShortOrderedZ => z.1) (measurable_const (a := σ u)) measurable_fst)
    rw [show {z : ShortOrderedZ | ∃ r ∈ u :: us, σ r ∈ Icc z.2 z.1} =
        {z : ShortOrderedZ | σ u ∈ Icc z.2 z.1} ∪ {z : ShortOrderedZ | ∃ r ∈ us, σ r ∈ Icc z.2 z.1} by
      ext z
      exact List.exists_mem_cons_iff _ _ _]
    exact hu.union ih

private theorem meas_retime_family {X Z : Type} [MeasurableSpace Z]
    {F : Z → CompactTree X → ℝ} (hF : TreeTestMeasurable F) (T : CompactTree X)
    {τ : Z → Times} (hτ : Measurable τ) :
    Measurable (fun z => F z (T.retimeClocks (τ z))) := by
  have h : Measurable (fun z => (z, mapClocks (τ z) (shapeOf T).1 (shapeOf T).2)) :=
    measurable_id.prodMk ((times_measurable _ _).comp hτ)
  simpa only [Function.comp_def, realize_mapClocks_retime, CompactShape.realize_shapeOf] using (hF _).comp h

private theorem coeff_measurable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (σ : Times) :
    Measurable (fun z : ShortOrderedZ => d.coeff c R z.2 z.1 σ) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have hFactor : Measurable (R.factor d.weights) := by
    unfold Route.factor
    induction R.draws with
    | nil => exact measurable_const
    | cons e es ih =>
      exact (e.measurable_gate (CompactWeights.ofFree_left_measurable d.D.s d.ν)
        (CompactWeights.ofFree_right_measurable d.D.s d.ν)).mul ih
  have hτ := set_measurable c σ measurable_fst
  let F := scalarFactor (O := JointName 1) d.Q d.D.profile.val
    (Sites.pair (none, false) (none, true)) (Finset.range a)
  have hF : TreeTestMeasurable (fun _ : Unit => F) := fun t =>
    ((scalar_admissible d.Q d.D.profile.val (Sites.pair (none, false) (none, true))
      (fun w => (pair_abs _ _ w).le) (Finset.range a)).meas t).comp measurable_snd
  unfold ShortOrderedData.coeff
  exact (hFactor.comp hτ).mul ((times_eval F hF R.tree).comp hτ)

private theorem phys_measurable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (σ : Times)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun z : ShortOrderedZ => d.phys c R (Finset.range a) (SKUpper.clip d.cut) z.2 (p z) σ) := by
  apply meas_retime_family _ R.tree (set_measurable c σ hp)
  apply endpointProductMoment_measurable d.D d.f.ht.1 _ (clip_measurable _)
  intro w
  have hMean : Continuous (expectedSelfOverlap d.D) :=
    continuous_vectorMeanOverlap d.D.profile.val d.D.β (oldTime d.D) d.D.s (oldTimeBound d.D)
  unfold shortTieClip centeredPairClipAt
  exact ((clip_measurable d.H).comp (measurable_const.sub (hMean.measurable.comp measurable_snd))).sub
    ((clipMeanAt_measurable d.D d.f.ht.1 d.H).comp measurable_snd)

private theorem clipIns_range {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n) (ha : 3 ≤ a) :
    d.clipIns (Finset.range a).card = SKUpper.clip d.cut := by
  simp [ShortOrderedData.clipIns, show ¬a ≤ 2 by omega]

private theorem phys_bound {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (q p : Level) (σ : Times) :
    ‖d.phys c R (Finset.range a) (SKUpper.clip d.cut) q p σ‖ ≤ 2 * d.H * d.cut ^ a := by
  unfold ShortOrderedData.phys
  simpa only [Finset.card_range] using
    (endpointProductMoment_bound d.D d.f.ht.1 (SKUpper.clip d.cut) (cut_pos d).le
      (mul_nonneg (by norm_num) (height_nonneg d)) (fun _ _ => clip_abs_bound (cut_pos d).le)
      (shortTieClip d.D d.H q) (fun _ => centeredPairClipAt_bound d.D (height_nonneg d) q _ _)
      (Finset.range a) (R.tree.retimeClocks (c.set q p σ)))

private theorem delta_integrable {s : ShortScope} {n a k : ℕ} (d : ShortOrderedData s n)
    [IsFiniteMeasure d.χ] (c : ShortOrderedChart a) (R : ShortOrderedRoute) (σ : Times)
    (ha : 3 ≤ a) (hCoef : ∀ᵐ z ∂d.χ, |d.coeff c R z.2 z.1 σ| ≤ k) :
    Integrable (fun z => d.delta c R (Finset.range a) Prod.fst z σ) d.χ := by
  have hGate : MeasurableSet {z : ShortOrderedZ | ¬ ShortOrderedChart.hit R z σ ∧
      c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ} :=
    (hit_measurable R σ).compl.inter ((legal_measurable c R σ measurable_snd).inter
      (legal_measurable c R σ measurable_fst))
  have hm : Measurable (fun z => d.delta c R (Finset.range a) Prod.fst z σ) := by
    unfold ShortOrderedData.delta
    rw [clipIns_range d ha]
    exact Measurable.ite hGate ((coeff_measurable d c R σ).mul
      ((phys_measurable d c R σ measurable_snd).sub (phys_measurable d c R σ measurable_fst)))
      measurable_const
  let B := 2 * d.H * d.cut ^ a
  apply Integrable.of_bound hm.aestronglyMeasurable ((k : ℝ) * (B + B))
  filter_upwards [hCoef] with z hz
  unfold ShortOrderedData.delta
  rw [clipIns_range d ha]
  split_ifs
  · rw [norm_mul, Real.norm_eq_abs (d.coeff c R z.2 z.1 σ)]
    exact mul_le_mul hz ((norm_sub_le _ _).trans
      (add_le_add (phys_bound d c R z.2 z.2 σ) (phys_bound d c R z.2 z.1 σ)))
      (norm_nonneg _) (Nat.cast_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      ((norm_nonneg _).trans (phys_bound d c R z.2 z.2 σ))
      ((norm_nonneg _).trans (phys_bound d c R z.2 z.1 σ)))

private theorem abs_prod_le_one {I : Type} (A : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ A, |f i| ≤ 1) : |∏ i ∈ A, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) h

private theorem remaining_bound {I Ω : Type} (B J : Finset I) (i j : I)
    (hJ : J.card ≤ 4) (V U : I → Ω → ℝ) (z : Ω)
    (hV : ∀ i, |V i z| ≤ 1) (hU : ∀ i, |U i z| ≤ 1) :
    |remainingIncrement B J i j V U z| ≤ 16 := by
  let K := (J.erase i).erase j
  have hK : K.card ≤ 4 := Finset.card_erase_le.trans (Finset.card_erase_le.trans hJ)
  have hProd : |∏ l ∈ K, (V l z - U l z)| ≤ 16 := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ ∈ K, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ =>
        (abs_sub _ _).trans (by linarith only [hV l, hU l])
      _ = (2 : ℝ) ^ K.card := Finset.prod_const _
      _ ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK).trans_eq (by norm_num)
  unfold remainingIncrement
  rw [abs_mul]
  exact (mul_le_mul hProd (abs_prod_le_one _ _ (fun l _ => hU l)) (abs_nonneg _) (by norm_num)).trans_eq
    (mul_one _)

private theorem indexed_child_clock {X : Type} {m : ℕ} (T : Fin m → CompactTree X) (p : Level)
    (h : forestClockOrdered p (forestShapeOf (indexedForest T)).1 (forestShapeOf (indexedForest T)).2)
    (i : Fin m) : clockOrdered p (CompactShape.shapeOf (T i)).1 (CompactShape.shapeOf (T i)).2 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih => exact Fin.cases h.1 (fun j => ih (fun l => T l.succ) h.2 j) i

private theorem fork_change_bound {X I : Type} {m : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine X) (T : Fin m → CompactTree X) {p q : Level} (hpq : p ≤ q)
    (hClock : ∀ r ∈ ({p, q} : Finset Level),
      clockOrdered 0 (CompactShape.shapeOf (S.plug (.fork r (indexedForest T)))).1
        (CompactShape.shapeOf (S.plug (.fork r (indexedForest T)))).2)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (A : Finset I) (hCard : A.card ≤ 4) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ)
    (hF : ∀ i x y, |F i x y| ≤ 1)
    (G : (X → Configuration D.N) → ℝ) {H : ℝ} (hH : 0 ≤ H) (hG : ∀ w, |G w| ≤ 2 * H)
    (E : Finset X) (hRead : ∀ u v, (∀ x ∈ E, u x = v x) → G u = G v)
    (hExt : ∀ x ∈ E, x ∈ S.labels)
    (hA : ∀ i ∈ A, a i ∈ (S.plug (.fork p (indexedForest T))).labels ∧
      b i ∈ (S.plug (.fork p (indexedForest T))).labels)
    (hOff : ∀ i ∈ A, (S.plug (.fork p (indexedForest T))).sharedLevel (a i) (b i) ≠ p) :
    let B := usedChildren T A a b
    |forkPairValue D ht S q T A a b F G - forkPairValue D ht S p T A a b F G| ≤
      512 * H * ∑ i ∈ B, ∑ ζ : SideOutcome D.N S,
        armEnergy D (trialSideMass D S ζ) (T i) (armProduct D S T A a b F i ζ) p q := by
  intro B
  let U := armProduct D S T A a b F
  let G₀ := exteriorProduct D S T A a b F G
  let energy (i : Fin m) (ζ : SideOutcome D.N S) :=
    armEnergy D (trialSideMass D S ζ) (T i) (U i ζ) p q
  let total := ∑ i ∈ B, ∑ ζ, energy i ζ
  have hEnergy (i) (ζ) : 0 ≤ energy i ζ :=
    armEnergy_nonneg D _ (.of_forall (trialSideMass_nonneg D S ζ)) _ _ _ _
  have hTotal : 0 ≤ total := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ζ _ => hEnergy i ζ
  have hB : B.card ≤ 4 := (usedChildren_card T A a b).trans hCard
  have hpClock := (S.clockOrdered_plug 0 (.fork p (indexedForest T))).mp
    (hClock p (Finset.mem_insert_self ..))
  have hqClock := (S.clockOrdered_plug 0 (.fork q (indexedForest T))).mp
    (hClock q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hChange := forkPairValue_compatible D ht S (p := p) (p' := q) hpClock.1 hpClock.2.2.1 hpq T
    (indexed_child_clock T p hpClock.2.2.2) (indexed_child_clock T q hqClock.2.2.2)
    hN hClock A a b F G E hRead hExt hA (compatible_of_away hN hOff)
  change _ - _ = ∑ J ∈ B.powerset with 2 ≤ J.card, forkIncrementSum D S T U G₀ B J p q at hChange
  rw [hChange]
  have hExterior (ζ : SideOutcome D.N S) : |G₀ ζ| ≤ 2 * H := by
    unfold G₀ exteriorProduct
    rw [abs_mul]
    exact (mul_le_mul (hG _) (abs_prod_le_one _ _ (fun i _ => hF i _ _))
      (abs_nonneg _) (mul_nonneg (by norm_num) hH)).trans_eq (mul_one _)
  have hArm (r : Level) (i : Fin m) (ζ : SideOutcome D.N S) (ω : Sample D) :
      |compactArm D r (T i) (U i ζ) ω| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    apply armProjection_bound
    intro u
    rw [Real.norm_eq_abs]
    exact abs_prod_le_one _ _ (fun j _ => hF j _ _)
  have hTerm (J : Finset (Fin m)) (hJ : J ∈ B.powerset.filter (fun J => 2 ≤ J.card)) :
      |forkIncrementSum D S T U G₀ B J p q| ≤ 32 * H * total := by
    obtain ⟨hSub, hTwo⟩ := Finset.mem_filter.mp hJ
    have hJB := Finset.mem_powerset.mp hSub
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hTwo
    have hPrice := forkIncrementSum_pointwise D S T U G₀ (p := p) (q := q) hpClock.1 hpClock.2.2.1 B J
      hi hj hij (mul_nonneg (by norm_num) hH) (by norm_num : (0 : ℝ) ≤ 16) hExterior
      (fun ζ => .of_forall fun ω => remaining_bound B J i j ((Finset.card_le_card hJB).trans hB)
        _ _ ω (fun l => hArm q l ζ ω) (fun l => hArm p l ζ ω))
    have hSingle (l : Fin m) (hl : l ∈ B) : (∑ ζ, energy l ζ) ≤ total :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun ζ _ => hEnergy i ζ) hl
    have hPair : (∑ ζ, Real.sqrt (energy i ζ) * Real.sqrt (energy j ζ)) ≤ total := by
      calc
        _ ≤ ∑ ζ, (energy i ζ + energy j ζ) / 2 := by
          apply Finset.sum_le_sum
          intro ζ _
          nlinarith only [sq_nonneg (Real.sqrt (energy i ζ) - Real.sqrt (energy j ζ)),
            Real.sq_sqrt (hEnergy i ζ), Real.sq_sqrt (hEnergy j ζ)]
        _ = ((∑ ζ, energy i ζ) + (∑ ζ, energy j ζ)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ total := by linarith only [hSingle i (hJB hi), hSingle j (hJB hj)]
    refine hPrice.trans ?_
    exact (mul_le_mul_of_nonneg_left hPair (by positivity : 0 ≤ 2 * H * 16)).trans_eq (by ring)
  let Jset := B.powerset.filter (fun J => 2 ≤ J.card)
  have hCount : Jset.card ≤ 16 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset]
    exact (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) hB).trans_eq (by decide)
  change |∑ J ∈ Jset, forkIncrementSum D S T U G₀ B J p q| ≤ 512 * H * total
  calc
    _ ≤ ∑ J ∈ Jset, |forkIncrementSum D S T U G₀ B J p q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Jset, 32 * H * total := Finset.sum_le_sum hTerm
    _ = (Jset.card : ℝ) * (32 * H * total) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * (32 * H * total) := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) (by positivity)
    _ = 512 * H * total := by ring

private theorem set_stamps {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 ∧ c.set q p σ 1 = 1 ∧ c.set q p σ c.q = q ∧ c.set q p σ c.p = p := by
  have h0p := (c.hq.trans c.hp).ne
  have h01 := (c.hq.trans (c.hp.trans c.ht)).ne
  have hq1 := (c.hp.trans c.ht).ne
  simp only [ShortOrderedChart.set, Function.update_of_ne h0p, Function.update_of_ne c.hq.ne,
    Function.update_of_ne h01, Function.update_of_ne c.ht.ne.symm, Function.update_of_ne hq1.symm,
    Function.update_of_ne c.hp.ne, Function.update_self, and_self]

private theorem old_forks {a : ℕ} (c : ShortOrderedChart a) (r : Level) :
    r ∈ (jointTree (![c.q], c.p)).forkNodes ↔ r = c.q ∨ r = c.p := by
  unfold jointTree
  rw [comb_forks]
  simp [jointPast]

private theorem set_free {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hR : R ∈ c.panels)
    (q p : Level) (σ : Times) {r : Level} (hr : r ∈ R.freeSlots) : c.set q p σ r = σ r := by
  obtain ⟨y, hy, he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hr)
  have hUnused := c.panel.fresh.2 y hy
  have h0 : r ≠ 0 := he ▸ hUnused.1
  have hOld : r ∉ (jointTree (![c.q], c.p)).forkNodes := he ▸ hUnused.2
  have hq : r ≠ c.q := fun e => hOld ((old_forks c r).mpr (Or.inl e))
  have hp : r ≠ c.p := fun e => hOld ((old_forks c r).mpr (Or.inr e))
  have h1 : r ≠ 1 := fun e => c.panel.route_top hR (e ▸ hr)
  simp only [ShortOrderedChart.set, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne hq, Function.update_of_ne hp]

private theorem frame_retime {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute) (f : c.Moved R)
    (q p : Level) (σ : Times) :
    let τ := c.set q q σ
    R.tree.retimeClocks (c.set q p σ) = (f.S.retimeClocks τ).plug
      (.fork p (indexedForest (fun i => (f.T i).retimeClocks τ))) := by
  intro τ
  have hEq (r : Level) (hr : r ∉ ({c.p} : Set Level)) : c.set q p σ r = τ r := by
    have hn : r ≠ c.p := hr
    simp only [τ, ShortOrderedChart.set, Function.update_of_ne hn]
  have hS := f.S.retime_congr_of_avoidsWindow _ _ hEq f.frame.free
  have hT : (indexedForest f.T).retimeClocks (c.set q p σ) = (indexedForest f.T).retimeClocks τ := by
    apply CompactForest.retime_congr_of_window_empty _ _ hEq _
    apply empty_window
    intro r hr
    have he : r = c.p := hr
    exact f.frame.late r ((old_forks c r).mpr (Or.inr he))
  rw [f.frame.plug, Spine.retime_plug, CompactTree.retimeClocks, hS, hT, retime_indexedForest,
    (set_stamps c q p σ).2.2.2]

private theorem upper_order {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hR : R ∈ c.panels) (z : ShortOrderedZ) (σ : Times) (hq : 0 < z.2) (hp : z.2 < z.1)
    (hl : c.legal R z.2 z.1 σ) : Deletion.Ordered 0 (R.tree.retimeClocks (c.set z.2 z.1 σ)) := by
  let τ := c.set z.2 z.1 σ
  obtain ⟨h0, _, htq, htp⟩ := set_stamps c z.2 z.1 σ
  have hBase : StrictAt (τ 0) ((jointTree (![c.q], c.p)).retimeClocks τ) := by
    change StrictAt (c.set z.2 z.1 σ 0) ((jointTree (![c.q], c.p)).retimeClocks (c.set z.2 z.1 σ))
    simp [jointTree, jointPast, comb_cons, comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.retimeClocks, CompactForest.retimeClocks, h0, htq, htp, hq, hp,
      CompactTree.twig, CompactTree.orderedForks, orderedForest]
  exact Deletion.from_strict ((order_route τ hR).mpr ⟨hBase, hl⟩).2

private theorem lower_order {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hR : R ∈ c.panels) (z : ShortOrderedZ) (σ : Times) (hp : z.2 ≤ z.1)
    (hOff : ¬ ShortOrderedChart.hit R z σ)
    (hUpper : Deletion.Ordered 0 (R.tree.retimeClocks (c.set z.2 z.1 σ))) :
    Deletion.Ordered 0 (R.tree.retimeClocks (c.set z.2 z.2 σ)) := by
  let g (t : Level) := if t ≤ z.1 then min t z.2 else t
  have hg : Monotone g := by
    intro x y hxy
    by_cases hy : y ≤ z.1
    · rw [show g x = min x z.2 from ite_eq_left (hxy.trans hy), show g y = min y z.2 from ite_eq_left hy]
      exact min_le_min_right _ hxy
    · rw [show g y = y from ite_eq_right hy]
      apply le_trans _ hxy
      unfold g
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
  have g0 : g 0 = 0 := by simp [g, show (0 : Level) ≤ z.2 from bot_le, show (0 : Level) ≤ z.1 from bot_le]
  have gq : g z.2 = z.2 := by simp [g, hp]
  have gp : g z.1 = z.2 := by simp [g, min_eq_right hp]
  have he : (R.tree.retimeClocks (c.set z.2 z.1 σ)).retimeClocks g =
      R.tree.retimeClocks (c.set z.2 z.2 σ) := by
    rw [CompactTree.retime_comp]
    apply CompactTree.retime_congr_forkNodes
    intro r hr
    rcases (route_has_slot hR r).mp hr with hr | hr
    · rw [Function.comp_apply, set_free c R hR z.2 z.1 σ hr, set_free c R hR z.2 z.2 σ hr]
      by_cases h : σ r ≤ z.1
      · have h' : σ r ≤ z.2 := (lt_of_not_ge fun h' => hOff ⟨r, hr, h', h⟩).le
        exact (ite_eq_left h).trans (min_eq_left h')
      · exact ite_eq_right h
    · rcases (old_forks c r).mp hr with rfl | rfl
      · rw [Function.comp_apply, (set_stamps c z.2 z.1 σ).2.2.1, (set_stamps c z.2 z.2 σ).2.2.1, gq]
      · rw [Function.comp_apply, (set_stamps c z.2 z.1 σ).2.2.2, (set_stamps c z.2 z.2 σ).2.2.2, gp]
  have h := CompactTree.ordered_weak_retime hg 0 _ hUpper
  rwa [g0, he] at h

private theorem endpoint_on_ordered_clocks {O : Type} (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O))
    (hT : clockOrdered 0 (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2) :
    endpointProductMoment D ht φ G A T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => G (old w) * ∏ i ∈ A, φ (markedFluctuation D i T w)) := by
  let t := (CompactShape.shapeOf T).1
  let c := (CompactShape.shapeOf T).2
  have he : CompactShape.realize t c = T := CompactShape.realize_shapeOf T
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ hT, mapClocks_id]
  conv_rhs => rw [← he, CompactTree.namedEval_realize]
  rfl

private theorem scaled_pair_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (R : ShortOrderedRoute) (σ : Times) (i : ℕ) (x y : Configuration d.D.N) :
    |d.scaledPair R σ i x y| ≤ 1 := by
  unfold ShortOrderedData.scaledPair
  dsimp only
  rw [abs_div, abs_of_pos (cut_pos d), div_le_iff₀ (cut_pos d), one_mul]
  exact clip_abs_bound (cut_pos d).le

private theorem phys_scaled {s : ShortScope} {n a m : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hR : R ∈ c.panels)
    (hLive : shortOrderedLive R (Finset.range a)) (hFresh : ShortOrderedChart.fresh R (Finset.range a))
    (q p : Level) (σ : Times) (S : Spine (Name (JointName 1))) (T : Fin m → CompactTree (Name (JointName 1)))
    (hTree : R.tree.retimeClocks (c.set q p σ) = S.plug (.fork p (indexedForest T)))
    (hClock : clockOrdered 0 (CompactShape.shapeOf (R.tree.retimeClocks (c.set q p σ))).1
      (CompactShape.shapeOf (R.tree.retimeClocks (c.set q p σ))).2) :
    d.phys c R (Finset.range a) (SKUpper.clip d.cut) q p σ =
      d.cut ^ a * forkPairValue d.D d.f.ht.1 S p T (Finset.range a) markLeft markRight
        (d.scaledPair R σ) (shortTieClip d.D d.H q ∘ old) := by
  let V := R.tree.retimeClocks (c.set q p σ)
  have hIns (w : Name (JointName 1) → Configuration d.D.N) (i : ℕ) (hi : i ∈ Finset.range a) :
      SKUpper.clip d.cut (markedFluctuation d.D i V w) =
        d.cut * d.scaledPair R σ i (w (markLeft i)) (w (markRight i)) := by
    have hSep : ¬V.shareLeaf (mark i false) (mark i true) :=
      fun h => hLive i hi ((retime_shareLeaf (c.set q p σ) _ _ R.tree).mp h)
    unfold markedFluctuation ShortOrderedData.scaledPair
    rw [ite_eq_right hSep]
    unfold V
    rw [retime_sharedLevel _ (set_stamps c q p σ).2.1, set_free c R hR q p σ (hFresh i hi)]
    exact (mul_div_cancel₀ _ (cut_pos d).ne').symm
  unfold ShortOrderedData.phys
  rw [endpoint_on_ordered_clocks _ _ _ _ _ _ hClock]
  unfold forkPairValue
  rw [← hTree, ← CompactTree.namedEval_const_mul]
  congr 1
  funext w
  have hProd := Finset.prod_congr (rfl : Finset.range a = Finset.range a) (hIns w)
  rw [hProd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp only [Function.comp_apply]
  ring

private abbrev earlierName (b : Bool) : Name (JointName 1) := Sum.inl (some 0, b)

private theorem earlier_mem {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute) (f : c.Moved R)
    (τ : Times) (b : Bool) : earlierName b ∈ (f.S.retimeClocks τ).labels := by
  rw [SKSharp.Scalar.spineRetime_labels]
  apply f.frame.exterior
  · unfold jointTree
    rw [c.panel.names]
    exact Finset.mem_def.mp (active_original ∅ ((some 0, b) : JointName 1))
  · simp [earlierName]
  · simp [earlierName]

private theorem physical_change {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hFresh : c.allFresh R) (f : c.Moved R)
    (z : ShortOrderedZ) (σ : Times) (hq : 0 < z.2) (hp : z.2 < z.1)
    (hGate : ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ) :
    |d.phys c R (Finset.range a) (SKUpper.clip d.cut) z.2 z.2 σ -
      d.phys c R (Finset.range a) (SKUpper.clip d.cut) z.2 z.1 σ| ≤ 512 * d.H * d.rise f z σ := by
  obtain ⟨ha, hR, hLive, hFresh⟩ := hFresh
  let τ := c.set z.2 z.2 σ
  let S := f.S.retimeClocks τ
  let T (i : Fin f.m) := (f.T i).retimeClocks τ
  let A := Finset.range a
  let F := d.scaledPair R σ
  let G := shortTieClip d.D d.H z.2 ∘ (old (X := Configuration d.D.N))
  let E : Finset (Name (JointName 1)) := {earlierName false, earlierName true}
  have hTree (p : Level) : R.tree.retimeClocks (c.set z.2 p σ) = S.plug (.fork p (indexedForest T)) :=
    frame_retime c R f z.2 p σ
  have hUpper := upper_order c R hR z σ hq hp hGate.2.2
  have hLower := lower_order c R hR z σ hp.le hGate.1 hUpper
  have hClock (p : Level) (h : p ∈ ({z.2, z.1} : Finset Level)) :
      clockOrdered 0 (CompactShape.shapeOf (S.plug (.fork p (indexedForest T)))).1
        (CompactShape.shapeOf (S.plug (.fork p (indexedForest T)))).2 := by
    rw [← hTree p]
    apply Sites.forward
    rcases Finset.mem_insert.mp h with h | h
    · rwa [h]
    · rwa [Finset.mem_singleton.mp h]
  have hN : (S.plug (.fork z.2 (indexedForest T))).labels.Nodup := by
    rw [← hTree z.2, CompactTree.retime_labels]
    exact f.frame.names
  have hA (i : ℕ) (hi : i ∈ A) : markLeft i ∈ (S.plug (.fork z.2 (indexedForest T))).labels ∧
      markRight i ∈ (S.plug (.fork z.2 (indexedForest T))).labels := by
    rw [← hTree z.2, CompactTree.retime_labels, c.panel.route_labels hR]
    exact ⟨Finset.mem_def.mp ((active_mark _ i false).mpr hi),
      Finset.mem_def.mp ((active_mark _ i true).mpr hi)⟩
  have hOff (i : ℕ) (hi : i ∈ A) :
      (S.plug (.fork z.2 (indexedForest T))).sharedLevel (markLeft i) (markRight i) ≠ z.2 := by
    have hf := hFresh i hi
    rw [← hTree z.2, retime_sharedLevel _ (set_stamps c z.2 z.2 σ).2.1, set_free c R hR z.2 z.2 σ hf]
    intro he
    exact hGate.1 ⟨_, hf, he.symm ▸ left_mem_Icc.mpr hp.le⟩
  have hRead (u v : Name (JointName 1) → Configuration d.D.N)
      (h : ∀ x ∈ E, u x = v x) : G u = G v := by
    change centeredPairClipAt d.D d.H z.2 (u (earlierName false)) (u (earlierName true)) =
      centeredPairClipAt d.D d.H z.2 (v (earlierName false)) (v (earlierName true))
    rw [h _ (by simp [E]), h _ (by simp [E])]
  have hExt (x) (hx : x ∈ E) : x ∈ S.labels := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ earlier_mem c R f τ false
    · exact (Finset.mem_singleton.mp h) ▸ earlier_mem c R f τ true
  have hBound := fork_change_bound d.D d.f.ht.1 S T hp.le hClock hN A
    (by simpa only [A, Finset.card_range] using (Finset.mem_Icc.mp ha).2)
    markLeft markRight F (scaled_pair_bound d R σ) G (height_nonneg d)
    (fun w => centeredPairClipAt_bound d.D (height_nonneg d) z.2 (w (earlierName false)) (w (earlierName true)))
    E hRead hExt hA hOff
  have hLo := phys_scaled d c R hR hLive hFresh z.2 z.2 σ S T (hTree z.2) (Sites.forward 0 _ hLower)
  have hHi := phys_scaled d c R hR hLive hFresh z.2 z.1 σ S T (hTree z.1) (Sites.forward 0 _ hUpper)
  unfold ShortOrderedData.rise
  rw [ite_eq_left hGate, hLo, hHi, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (cut_pos d).le _), abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left hBound (pow_nonneg (cut_pos d).le a)).trans_eq (by ring)

private theorem delta_pointwise {s : ShortScope} {n a k : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hFresh : c.allFresh R) (f : c.Moved R)
    (z : ShortOrderedZ) (σ : Times) (hq : 0 < z.2) (hp : z.2 < z.1) (hk : (512 : ℝ) ≤ k)
    (hCoeff : |d.coeff c R z.2 z.1 σ| ≤ k) :
    |d.delta c R (Finset.range a) Prod.fst z σ| ≤ (k : ℝ) ^ 2 * d.H * d.rise f z σ := by
  by_cases hGate : ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ
  · have hPhys := physical_change d c R hFresh f z σ hq hp hGate
    have hNonneg : 0 ≤ d.H * d.rise f z σ := by
      have h := (abs_nonneg _).trans hPhys
      linarith only [show 0 ≤ 512 * (d.H * d.rise f z σ) by simpa only [mul_assoc] using h]
    have ha : 3 ≤ a := (Finset.mem_Icc.mp hFresh.1).1
    unfold ShortOrderedData.delta
    rw [ite_eq_left hGate, clipIns_range d ha, abs_mul]
    calc
      _ ≤ (k : ℝ) * (512 * d.H * d.rise f z σ) :=
        mul_le_mul hCoeff hPhys (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((k : ℝ) * 512) * (d.H * d.rise f z σ) := by ring
      _ ≤ (k : ℝ) ^ 2 * (d.H * d.rise f z σ) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)) hNonneg
      _ = _ := by ring
  · simp only [ShortOrderedData.delta, ShortOrderedData.rise, ite_eq_right hGate, abs_zero, mul_zero, le_refl]

public theorem ShortOrderedRiseBound : SKSharp.ShortOrderedRiseBoundStatement := by
  intro s n d k hGood hScalar a c R hFresh f
  let _ : IsFiniteMeasure d.χ := hGood.geom.finite
  obtain ⟨ha, hR, _, _⟩ := (show c.allFresh R from hFresh)
  have ha' : a ∈ Finset.Icc 2 4 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
  have hOrder : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    (d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)).mono fun _ hz => hz.1
  have hη : ∀ᵐ q ∂d.x.η, (0 : Level) < q := hGood.geom.carrier.mono fun _ hq => hq.1.1.1
  have hMap : d.χ.map Prod.snd ≤ d.x.η := by
    change d.χ.map (shortOrderedEnd false) ≤ d.x.η
    exact hGood.geom.dom false
  have hEarlier : ∀ᵐ z ∂d.χ, 0 < z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hη.filter_mono (ae_mono hMap))
  have hk : (512 : ℝ) ≤ k := by
    have h := hGood.geom.large
    exact_mod_cast (show 512 ≤ k by omega)
  have hCoeff : ∀ᵐ z ∂d.χ, ∀ σ : Times, |d.coeff c R z.2 z.1 σ| ≤ k := by
    filter_upwards [hOrder, hScalar c ha' R hR] with z hz hs
    exact fun σ => (hs z.1 ⟨hz.le, le_rfl⟩ σ).1
  have hEvery (σ : Times) :
      Integrable (fun z => d.delta c R (Finset.range a) Prod.fst z σ) d.χ ∧
      ∀ᵐ z ∂d.χ, |d.delta c R (Finset.range a) Prod.fst z σ| ≤ (k : ℝ) ^ 2 * d.H * d.rise f z σ := by
    refine ⟨delta_integrable d c R σ (Finset.mem_Icc.mp ha).1 (hCoeff.mono fun _ h => h σ), ?_⟩
    filter_upwards [hEarlier, hOrder, hCoeff] with z hq hp hc
    exact delta_pointwise d c R hFresh f z σ hq hp hk (hc σ)
  exact SlotsAE.if_invariant _ _ _ (hEvery id) (fun _ _ _ _ _ => hEvery _)

end

end SKSharp.Short.Proofs
