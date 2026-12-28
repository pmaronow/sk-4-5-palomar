module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites
open Heat.Cubic Heat.Spine Scalar Cavity UpperFlank BudgetScale Thermal
open scoped Classical Topology ENNReal

noncomputable section

set_option maxHeartbeats 800000

private theorem cdfCarrier_measurable (D : Trial) (v : ℝ) :
    MeasurableSet {w : Level | v ≤ cdf D w} :=
  measurableSet_le measurable_const
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe)

private theorem weightedScore_square (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {F : Level → ℝ} {K v E : ℝ} (hF : Measurable F) (hK : 0 ≤ K)
    (hbound : ∀ w, |F w| ≤ K) (hsupport : ∀ w : Level, ¬v ≤ cdf D w → F w = 0)
    (hscore : Integrable (Moving.scoreRate D) (freeMeasure D))
    (henergy : (∫ w in {w : Level | v ≤ cdf D w}, Moving.scoreRate D w ∂freeMeasure D) ≤ E) :
    (∫ ω : Path.Point D, (weightedPlantedScore D F ω)^2 ∂Path.law D) ≤ K^2 * E := by
  let ν := freeMeasure D
  let P := Path.law D
  let A := {w : Level | v ≤ cdf D w}
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let Y (w : Level × Path.Point D) := F w.1 * Path.Y D w.1 w.2
  have hY : Integrable Y (ν.prod P) := by
    refine Integrable.of_bound ((hF.comp measurable_fst).mul (Path.Y_meas D)).aestronglyMeasurable
      (K * 4) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbound _) (Path.Y_bound D _ _) (abs_nonneg _) hK
  have hAverage : Path.powerAverage D F 1 0 = fun ω => ∫ w, Y (w, ω) ∂ν := by
    funext ω
    simp only [Path.powerAverage, Nat.zero_add, pow_one, div_one, Y, ν]
  have hCenter : (∫ ω, Path.powerAverage D F 1 0 ω ∂P) = 0 := by
    rw [hAverage, ← integral_integral_swap hY]
    simp [Y, P, integral_const_mul, Flank.Y_center hN ht]
  have hPlanted (ω : Path.Point D) : weightedPlantedScore D F ω =
      Path.powerAverage D F 1 0 ω := by
    simp only [weightedPlantedScore, Path.powerAverage, Nat.zero_add, pow_one, div_one, Path.Y_eq]
  let f (w : Level × Path.Point D) := F w.1 ^ 2 * Path.innovation D w.1 w.2
  have hf : Integrable f (ν.prod P) := by
    refine Integrable.of_bound (((hF.comp measurable_fst).pow_const 2).mul
      (Path.innovation_meas D)).aestronglyMeasurable (K^2 * 4) (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Path.innovation_nonneg D _ _), ← sq_abs (F w.1)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2) (Path.innovation_le D _ _)
      (Path.innovation_nonneg D _ _) (sq_nonneg _)
  have hPower := Path.powerMoment D F 1 0 ht hF hK hbound 0
  dsimp only at hPower
  rw [hCenter] at hPower
  norm_num [Path.powerEnergy, integral_const_mul] at hPower
  simp_rw [hPlanted]
  apply hPower.trans
  change 2 * (4 * ∫ ω, (∫ w, f (w, ω) ∂ν) ∂P) ≤ _
  rw [← integral_integral_swap hf]
  have he (w : Level) : (∫ ω, f (w, ω) ∂P) = F w ^ 2 * Moving.meanEnergy D w := by
    exact integral_const_mul (μ := P) (F w ^ 2) (Path.innovation D w)
  simp_rw [he]
  rw [show (2:ℝ) * (4 * ∫ w, F w ^ 2 * Moving.meanEnergy D w ∂ν) =
      ∫ w, F w ^ 2 * Moving.scoreRate D w ∂ν by
    simp only [Moving.scoreRate, ← integral_const_mul]; congr 1; funext w; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left henergy (sq_nonneg K))
  rw [← integral_indicator (cdfCarrier_measurable D v), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun w => ?_)
    ((hscore.indicator (cdfCarrier_measurable D v)).const_mul _) (.of_forall fun w => ?_)
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Moving.energy_nonneg D w))
  · change F w ^ 2 * Moving.scoreRate D w ≤ K ^ 2 * A.indicator (Moving.scoreRate D) w
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs (F w)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound w) 2)
        (mul_nonneg (by norm_num) (Moving.energy_nonneg D w))
    · simp [indicator_of_notMem h, hsupport w h]

private theorem signedMixed_price (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ q) (hqp : q ≤ p) {G : Path.Branch D → ℝ}
    (hG : Measurable G) (hadapt : ∀ a, Measurable[Path.past D q] (fun ω => G (ω, a)))
    {L K v B E : ℝ} (hL : 0 ≤ L) (hGbound : ∀ a, |G a| ≤ L)
    {F : Level → ℝ} (hF : Measurable F) (hK : 0 ≤ K) (hFbound : ∀ w, |F w| ≤ K)
    (hsupport : ∀ w : Level, ¬v ≤ cdf D w → F w = 0)
    (hscore : Integrable (Moving.scoreRate D) (freeMeasure D))
    (henergy : (∫ w in {w : Level | v ≤ cdf D w}, Moving.scoreRate D w ∂freeMeasure D) ≤ E)
    (hearlier : (∫ a, (terminalIncrement D q p a)^2 ∂Path.branchLaw D z) ≤ B) :
    |∫ w, F w * mixedArmPairing D hN ht z q p G w ∂freeMeasure D| ≤
      K * L * Real.sqrt B * Real.sqrt E := by
  let Z := averagedExteriorIncrement D z q p G
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hZi : MemLp Z ⊤ (Path.law D) := averagedExteriorIncrement_memLp D hN ht z q p hG hGbound
  have hFi : Integrable F (freeMeasure D) := Integrable.of_bound hF.aestronglyMeasurable K
    (.of_forall fun w => (Real.norm_eq_abs _).trans_le (hFbound w))
  simp_rw [mixedArm_pairing_eq D hN ht hz hqp hG hadapt hGbound]
  rw [integrate_planted_pairing D hN ht hF hK hFbound (hZi.integrable le_top)]
  refine (abs_product_integral (hZi.mono_exponent le_top)
    (weightedPlantedScore_memLp D hN ht hF hFi 2)).trans ?_
  have hZ := (averagedExteriorIncrement_sq_le D hN ht z q p hGbound).trans
    (mul_le_mul_of_nonneg_left hearlier (sq_nonneg L))
  have hY := weightedScore_square D hN ht hF hK hFbound hsupport hscore henergy
  refine (mul_le_mul (Real.sqrt_le_sqrt hZ) (Real.sqrt_le_sqrt hY)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hL, Real.sqrt_sq hK]
  ring

private abbrev leftName : JointName 1 := (none, false)
private abbrev rightName : JointName 1 := (none, true)
private abbrev Chart := ShortOrderedChart 2
private abbrev Base (c : Chart) := jointTree (![c.q], c.p)

private theorem jointPast_one (q : Level) :
    jointPast ![q] = [(q, Sum.inl (some 0, false), Sum.inl (some 0, true))] := by
  simp [jointPast, List.ofFn_succ]

private theorem base_forks (c : Chart) (w : Level) :
    w ∈ (Base c).forkNodes ↔ w = c.q ∨ w = c.p := by
  rw [show Base c = combTree (.inl leftName) (.inl rightName) c.p (jointPast ![c.q]) from rfl,
    comb_forks, jointPast_one]
  simp

private theorem chart_set_zero (c : Chart) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  have h01 : (0 : Level) ≠ 1 := by
    intro he
    have h := congrArg (fun w : Level => (w : ℝ)) he
    norm_num at h
  simp only [ShortOrderedChart.set, Function.update_of_ne (c.hq.trans c.hp).ne,
    Function.update_of_ne c.hq.ne, Function.update_of_ne h01, Function.update_self]

private theorem chart_set_old (c : Chart) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  simp only [ShortOrderedChart.set, Function.update_of_ne c.hp.ne, Function.update_self]

private theorem chart_set_pivot (c : Chart) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p :=
  Function.update_self ..

private theorem chart_set_swap_pivot (c : Chart) (q p t : Level) (σ : Times) :
    Function.update (c.set q p σ) c.p t = c.set q t σ := by
  simp only [ShortOrderedChart.set, Function.update_idem]

private theorem free_distinct (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {w : Level} (hw : w ∈ R.freeSlots) :
    w ≠ c.p ∧ w ≠ c.q ∧ w ≠ 0 ∧ w ≠ 1 := by
  have h := freeSlots_disjoint c.panel.fresh hR hw
  refine ⟨fun he => h (Finset.mem_insert_of_mem ((base_forks c w).mpr (Or.inr he))),
    fun he => h (Finset.mem_insert_of_mem ((base_forks c w).mpr (Or.inl he))),
    fun he => h (he ▸ Finset.mem_insert_self _ _), fun he => c.panel.route_top hR (he ▸ hw)⟩

private theorem chart_set_free (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {w : Level} (hw : w ∈ R.freeSlots) (q p : Level) (σ : Times) :
    c.set q p σ w = σ w := by
  obtain ⟨hp, hq, h0, h1⟩ := free_distinct c hR hw
  simp only [ShortOrderedChart.set, Function.update_of_ne hp, Function.update_of_ne hq,
    Function.update_of_ne h0, Function.update_of_ne h1]

private theorem chart_set_update_free (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {u : Level} (hu : u ∈ R.freeSlots) (q p w : Level) (σ : Times) :
    c.set q p (Function.update σ u w) = Function.update (c.set q p σ) u w := by
  obtain ⟨hp, hq, h0, h1⟩ := free_distinct c hR hu
  simp only [ShortOrderedChart.set]
  rw [Function.update_comm h0, Function.update_comm h1, Function.update_comm hq,
    Function.update_comm hp]

private theorem chart_set_measurable (c : Chart) (q p : Level) :
    Measurable (c.set q p) := by
  have hm (u t : Level) : Measurable (fun σ : Times => Function.update σ u t) :=
    (measurable_update' (a := u)).comp (measurable_id.prodMk measurable_const)
  exact (hm c.p p).comp ((hm c.q q).comp ((hm 1 1).comp (hm 0 0)))

private theorem route_strict (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {q p : Level} (hq : 0 < q) (hp : q < p) (σ : Times) (hlegal : c.legal R q p σ) :
    StrictAt 0 (R.tree.retimeClocks (c.set q p σ)) := by
  rw [← chart_set_zero c q p σ, order_route _ hR]
  refine ⟨?_, hlegal⟩
  have he : (Base c).retimeClocks (c.set q p σ) = jointTree (![q], p) := by
    simp only [jointTree, jointPast_one, comb_cons, comb_empty, scalarPairTree,
      CompactTree.twig, CompactTree.retimeClocks, CompactForest.retimeClocks,
      chart_set_old, chart_set_pivot]
  rw [he, chart_set_zero]
  change StrictAt 0 (combTree (.inl leftName) (.inl rightName) p (jointPast ![q]))
  rw [comb_order, jointPast_one]
  simp [hq, hp, hq.trans hp]

private theorem update_lt_between {σ : Times} {u a b q t p : Level} (hqt : q ≤ t) (htp : t ≤ p)
    (hq : Function.update σ u q a < Function.update σ u q b)
    (hp : Function.update σ u p a < Function.update σ u p b) :
    Function.update σ u t a < Function.update σ u t b := by
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · subst b
      exact (lt_irrefl _ hq).elim
    · simp only [Function.update_self, Function.update_of_ne hb] at hp ⊢
      exact htp.trans_lt hp
  · by_cases hb : b = u
    · subst b
      simp only [Function.update_self, Function.update_of_ne ha] at hq ⊢
      exact hq.trans_le hqt
    · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hq

private theorem draw_allows_between (e : Draw) {σ : Times} {u q t p : Level}
    (hqt : q ≤ t) (htp : t ≤ p) (hq : e.Allows (Function.update σ u q))
    (hp : e.Allows (Function.update σ u p)) :
    e.Allows (Function.update σ u t) := by
  cases e with
  | stay | join => trivial
  | birth v a b =>
    cases b with
    | none =>
      change _ < _ ∧ _ ≤ (1 : Level)
      exact ⟨update_lt_between hqt htp hq.1 hp.1, (Function.update σ u t v).property.2⟩
    | some b =>
      change _ < _ ∧ _ < _
      exact ⟨update_lt_between hqt htp hq.1 hp.1, update_lt_between hqt htp hq.2 hp.2⟩

private theorem legal_between (c : Chart) (R : ShortOrderedRoute) (σ : Times)
    {q t p : Level} (hqt : q ≤ t) (htp : t ≤ p)
    (hl : c.legal R q q σ) (hu : c.legal R q p σ) :
    c.legal R q t σ := by
  intro e he
  rw [← chart_set_swap_pivot c q p t σ]
  apply draw_allows_between e hqt htp
  · rw [chart_set_swap_pivot]
    exact hl e he
  · rw [chart_set_swap_pivot]
    exact hu e he

private def deltaGate (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) : Prop :=
  ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ

private theorem chart_legal_measurable (c : Chart) (R : ShortOrderedRoute) (q p : Level) :
    MeasurableSet {σ : Times | c.legal R q p σ} := by
  have he : {σ : Times | c.legal R q p σ} =
      ⋂ e ∈ R.draws.toFinset, {σ : Times | e.Allows (c.set q p σ)} := by
    ext σ
    simp [ShortOrderedChart.legal]
  rw [he]
  refine Finset.measurableSet_biInter _ fun e _ => ?_
  change MeasurableSet ((c.set q p) ⁻¹' {τ : Times | e.Allows τ})
  apply MeasurableSet.preimage _ (chart_set_measurable c q p)
  cases e with
  | stay | join => simp [Draw.Allows]
  | birth u a b =>
    exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply u))

private theorem deltaGate_measurable (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) :
    MeasurableSet {σ : Times | deltaGate c R z σ} := by
  have he : {σ : Times | ShortOrderedChart.hit R z σ} =
      ⋃ u ∈ R.freeSlots.toFinset, {σ : Times | σ u ∈ Icc z.2 z.1} := by
    ext σ
    simp only [mem_ofPred_eq, mem_iUnion, List.mem_toFinset, ShortOrderedChart.hit, exists_prop]
  have hhit : MeasurableSet {σ : Times | ShortOrderedChart.hit R z σ} := by
    rw [he]
    exact Finset.measurableSet_biUnion _ fun u _ => (measurable_pi_apply u) measurableSet_Icc
  exact hhit.compl.inter
    ((chart_legal_measurable c R z.2 z.2).inter (chart_legal_measurable c R z.2 z.1))

section ChartData

variable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)

private theorem clip_bound (hH : 0 ≤ d.H) (q : Level) (a : JointName 1 → Configuration d.D.N) :
    |shortTieClip d.D d.H q a| ≤ 2 * d.H :=
  centeredPairClipAt_bound d.D hH q _ _

private theorem clip_side (c : Chart) {R : ShortOrderedRoute} {S : Spine (Name (JointName 1))}
    {m : ℕ} {T : Fin m → CompactTree (Name (JointName 1))}
    (hF : Frame R.tree c.p (Base c) (.inl leftName) (.inl rightName) S T)
    (τ : Times) (q : Level) : SideTest d.D (S.retimeClocks τ) (shortTieClip d.D d.H q) := by
  have hname (b : Bool) : (Sum.inl (some 0, b) : Name (JointName 1)) ∈ (S.retimeClocks τ).labels := by
    rw [Spine.retime_labels]
    apply hF.exterior
    · change Sum.inl (some 0, b) ∈ (combTree (.inl leftName) (.inl rightName) c.p
        (jointPast ![c.q])).labels
      cases b <;> simp [comb_labels, jointPast_one, leftName, rightName]
    · simp
    · simp
  intro a b h
  unfold shortTieClip
  exact congrArg₂ (centeredPairClipAt d.D d.H q) (h _ (hname false)) (h _ (hname true))

private theorem coeff_measurable (c : Chart) (R : ShortOrderedRoute) (q p : Level) :
    Measurable (d.coeff c R q p) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  let L := Heat.Sites.pair leftName rightName
  have hL (w : JointName 1 → Bool) : |L w| ≤ 1 := (pair_abs _ _ w).le
  have hs := (scalar_admissible d.Q d.D.profile.val L hL (Finset.range 2)).meas
  have hs' : Measurable (fun σ : Times =>
      scalarFactor d.Q d.D.profile.val L (Finset.range 2) (R.tree.retimeClocks σ)) :=
    times_eval _ (fun t => (hs t).comp measurable_snd) R.tree
  have hf := R.factor_measurable (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν)
  exact (hf.mul hs').comp (chart_set_measurable c q p)

private def signedCoeff (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) : ℝ :=
  if deltaGate c R z σ then d.coeff c R z.2 z.1 σ else 0

private theorem signedCoeff_measurable (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) :
    Measurable (signedCoeff d c R z) :=
  Measurable.ite (deltaGate_measurable c R z) (coeff_measurable d c R z.2 z.1) measurable_const

private theorem signedCoeff_bound (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) {K : ℝ}
    (hK : 0 ≤ K) (hcoeff : ∀ σ, |d.coeff c R z.2 z.1 σ| ≤ K) (σ : Times) :
    |signedCoeff d c R z σ| ≤ K := by
  unfold signedCoeff
  split
  · exact hcoeff σ
  · simpa only [abs_zero] using hK

private theorem delta_eq (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) :
    d.delta c R (Finset.range 2) Prod.fst z σ =
      signedCoeff d c R z σ *
        (d.phys c R (Finset.range 2) id z.2 z.2 σ - d.phys c R (Finset.range 2) id z.2 z.1 σ) := by
  unfold ShortOrderedData.delta signedCoeff deltaGate
  have hclip : d.clipIns (Finset.range 2).card = id := by simp [ShortOrderedData.clipIns]
  rw [hclip]
  split <;> simp_all

private theorem phys_measurable (c : Chart) (R : ShortOrderedRoute) (q p : Level) :
    Measurable (d.phys c R (Finset.range 2) id q p) := by
  let f := endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H q) (Finset.range 2)
  exact (times_eval f (endpointProductMoment_measurable d.D d.f.ht.1 id measurable_id
    (fun _ : Unit => shortTieClip d.D d.H q) (fun _ => measurable_const) _) R.tree).comp
    (chart_set_measurable c q p)

private theorem phys_bound (hH : 0 ≤ d.H) (c : Chart) (R : ShortOrderedRoute)
    (q p : Level) (σ : Times) :
    ‖d.phys c R (Finset.range 2) id q p σ‖ ≤ 8 * d.H := by
  refine (endpointProductMoment_bound d.D d.f.ht.1 id zero_le_two
    (mul_nonneg (by norm_num) hH) (fun _ hw => hw) _ (clip_bound d hH q) _ _).trans_eq ?_
  simp [mul_assoc]
  ring

private theorem delta_regular (hH : 0 ≤ d.H) (c : Chart) (R : ShortOrderedRoute)
    (z : ShortOrderedZ) {K : ℝ} (hK : 0 ≤ K) (hcoeff : ∀ σ, |d.coeff c R z.2 z.1 σ| ≤ K) :
    Regular (d.delta c R (Finset.range 2) Prod.fst z) := by
  rw [funext (delta_eq d c R z)]
  refine ⟨(signedCoeff_measurable d c R z).mul
    ((phys_measurable d c R z.2 z.2).sub (phys_measurable d c R z.2 z.1)),
    K * (8 * d.H + 8 * d.H), by positivity, fun σ => ?_⟩
  rw [norm_mul, Real.norm_eq_abs (signedCoeff d c R z σ)]
  exact mul_le_mul (signedCoeff_bound d c R z hK hcoeff σ)
    ((norm_sub_le _ _).trans (add_le_add (phys_bound d hH c R z.2 z.2 σ)
      (phys_bound d hH c R z.2 z.1 σ))) (norm_nonneg _) hK

private theorem phys_continuous (c : Chart) (R : ShortOrderedRoute) (q : Level) (σ : Times) :
    Continuous (fun t => d.phys c R (Finset.range 2) id q t σ) := by
  let S := (shapeOf R.tree).1
  let C := (shapeOf R.tree).2
  let F := productEndpointFamily d.D id (shortTieClip d.D d.H q) (Finset.range 2)
  have hc (a : Outcome (Configuration d.D.N) S) : Continuous (fun b : clocks S => F S b a) := by
    simpa only [F, productEndpointFamily, id_eq, jointPhysicalTest, markedFluctuation,
      shareLeaf_realize] using jointPhysicalTest_continuous d.D (shortTieClip d.D d.H q)
        (Finset.range 2) S a
  have hret (τ : Times) : R.tree.retimeClocks τ = CompactShape.realize S (mapClocks τ S C) := by
    rw [realize_mapClocks_retime, show CompactShape.realize S C = R.tree from realize_shapeOf R.tree]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have ht : ∀ w : Level, Tendsto (fun a => c.set q a σ w) (𝓝 t) (𝓝 (c.set q t σ w)) := by
    intro w
    by_cases h : w = c.p
    · subst w
      simp only [chart_set_pivot]
      change Tendsto (id : Level → Level) (𝓝 t) (𝓝 t)
      exact tendsto_id
    · have he (a : Level) : c.set q a σ w = c.set q t σ w := by
        rw [← chart_set_swap_pivot c q t a σ, Function.update_of_ne h]
      simpa only [he] using (tendsto_const_nhds (x := c.set q t σ w) (f := 𝓝 t))
  have hclock := treeClockTendsto_retime S C ht
  simp only [ContinuousAt, ShortOrderedData.phys, hret, endpointProductMoment]
  exact endpointValue_tendsto (trialCompleted d.D d.f.ht.1) d.D.s tendsto_const_nhds
    monotone_id rfl continuous_id (fun _ => F) F S hclock (fun a =>
      (hc a).continuousAt.tendsto.comp ((clockTendsto_iff S _ _).mp hclock))

private theorem exteriorSlot (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {S : Spine (Name (JointName 1))} {m : ℕ} {T : Fin m → CompactTree (Name (JointName 1))}
    (hF : Frame R.tree c.p (Base c) (.inl leftName) (.inl rightName) S T)
    {x : Name (JointName 1)} (hx : x ∈ S.labels) :
    exteriorDeparture 0 S x = c.q ∨ exteriorDeparture 0 S x ∈ R.freeSlots := by
  let v := exteriorDeparture 0 S x
  have hv := exteriorDeparture_mem_outer S 0 x hx
  have hc : R.tree.windowForks univ =
      outerSlots S + (CompactTree.fork c.p (indexedForest T)).windowForks univ := by
    rw [hF.plug, plug_slots]
  have hvTree : v ∈ R.tree.forkNodes := by
    apply ((R.tree.mem_windowForks univ v).mp ?_).2
    rw [hc]
    exact Multiset.mem_add.mpr (Or.inl hv)
  have hvp : v ≠ c.p := by
    intro he
    have hn := hF.levels
    rw [hc, Multiset.nodup_add] at hn
    exact Multiset.disjoint_left.mp hn.2.2 (he ▸ hv)
      (((CompactTree.fork c.p (indexedForest T)).mem_windowForks univ c.p).mpr
        ⟨mem_univ _, by simp [CompactTree.forkNodes]⟩)
  rcases (route_has_slot hR v).mp hvTree with h | h
  · exact Or.inr h
  · exact Or.inl (((base_forks c v).mp h).resolve_right hvp)

private theorem strictMixedSlot (c : Chart) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    (z : ShortOrderedZ) {t : Level} (hz : 0 < z.2) (hzt : z.2 < t) (htp : t ≤ z.1)
    {S : Spine (Name (JointName 1))} {m : ℕ} {T : Fin m → CompactTree (Name (JointName 1))}
    (hF : Frame R.tree c.p (Base c) (.inl leftName) (.inl rightName) S T)
    {i j : ℕ} (hlabels : (Finset.range 2 : Labels) = {i, j})
    {r l : Fin m} (hrl : r ≠ l) {x : Name (JointName 1)}
    (hout : OutsideOne S T i r x) (hin : Inside T j l)
    (σ : Times) (hN : 2 ≤ d.D.N) (hH : 0 ≤ d.H)
    {K B E : ℝ} (hK : 0 ≤ K) (hcoeff : ∀ τ, |d.coeff c R z.2 z.1 τ| ≤ K)
    (hrank : d.x.v ≤ cdf d.D z.1)
    (hscore : Integrable (Moving.scoreRate d.D) d.ν)
    (henergy : (∫ w in {w : Level | d.x.v ≤ cdf d.D w}, Moving.scoreRate d.D w ∂d.ν) ≤ E)
    (hearly : let a := c.set z.2 t σ (exteriorDeparture 0 S x)
      a ≤ t → (∫ y, (terminalIncrement d.D t z.1 y)^2 ∂Path.branchLaw d.D a) ≤ B) :
    let u := internalTime (T l) j
    let τ := fun w : Level => Function.update σ u w
    |∫ w, signedCoeff d c R z (τ w) * (d.phys c R (Finset.range 2) id z.2 t (τ w) -
      d.phys c R (Finset.range 2) id z.2 z.1 (τ w)) ∂d.ν| ≤
      K * (2 * d.H) * Real.sqrt B * Real.sqrt E := by
  intro u τ
  let W (w : Level) := signedCoeff d c R z (τ w)
  let γ (w : Level) := c.set z.2 t (τ w)
  let γ₀ := c.set z.2 t σ
  let S₀ := S.retimeClocks γ₀
  let C (w : Level) (b : Fin m) := (T b).retimeClocks (γ w)
  let a := γ₀ (exteriorDeparture 0 S x)
  let G := sideExteriorWeight d.D S₀ x (fun ζ => d.G z (old (sideSpin d.D S₀ ζ)))
  have huNode : u ∈ (T l).forkNodes := frame_slot hF hin
  have hu := hF.slot hR huNode
  have hp : c.p ∈ (Base c).forkNodes := (base_forks c c.p).mpr (Or.inr rfl)
  have hS (w : Level) : S.retimeClocks (γ w) = S₀ := by
    change S.retimeClocks (c.set z.2 t (Function.update σ u w)) = S.retimeClocks γ₀
    rw [chart_set_update_free c hR hu]
    exact frame_internal_retime_spine hF huNode γ₀ w
  have hLo (w : Level) :
      R.tree.retimeClocks (γ w) = physicalFork S₀ t (C w) := by
    rw [frame_current_retime hF, hS, show γ w c.p = t from chart_set_pivot c z.2 t (τ w)]
  have hHi (w : Level) :
      R.tree.retimeClocks (c.set z.2 z.1 (τ w)) = physicalFork S₀ z.1 (C w) := by
    rw [← chart_set_swap_pivot c z.2 t z.1 (τ w), hF.single_move hp]
    change (S.retimeClocks (γ w)).plug (.fork z.1 (indexedForest (C w))) = _
    rw [hS]
  have hLower (w : Level) (hw : deltaGate c R z (τ w)) : (physicalFork S₀ t (C w)).orderedForks :=
    hLo w ▸ (route_strict c hR hz hzt (τ w) (legal_between c R (τ w) hzt.le htp hw.2.1 hw.2.2)).2
  have hUpper (w : Level) (hw : deltaGate c R z (τ w)) : (physicalFork S₀ z.1 (C w)).orderedForks :=
    hHi w ▸ (route_strict c hR hz (hzt.trans_le htp) (τ w) hw.2.2).2
  have hClock (w : Level) : internalTime (C w l) j = w := by
    change ((T l).retimeClocks (γ w)).sharedLevel (markLeft j) (markRight j) = w
    rw [hin.clock (γ w)]
    change c.set z.2 t (Function.update σ u w) u = w
    rw [chart_set_free c hR hu, Function.update_self]
  have hDeparture : exteriorDeparture 0 S₀ x = a :=
    exteriorDeparture_retime S γ₀ 0 0 x hout.exterior
  have hzero (w : Level) (hw : ¬deltaGate c R z (τ w)) : W w = 0 :=
    ite_eq_right hw
  by_cases hSome : ∃ w, deltaGate c R z (τ w)
  · obtain ⟨w₀, hw₀⟩ := hSome
    have hSide := physical_frame_order S₀ t (C w₀) (hLower w₀ hw₀)
    have hat : a ≤ t := hDeparture ▸
      (exteriorDeparture_le_cut S₀ hSide.1 x).trans hSide.2.1
    have hGm := sideExteriorWeight_measurable d.D hN d.f.ht.1 S₀ hSide.1 hSide.2.1 x
      (fun ζ => d.G z (old (sideSpin d.D S₀ ζ)))
    have hGa := sideExteriorWeight_adapted d.D hN d.f.ht.1 S₀ hSide.1 hSide.2.1 x
      (fun ζ => d.G z (old (sideSpin d.D S₀ ζ)))
    have hGb := sideExteriorWeight_abs_le d.D S₀ x
      (fun ζ => d.G z (old (sideSpin d.D S₀ ζ))) (mul_nonneg (by norm_num) hH)
      (fun ζ => clip_bound d hH z.2 (old (sideSpin d.D S₀ ζ)))
    have hWm : Measurable W := (signedCoeff_measurable d c R z).comp (measurable_update σ)
    have hWb (w : Level) : |W w| ≤ K := signedCoeff_bound d c R z hK hcoeff (τ w)
    have hSupport (w : Level) (hw : ¬d.x.v ≤ cdf d.D w) : W w = 0 := by
      apply hzero
      intro he
      have hOrder := (physical_frame_order S₀ z.1 (C w) (hUpper w he)).2.2 l
      have hle := forward_sharedLevel_le (C w l) z.1 hOrder (markLeft j) (markRight j)
      change z.1 ≤ internalTime (C w l) j at hle
      rw [hClock] at hle
      exact hw (hrank.trans (Paper.parisiCDF_monotone _ hle))
    have hEq (w : Level) :
        W w * (d.phys c R (Finset.range 2) id z.2 t (τ w) -
          d.phys c R (Finset.range 2) id z.2 z.1 (τ w)) =
        -(W w * mixedArmPairing d.D hN d.f.ht.1 a t z.1 G w) := by
      by_cases hw : deltaGate c R z (τ w)
      · have hn : (physicalFork S₀ t (C w)).labels.Nodup := by
          rw [← hLo, CompactTree.retime_labels]
          exact hF.names
        have htOut : OutsideOne S₀ (C w) i r x := by
          rw [← hS w]
          exact hout.retime (γ w)
        have hpair := productMoment_mixed d.D hN d.f.ht.1 htp (hLower w hw) (hUpper w hw) hn
          (d.G z) (clip_side d c hF γ₀ z.2) (clip_bound d hH z.2) hrl htOut (hin.retime (γ w))
        change _ = mixedArmPairing d.D hN d.f.ht.1 (exteriorDeparture 0 S₀ x) t z.1 G
          (internalTime (C w l) j) at hpair
        rw [hDeparture, hClock] at hpair
        change W w * (endpointProductMoment d.D d.f.ht.1 id (d.G z) (Finset.range 2)
          (R.tree.retimeClocks (γ w)) -
          endpointProductMoment d.D d.f.ht.1 id (d.G z) (Finset.range 2)
            (R.tree.retimeClocks (c.set z.2 z.1 (τ w)))) = _
        rw [hlabels, hLo, hHi,
          endpointProductMoment_ordered d.D d.f.ht.1 id _ _ _ (hLower w hw),
          endpointProductMoment_ordered d.D d.f.ht.1 id _ _ _ (hUpper w hw)]
        simp only [id_eq]
        change W w * (productMoment d.D d.f.ht.1 (d.G z) {i, j} (physicalFork S₀ t (C w)) -
          productMoment d.D d.f.ht.1 (d.G z) {i, j} (physicalFork S₀ z.1 (C w))) = _
        rw [← hpair]
        ring
      · rw [hzero w hw, zero_mul, zero_mul, neg_zero]
    change |∫ w, W w * _ ∂d.ν| ≤ _
    simp_rw [hEq, integral_neg, abs_neg]
    exact signedMixed_price d.D hN d.f.ht.1 hat htp hGm hGa
      (mul_nonneg (by norm_num) hH) hGb hWm hK hWb hSupport hscore henergy (hearly hat)
  · have hW (w : Level) : W w = 0 := hzero w (fun hw => hSome ⟨w, hw⟩)
    change |∫ w, W w * _ ∂d.ν| ≤ _
    simp only [hW, zero_mul, integral_zero, abs_zero]
    positivity

private theorem lowerDiagonal (c : Chart) (R : ShortOrderedRoute) (z : ShortOrderedZ)
    (hz : z.2 < z.1) (hH : 0 ≤ d.H) (u : Level) (σ : Times) {K M : ℝ}
    (hK : 0 ≤ K) (hcoeff : ∀ τ, |d.coeff c R z.2 z.1 τ| ≤ K)
    (hstrict : ∀ t ∈ Ioc z.2 z.1,
      |∫ w : Level, signedCoeff d c R z (Function.update σ u w) *
        (d.phys c R (Finset.range 2) id z.2 t (Function.update σ u w) -
          d.phys c R (Finset.range 2) id z.2 z.1 (Function.update σ u w)) ∂d.ν| ≤ M) :
    |integrateSlots d.ν (d.delta c R (Finset.range 2) Prod.fst z) [u] σ| ≤ M := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  let _ : NeBot (𝓝[>] z.2) := nhdsGT_neBot_of_exists_gt ⟨z.1, hz⟩
  let τ (w : Level) := Function.update σ u w
  let F (t w : Level) := signedCoeff d c R z (τ w) *
    (d.phys c R (Finset.range 2) id z.2 t (τ w) - d.phys c R (Finset.range 2) id z.2 z.1 (τ w))
  have hlim : Tendsto (fun t => ∫ w, F t w ∂d.ν) (𝓝[>] z.2) (𝓝 (∫ w, F z.2 w ∂d.ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K * (8 * d.H + 8 * d.H))
      (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun w => ?_)
      (integrable_const _) (.of_forall fun w => ?_)
    · exact (((signedCoeff_measurable d c R z).mul
        ((phys_measurable d c R z.2 t).sub (phys_measurable d c R z.2 z.1))).comp
        (measurable_update σ)).aestronglyMeasurable
    · change ‖signedCoeff d c R z (τ w) * _‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (signedCoeff d c R z (τ w))]
      exact mul_le_mul (signedCoeff_bound d c R z hK hcoeff (τ w))
        ((norm_sub_le _ _).trans (add_le_add (phys_bound d hH c R z.2 t (τ w))
          (phys_bound d hH c R z.2 z.1 (τ w)))) (norm_nonneg _) hK
    · have hc : Continuous (fun t => F t w) :=
        continuous_const.mul ((phys_continuous d c R z.2 (τ w)).sub continuous_const)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  change |∫ w : Level, d.delta c R (Finset.range 2) Prod.fst z (τ w) ∂d.ν| ≤ M
  simp_rw [delta_eq]
  have hmem : ∀ᶠ t in 𝓝[>] z.2, t ∈ Ioc z.2 z.1 := Ioc_mem_nhdsGT hz
  exact le_of_tendsto hlim.abs (hmem.mono hstrict)

private theorem pricedFork (k : ℕ) (hG : d.Good k) (hScalar : d.Scalar k)
    (c : Chart) (R : ShortOrderedRoute) (hR : R ∈ c.panels)
    {S : Spine (Name (JointName 1))} {m : ℕ} {T : Fin m → CompactTree (Name (JointName 1))}
    (hF : Frame R.tree c.p (Base c) (.inl leftName) (.inl rightName) S T)
    {i j : ℕ} (hlabels : (Finset.range 2 : Labels) = {i, j})
    {r l : Fin m} (hrl : r ≠ l) {x : Name (JointName 1)}
    (hout : OutsideOne S T i r x) (hin : Inside T j l) :
    ∃ u ∈ R.freeSlots, ∃ v, u ≠ v ∧ (v = c.q ∨ v ∈ R.freeSlots) ∧
      ∀ᵐ z ∂d.χ, ∀ σ, Regular (d.delta c R (Finset.range 2) Prod.fst z) ∧
        |integrateSlots d.ν (d.delta c R (Finset.range 2) Prod.fst z) [u] σ| ≤
          (k : ℝ)^3 * d.H * Real.sqrt (d.P k) *
            Real.sqrt (if v = c.q then d.T z.2 else earlierSquareEnvelope d.D (d.u k) (σ v)) := by
  let u := internalTime (T l) j
  let v := exteriorDeparture 0 S x
  have hu := hF.slot hR (frame_slot hF hin)
  have huv : u ≠ v := (exteriorDeparture_ne_active_split hF hout.exterior hin).symm
  have hv := exteriorSlot c hR hF hout.exterior
  refine ⟨u, hu, v, huv, hv, ?_⟩
  have hkLarge := hG.geom.large
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hN : 2 ≤ d.D.N := by
    have hm := d.f.hm
    rw [d.f.size]
    omega
  have hH : 0 ≤ d.H := mul_nonneg (radius_pos d.D.positiveSize).le
    (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  have hu0 : 0 < d.u k := div_pos (SKUpper.Geometry.bandValue_pos d.D d.x.i) hkpos
  have hu1 : d.u k < 1 := (div_lt_one hkpos).mpr
    ((show d.x.v ≤ 1 from d.x.band).trans_lt (by linarith))
  have hOrder : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    (d.pair.actual.pair.mono fun _ h => h.1).filter_mono (ae_mono d.pair.history.dominated)
  have hDom : d.χ.map Prod.snd ≤ d.x.η := hG.geom.dom false
  have hMap : ∀ᵐ q : Level ∂d.χ.map Prod.snd, 0 < q ∧ d.x.v ≤ cdf d.D q ∧
      d.u k ≤ (q : ℝ) ∧ d.u k ≤ cdf d.D ((q : ℝ) / 2) :=
    (hG.geom.carrier.filter_mono (ae_mono hDom)).mono fun _ h =>
      ⟨h.1.1.1, h.2.1.2.2, h.2.2.1, h.2.2.2.1⟩
  have hInputs : ∀ᵐ z ∂d.χ, 0 < z.2 ∧ d.x.v ≤ cdf d.D z.2 ∧
      d.u k ≤ (z.2 : ℝ) ∧ d.u k ≤ cdf d.D ((z.2 : ℝ) / 2) :=
    ae_of_ae_map measurable_snd.aemeasurable hMap
  filter_upwards [hOrder, hInputs, hScalar c (by simp) R hR] with z hz hzInput hSc
  obtain ⟨hzPos, hzRank, hCoord, hCDF⟩ := hzInput
  have hcoeff (σ : Times) : |d.coeff c R z.2 z.1 σ| ≤ k := (hSc z.1 ⟨hz.le, le_rfl⟩ σ).1
  have hpRank := hzRank.trans (Paper.parisiCDF_monotone d.D.profile.val (show (z.2 : ℝ) ≤ z.1 from hz.le))
  intro σ
  refine ⟨delta_regular d hH c R z hkpos.le hcoeff, ?_⟩
  let B := if v = c.q then 4 * d.T z.2 else earlierSquareEnvelope d.D (d.u k) (σ v)
  let B₀ := if v = c.q then d.T z.2 else earlierSquareEnvelope d.D (d.u k) (σ v)
  have hEarlier (t : Level) (ht : t ∈ Ioc z.2 z.1) :
      let a := c.set z.2 t σ v
      a ≤ t → (∫ y, (terminalIncrement d.D t z.1 y)^2 ∂Path.branchLaw d.D a) ≤ B := by
    dsimp only
    by_cases hvq : v = c.q
    · rw [hvq, chart_set_old, show B = 4 * d.T z.2 from ite_eq_left hvq]
      exact fun h => terminalIncrement_earlier_thermal d.D hN d.f.ht.1 h ht.2
    · rw [chart_set_free c hR (hv.resolve_left hvq), show B = _ from ite_eq_right hvq]
      intro h
      exact earlierSquareEnvelope_bound d.D hN d.f.ht.1 h ht.2 hu0 hu1
        (hCoord.trans ht.1.le)
        (hCDF.trans (Paper.parisiCDF_monotone _ (div_le_div_of_nonneg_right ht.1.le (by norm_num))))
  have hprice : |integrateSlots d.ν (d.delta c R (Finset.range 2) Prod.fst z) [u] σ| ≤
      (k : ℝ) * (2 * d.H) * Real.sqrt B * Real.sqrt (d.P k) := by
    apply lowerDiagonal d c R z hz hH u σ hkpos.le hcoeff
    intro t ht
    exact strictMixedSlot d c hR z hzPos ht.1 ht.2 hF hlabels hrl hout hin σ hN hH hkpos.le
      hcoeff hpRank hG.tail.later.1 hG.tail.later.2 (hEarlier t ht)
  have hB : Real.sqrt B ≤ 2 * Real.sqrt B₀ := by
    by_cases hvq : v = c.q
    · simp only [B, B₀, hvq, ite_true]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num]
    · simp only [B, B₀, hvq, ite_false]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
  have h4k : 4 * (k : ℝ) ≤ (k : ℝ)^3 := by
    have h4 : (4 : ℝ) ≤ (k : ℝ)^2 := by
      calc
        (4 : ℝ) = (2 : ℝ)^2 := by norm_num
        _ ≤ (k : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hk2 2
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right h4 hkpos.le
  calc
    _ ≤ (k : ℝ) * (2 * d.H) * Real.sqrt B * Real.sqrt (d.P k) := hprice
    _ ≤ (k : ℝ) * (2 * d.H) * (2 * Real.sqrt B₀) * Real.sqrt (d.P k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (Real.sqrt_nonneg _)
    _ = (4 * (k : ℝ)) * d.H * Real.sqrt (d.P k) * Real.sqrt B₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4k hH) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end ChartData

public theorem ShortOrderedOneSlot : SKSharp.ShortOrderedOneSlotStatement := by
  intro s
  apply Eventually.of_forall
  intro k
  apply Eventually.of_forall
  intro n d _ hG hScalar e R ho f he
  obtain ⟨r, l, hrl, h⟩ := he
  rcases h with ⟨x, hout, hin⟩ | ⟨x, hin, hout⟩
  · exact pricedFork d k hG hScalar e.c R ho.1 f.frame e.pool hrl hout hin
  · exact pricedFork d k hG hScalar e.c R ho.1 f.frame
      (e.pool.trans (Finset.pair_comm _ _)) hrl.symm hout hin

end

end SKSharp.Short.Proofs
