module
public import SX.Short.Statements.OrderedPanels
import HeatCubicFrozen
import HeatCubicPanelIntegrate
import ShortMixedStampedLinear

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale
open SKSharp.Path
open scoped Classical

noncomputable section

variable {s : ShortScope} {n a : ℕ}
variable (d : ShortOrderedData s n) (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels)

private theorem clip_measurable (b : ℝ) : Measurable (SKUpper.clip b) := by
  unfold SKUpper.clip
  exact (continuous_const.max (continuous_const.min continuous_id)).measurable

private theorem clocks_measurable {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => c.set x.1.2 (p x.1) x.2) := by
  have h₀ : Measurable (fun x : ShortOrderedZ × Times => Function.update x.2 0 (0 : Level)) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_const)
  have h₁ : Measurable (fun x : ShortOrderedZ × Times =>
      Function.update (Function.update x.2 0 (0 : Level)) 1 (1 : Level)) :=
    measurable_update'.comp (h₀.prodMk measurable_const)
  have hq : Measurable (fun x : ShortOrderedZ × Times =>
      Function.update (Function.update (Function.update x.2 0 (0 : Level)) 1 (1 : Level)) c.q x.1.2) :=
    measurable_update'.comp (h₁.prodMk measurable_fst.snd)
  exact measurable_update'.comp (hq.prodMk (hp.comp measurable_fst))

private theorem draw_allows_measurable (e : Draw) : MeasurableSet {τ : Times | e.Allows τ} := by
  cases e with
  | stay | join => simp [Draw.Allows]
  | birth u q p =>
    exact (Draw.measurableDomain q p).preimage (measurable_id.prodMk (measurable_pi_apply u))

private theorem legal_measurable {p : ShortOrderedZ → Level} (hp : Measurable p) :
    MeasurableSet {x : ShortOrderedZ × Times | c.legal R x.1.2 (p x.1) x.2} := by
  have h (draws : List Draw) : MeasurableSet {τ : Times | ∀ e ∈ draws, e.Allows τ} := by
    induction draws with
    | nil => simp
    | cons e draws ih =>
      simpa only [List.forall_mem_cons, Set.ofPred_and] using (draw_allows_measurable e).inter ih
  exact (h R.draws).preimage (clocks_measurable c hp)

private theorem hit_measurable :
    MeasurableSet {x : ShortOrderedZ × Times | ShortOrderedChart.hit R x.1 x.2} := by
  have he : {x : ShortOrderedZ × Times | ShortOrderedChart.hit R x.1 x.2} =
      ⋃ r ∈ R.freeSlots.toFinset, {x : ShortOrderedZ × Times | x.2 r ∈ Icc x.1.2 x.1.1} := by
    ext x
    simp only [ShortOrderedChart.hit, mem_ofPred_eq, mem_iUnion, List.mem_toFinset, exists_prop]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun r _ => ?_
  have hr : Measurable (fun x : ShortOrderedZ × Times => x.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  exact (measurableSet_le (α := Level) measurable_fst.snd hr).inter
    (measurableSet_le (α := Level) hr measurable_fst.fst)

private theorem coefficient_regular (hR : R ∈ c.panels) :
    Regular (fun τ : Times => R.factor d.weights τ * scalarFactor d.Q d.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (Finset.range a) (R.tree.retimeClocks τ)) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have h := scalar_admissible d.Q d.D.profile.val
    (Heat.Sites.pair (O := JointName 1) (none, false) (none, true))
    (fun w => (pair_abs (none, false) (none, true) w).le) (Finset.range a)
  obtain ⟨B, hB, hb⟩ := h.bdd
  exact R.regular_panel (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν) h.scalar_treeMeasurable hB hb hR

private theorem coeff_measurable (hR : R ∈ c.panels) {p : ShortOrderedZ → Level}
    (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => d.coeff c R x.1.2 (p x.1) x.2) :=
  (coefficient_regular d c R hR).meas.comp (clocks_measurable c hp)

private theorem coeff_zero {q p : Level} {σ : Times} (h : ¬c.legal R q p σ) :
    d.coeff c R q p σ = 0 := by
  unfold ShortOrderedData.coeff
  dsimp only
  rw [R.factor_eq, ite_eq_right (show ¬R.allowed (c.set q p σ) from h), zero_mul]

private theorem phys_measurable {φ : ℝ → ℝ} (hφ : Measurable φ)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => d.phys c R I φ x.1.2 (p x.1) x.2) := by
  have hm : Measurable (expectedSelfOverlap d.D) :=
    (continuous_vectorMeanOverlap d.D.profile.val d.D.β (oldTime d.D) d.D.s (oldTimeBound d.D)).measurable
  have hG (w : JointName 1 → Configuration d.D.N) :
      Measurable (fun z : ShortOrderedZ => shortTieClip d.D d.H z.2 w) := by
    unfold shortTieClip centeredPairClipAt
    exact ((clip_measurable d.H).comp (measurable_const.sub (hm.comp measurable_snd))).sub
      ((clipMeanAt_measurable d.D d.f.ht.1 d.H).comp measurable_snd)
  have h := endpointProductMoment_measurable d.D d.f.ht.1 φ hφ
    (fun z : ShortOrderedZ => shortTieClip d.D d.H z.2) hG I
  exact (times_family_eval _ h R.tree).comp (measurable_fst.prodMk (clocks_measurable c hp))

private theorem phys_bound (hH : 0 ≤ d.H) {φ : ℝ → ℝ} (hφ : ∀ x, |x| ≤ 2 → |φ x| ≤ 2)
    (q p : Level) (σ : Times) :
    ‖d.phys c R I φ q p σ‖ ≤ (2 * d.H) * 2 ^ I.card :=
  endpointProductMoment_bound d.D d.f.ht.1 φ (by norm_num) (by positivity) hφ _
    (fun _ => centeredPairClipAt_bound d.D hH q _ _) I _

private theorem clipIns_measurable : Measurable (d.clipIns I.card) := by
  unfold ShortOrderedData.clipIns
  split
  · exact measurable_id
  · exact clip_measurable d.cut

private theorem clipIns_bound (hcut : 0 ≤ d.cut) (x : ℝ) (hx : |x| ≤ 2) :
    |d.clipIns I.card x| ≤ 2 := by
  unfold ShortOrderedData.clipIns
  split
  · exact hx
  · exact (clip_abs_le_input hcut).trans hx

private def panelIntegrand (p : ShortOrderedZ → Level) (z : ShortOrderedZ) (σ : Times) :=
  d.coeff c R z.2 (p z) σ * d.phys c R I id z.2 (p z) σ

private theorem panel_regular (hR : R ∈ c.panels) (hH : 0 ≤ d.H)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => panelIntegrand d c R I p x.1 x.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ShortOrderedZ × Times, ‖panelIntegrand d c R I p x.1 x.2‖ ≤ C := by
  refine ⟨(coeff_measurable d c R hR hp).mul (phys_measurable d c R I measurable_id hp), ?_⟩
  obtain ⟨B, hB, hb⟩ := (coefficient_regular d c R hR).bound
  refine ⟨B * ((2 * d.H) * 2 ^ I.card), by positivity, fun x => ?_⟩
  rw [panelIntegrand, norm_mul]
  exact mul_le_mul (hb _) (phys_bound d c R I hH (fun _ hx => hx) _ _ _) (norm_nonneg _) hB

private theorem delta_regular (hR : R ∈ c.panels) (hH : 0 ≤ d.H) (hcut : 0 ≤ d.cut)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => d.delta c R I p x.1 x.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ShortOrderedZ × Times, ‖d.delta c R I p x.1 x.2‖ ≤ C := by
  refine ⟨?_, ?_⟩
  · unfold ShortOrderedData.delta
    exact Measurable.ite
      ((hit_measurable R).compl.inter
        ((legal_measurable c R measurable_snd).inter (legal_measurable c R hp)))
      ((coeff_measurable d c R hR hp).mul
        ((phys_measurable d c R I (clipIns_measurable d I) measurable_snd).sub
          (phys_measurable d c R I (clipIns_measurable d I) hp))) measurable_const
  · obtain ⟨B, hB, hb⟩ := (coefficient_regular d c R hR).bound
    let P : ℝ := (2 * d.H) * 2 ^ I.card
    have hP : 0 ≤ P := by unfold P; positivity
    have hphys := phys_bound d c R I hH (clipIns_bound d I hcut)
    refine ⟨B * (P + P), by positivity, fun x => ?_⟩
    unfold ShortOrderedData.delta
    split
    · rw [norm_mul]
      exact mul_le_mul (hb _) ((norm_sub_le _ _).trans (add_le_add (hphys _ _ _) (hphys _ _ _)))
        (norm_nonneg _) hB
    · rw [norm_zero]
      positivity

private theorem placement_integrable {Z : Type*} [MeasurableSpace Z]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (χ : Measure Z) [IsFiniteMeasure χ]
    (slots : List ClockLevel) (F : Z × Times → ℝ)
    (h : Measurable F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun z => integrateSlots ν (fun σ => F (z, σ)) slots id) χ ∧
      ∀ z, Regular (fun σ => F (z, σ)) := by
  obtain ⟨hm, C, hC, hb⟩ := h
  refine ⟨?_, fun z => ⟨hm.comp (measurable_const.prodMk measurable_id), C, hC, fun σ => hb (z, σ)⟩⟩
  have hI := (measurable_integrateSlots_family ν slots F hm).comp
    ((measurable_id (α := Z)).prodMk (measurable_const (a := (id : Times))))
  exact Integrable.of_bound hI.aestronglyMeasurable (ν.real univ ^ slots.length * C)
    (.of_forall fun z => integrateSlots_norm_le ν slots _ hC (fun σ => hb (z, σ)) id)

private theorem replica_second_eq (D : Trial) (q : Level) :
    replicaMoment D q 1 2 = evenReplicaCharge D 1 q :=
  replicaMoment_even_eq D 1 q

private theorem replica_second_nonneg (D : Trial) (q : Level) :
    0 ≤ replicaMoment D q 1 2 :=
  (replica_second_eq D q).symm ▸ evenReplicaCharge_nonneg D 1 q

private theorem envelope_nonneg (hcut : 0 ≤ d.cut) (q : Level) (σ : Times) :
    0 ≤ d.envelope R I q σ := by
  unfold ShortOrderedData.envelope
  refine Finset.sum_nonneg fun i _ => ?_
  dsimp only
  split
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (pow_nonneg hcut _) (replica_second_nonneg d.D _)

private theorem envelope_regular (q : Level) : Regular (d.envelope R I q) := by
  unfold ShortOrderedData.envelope
  refine regular_finsetSum _ _ fun i _ => ?_
  let t := R.tree.sharedLevel (mark i false) (mark i true)
  let f (σ : Times) := if t ∈ R.freeSlots then σ t else q
  change Regular (fun σ => if I.card = 1 then Real.sqrt (replicaMoment d.D (f σ) 1 2)
    else d.cut ^ (I.card - 2) * replicaMoment d.D (f σ) 1 2)
  have hf : Measurable f := by
    unfold f
    split
    · exact measurable_pi_apply t
    · exact measurable_const
  have hV : Regular (fun σ => replicaMoment d.D (f σ) 1 2) := by
    simp only [replica_second_eq]
    exact ⟨(evenReplicaCharge_measurable d.D d.f.ht.1 1).comp hf, 4, by norm_num, fun σ => by
      exact (evenReplicaCharge_bound d.D 1 (f σ)).trans_eq (by norm_num)⟩
  by_cases hj : I.card = 1
  · simpa only [ite_eq_left hj] using regular_sqrt hV
  · simpa only [ite_eq_right hj] using regular_mul (regular_const (d.cut ^ (I.card - 2))) hV

private theorem strip_regular (z : ShortOrderedZ) : Regular (d.strip R I z) := by
  have hh : MeasurableSet {σ : Times | ShortOrderedChart.hit R z σ} :=
    (hit_measurable R).preimage (measurable_const.prodMk measurable_id)
  have h : Regular (fun σ => if ShortOrderedChart.hit R z σ then 1 else 0) := by
    refine ⟨Measurable.ite hh measurable_const measurable_const, 1, zero_le_one, fun σ => ?_⟩
    split <;> simp
  exact regular_mul ((regular_const d.H).add h) (envelope_regular d R I z.2)

private theorem endpoint_product_bound {A X U K E T : ℝ} (hK : 0 ≤ K)
    (hA : |A| ≤ K) (hU : |U| ≤ E) (hX : |X - U| ≤ T) :
    |A * X| ≤ K * E + K * T := by
  have hx : |X| ≤ E + T := by
    calc
      |X| = |U + (X - U)| := by rw [show U + (X - U) = X by ring]
      _ ≤ |U| + |X - U| := abs_add_le _ _
      _ ≤ E + T := add_le_add hU hX
  rw [abs_mul, ← mul_add]
  exact mul_le_mul hA hx (abs_nonneg _) hK

private theorem common_coefficient_bound {A B X Y U V K H E T : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hA : |A| ≤ K) (hB : |B| ≤ K)
    (hm : |A - B| ≤ K * H) (hU : |U| ≤ K * H * E)
    (hx : |X - U| ≤ T) (hy : |Y - V| ≤ T) :
    |A * X - B * Y - B * (U - V)| ≤ K ^ 2 * H * (H * E) + 2 * K * T := by
  rw [show A * X - B * Y - B * (U - V) = (A - B) * U + (A * (X - U) - B * (Y - V)) by ring]
  calc
    _ ≤ |(A - B) * U| + (|A * (X - U)| + |B * (Y - V)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ K * H * (K * H * E) + (K * T + K * T) := by
      rw [abs_mul, abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hm hU (abs_nonneg _) (mul_nonneg hK hH))
        (add_le_add (mul_le_mul hA hx (abs_nonneg _) hK) (mul_le_mul hB hy (abs_nonneg _) hK))
    _ = _ := by ring

private theorem slot_residual_bound {A B X Y U V K H E T : ℝ} {hit lower upper : Prop}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hA : |A| ≤ K) (hB : |B| ≤ K)
    (hmove : ¬hit → (lower ↔ upper) ∧ |A - B| ≤ K * H)
    (ha : ¬lower → A = 0) (hb : ¬upper → B = 0)
    (hlo : lower → |U| ≤ K * H * E ∧ |X - U| ≤ T)
    (hup : upper → |V| ≤ K * H * E ∧ |Y - V| ≤ T) :
    |A * X - B * Y - (if ¬hit ∧ lower ∧ upper then B * (U - V) else 0)| ≤
      (2 * K ^ 2 * H) * ((H + if hit then 1 else 0) * E) + 2 * K * T := by
  by_cases hh : hit
  · have endpoint {C Z W : ℝ} {legal : Prop} (hC : |C| ≤ K) (hz : ¬legal → C = 0)
        (hphys : legal → |W| ≤ K * H * E ∧ |Z - W| ≤ T) :
        |C * Z| ≤ K * (K * H * E) + K * T := by
      by_cases hl : legal
      · exact endpoint_product_bound hK hC (hphys hl).1 (hphys hl).2
      · rw [hz hl, zero_mul, abs_zero]
        positivity
    rw [ite_eq_right (fun h => h.1 hh), sub_zero, ite_eq_left hh]
    calc
      _ ≤ (K * (K * H * E) + K * T) + (K * (K * H * E) + K * T) :=
        (abs_sub _ _).trans (add_le_add (endpoint hA ha hlo) (endpoint hB hb hup))
      _ = (2 * K ^ 2 * H) * E + 2 * K * T := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hH hE]) (by positivity)) le_rfl
  · obtain ⟨hlegal, hdiff⟩ := hmove hh
    rw [ite_eq_right hh, add_zero]
    by_cases hl : lower
    · have hu := hlegal.mp hl
      rw [ite_eq_left ⟨hh, hl, hu⟩]
      exact (common_coefficient_bound hK hH hA hB hdiff (hlo hl).1 (hlo hl).2 (hup hu).2).trans
        (by nlinarith only [show 0 ≤ K ^ 2 * H * (H * E) by positivity])
    · have hu : ¬upper := fun e => hl (hlegal.mpr e)
      rw [ite_eq_right (fun h => hl h.2.1), ha hl, hb hu, zero_mul, zero_mul, sub_zero, sub_zero, abs_zero]
      positivity

private theorem slot_residual_ae (k : ℕ) (hH : 0 ≤ d.H) (hcut : 0 ≤ d.cut)
    (hT : 0 ≤ d.H * d.x.r ^ 10) (hscalar : d.Scalar k) (hphysical : d.Physical k)
    (hiso : ShortOrderedData.isolates I.card I c R) {p : ShortOrderedZ → Level}
    (hp : d.between p) (hq : d.between Prod.snd) :
    ∀ᵐ z ∂d.χ, SlotsAE d.ν (fun σ =>
      |panelIntegrand d c R I Prod.snd z σ - panelIntegrand d c R I p z σ - d.delta c R I p z σ| ≤
        (2 * (k : ℝ) ^ 2 * d.H) * d.strip R I z σ + 2 * k * (d.H * d.x.r ^ 10)) R.freeSlots id := by
  filter_upwards [hscalar c hiso.1 R hiso.2.1, hphysical c R I hiso Prod.snd hq,
    hphysical c R I hiso p hp, hp.2, hq.2] with z hcoeff hlower hupper hpz hqz
  refine (SlotsAE.and R.freeSlots id hlower hupper).mono R.freeSlots id ?_
  intro σ hphys
  have h₀ := (hcoeff z.2 hqz σ).1
  have h₁ := hcoeff (p z) hpz σ
  have he : (if I.card ≤ 2 then 0 else d.H * d.x.r ^ 10) ≤ d.H * d.x.r ^ 10 := by
    split
    · exact hT
    · exact le_rfl
  unfold panelIntegrand ShortOrderedData.delta ShortOrderedData.strip
  refine slot_residual_bound (Nat.cast_nonneg k) hH (envelope_nonneg d R I hcut z.2 σ)
    hT h₀ h₁.1 h₁.2 (fun h => coeff_zero d c R h) (fun h => coeff_zero d c R h) ?_ ?_
  · intro h
    exact ⟨(hphys.1 h).1, (hphys.1 h).2.trans he⟩
  · intro h
    exact ⟨(hphys.2 h).1, (hphys.2 h).2.trans he⟩

private theorem free_mass_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, freeMeasure, parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem integrate_slots_abs_le_ae (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (slots : List ClockLevel) (σ : Times) {F G : Times → ℝ} (hF : Regular F) (hG : Regular G)
    (h : SlotsAE ν (fun τ => |F τ| ≤ G τ) slots σ) :
    |integrateSlots ν F slots σ| ≤ integrateSlots ν G slots σ := by
  induction slots generalizing σ with
  | nil => exact h
  | cons u slots ih =>
    change ∀ᵐ r ∂ν, SlotsAE ν _ slots (Function.update σ u r) at h
    simp only [integrateSlots]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae ((hF.integrateSlots ν slots).integrable σ u).abs
        ((hG.integrateSlots ν slots).integrable σ u) (h.mono fun r hr => ih (Function.update σ u r) hr))

private theorem integrate_slots_bound (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) (slots : List ClockLevel) (σ : Times) {F G : Times → ℝ}
    (hF : Regular F) (hG : Regular G) {C T : ℝ} (hT : 0 ≤ T)
    (h : SlotsAE ν (fun τ => |F τ| ≤ C * G τ + T) slots σ) :
    |integrateSlots ν F slots σ| ≤ C * integrateSlots ν G slots σ + T := by
  have hc := regular_mul (regular_const C) hG
  refine (integrate_slots_abs_le_ae ν slots σ hF (hc.add (regular_const T)) h).trans ?_
  rw [integrateSlots_add ν slots _ _ hc (regular_const T),
    integrateSlots_factor ν slots (fun _ => C) G (fun _ _ _ _ => rfl), integrateSlots_constant]
  exact add_le_add le_rfl (mul_le_of_le_one_left hT (pow_le_one₀ measureReal_nonneg hν))

private theorem listAbs_bound {Z : Type*} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    (hχ : χ.real univ ≤ 2) {F G : Z → ℝ} (hF : Integrable F χ) (hG : Integrable G χ)
    {C T P : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hG' : listAbs χ G ≤ P)
    (h : ∀ᵐ z ∂χ, |F z| ≤ C * |G z| + T) :
    listAbs χ F ≤ C * P + 2 * T := by
  have hCG : Integrable (fun z => C * |G z|) χ := hG.abs.const_mul C
  calc
    listAbs χ F ≤ ∫ z, (C * |G z| + T) ∂χ :=
      integral_mono_ae hF.abs (hCG.add (integrable_const T)) h
    _ = C * listAbs χ G + χ.real univ * T := by
      rw [listAbs, integral_add hCG (integrable_const T), integral_const_mul, integral_const, smul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hG' hC) (mul_le_mul_of_nonneg_right hχ hT)

private theorem absorb_constants {K W H M E : ℝ} (hk : 4 ≤ K) (hkW : K ≤ W)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    (2 * K ^ 2 * H) * (K * H * M) + 2 * (2 * K * E) ≤
      W ^ 5 * H ^ 2 * M + W ^ 5 * E := by
  have hk₀ : 0 ≤ K := by linarith only [hk]
  have hW : 1 ≤ W := by linarith only [hk, hkW]
  have hmain : 2 * K ^ 3 ≤ W ^ 5 := calc
    _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [hk]) (pow_nonneg hk₀ _)
    _ = K ^ 4 := by ring
    _ ≤ W ^ 4 := pow_le_pow_left₀ hk₀ hkW 4
    _ ≤ W ^ 5 := pow_le_pow_right₀ hW (by decide)
  have herr : 4 * K ≤ W ^ 5 := calc
    _ ≤ K * K := mul_le_mul_of_nonneg_right hk hk₀
    _ = K ^ 2 := by ring
    _ ≤ W ^ 2 := pow_le_pow_left₀ hk₀ hkW 2
    _ ≤ W ^ 5 := pow_le_pow_right₀ hW (by decide)
  calc
    _ = (2 * K ^ 3) * (H ^ 2 * M) + (4 * K) * E := by ring
    _ ≤ W ^ 5 * (H ^ 2 * M) + W ^ 5 * E :=
      add_le_add (mul_le_mul_of_nonneg_right hmain (mul_nonneg (pow_nonneg hH _) hM))
        (mul_le_mul_of_nonneg_right herr hE)
    _ = _ := by ring

public theorem ShortOrderedOmit : SKSharp.ShortOrderedOmitStatement := by
  intro s n d k hgood hscalar hphysical hsweep a c R I hiso p hp
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let _ : IsFiniteMeasure d.χ := hgood.geom.finite
  have hR := hiso.2.1
  have hr : 0 ≤ d.x.r := (radius_pos d.D.positiveSize).le
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  have hcut : 0 ≤ d.cut := Real.rpow_nonneg hr _
  have hE : 0 ≤ d.H * d.x.r ^ 10 := mul_nonneg hH (pow_nonneg hr _)
  have hq : d.between Prod.snd :=
    ⟨measurable_snd, hp.2.mono fun _ hz => ⟨le_rfl, hz.1.trans hz.2⟩⟩
  obtain ⟨hlower, hlowerReg⟩ := placement_integrable d.ν d.χ R.freeSlots _
    (panel_regular d c R I hR hH measurable_snd)
  obtain ⟨hupper, hupperReg⟩ := placement_integrable d.ν d.χ R.freeSlots _
    (panel_regular d c R I hR hH hp.1)
  obtain ⟨hchange, hchangeReg⟩ := placement_integrable d.ν d.χ R.freeSlots _
    (delta_regular d c R I hR hH hcut hp.1)
  have hOmitted : Integrable (d.omitted c R I p) d.χ := (hlower.sub hupper).sub hchange
  refine ⟨hupper, hchange, hOmitted, ?_⟩
  let C : ℝ := 2 * (k : ℝ) ^ 2 * d.H
  let T : ℝ := 2 * (k : ℝ) * (d.H * d.x.r ^ 10)
  let S (z : ShortOrderedZ) := integrateSlots d.ν (d.strip R I z) R.freeSlots id
  let M : ℝ := if I.card = 1 then Real.sqrt d.D₂ else d.cut ^ (I.card - 2) * d.D₂
  have hC : 0 ≤ C := by unfold C; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hbound : ∀ᵐ z ∂d.χ, |d.omitted c R I p z| ≤ C * |S z| + T := by
    filter_upwards [slot_residual_ae d c R I k hH hcut hE hscalar hphysical hiso hp hq] with z hz
    let L := panelIntegrand d c R I Prod.snd z
    let U := panelIntegrand d c R I p z
    let Δ := d.delta c R I p z
    have hLU : Regular (fun σ => L σ - U σ) := regular_sub (hlowerReg z) (hupperReg z)
    have heq : d.omitted c R I p z =
        integrateSlots d.ν (fun σ => L σ - U σ - Δ σ) R.freeSlots id := by
      rw [integrateSlots_sub d.ν _ _ _ hLU (hchangeReg z),
        integrateSlots_sub d.ν _ L U (hlowerReg z) (hupperReg z)]
      rfl
    rw [heq]
    exact (integrate_slots_bound d.ν (free_mass_le_one d.D) R.freeSlots id
      (regular_sub hLU (hchangeReg z)) (strip_regular d R I z) hT hz).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self (S z)) hC) le_rfl)
  have hS : d.Cost S (k * d.H * M) := hsweep c R I hiso
  have hχ : d.χ.real univ ≤ 2 := calc
    _ ≤ 2 * d.x.v := hgood.geom.small
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left d.x.band (by norm_num)
    _ = 2 := mul_one 2
  have hD₂ : 0 ≤ d.D₂ := integral_nonneg (replica_second_nonneg d.D)
  have hM : 0 ≤ M := by
    unfold M
    split
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg (pow_nonneg hcut _) hD₂
  have hk : (4 : ℝ) ≤ k := by
    exact_mod_cast (show 4 ≤ k from (by decide : 4 ≤ 100000).trans hgood.geom.large)
  have hkW : (k : ℝ) ≤ d.W k :=
    le_mul_of_one_le_right (Nat.cast_nonneg k)
      (by linarith only [Real.log_nonneg d.x.one])
  calc
    _ ≤ C * (k * d.H * M) + 2 * T :=
      listAbs_bound hχ hOmitted hS.1 hC hT hS.2 hbound
    _ ≤ (d.W k) ^ 5 * d.H ^ 2 * M + (d.W k) ^ 5 * (d.H * d.x.r ^ 10) :=
      absorb_constants hk hkW hH hM hE
    _ = d.err k I.card := by
      unfold M ShortOrderedData.err ShortOrderedData.price
      rw [mul_assoc ((d.W k) ^ 5) d.H (d.x.r ^ 10)]

end
end SKSharp.Short.Proofs
