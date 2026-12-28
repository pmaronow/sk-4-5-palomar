module
public import SX.Short.Statements.OrderedPanels
public import HeatCubicPanelIntegrate
public import HeatCubicSlotSum
public import HeatCubicSlotFubini
public import HeatCubicSlotCharge
public import LowerReplicaJoint
public import LowerReplicaMoments
public import PlacementFlatten
public import RowTransfer
public import UPairBaseRank
public import HeatCombPanel

open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames SKSharp.Path

noncomputable section

private def hitP (L : List ClockLevel) (z : Level × Level) (σ : Times) : Prop :=
  ∃ r ∈ L, σ r ∈ Icc z.2 z.1

private def term (L : List ClockLevel) (H : ℝ) (g : Level → ℝ) (t : ClockLevel)
    (p : (Level × Level) × Times) : ℝ :=
  (H + if hitP L p.1 p.2 then 1 else 0) *
    g (if t ∈ L then p.2 t else p.1.2)

private lemma hit_meas (L : List ClockLevel) :
    MeasurableSet {p : (Level × Level) × Times | hitP L p.1 p.2} := by
  have e : {p : (Level × Level) × Times | hitP L p.1 p.2} =
      ⋃ r ∈ {r | r ∈ L}, ({p : (Level × Level) × Times | p.1.2 ≤ p.2 r} ∩
        {p : (Level × Level) × Times | p.2 r ≤ p.1.1}) := by
    ext p
    simp only [hitP, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Icc, exists_prop]
  rw [e]
  refine L.finite_toSet.measurableSet_biUnion fun r _ => ?_
  have h1 : Measurable (fun p : (Level × Level) × Times => p.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  exact (measurableSet_le (f := fun p : (Level × Level) × Times => p.1.2)
    (g := fun p => p.2 r) measurable_fst.snd h1).inter
    (measurableSet_le (f := fun p : (Level × Level) × Times => p.2 r)
      (g := fun p => p.1.1) h1 measurable_fst.fst)

private lemma term_meas (L : List ClockLevel) (H : ℝ) {g : Level → ℝ} (hg : Measurable g)
    (t : ClockLevel) : Measurable (term L H g t) := by
  unfold term
  refine (measurable_const.add (Measurable.ite (hit_meas L) measurable_const measurable_const)).mul
    (hg.comp ?_)
  exact Measurable.ite (MeasurableSet.const _) ((measurable_pi_apply t).comp measurable_snd)
    measurable_fst.snd

private lemma term_nonneg (L : List ClockLevel) {H : ℝ} (hH : 0 ≤ H) {g : Level → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (t : ClockLevel) (p : (Level × Level) × Times) :
    0 ≤ term L H g t p := by
  unfold term
  refine mul_nonneg ?_ (hg0 _)
  split_ifs <;> linarith

private lemma term_bound (L : List ClockLevel) {H : ℝ} (hH : 0 ≤ H) {g : Level → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hgC : ∀ y, g y ≤ C) (t : ClockLevel)
    (p : (Level × Level) × Times) : ‖term L H g t p‖ ≤ (H + 1) * C := by
  rw [Real.norm_of_nonneg (term_nonneg L hH hg0 t p)]
  unfold term
  have hC : 0 ≤ C := (hg0 _).trans (hgC (p.1.2))
  refine mul_le_mul ?_ (hgC _) (hg0 _) (by linarith)
  split_ifs <;> linarith

private lemma slots_meas {ν : Measure ClockLevel} [IsFiniteMeasure ν] (L : List ClockLevel)
    (H : ℝ) {g : Level → ℝ} (hg : Measurable g) (t : ClockLevel) :
    Measurable (fun z : Level × Level =>
      integrateSlots ν (fun σ => term L H g t (z,σ)) L id) :=
  (measurable_integrateSlots_family ν L (term L H g t) (term_meas L H hg t)).comp
    (measurable_id.prodMk measurable_const)

private lemma slots_integrable {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {χ : Measure (Level × Level)} [IsFiniteMeasure χ] (L : List ClockLevel)
    {H : ℝ} (hH : 0 ≤ H) {g : Level → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ}
    (hgC : ∀ y, g y ≤ C) (t : ClockLevel) :
    Integrable (fun z : Level × Level =>
      integrateSlots ν (fun σ => term L H g t (z,σ)) L id) χ := by
  have hC : 0 ≤ C := (hg0 0).trans (hgC 0)
  exact Integrable.of_bound (slots_meas L H hg t).aestronglyMeasurable _
    (.of_forall fun z => integrateSlots_norm_le ν L _ (by positivity)
      (fun σ => term_bound L hH hg0 hgC t (z,σ)) id)

private lemma hit_mass {χ : Measure (Level × Level)} [IsFiniteMeasure χ] (L : List ClockLevel)
    {H : ℝ} (hsweep : ∀ q : Level, χ.real {z | z.2 ≤ q ∧ q ≤ z.1} ≤ H) (σ : Times) :
    χ.real {z : Level × Level | hitP L z σ} ≤ L.length * H := by
  have e : {z : Level × Level | hitP L z σ} =
      ⋃ r ∈ L.toFinset, {z : Level × Level | z.2 ≤ σ r ∧ σ r ≤ z.1} := by
    ext z
    simp only [hitP, mem_ofPred_eq, mem_iUnion, exists_prop, List.mem_toFinset, mem_Icc]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ H fun r _ => hsweep (σ r)).trans ?_
  rw [nsmul_eq_mul]
  have hH : 0 ≤ H := measureReal_nonneg.trans (hsweep 0)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.toFinset_card_le) hH

private lemma fresh_bound {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {χ : Measure (Level × Level)} [IsFiniteMeasure χ] (L : List ClockLevel) (hL : L.Nodup)
    (hlen : L.length ≤ 8) (hν : ν.real univ ≤ 1) (hχ : χ.real univ ≤ 1) {H : ℝ} (hH : 0 ≤ H)
    (hsweep : ∀ q : Level, χ.real {z | z.2 ≤ q ∧ q ≤ z.1} ≤ H)
    {g : Level → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hgC : ∀ y, g y ≤ C)
    {t : ClockLevel} (ht : t ∈ L) :
    ∫ z, integrateSlots ν (fun σ => term L H g t (z,σ)) L id ∂χ ≤ 9 * H * ∫ y, g y ∂ν := by
  have hC : 0 ≤ C := (hg0 0).trans (hgC 0)
  rw [integrateSlots_fubini ν χ L (term L H g t) (term_meas L H hg t) (C := (H+1)*C)
    (by positivity) (term_bound L hH hg0 hgC t) id]
  have hpt : ∀ σ : Times, ∫ z, term L H g t (z,σ) ∂χ ≤ 9 * H * g (σ t) := by
    intro σ
    set S := {z : Level × Level | hitP L z σ} with hSdef
    have hS : MeasurableSet S :=
      (hit_meas L).preimage (measurable_id.prodMk measurable_const)
    have e : (fun z => term L H g t (z,σ)) =
        fun z => (H + S.indicator (fun _ => (1:ℝ)) z) * g (σ t) := by
      funext z
      simp only [term, ht, ↓reduceIte]
      congr 1
    rw [e, integral_mul_const, integral_add (integrable_const _)
      ((integrable_const (1:ℝ)).indicator hS), integral_const, integral_indicator hS,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have h1 := hit_mass L hsweep σ
    have h2 : χ.real univ * H ≤ H := mul_le_of_le_one_left hH hχ
    have h3 : (L.length : ℝ) * H ≤ 8 * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hH
    have h4 : χ.real univ * H + χ.real S ≤ 9 * H := by
      rw [hSdef]; linarith
    exact mul_le_mul_of_nonneg_right h4 (hg0 _)
  have hreg : Regular (fun σ : Times => 9 * H * g (σ t)) :=
    ⟨(hg.comp (measurable_pi_apply t)).const_mul _, 9 * H * C, by positivity, fun σ => by
      rw [Real.norm_of_nonneg (by have := hg0 (σ t); positivity)]
      exact mul_le_mul_of_nonneg_left (hgC _) (by positivity)⟩
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hg0 y)]; exact hgC y)
  calc integrateSlots ν (fun σ => ∫ z, term L H g t (z,σ) ∂χ) L id
      ≤ integrateSlots ν (fun σ => 9 * H * g (σ t)) L id :=
        integrateSlots_mono ν L _ _ (fun σ => integral_nonneg fun z => term_nonneg L hH hg0 t _)
          hreg hpt id
    _ ≤ ∫ y, 9 * H * g y ∂ν :=
        integrateSlots_pay_slot ν hν L hL t ht (fun y => 9 * H * g y)
          (fun y => by have := hg0 y; positivity) (hgi.const_mul _) id
    _ = 9 * H * ∫ y, g y ∂ν := integral_const_mul _ _

private lemma pres_bound {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {χ : Measure (Level × Level)} [IsFiniteMeasure χ] (L : List ClockLevel) (hL : L.Nodup)
    (hlen : L.length ≤ 8) (hν : ν.real univ ≤ 1) {H : ℝ} (hH : 0 ≤ H)
    (hpair : ∀ᵐ z ∂χ, ν.real (Icc z.2 z.1) ≤ H)
    {g : Level → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ} (hgC : ∀ y, g y ≤ C)
    {t : ClockLevel} (ht : t ∉ L) :
    ∫ z, integrateSlots ν (fun σ => term L H g t (z,σ)) L id ∂χ ≤ 9 * H * ∫ z, g z.2 ∂χ := by
  have hC : 0 ≤ C := (hg0 0).trans (hgC 0)
  have hpt : ∀ z : Level × Level, integrateSlots ν (fun σ => term L H g t (z,σ)) L id ≤
      g z.2 * H + L.length * (g z.2 * ν.real (Icc z.2 z.1)) := by
    intro z
    let ind : ClockLevel → ℝ := (Icc z.2 z.1).indicator (fun _ => (1:ℝ))
    have hind : Measurable ind := measurable_const.indicator measurableSet_Icc
    have hind0 : ∀ y, 0 ≤ ind y := fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    have hind1 : ∀ y, ind y ≤ 1 := fun y => indicator_le_self' (fun _ _ => zero_le_one) y
    let G : Times → ℝ := fun σ => g z.2 * H + ∑ r ∈ L.toFinset, g z.2 * ind (σ r)
    have hregK : ∀ r ∈ L.toFinset, Regular (fun σ : Times => g z.2 * ind (σ r)) := by
      intro r _
      exact ⟨(hind.comp (measurable_pi_apply r)).const_mul _, g z.2, hg0 _, fun σ => by
        rw [Real.norm_of_nonneg (mul_nonneg (hg0 _) (hind0 _))]
        exact mul_le_of_le_one_right (hg0 _) (hind1 _)⟩
    have hregS := regular_finsetSum L.toFinset (fun r σ => g z.2 * ind (σ r)) hregK
    have hreg : Regular G := (regular_const (g z.2 * H)).add hregS
    have hle : ∀ σ, term L H g t (z,σ) ≤ G σ := by
      intro σ
      simp only [term, ht, ↓reduceIte, G]
      rw [add_mul, mul_comm H]
      refine add_le_add le_rfl ?_
      split_ifs with h
      · obtain ⟨r, hr, hm⟩ : ∃ r ∈ L, σ r ∈ Icc z.2 z.1 := h
        rw [one_mul]
        have hs := Finset.single_le_sum (f := fun r => g z.2 * ind (σ r))
          (fun r _ => mul_nonneg (hg0 _) (hind0 _)) (List.mem_toFinset.mpr hr)
        have : ind (σ r) = 1 := indicator_of_mem hm _
        simp only [this, mul_one] at hs
        exact hs
      · rw [zero_mul]
        exact Finset.sum_nonneg fun r _ => mul_nonneg (hg0 _) (hind0 _)
    refine (integrateSlots_mono ν L _ G (fun σ => term_nonneg L hH hg0 t (z,σ)) hreg hle id).trans ?_
    simp only [G]
    rw [integrateSlots_add ν L _ _ (regular_const _) hregS id, integrateSlots_constant,
      integrateSlots_finsetSum ν L L.toFinset _ hregK id]
    have hpay : ∀ r ∈ L.toFinset, integrateSlots ν (fun σ => g z.2 * ind (σ r)) L id ≤
        g z.2 * ν.real (Icc z.2 z.1) := by
      intro r hr
      refine (integrateSlots_pay_slot ν hν L hL r (List.mem_toFinset.mp hr)
        (fun y => g z.2 * ind y) (fun y => mul_nonneg (hg0 _) (hind0 _))
        ((Integrable.of_bound hind.aestronglyMeasurable 1 (.of_forall fun y => by
          rw [Real.norm_of_nonneg (hind0 y)]; exact hind1 y)).const_mul _) id).trans_eq ?_
      rw [integral_const_mul]
      congr 1
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    have h1 : ν.real univ ^ L.length * (g z.2 * H) ≤ g z.2 * H :=
      mul_le_of_le_one_left (mul_nonneg (hg0 _) hH) (pow_le_one₀ measureReal_nonneg hν)
    have h2 := (Finset.sum_le_card_nsmul _ _ _ hpay)
    rw [nsmul_eq_mul] at h2
    have h3 : (L.toFinset.card : ℝ) * (g z.2 * ν.real (Icc z.2 z.1)) ≤
        L.length * (g z.2 * ν.real (Icc z.2 z.1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast L.toFinset_card_le)
        (mul_nonneg (hg0 _) measureReal_nonneg)
    linarith
  have hgi : Integrable (fun z : Level × Level => 9 * H * g z.2) χ :=
    (Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable C
      (.of_forall fun z => by
        show ‖g z.2‖ ≤ C
        rw [Real.norm_of_nonneg (hg0 _)]; exact hgC _)).const_mul _
  rw [← integral_const_mul]
  refine integral_mono_ae (slots_integrable L hH hg hg0 hgC t) hgi ?_
  filter_upwards [hpair] with z hz
  refine (hpt z).trans ?_
  have h3 : (L.length : ℝ) * (g z.2 * ν.real (Icc z.2 z.1)) ≤ 8 * (g z.2 * H) :=
    mul_le_mul (by exact_mod_cast hlen) (mul_le_mul_of_nonneg_left hz (hg0 _))
      (mul_nonneg (hg0 _) measureReal_nonneg) (by norm_num)
  nlinarith [hg0 z.2]

private lemma sqrt_int_le {μ : Measure Level} [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1)
    {V : Level → ℝ} (hV : Measurable V) (h0 : ∀ y, 0 ≤ V y) (h4 : ∀ y, V y ≤ 4) :
    ∫ y, Real.sqrt (V y) ∂μ ≤ Real.sqrt (∫ y, V y ∂μ) := by
  have hVi : Integrable V μ := Integrable.of_bound hV.aestronglyMeasurable 4
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h4 y)
  have hSi : Integrable (fun y => Real.sqrt (V y)) μ :=
    Integrable.of_bound hV.sqrt.aestronglyMeasurable 4 (.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (V y) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (h4 y)
        _ ≤ 4 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num)
  set D := ∫ y, V y ∂μ with hDdef
  have hD : 0 ≤ D := integral_nonneg h0
  rcases hD.eq_or_lt with hD0 | hDp
  · have hae : V =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg h0 hVi).mp hD0.symm
    have : ∫ y, Real.sqrt (V y) ∂μ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with y hy
      simp [hy]
    rw [this, ← hD0, Real.sqrt_zero]
  · set s := Real.sqrt D
    have hs : 0 < s := Real.sqrt_pos.mpr hDp
    have hss : s * s = D := Real.mul_self_sqrt hD
    have hpt : ∀ y, Real.sqrt (V y) ≤ (1 / (2 * s)) * V y + s / 2 := by
      intro y
      have h2 : Real.sqrt (V y) * Real.sqrt (V y) = V y := Real.mul_self_sqrt (h0 y)
      have h3 : 2 * s * Real.sqrt (V y) ≤ V y + s * s := by
        nlinarith [sq_nonneg (Real.sqrt (V y) - s)]
      have e : (1 / (2 * s)) * V y + s / 2 = (V y + s * s) / (2 * s) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    have hm := integral_mono (g := fun y => (1 / (2 * s)) * V y + s / 2) hSi
      ((hVi.const_mul (1 / (2 * s))).add (integrable_const (s / 2))) hpt
    have hcalc : ∫ y, ((1 / (2 * s)) * V y + s / 2) ∂μ = 1 / (2 * s) * D + μ.real univ * (s / 2) := by
      rw [integral_add (hVi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        smul_eq_mul]
    rw [hcalc] at hm
    have e1 : 1 / (2 * s) * D = s / 2 := by
      rw [← hss]
      field_simp
    have e2 : μ.real univ * (s / 2) ≤ s / 2 := mul_le_of_le_one_left (by positivity) hμ
    linarith

private lemma rep_meas (D : Trial) (h : 0 < D.ρ) :
    Measurable (fun q : Level => replicaMoment D q 1 2) := by
  have e : (fun q : Level => replicaMoment D q 1 2) =
      fun q : Level => ∫ z, centeredOverlap D q z ^ 2 ∂replicaLaw D q := by
    funext q
    simp only [replicaMoment, centeredOverlap, div_one, sq_abs]
  rw [e]
  exact centered_replicaMoment_measurable D h 2

private lemma rep_bounds (D : Trial) (q : Level) :
    0 ≤ replicaMoment D q 1 2 ∧ replicaMoment D q 1 2 ≤ 4 := by
  have : IsProbabilityMeasure (replicaLaw D q) := by
    unfold replicaLaw
    infer_instance
  constructor
  · unfold replicaMoment
    exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  · unfold replicaMoment
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (integrable_const (4:ℝ)) (Eventually.of_forall fun z => ?_)).trans_eq (by simp)
    show |centeredOverlap D q z / 1| ^ 2 ≤ 4
    rw [div_one]
    have h2 : |centeredOverlap D q z| ≤ 2 := centeredOverlap_bound D q z
    nlinarith [abs_nonneg (centeredOverlap D q z)]

end

public theorem ShortOrderedSweep : SKSharp.ShortOrderedSweepStatement := by
  intro s n d k hk
  unfold ShortOrderedData.Sweep
  intro a c R I hiso
  obtain ⟨ha, hR, hIa, -, -, -, -⟩ := hiso
  have : IsFiniteMeasure d.ν := freeMeasure_finite_reserve _
  have : IsFiniteMeasure d.χ := hk.geom.finite
  have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
  have hL : R.freeSlots.Nodup := freeSlots_unique c.panel.fresh hR
  have hlen : R.freeSlots.length ≤ 8 := by
    have h1 := (freeSlots_sub hR).length_le
    have h2 : (c.slots.map Prod.fst).length = 2 * (Finset.range a).card := by
      rw [c.panel.tags_eq]
      exact Cavity.tags_len (fun i => rfl) _
    rw [List.length_map] at h1 h2
    rw [Finset.card_range] at h2
    omega
  have hIcard : I.card ≤ 4 :=
    (Finset.card_le_card hIa).trans (by rw [Finset.card_range]; exact ha4)
  have hν : d.ν.real univ ≤ 1 := by
    rw [freeMeasure_real_univ_reserve]
    linarith [d.D.floorRange.1]
  have hend : (shortOrderedEnd false : ShortOrderedZ → Level) = Prod.snd := by
    funext z
    rfl
  have hmap : d.χ.map Prod.snd ≤ d.ν := by
    have := hk.geom.dom false
    rw [hend] at this
    exact this.trans hk.geom.νdom
  have hχ : d.χ.real univ ≤ 1 := by
    have h1 : (d.χ.map Prod.snd).real univ = d.χ.real univ := by
      simp only [Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
    rw [← h1]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hmap univ)).trans hν
  have hH : 0 ≤ d.H := measureReal_nonneg.trans (hk.geom.sweep 0)
  have hpair : ∀ᵐ z ∂d.χ, d.ν.real (Icc z.2 z.1) ≤ d.H := by
    have h := d.pair.actual.pair
    have hle : d.χ ≤ d.π := UpperFlank.selectedPairList_le _ _ _ _ _ _
    filter_upwards [ae_mono hle h] with z hz
    exact hz.2.2.2.2.2.2.2.2.1
  have hρ : 0 < d.D.ρ := d.f.ht.1
  have hr : 0 ≤ d.x.r := by
    show 0 ≤ SKSharp.radius d.x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcut : 0 ≤ d.cut := Real.rpow_nonneg hr _
  have hD₂ : 0 ≤ d.D₂ := integral_nonneg fun q => (rep_bounds d.D q).1
  let V : Level → ℝ := fun y => replicaMoment d.D y 1 2
  have hV : Measurable V := rep_meas d.D hρ
  have hV0 : ∀ y, 0 ≤ V y := fun y => (rep_bounds d.D y).1
  have hV4 : ∀ y, V y ≤ 4 := fun y => (rep_bounds d.D y).2
  have hVi : Integrable V d.ν := Integrable.of_bound hV.aestronglyMeasurable 4
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hV0 y)]; exact hV4 y)
  have hVχ : ∫ z, V z.2 ∂d.χ ≤ d.D₂ := by
    rw [← integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
    exact integral_mono_measure hmap (.of_forall hV0) hVi
  let g : Level → ℝ := fun y =>
    if I.card = 1 then Real.sqrt (V y) else d.cut ^ (I.card - 2) * V y
  set B : ℝ := (if I.card = 1 then Real.sqrt d.D₂ else d.cut ^ (I.card - 2) * d.D₂) with hB
  have hcp : 0 ≤ d.cut ^ (I.card - 2) := pow_nonneg hcut _
  have hg : Measurable g := by
    by_cases h1 : I.card = 1
    · simp only [g, h1, ↓reduceIte]; exact hV.sqrt
    · simp only [g, h1, ↓reduceIte]; exact hV.const_mul _
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    simp only [g]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg hcp (hV0 y)
  have hgC : ∀ y, g y ≤ 4 + d.cut ^ (I.card - 2) * 4 := fun y => by
    simp only [g]
    split_ifs
    · have : Real.sqrt (V y) ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        nlinarith [hV4 y]
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left (hV4 y) hcp]
  have hB0 : 0 ≤ B := by
    rw [hB]; split_ifs
    · exact Real.sqrt_nonneg _
    · exact mul_nonneg hcp hD₂
  have hgν : ∫ y, g y ∂d.ν ≤ B := by
    rw [hB]
    by_cases h1 : I.card = 1
    · simp only [g, h1, ↓reduceIte]
      exact sqrt_int_le hν hV hV0 hV4
    · simp only [g, h1, ↓reduceIte]
      rw [integral_const_mul]
  have hgχ : ∫ z, g z.2 ∂d.χ ≤ B := by
    rw [hB]
    by_cases h1 : I.card = 1
    · simp only [g, h1, ↓reduceIte]
      rw [← integral_map (f := fun y => Real.sqrt (V y)) measurable_snd.aemeasurable
        hV.sqrt.aestronglyMeasurable]
      have hm1 : (d.χ.map Prod.snd).real univ ≤ 1 := by
        simp only [Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
        exact hχ
      refine (sqrt_int_le hm1 hV hV0 hV4).trans (Real.sqrt_le_sqrt ?_)
      rw [integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
      exact hVχ
    · simp only [g, h1, ↓reduceIte]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hVχ hcp
  have hreg : ∀ (z : Level × Level) (t : ClockLevel),
      Regular (fun σ => term R.freeSlots d.H g t (z,σ)) := fun z t =>
    ⟨(term_meas R.freeSlots d.H hg t).comp (measurable_const.prodMk measurable_id),
      (d.H + 1) * (4 + d.cut ^ (I.card - 2) * 4), by positivity,
      fun σ => term_bound R.freeSlots hH hg0 hgC t (z,σ)⟩
  let tt : ℕ → ClockLevel := fun i => R.tree.sharedLevel (mark i false) (mark i true)
  have hF : (fun z => integrateSlots d.ν (d.strip R I z) R.freeSlots id) = fun z =>
      ∑ i ∈ I, integrateSlots d.ν (fun σ => term R.freeSlots d.H g (tt i) (z,σ))
        R.freeSlots id := by
    funext z
    rw [← integrateSlots_finsetSum d.ν R.freeSlots I _ (fun i _ => hreg z (tt i)) id]
    congr 1
    funext σ
    simp only [ShortOrderedData.strip, ShortOrderedData.envelope, Finset.mul_sum]
    rfl
  have hint : ∀ i ∈ I, Integrable (fun z : Level × Level =>
      integrateSlots d.ν (fun σ => term R.freeSlots d.H g (tt i) (z,σ)) R.freeSlots id) d.χ :=
    fun i _ => slots_integrable R.freeSlots hH hg hg0 hgC (tt i)
  have heach : ∀ i ∈ I, ∫ z, integrateSlots d.ν (fun σ => term R.freeSlots d.H g (tt i) (z,σ))
      R.freeSlots id ∂d.χ ≤ 9 * d.H * B := by
    intro i _
    by_cases ht : tt i ∈ R.freeSlots
    · exact (fresh_bound R.freeSlots hL hlen hν hχ hH hk.geom.sweep hg hg0 hgC ht).trans
        (mul_le_mul_of_nonneg_left hgν (by positivity))
    · exact (pres_bound R.freeSlots hL hlen hν hH hpair hg hg0 hgC ht).trans
        (mul_le_mul_of_nonneg_left hgχ (by positivity))
  intro F
  show d.Cost (fun z => integrateSlots d.ν (d.strip R I z) R.freeSlots id) _
  rw [hF]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  unfold UpperFlank.listAbs
  have habs : ∀ z : Level × Level, |∑ i ∈ I, integrateSlots d.ν
      (fun σ => term R.freeSlots d.H g (tt i) (z,σ)) R.freeSlots id| =
      ∑ i ∈ I, integrateSlots d.ν (fun σ => term R.freeSlots d.H g (tt i) (z,σ))
        R.freeSlots id :=
    fun z => abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      integrateSlots_nonneg d.ν R.freeSlots _ (fun σ => term_nonneg R.freeSlots hH hg0 _ (z,σ)) id)
  simp_rw [habs]
  rw [integral_finsetSum _ hint]
  refine (Finset.sum_le_card_nsmul _ _ _ heach).trans ?_
  rw [nsmul_eq_mul]
  have hk1 : (100000 : ℝ) ≤ k := by exact_mod_cast hk.geom.large
  have hc : (I.card : ℝ) ≤ 4 := by exact_mod_cast hIcard
  have hHB : 0 ≤ d.H * B := mul_nonneg hH hB0
  nlinarith

end SKSharp.Short.Proofs
