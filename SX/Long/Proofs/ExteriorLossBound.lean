module
public import SX.Long.Statements.ExteriorMotion

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp.Heat.Placement

noncomputable section

private theorem jcons_factor (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (u : Heat.ClockLevel) (rest : List Heat.ClockLevel) (A F : Times → ℝ)
    (hA : ∀ v ∈ rest, ∀ (τ : Times) (r : Heat.ClockLevel), A (Function.update τ v r) = A τ)
    (σ : Times) :
    integrateSlots ν (fun τ => A τ * F τ) (u :: rest) σ =
      ∫ r, A (Function.update σ u r) * integrateSlots ν F rest (Function.update σ u r) ∂ν := by
  show (∫ r, integrateSlots ν (fun τ => A τ * F τ) rest (Function.update σ u r) ∂ν) = _
  congr 1
  funext r
  exact integrateSlots_factor ν rest A F hA _

private theorem reg_const (c : ℝ) : Heat.Placement.Regular (fun _ : Times => c) :=
  ⟨measurable_const, ‖c‖, norm_nonneg _, fun _ => le_rfl⟩

private theorem reg_mul {F G : Times → ℝ} (hF : Heat.Placement.Regular F)
    (hG : Heat.Placement.Regular G) : Heat.Placement.Regular (fun τ => F τ * G τ) := by
  obtain ⟨C, hC, hFb⟩ := hF.bound
  obtain ⟨D, hD, hGb⟩ := hG.bound
  exact ⟨hF.meas.mul hG.meas, C * D, mul_nonneg hC hD, fun τ => by
    rw [norm_mul]; exact mul_le_mul (hFb τ) (hGb τ) (norm_nonneg _) hC⟩

private theorem reg_ind (I : Set Heat.ClockLevel) (hI : MeasurableSet I) (u : Heat.ClockLevel) :
    Heat.Placement.Regular (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) := by
  refine ⟨(measurable_const.indicator hI).comp (measurable_pi_apply u), 1, zero_le_one,
    fun τ => ?_⟩
  by_cases h : τ u ∈ I <;> simp [h]

private theorem reg_rv {rv : Heat.ClockLevel → ℝ} (hrvm : Measurable rv)
    (hrv0 : ∀ q, 0 ≤ rv q) (hrv4 : ∀ q, rv q ≤ 4) (u : Heat.ClockLevel) :
    Heat.Placement.Regular (fun τ : Times => rv (τ u)) :=
  ⟨hrvm.comp (measurable_pi_apply u), 4, by norm_num, fun τ => by
    rw [Real.norm_of_nonneg (hrv0 _)]; exact hrv4 _⟩

private theorem int_indicator_const (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (I : Set Heat.ClockLevel) (hI : MeasurableSet I) (c : ℝ) :
    ∫ r, I.indicator (fun _ => c) r ∂ν = ν.real I * c := by
  rw [integral_indicator_const c hI, smul_eq_mul]

private theorem erase_update_ind (u v : Heat.ClockLevel) (I : Set Heat.ClockLevel)
    (hv : v ≠ u) (τ : Times) (r : Heat.ClockLevel) :
    I.indicator (fun _ => (1:ℝ)) (Function.update τ v r u) = I.indicator (fun _ => (1:ℝ)) (τ u) := by
  rw [Function.update_of_ne (Ne.symm hv)]

private theorem strip_le (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (L : List Heat.ClockLevel) (hL : L.Nodup) (u : Heat.ClockLevel) (hu : u ∈ L)
    (I : Set Heat.ClockLevel) (hI : MeasurableSet I) (F : Times → ℝ)
    (hF : Heat.Placement.Regular F) (hFn : ∀ τ, 0 ≤ F τ) (M : ℝ)
    (hM : ∀ τ, integrateSlots ν F (L.erase u) τ ≤ M) (σ : Times) :
    integrateSlots ν (fun τ => I.indicator (fun _ => (1:ℝ)) (τ u) * F τ) L σ ≤ ν.real I * M := by
  have hnot : u ∉ L.erase u := List.Nodup.not_mem_erase hL
  have hA : ∀ v ∈ L.erase u, ∀ (τ : Times) (r : Heat.ClockLevel),
      (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) (Function.update τ v r)
        = (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) τ := by
    intro v hv τ r
    have hne : v ≠ u := fun h => hnot (h ▸ hv)
    exact erase_update_ind u v I hne τ r
  rw [integrateSlots_perm (reg_mul (reg_ind I hI u) hF) (List.perm_cons_erase hu) hL σ,
    jcons_factor ν u (L.erase u) (fun τ => I.indicator (fun _ => (1:ℝ)) (τ u)) F hA σ]
  calc ∫ r, (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) (Function.update σ u r) *
          integrateSlots ν F (L.erase u) (Function.update σ u r) ∂ν
      ≤ ∫ r, I.indicator (fun _ => M) r ∂ν := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun r => by
            simp only [Function.update_self]
            exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) r)
              (integrateSlots_nonneg ν _ F hFn _)
        · exact (integrable_const M).indicator hI
        · exact Eventually.of_forall fun r => by
            simp only [Function.update_self]
            by_cases h : r ∈ I
            · simp only [indicator_of_mem h, one_mul]
              exact hM _
            · simp [h]
    _ = ν.real I * M := int_indicator_const ν I hI M

private theorem strip_self_le (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) (rv : Heat.ClockLevel → ℝ) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrvm : Measurable rv) (hrv4 : ∀ q, rv q ≤ 4) (hrvν : Integrable rv ν)
    (L : List Heat.ClockLevel) (hL : L.Nodup) (u : Heat.ClockLevel)
    (hu : u ∈ L) (I : Set Heat.ClockLevel) (hI : MeasurableSet I) (σ : Times) :
    integrateSlots ν (fun τ => I.indicator (fun _ => (1:ℝ)) (τ u) * rv (τ u)) L σ ≤
      ∫ r, I.indicator rv r ∂ν := by
  have hnot : u ∉ L.erase u := List.Nodup.not_mem_erase hL
  have hA : ∀ v ∈ L.erase u, ∀ (τ : Times) (r : Heat.ClockLevel),
      (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) (Function.update τ v r)
        = (fun τ : Times => I.indicator (fun _ => (1:ℝ)) (τ u)) τ := by
    intro v hv τ r
    have hne : v ≠ u := fun h => hnot (h ▸ hv)
    exact erase_update_ind u v I hne τ r
  rw [integrateSlots_perm (reg_mul (reg_ind I hI u) (reg_rv hrvm hrv0 hrv4 u))
      (List.perm_cons_erase hu) hL σ,
    jcons_factor ν u (L.erase u) (fun τ => I.indicator (fun _ => (1:ℝ)) (τ u))
      (fun τ => rv (τ u)) hA σ]
  have hpow : (ν.real univ) ^ (L.erase u).length ≤ 1 :=
    pow_le_one₀ measureReal_nonneg hν
  refine integral_mono_of_nonneg ?_ (hrvν.indicator hI) ?_
  · refine Eventually.of_forall (fun (r : Heat.ClockLevel) => ?_)
    simp only [Function.update_self]
    refine mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) r) ?_
    rw [integrateSlots_skip_slot ν (L.erase u) u hnot rv]
    simp only [Function.update_self]
    exact mul_nonneg (pow_nonneg measureReal_nonneg _) (hrv0 r)
  · refine Eventually.of_forall (fun (r : Heat.ClockLevel) => ?_)
    simp only [Function.update_self]
    rw [integrateSlots_skip_slot ν (L.erase u) u hnot rv]
    simp only [Function.update_self]
    by_cases h : r ∈ I
    · simp only [indicator_of_mem h, one_mul]
      exact mul_le_of_le_one_left (hrv0 r) hpow
    · simp [h]

private theorem icc_set_meas :
    MeasurableSet {p : LongList × Heat.ClockLevel | p.2 ∈ Icc p.1.2 p.1.1} := by
  have h1 : Measurable (fun p : LongList × Heat.ClockLevel => p.1.2) :=
    measurable_snd.comp measurable_fst
  have h2 : Measurable (fun p : LongList × Heat.ClockLevel => p.2) := measurable_snd
  have h3 : Measurable (fun p : LongList × Heat.ClockLevel => p.1.1) :=
    measurable_fst.comp measurable_fst
  have e : {p : LongList × Heat.ClockLevel | p.2 ∈ Icc p.1.2 p.1.1} =
      {p | p.1.2 ≤ p.2} ∩ {p | p.2 ≤ p.1.1} := by
    ext p; simp [Set.mem_Icc]
  rw [e]
  exact (measurableSet_le h1 h2).inter (measurableSet_le h2 h3)

private theorem exists_meas (L : List Heat.ClockLevel) :
    MeasurableSet {p : LongList × Times | ∃ v ∈ L, p.2 v ∈ Icc p.1.2 p.1.1} := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have e : {p : LongList × Times | ∃ v ∈ u :: L, p.2 v ∈ Icc p.1.2 p.1.1} =
        {p : LongList × Times | p.2 u ∈ Icc p.1.2 p.1.1} ∪
          {p | ∃ v ∈ L, p.2 v ∈ Icc p.1.2 p.1.1} := by
      ext p; simp [or_and_right, exists_or]
    rw [e]
    refine MeasurableSet.union ?_ ih
    have h1 : Measurable (fun p : LongList × Times => p.1.2) := measurable_snd.comp measurable_fst
    have h2 : Measurable (fun p : LongList × Times => p.2 u) :=
      (measurable_pi_apply u).comp measurable_snd
    have h3 : Measurable (fun p : LongList × Times => p.1.1) := measurable_fst.comp measurable_fst
    have e2 : {p : LongList × Times | p.2 u ∈ Icc p.1.2 p.1.1} =
        {p | p.1.2 ≤ p.2 u} ∩ {p | p.2 u ≤ p.1.1} := by
      ext p; simp [Set.mem_Icc]
    rw [e2]
    exact (measurableSet_le h1 h2).inter (measurableSet_le h2 h3)

private theorem ind_meas (L : List Heat.ClockLevel) :
    Measurable (fun p : LongList × Times =>
      if (∃ v ∈ L, p.2 v ∈ Icc p.1.2 p.1.1) then (1:ℝ) else 0) :=
  Measurable.ite (exists_meas L) measurable_const measurable_const

private theorem chg_meas {rv : Heat.ClockLevel → ℝ} (hrvm : Measurable rv)
    (L : List Heat.ClockLevel) (a : Heat.ClockLevel) :
    Measurable (fun p : LongList × Times => if a ∈ L then rv (p.2 a) else rv p.1.2) := by
  by_cases ha : a ∈ L
  · have e : (fun p : LongList × Times => if a ∈ L then rv (p.2 a) else rv p.1.2) =
        fun p => rv (p.2 a) := funext fun p => by simp [ha]
    rw [e]
    exact hrvm.comp ((measurable_pi_apply a).comp measurable_snd)
  · have e : (fun p : LongList × Times => if a ∈ L then rv (p.2 a) else rv p.1.2) =
        fun p => rv p.1.2 := funext fun p => by simp [ha]
    rw [e]
    exact hrvm.comp (measurable_snd.comp measurable_fst)

private theorem J_meas (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (G : LongList × Times → ℝ) (hG : Measurable G) (l : List Heat.ClockLevel) :
    Measurable (fun p : LongList × Times => integrateSlots ν (fun τ => G (p.1, τ)) l p.2) := by
  induction l with
  | nil =>
    show Measurable (fun p : LongList × Times => G (p.1, p.2))
    exact hG.comp (measurable_fst.prodMk measurable_snd)
  | cons u l ih =>
    have hK : Measurable (fun q : (LongList × Times) × Heat.ClockLevel =>
        integrateSlots ν (fun τ => G (q.1.1, τ)) l (Function.update q.1.2 u q.2)) :=
      ih.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_update' (a := u)).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm := (hK.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    exact hm

private theorem tonelli_self (P : Measure LongList) [IsFiniteMeasure P]
    (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν]
    (rv : Heat.ClockLevel → ℝ) (hrvm : Measurable rv) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrv4 : ∀ q, rv q ≤ 4) (hrvν : Integrable rv ν) (H pd : ℝ) (hH : 0 ≤ H)
    (hpd : ∫ q, rv q ∂ν ≤ pd)
    (hsweep : ∀ y : Heat.ClockLevel, P.real {z : LongList | z.2 ≤ y ∧ y ≤ z.1} ≤ H) :
    ∫ z, (∫ r, (Icc z.2 z.1).indicator rv r ∂ν) ∂P ≤ H * pd := by
  have hG : Measurable (fun p : LongList × Heat.ClockLevel =>
      (Icc p.1.2 p.1.1).indicator rv p.2) := by
    have e : (fun p : LongList × Heat.ClockLevel => (Icc p.1.2 p.1.1).indicator rv p.2) =
        {p : LongList × Heat.ClockLevel | p.2 ∈ Icc p.1.2 p.1.1}.indicator (fun p => rv p.2) := by
      funext p; simp [Set.indicator_apply]
    rw [e]
    exact (hrvm.comp measurable_snd).indicator icc_set_meas
  have hbd : ∀ p : LongList × Heat.ClockLevel, ‖(Icc p.1.2 p.1.1).indicator rv p.2‖ ≤ 4 := by
    intro p
    by_cases h : p.2 ∈ Icc p.1.2 p.1.1
    · rw [indicator_of_mem h, Real.norm_of_nonneg (hrv0 _)]; exact hrv4 _
    · rw [indicator_of_notMem h, norm_zero]; norm_num
  have hint : Integrable (fun p : LongList × Heat.ClockLevel =>
      (Icc p.1.2 p.1.1).indicator rv p.2) (P.prod ν) :=
    Integrable.of_bound hG.aestronglyMeasurable 4 (Eventually.of_forall hbd)
  rw [integral_integral_swap hint]
  calc ∫ r, (∫ z, (Icc z.2 z.1).indicator rv r ∂P) ∂ν
      ≤ ∫ r, H * rv r ∂ν := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun r => integral_nonneg fun z =>
            indicator_nonneg (fun _ _ => hrv0 _) _) (hrvν.const_mul H)
          (Eventually.of_forall fun r => ?_)
        show (∫ z, (Icc z.2 z.1).indicator rv r ∂P) ≤ H * rv r
        have hS : {z : LongList | r ∈ Icc z.2 z.1} = {z | z.2 ≤ r ∧ r ≤ z.1} := by
          ext z; simp [Set.mem_Icc]
        have hSm : MeasurableSet {z : LongList | r ∈ Icc z.2 z.1} :=
          icc_set_meas.preimage (measurable_id.prodMk measurable_const)
        have e : (fun z : LongList => (Icc z.2 z.1).indicator rv r) =
            {z : LongList | r ∈ Icc z.2 z.1}.indicator (fun _ => rv r) := by
          funext z; simp [Set.indicator_apply]
        rw [e, integral_indicator_const _ hSm, smul_eq_mul, hS]
        exact mul_le_mul_of_nonneg_right (hsweep r) (hrv0 r)
    _ = H * ∫ r, rv r ∂ν := integral_const_mul H rv
    _ ≤ H * pd := mul_le_mul_of_nonneg_left hpd hH

private theorem near_self_integrable (P : Measure LongList) [IsFiniteMeasure P]
    (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (rv : Heat.ClockLevel → ℝ) (hrvm : Measurable rv) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrv4 : ∀ q, rv q ≤ 4) :
    Integrable (fun z : LongList => ∫ r, (Icc z.2 z.1).indicator rv r ∂ν) P := by
  have hG : Measurable (fun p : LongList × Heat.ClockLevel =>
      (Icc p.1.2 p.1.1).indicator rv p.2) := by
    have e : (fun p : LongList × Heat.ClockLevel => (Icc p.1.2 p.1.1).indicator rv p.2) =
        {p : LongList × Heat.ClockLevel | p.2 ∈ Icc p.1.2 p.1.1}.indicator (fun p => rv p.2) := by
      funext p; simp [Set.indicator_apply]
    rw [e]
    exact (hrvm.comp measurable_snd).indicator icc_set_meas
  have hm : Measurable (fun z : LongList => ∫ r, (Icc z.2 z.1).indicator rv r ∂ν) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 4 (Eventually.of_forall fun z => ?_)
  have hb : ∀ᵐ r ∂ν, ‖(Icc z.2 z.1).indicator rv r‖ ≤ 4 := by
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ Icc z.2 z.1
    · rw [indicator_of_mem h, Real.norm_of_nonneg (hrv0 _)]; exact hrv4 _
    · rw [indicator_of_notMem h, norm_zero]; norm_num
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  have h4 : (0:ℝ) ≤ 4 := by norm_num
  nlinarith [measureReal_nonneg (μ := ν) (s := univ)]

private def cfun (rv : Heat.ClockLevel → ℝ) (L : List Heat.ClockLevel) (a : Heat.ClockLevel)
    (z : LongList) (σ : Times) : ℝ :=
  if a ∈ L then rv (σ a) else rv z.2

private def nearI (L : List Heat.ClockLevel) (z : LongList) (σ : Times) : ℝ :=
  if (∃ v ∈ L, σ v ∈ Icc z.2 z.1) then 1 else 0

private def Tz (rv : Heat.ClockLevel → ℝ) (L : List Heat.ClockLevel) (a b : Heat.ClockLevel)
    (z : LongList) (u : Heat.ClockLevel) (σ : Times) : ℝ :=
  (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * (cfun rv L a z σ + cfun rv L b z σ)

private def lossFn (ν : Measure Heat.ClockLevel) (rv : Heat.ClockLevel → ℝ)
    (L : List Heat.ClockLevel) (H : ℝ) (a b : Heat.ClockLevel) (z : LongList) : ℝ :=
  integrateSlots ν (fun σ => (H + nearI L z σ) * (cfun rv L a z σ + cfun rv L b z σ)) L id

private theorem cfun_nonneg {rv : Heat.ClockLevel → ℝ} (hrv0 : ∀ q, 0 ≤ rv q)
    (L : List Heat.ClockLevel) (a : Heat.ClockLevel) (z : LongList) (σ : Times) :
    0 ≤ cfun rv L a z σ := by
  unfold cfun
  split_ifs
  · exact hrv0 _
  · exact hrv0 _

private theorem nearI_nonneg (L : List Heat.ClockLevel) (z : LongList) (σ : Times) :
    0 ≤ nearI L z σ := by
  unfold nearI
  split_ifs <;> norm_num

private theorem ind_sum_le (L : List Heat.ClockLevel) (I : Set Heat.ClockLevel) (σ : Times)
    (C : ℝ) (hC : 0 ≤ C) :
    (if (∃ v ∈ L, σ v ∈ I) then (1:ℝ) else 0) * C ≤
      (L.map fun u => I.indicator (fun _ => (1:ℝ)) (σ u) * C).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    have hnn : 0 ≤ (L.map fun u => I.indicator (fun _ => (1:ℝ)) (σ u) * C).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) hC
    by_cases hu : σ u ∈ I
    · have hex : ∃ v ∈ u :: L, σ v ∈ I := ⟨u, List.mem_cons_self, hu⟩
      simp only [hex, ite_true, List.map_cons, List.sum_cons, indicator_of_mem hu, one_mul]
      linarith
    · have hiff : (∃ v ∈ u :: L, σ v ∈ I) ↔ ∃ v ∈ L, σ v ∈ I := by
        constructor
        · rintro ⟨v, hv, hvI⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact absurd hvI hu
          · exact ⟨v, hv, hvI⟩
        · rintro ⟨v, hv, hvI⟩
          exact ⟨v, List.mem_cons_of_mem _ hv, hvI⟩
      simp only [hiff, List.map_cons, List.sum_cons, indicator_of_notMem hu, zero_mul, zero_add]
      exact ih

private theorem J_list_sum (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν] {ι : Type}
    (G : ι → Times → ℝ) (l : List Heat.ClockLevel) (σ : Times) (s : List ι) :
    (∀ i ∈ s, Heat.Placement.Regular (G i)) →
      integrateSlots ν (fun τ => (s.map fun i => G i τ).sum) l σ =
        (s.map fun i => integrateSlots ν (G i) l σ).sum := by
  induction s with
  | nil =>
    intro _
    simp [integrateSlots_constant]
  | cons i s ih =>
    intro hs
    have hi : Heat.Placement.Regular (G i) := hs i (List.mem_cons_self)
    have hs' : ∀ j ∈ s, Heat.Placement.Regular (G j) :=
      fun j hj => hs j (List.mem_cons_of_mem _ hj)
    have hrest := Heat.Placement.Regular.sum s G hs'
    have h := integrateSlots_add ν l (G i) (fun τ => (s.map fun j => G j τ).sum) hi hrest σ
    simp only [List.map_cons, List.sum_cons]
    rw [h, ih hs']

private theorem reg_chg {rv : Heat.ClockLevel → ℝ} (hrvm : Measurable rv)
    (hrv0 : ∀ q, 0 ≤ rv q) (hrv4 : ∀ q, rv q ≤ 4) (L : List Heat.ClockLevel)
    (a : Heat.ClockLevel) (z : LongList) :
    Heat.Placement.Regular (cfun rv L a z) := by
  by_cases ha : a ∈ L
  · have e : cfun rv L a z = fun σ : Times => rv (σ a) := funext fun σ => by
      simp [cfun, ha]
    rw [e]; exact reg_rv hrvm hrv0 hrv4 a
  · have e : cfun rv L a z = fun _ : Times => rv z.2 := funext fun σ => by
      simp [cfun, ha]
    rw [e]; exact reg_const _

private theorem reg_Tz {rv : Heat.ClockLevel → ℝ} (hrvm : Measurable rv)
    (hrv0 : ∀ q, 0 ≤ rv q) (hrv4 : ∀ q, rv q ≤ 4) (L : List Heat.ClockLevel)
    (a b : Heat.ClockLevel) (z : LongList) (u : Heat.ClockLevel) :
    Heat.Placement.Regular (Tz rv L a b z u) :=
  reg_mul (reg_ind (Icc z.2 z.1) measurableSet_Icc u)
    ((reg_chg hrvm hrv0 hrv4 L a z).add (reg_chg hrvm hrv0 hrv4 L b z))

private theorem charge_bound (P : Measure LongList) [IsFiniteMeasure P]
    (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (hPm : P.real univ ≤ 1) (rv : Heat.ClockLevel → ℝ) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrvν : Integrable rv ν) (pd : ℝ) (hrvI : ∫ q, rv q ∂ν ≤ pd)
    (hrvP : Integrable (fun z : LongList => rv z.2) P) (hrvPI : ∫ z, rv z.2 ∂P ≤ pd)
    (L : List Heat.ClockLevel) (hL : L.Nodup) (a : Heat.ClockLevel) :
    ∃ B : LongList → ℝ, Integrable B P ∧ (∫ z, B z ∂P) ≤ pd ∧
      ∀ z : LongList, integrateSlots ν (cfun rv L a z) L id ≤ B z := by
  by_cases ha : a ∈ L
  · refine ⟨fun _ => ∫ q, rv q ∂ν, integrable_const _, ?_, fun z => ?_⟩
    · show (∫ _z, (∫ q, rv q ∂ν) ∂P) ≤ pd
      rw [integral_const, smul_eq_mul]
      have h0 : 0 ≤ ∫ q, rv q ∂ν := integral_nonneg hrv0
      calc P.real univ * (∫ q, rv q ∂ν) ≤ 1 * (∫ q, rv q ∂ν) :=
            mul_le_mul_of_nonneg_right hPm h0
        _ ≤ pd := by linarith
    · have e : cfun rv L a z = fun σ : Times => rv (σ a) := funext fun σ => by
        simp [cfun, ha]
      rw [e]
      exact integrateSlots_pay_slot ν hν L hL a ha rv hrv0 hrvν id
  · refine ⟨fun z => rv z.2, hrvP, hrvPI, fun z => ?_⟩
    have e : cfun rv L a z = fun _ : Times => rv z.2 := funext fun σ => by
      simp [cfun, ha]
    rw [e, integrateSlots_constant]
    have hpow : ν.real univ ^ L.length ≤ 1 := pow_le_one₀ measureReal_nonneg hν
    exact mul_le_of_le_one_left (hrv0 _) hpow

private theorem near_slot (P : Measure LongList) [IsFiniteMeasure P]
    (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (hPm : P.real univ ≤ 1)
    (rv : Heat.ClockLevel → ℝ) (hrvm : Measurable rv) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrv4 : ∀ q, rv q ≤ 4) (hrvν : Integrable rv ν) (H pd : ℝ) (hH : 0 ≤ H)
    (hrvI : ∫ q, rv q ∂ν ≤ pd)
    (hrvP : Integrable (fun z : LongList => rv z.2) P) (hrvPI : ∫ z, rv z.2 ∂P ≤ pd)
    (hsweep : ∀ y : Heat.ClockLevel, P.real {z : LongList | z.2 ≤ y ∧ y ≤ z.1} ≤ H)
    (hgood : ∀ᵐ z ∂P, ν.real (Icc z.2 z.1) ≤ H)
    (L : List Heat.ClockLevel) (hL : L.Nodup) (u : Heat.ClockLevel) (hu : u ∈ L)
    (a : Heat.ClockLevel) :
    ∃ X : LongList → ℝ, Integrable X P ∧ (∫ z, X z ∂P) ≤ H * pd ∧
      ∀ᵐ z ∂P, integrateSlots ν (fun σ => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) *
        cfun rv L a z σ) L id ≤ X z := by
  by_cases ha : a ∈ L
  · by_cases hau : a = u
    · refine ⟨fun z => ∫ r, (Icc z.2 z.1).indicator rv r ∂ν,
        near_self_integrable P ν hν rv hrvm hrv0 hrv4, ?_, Eventually.of_forall fun z => ?_⟩
      · exact tonelli_self P ν rv hrvm hrv0 hrv4 hrvν H pd hH hrvI hsweep
      · have hc : ∀ σ : Times, cfun rv L a z σ = rv (σ u) := fun σ => by
          unfold cfun
          simp only [ha, ite_true]
          rw [hau]
        have e : (fun σ : Times => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) *
            cfun rv L a z σ) = fun σ => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * rv (σ u) :=
          funext fun σ => by rw [hc σ]
        rw [e]
        exact strip_self_le ν hν rv hrv0 hrvm hrv4 hrvν L hL u hu (Icc z.2 z.1) measurableSet_Icc id
    · refine ⟨fun _ => H * pd, integrable_const _, ?_, ?_⟩
      · show (∫ _z, H * pd ∂P) ≤ H * pd
        rw [integral_const, smul_eq_mul]
        have h0 : 0 ≤ H * pd := mul_nonneg hH (le_trans (integral_nonneg hrv0) hrvI)
        exact mul_le_of_le_one_left h0 hPm
      · filter_upwards [hgood] with z hz
        have e : (fun σ : Times => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) *
            cfun rv L a z σ) = fun σ => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * rv (σ a) :=
          funext fun σ => by simp [cfun, ha]
        rw [e]
        have hM : ∀ τ : Times, integrateSlots ν (fun τ => rv (τ a)) (L.erase u) τ ≤ ∫ q, rv q ∂ν :=
          fun τ => integrateSlots_pay_slot ν hν (L.erase u) (hL.erase u) a
            ((List.mem_erase_of_ne hau).2 ha) rv hrv0 hrvν τ
        calc _ ≤ ν.real (Icc z.2 z.1) * ∫ q, rv q ∂ν :=
              strip_le ν L hL u hu (Icc z.2 z.1) measurableSet_Icc (fun τ => rv (τ a))
                (reg_rv hrvm hrv0 hrv4 a) (fun τ => hrv0 _) _ hM id
          _ ≤ H * pd := mul_le_mul hz hrvI (integral_nonneg hrv0) hH
  · refine ⟨fun z => H * rv z.2, hrvP.const_mul H, ?_, ?_⟩
    · show (∫ z, H * rv z.2 ∂P) ≤ H * pd
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hrvPI hH
    · filter_upwards [hgood] with z hz
      have e : (fun σ : Times => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) *
          cfun rv L a z σ) = fun σ => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * rv z.2 :=
        funext fun σ => by simp [cfun, ha]
      rw [e]
      have hM : ∀ τ : Times, integrateSlots ν (fun _ : Times => rv z.2) (L.erase u) τ ≤ rv z.2 := by
        intro τ
        rw [integrateSlots_constant]
        exact mul_le_of_le_one_left (hrv0 _) (pow_le_one₀ measureReal_nonneg hν)
      calc _ ≤ ν.real (Icc z.2 z.1) * rv z.2 :=
            strip_le ν L hL u hu (Icc z.2 z.1) measurableSet_Icc (fun _ => rv z.2)
              (reg_const _) (fun _ => hrv0 _) _ hM id
        _ ≤ H * rv z.2 := mul_le_mul_of_nonneg_right hz (hrv0 _)

private theorem list_bound (P : Measure LongList) [IsFiniteMeasure P]
    (g : Heat.ClockLevel → LongList → ℝ) (c : ℝ) (s : List Heat.ClockLevel) :
    (∀ u ∈ s, ∃ X : LongList → ℝ, Integrable X P ∧ (∫ z, X z ∂P) ≤ c ∧
        ∀ᵐ z ∂P, g u z ≤ X z) →
    ∃ Y : LongList → ℝ, Integrable Y P ∧ (∫ z, Y z ∂P) ≤ (s.length : ℝ) * c ∧
      ∀ᵐ z ∂P, (s.map fun u => g u z).sum ≤ Y z := by
  induction s with
  | nil =>
    intro _
    exact ⟨fun _ => 0, integrable_const _, by simp, Eventually.of_forall fun z => by simp⟩
  | cons u s ih =>
    intro h
    obtain ⟨X, hX, hXc, hXg⟩ := h u List.mem_cons_self
    obtain ⟨Y, hY, hYc, hYg⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨fun z => X z + Y z, hX.add hY, ?_, ?_⟩
    · show (∫ z, (X z + Y z) ∂P) ≤ _
      rw [integral_add hX hY]
      have e : ((u :: s).length : ℝ) * c = c + (s.length : ℝ) * c := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [e]
      linarith
    · filter_upwards [hXg, hYg] with z h1 h2
      simp only [List.map_cons, List.sum_cons]
      linarith

private theorem generic_core (P : Measure LongList) [IsFiniteMeasure P]
    (ν : Measure Heat.ClockLevel) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (hPm : P.real univ ≤ 1)
    (rv : Heat.ClockLevel → ℝ) (hrvm : Measurable rv) (hrv0 : ∀ q, 0 ≤ rv q)
    (hrv4 : ∀ q, rv q ≤ 4) (hrvν : Integrable rv ν) (H pd : ℝ) (hH : 0 ≤ H)
    (hpd0 : 0 ≤ pd) (hrvI : ∫ q, rv q ∂ν ≤ pd)
    (hrvP : Integrable (fun z : LongList => rv z.2) P) (hrvPI : ∫ z, rv z.2 ∂P ≤ pd)
    (hsweep : ∀ y : Heat.ClockLevel, P.real {z : LongList | z.2 ≤ y ∧ y ≤ z.1} ≤ H)
    (hgood : ∀ᵐ z ∂P, ν.real (Icc z.2 z.1) ≤ H)
    (L : List Heat.ClockLevel) (hL : L.Nodup) (hlen : L.length ≤ 4)
    (a b : Heat.ClockLevel) :
    Integrable (lossFn ν rv L H a b) P ∧
      (∫ z, |lossFn ν rv L H a b z| ∂P) ≤ 10 * H * pd := by
  have hnn : ∀ z, 0 ≤ lossFn ν rv L H a b z := fun z =>
    integrateSlots_nonneg ν L _ (fun σ => mul_nonneg (add_nonneg hH (nearI_nonneg L z σ))
      (add_nonneg (cfun_nonneg hrv0 L a z σ) (cfun_nonneg hrv0 L b z σ))) id
  have hmeas : Measurable (lossFn ν rv L H a b) := by
    have hI : Measurable (fun p : LongList × Times => nearI L p.1 p.2) :=
      ind_meas L
    have hA : Measurable (fun p : LongList × Times => cfun rv L a p.1 p.2) := chg_meas hrvm L a
    have hB : Measurable (fun p : LongList × Times => cfun rv L b p.1 p.2) := chg_meas hrvm L b
    have hG : Measurable (fun p : LongList × Times =>
        (H + nearI L p.1 p.2) * (cfun rv L a p.1 p.2 + cfun rv L b p.1 p.2)) :=
      (measurable_const.add hI).mul (hA.add hB)
    exact (J_meas ν _ hG L).comp (measurable_id.prodMk measurable_const)
  obtain ⟨Ba, hBa, hBac, hBa'⟩ := charge_bound P ν hν hPm rv hrv0 hrvν pd hrvI hrvP hrvPI L hL a
  obtain ⟨Bb, hBb, hBbc, hBb'⟩ := charge_bound P ν hν hPm rv hrv0 hrvν pd hrvI hrvP hrvPI L hL b
  have hnear : ∀ u ∈ L, ∃ X : LongList → ℝ, Integrable X P ∧ (∫ z, X z ∂P) ≤ 2 * H * pd ∧
      ∀ᵐ z ∂P, integrateSlots ν (fun σ => Tz rv L a b z u σ) L id ≤ X z := by
    intro u hu
    obtain ⟨Xa, hXa, hXac, hXag⟩ := near_slot P ν hν hPm rv hrvm hrv0 hrv4 hrvν H pd hH hrvI
      hrvP hrvPI hsweep hgood L hL u hu a
    obtain ⟨Xb, hXb, hXbc, hXbg⟩ := near_slot P ν hν hPm rv hrvm hrv0 hrv4 hrvν H pd hH hrvI
      hrvP hrvPI hsweep hgood L hL u hu b
    refine ⟨fun z => Xa z + Xb z, hXa.add hXb, ?_, ?_⟩
    · show (∫ z, (Xa z + Xb z) ∂P) ≤ _
      rw [integral_add hXa hXb]
      have e : 2 * H * pd = H * pd + H * pd := by ring
      rw [e]
      linarith
    · filter_upwards [hXag, hXbg] with z h1 h2
      have e : (fun σ : Times => Tz rv L a b z u σ) = fun σ =>
          (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * cfun rv L a z σ +
            (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) * cfun rv L b z σ :=
        funext fun σ => by unfold Tz; exact mul_add _ _ _
      rw [e, integrateSlots_add ν L _ _
        (reg_mul (reg_ind (Icc z.2 z.1) measurableSet_Icc u) (reg_chg hrvm hrv0 hrv4 L a z))
        (reg_mul (reg_ind (Icc z.2 z.1) measurableSet_Icc u) (reg_chg hrvm hrv0 hrv4 L b z)) id]
      show _ ≤ Xa z + Xb z
      linarith
  obtain ⟨Y, hY, hYc, hYg⟩ := list_bound P
    (fun u z => integrateSlots ν (fun σ => Tz rv L a b z u σ) L id) (2 * H * pd) L hnear
  have hΦ : Integrable (fun z => H * (Ba z + Bb z) + Y z) P :=
    ((hBa.add hBb).const_mul H).add hY
  have hpt : ∀ᵐ z ∂P, lossFn ν rv L H a b z ≤ H * (Ba z + Bb z) + Y z := by
    filter_upwards [hYg] with z hz
    have hCz : Heat.Placement.Regular (fun σ : Times => cfun rv L a z σ + cfun rv L b z σ) :=
      (reg_chg hrvm hrv0 hrv4 L a z).add (reg_chg hrvm hrv0 hrv4 L b z)
    have hHC : Heat.Placement.Regular (fun σ : Times => H * (cfun rv L a z σ + cfun rv L b z σ)) :=
      reg_mul (reg_const H) hCz
    have hsum : Heat.Placement.Regular (fun σ : Times =>
        (L.map fun u => Tz rv L a b z u σ).sum) :=
      Heat.Placement.Regular.sum L (fun u => Tz rv L a b z u)
        (fun u _ => reg_Tz hrvm hrv0 hrv4 L a b z u)
    have hF : ∀ σ : Times, (H + nearI L z σ) * (cfun rv L a z σ + cfun rv L b z σ) ≤
        (fun σ : Times => H * (cfun rv L a z σ + cfun rv L b z σ) +
          (L.map fun u => Tz rv L a b z u σ).sum) σ := by
      intro σ
      have k := ind_sum_le L (Icc z.2 z.1) σ (cfun rv L a z σ + cfun rv L b z σ)
        (add_nonneg (cfun_nonneg hrv0 L a z σ) (cfun_nonneg hrv0 L b z σ))
      have hk : (L.map fun u => (Icc z.2 z.1).indicator (fun _ => (1:ℝ)) (σ u) *
          (cfun rv L a z σ + cfun rv L b z σ)) = (L.map fun u => Tz rv L a b z u σ) := rfl
      have hnear' : nearI L z σ * (cfun rv L a z σ + cfun rv L b z σ) ≤
          (L.map fun u => Tz rv L a b z u σ).sum := by
        unfold nearI
        rw [← hk]
        convert k
      show (H + nearI L z σ) * (cfun rv L a z σ + cfun rv L b z σ) ≤
        H * (cfun rv L a z σ + cfun rv L b z σ) + (L.map fun u => Tz rv L a b z u σ).sum
      linarith [hnear']
    have hmono := integrateSlots_mono ν L
      (fun σ : Times => (H + nearI L z σ) * (cfun rv L a z σ + cfun rv L b z σ))
      (fun σ : Times => H * (cfun rv L a z σ + cfun rv L b z σ) +
        (L.map fun u => Tz rv L a b z u σ).sum)
      (fun σ => mul_nonneg (add_nonneg hH (nearI_nonneg L z σ))
        (add_nonneg (cfun_nonneg hrv0 L a z σ) (cfun_nonneg hrv0 L b z σ)))
      (hHC.add hsum) hF id
    have hsplit := integrateSlots_add ν L (fun σ : Times => H * (cfun rv L a z σ + cfun rv L b z σ))
      (fun σ : Times => (L.map fun u => Tz rv L a b z u σ).sum) hHC hsum id
    have hfac := integrateSlots_factor ν L (fun _ : Times => H)
      (fun σ : Times => cfun rv L a z σ + cfun rv L b z σ) (fun _ _ _ _ => rfl) id
    have hJC := integrateSlots_add ν L (cfun rv L a z) (cfun rv L b z)
      (reg_chg hrvm hrv0 hrv4 L a z) (reg_chg hrvm hrv0 hrv4 L b z) id
    have hJS := J_list_sum ν (fun u => fun σ => Tz rv L a b z u σ) L id L
      (fun u _ => reg_Tz hrvm hrv0 hrv4 L a b z u)
    have hBa'' := hBa' z
    have hBb'' := hBb' z
    unfold lossFn
    have hmono' : integrateSlots ν (fun σ : Times => (H + nearI L z σ) *
        (cfun rv L a z σ + cfun rv L b z σ)) L id ≤
        H * (integrateSlots ν (fun σ : Times => cfun rv L a z σ + cfun rv L b z σ) L id) +
          (L.map fun u => integrateSlots ν (fun σ => Tz rv L a b z u σ) L id).sum := by
      refine hmono.trans (le_of_eq ?_)
      rw [hsplit, hfac, hJS]
    have hJC' : integrateSlots ν (fun σ : Times => cfun rv L a z σ + cfun rv L b z σ) L id =
        integrateSlots ν (cfun rv L a z) L id + integrateSlots ν (cfun rv L b z) L id := hJC
    rw [hJC'] at hmono'
    have hHnn : 0 ≤ H := hH
    have h1 : H * (integrateSlots ν (cfun rv L a z) L id + integrateSlots ν (cfun rv L b z) L id) ≤
        H * (Ba z + Bb z) := mul_le_mul_of_nonneg_left (add_le_add hBa'' hBb'') hHnn
    linarith [hmono', h1, hz]
  have hint : Integrable (lossFn ν rv L H a b) P :=
    Integrable.mono' hΦ hmeas.aestronglyMeasurable (by
      filter_upwards [hpt] with z hz
      rw [Real.norm_of_nonneg (hnn z)]
      exact hz)
  have hΦint : (∫ z, (H * (Ba z + Bb z) + Y z) ∂P) ≤ 10 * H * pd := by
    have hI1 : Integrable (fun z => H * (Ba z + Bb z)) P := (hBa.add hBb).const_mul H
    rw [integral_add hI1 hY, integral_const_mul, integral_add hBa hBb]
    have hL4 : (L.length : ℝ) ≤ 4 := by exact_mod_cast hlen
    have h2pd : 0 ≤ 2 * H * pd := by
      have := mul_nonneg hH hpd0
      linarith
    have hY' : (∫ z, Y z ∂P) ≤ 4 * (2 * H * pd) :=
      hYc.trans (mul_le_mul_of_nonneg_right hL4 h2pd)
    have hsum : H * ((∫ z, Ba z ∂P) + ∫ z, Bb z ∂P) ≤ H * (pd + pd) :=
      mul_le_mul_of_nonneg_left (add_le_add hBac hBbc) hH
    have e2 : 10 * H * pd = H * (pd + pd) + 4 * (2 * H * pd) := by ring
    rw [e2]
    linarith
  have hfinal : (∫ z, |lossFn ν rv L H a b z| ∂P) ≤ ∫ z, (H * (Ba z + Bb z) + Y z) ∂P :=
    integral_mono_ae hint.abs hΦ (by
      filter_upwards [hpt] with z hz
      rw [abs_of_nonneg (hnn z)]
      exact hz)
  exact ⟨hint, hfinal.trans hΦint⟩

private theorem job_slots (w : SKSharp.Long.Exterior.Job) :
    w.r.freeSlots.Nodup ∧ w.r.freeSlots.length ≤ 4 := by
  have hmem : w.r ∈ routes 0 w.f.slots w.f.base := by
    exact (List.mem_filter.1 w.mem).1
  have hU : Unused (0 : Heat.ClockLevel) w.f.base w.f.slots := w.f.comb.fresh
  have hlen : w.f.slots.length = 4 := by
    have h1 := congrArg List.length w.f.comb.tags_eq
    rw [List.length_map] at h1
    rw [h1, w.f.order]
    rfl
  have hsub := (freeSlots_sub hmem).length_le
  rw [List.length_map] at hsub
  exact ⟨freeSlots_unique hU hmem, hsub.trans hlen.le⟩

public theorem ExteriorLossBound : SKSharp.Long.Exterior.LossBoundStatement := by
  intro d t hd w
  obtain ⟨hnodup, hlen⟩ := job_slots w
  have hρ : 0 < d.D.ρ := d.ht.1
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure d.D) := by
    delta SKUpper.freeMeasure; infer_instance
  have hPfin : IsFiniteMeasure d.π := hd.support.finite
  have hfree : SKUpper.freeMeasure d.D univ = ENNReal.ofReal (1 - d.D.s) :=
    QuantitativeFollowup.parisiFreeMeasure_univ d.D.profile.val d.D.s
  have hν : (SKUpper.freeMeasure d.D).real univ ≤ 1 := by
    rw [measureReal_def, hfree, ENNReal.toReal_ofReal (by linarith [d.D.floorRange.2])]
    linarith [d.D.floorRange.1]
  have hle : d.π.map Prod.snd ≤ SKUpper.freeMeasure d.D :=
    hd.support.marginal.trans (d.geo.band.trans Measure.restrict_le_self)
  have hPm : d.π.real univ ≤ 1 := by
    have h := (Measure.le_iff.1 hle) univ MeasurableSet.univ
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, hfree] at h
    rw [measureReal_def]
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by linarith [d.D.floorRange.2])] at h'
    linarith [d.D.floorRange.1]
  have hrvEq : ∀ q, Heat.Sites.evenReplicaCharge d.D 1 q = replicaVariance d.D q := fun q => by
    delta Heat.Sites.evenReplicaCharge
    simpa only [Nat.mul_one] using SKSharp.replica_centered_second d.D hρ q
  have hrvm : Measurable (replicaVariance d.D) := by
    have e : replicaVariance d.D = Heat.Sites.evenReplicaCharge d.D 1 :=
      funext fun q => (hrvEq q).symm
    rw [e]
    exact Heat.Sites.evenReplicaCharge_measurable d.D hρ 1
  have hrv4 : ∀ q, replicaVariance d.D q ≤ 4 := fun q => by
    have h := Heat.Sites.evenReplicaCharge_bound d.D 1 q
    rw [hrvEq q, Real.norm_eq_abs] at h
    norm_num at h
    exact (le_abs_self _).trans h
  have hrv0 : ∀ q, 0 ≤ replicaVariance d.D q := fun q => replicaVariance_nonneg d.D q
  have hrvν : Integrable (replicaVariance d.D) (SKUpper.freeMeasure d.D) := hd.support.full.1
  have hrvI : ∫ q, replicaVariance d.D q ∂(SKUpper.freeMeasure d.D) ≤ SKUpper.paddedDefect d.D :=
    hd.support.full.2
  have hrvP : Integrable (fun z : LongList => replicaVariance d.D z.2) d.π :=
    hd.support.variance.1
  have hrvPI : ∫ z, replicaVariance d.D z.2 ∂d.π ≤ SKUpper.paddedDefect d.D := hd.support.variance.2
  have hpd0 : 0 ≤ SKUpper.paddedDefect d.D := hd.scale.pos.2.2.2.2.2
  have hH : 0 ≤ d.H := (hd.scale.pos.2.2.1).le
  have hsweep : ∀ y : Heat.ClockLevel, d.π.real {z : LongList | z.2 ≤ y ∧ y ≤ z.1} ≤ d.H :=
    hd.support.sweep
  have hgood : ∀ᵐ z ∂d.π, (SKUpper.freeMeasure d.D).real (Icc z.2 z.1) ≤ d.H := by
    filter_upwards [hd.support.good] with z hz
    obtain ⟨_, _, _, _, _, _, _, _, h9⟩ := hz
    exact h9
  set a := w.r.tree.sharedLevel (Heat.Sites.markLeft w.f.i) (Heat.Sites.markRight w.f.i) with ha
  set b := w.r.tree.sharedLevel (Heat.Sites.markLeft w.f.j) (Heat.Sites.markRight w.f.j) with hb
  have key := generic_core d.π (SKUpper.freeMeasure d.D) hν hPm (replicaVariance d.D) hrvm hrv0
    hrv4 hrvν d.H (SKUpper.paddedDefect d.D) hH hpd0 hrvI hrvP hrvPI hsweep hgood w.r.freeSlots hnodup
    hlen a b
  have hloss : w.loss d = lossFn (SKUpper.freeMeasure d.D) (replicaVariance d.D) w.r.freeSlots
      d.H a b := by
    funext z
    delta SKSharp.Long.Exterior.Job.loss SKSharp.Long.Exterior.Job.charge
      SKSharp.Long.Exterior.Job.near
    unfold lossFn nearI cfun
    simp only [Finset.sum_pair w.f.ne]
    convert rfl
  delta SKSharp.Long.Exterior.LossBound SKSharp.Long.Paid
  rw [hloss]
  refine ⟨key.1, key.2.trans ?_⟩
  have h0 : 0 ≤ d.H * SKUpper.paddedDefect d.D := mul_nonneg hH hpd0
  linarith

end

end SKSharp.Long.Proofs
