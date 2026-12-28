module
public import SKUpper.Statements.I.PenalizedAttainmentContact
public import SKUpper.Statements.I.MassSlideTracesParts
public import SKUpper.Statements.I.MassSlideTraces

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace KI56

open SKUpper

theorem gal_overlap (μ : Paper.ParisiMeasure) {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((QuantitativeFollowup.parisiOverlapQuantile μ u : Paper.Overlap) : ℝ) ≤ t ↔
      u ≤ Paper.parisiCDF μ t := by
  show QuantitativeFollowup.parisiQuantile μ u ≤ t ↔ _
  rw [QuantitativeFollowup.parisiQuantile_le_iff μ u t ht,
    QuantitativeFollowup.quantileLevel_eq hu]

theorem gal_free (μ : Paper.ParisiMeasure) {s w t : ℝ} (hs : 0 ≤ s)
    (hw : w ∈ Ioc (0:ℝ) (1 - s)) (ht : t ∈ Icc (0:ℝ) 1) :
    ((QuantitativeFollowup.parisiFreeQuantile μ s w : Paper.Overlap) : ℝ) ≤ t ↔
      w ≤ Paper.parisiCDF μ t - s := by
  have hu : s + w ∈ Icc (0:ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h := gal_overlap μ hu ht
  change ((QuantitativeFollowup.parisiOverlapQuantile μ (s + w) : Paper.Overlap) : ℝ) ≤ t ↔ _
  rw [h]
  constructor <;> intro h' <;> linarith

theorem sInf_mem_unit {S : Set ℝ} (hS : S.Nonempty) (hS1 : S ⊆ Icc (0:ℝ) 1) :
    sInf S ∈ Icc (0:ℝ) 1 := by
  have hb : BddBelow S := ⟨0, fun x hx => (hS1 hx).1⟩
  exact ⟨le_csInf hS (fun x hx => (hS1 hx).1),
    (csInf_le hb hS.some_mem).trans (hS1 hS.some_mem).2⟩

theorem sSup_mem_unit {S : Set ℝ} (hS : S.Nonempty) (hS1 : S ⊆ Icc (0:ℝ) 1) :
    sSup S ∈ Icc (0:ℝ) 1 := by
  have ha : BddAbove S := ⟨1, fun x hx => (hS1 hx).2⟩
  exact ⟨(hS1 hS.some_mem).1.trans (le_csSup ha hS.some_mem),
    csSup_le hS (fun x hx => (hS1 hx).2)⟩

theorem center_image_sub {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1 - s) : C '' Ioo a b ⊆ Icc (0:ℝ) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  exact hC.2.2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem cRT_mem {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) (hs : s < 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - s) : centerRightTrace s C v ∈ Icc (0:ℝ) 1 := by
  unfold centerRightTrace
  split_ifs with h
  · exact sInf_mem_unit ((nonempty_Ioo.2 h).image C) (center_image_sub hC hv0 le_rfl)
  · exact sSup_mem_unit ((nonempty_Ioo.2 (by linarith)).image C)
      (center_image_sub hC le_rfl le_rfl)

theorem cLT_mem {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) (hs : s < 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - s) : centerLeftTrace s C v ∈ Icc (0:ℝ) 1 := by
  unfold centerLeftTrace
  split_ifs with h
  · exact sSup_mem_unit ((nonempty_Ioo.2 h).image C) (center_image_sub hC le_rfl hv1)
  · exact sInf_mem_unit ((nonempty_Ioo.2 (by linarith)).image C)
      (center_image_sub hC le_rfl le_rfl)

theorem cRT_mono {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) (hs : s < 1) {v v' : ℝ}
    (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 1 - s) :
    centerRightTrace s C v ≤ centerRightTrace s C v' := by
  unfold centerRightTrace
  by_cases h1 : v' < 1 - s
  · have h0 : v < 1 - s := lt_of_le_of_lt hvv h1
    rw [if_pos h0, if_pos h1]
    apply csInf_le_csInf
    · exact ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC hv le_rfl ⟨x, hx, rfl⟩).1⟩
    · exact (nonempty_Ioo.2 h1).image C
    · exact Set.image_mono (Ioo_subset_Ioo_left hvv)
  · have hv'eq : v' = 1 - s := le_antisymm hv' (not_lt.mp h1)
    by_cases h0 : v < 1 - s
    · rw [if_pos h0, if_neg h1]
      have hmid : (v + (1 - s)) / 2 ∈ Ioo v (1 - s) := ⟨by linarith, by linarith⟩
      calc sInf (C '' Ioo v (1 - s)) ≤ C ((v + (1 - s)) / 2) :=
            csInf_le ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC hv le_rfl ⟨x, hx, rfl⟩).1⟩
              ⟨_, hmid, rfl⟩
        _ ≤ sSup (C '' Ioo 0 (1 - s)) :=
            le_csSup ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC le_rfl le_rfl ⟨x, hx, rfl⟩).2⟩
              ⟨_, ⟨by linarith [hmid.1], by linarith [hmid.2]⟩, rfl⟩
    · rw [if_neg h0, if_neg h1]

theorem cLT_mono {s : ℝ} {C : ℝ → ℝ} (hC : IsCenter s C) (hs : s < 1) {v v' : ℝ}
    (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 1 - s) :
    centerLeftTrace s C v ≤ centerLeftTrace s C v' := by
  unfold centerLeftTrace
  by_cases h1 : 0 < v
  · have h1' : 0 < v' := lt_of_lt_of_le h1 hvv
    rw [if_pos h1, if_pos h1']
    apply csSup_le_csSup
    · exact ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC le_rfl hv' ⟨x, hx, rfl⟩).2⟩
    · exact (nonempty_Ioo.2 h1).image C
    · exact Set.image_mono (Ioo_subset_Ioo_right hvv)
  · rw [if_neg h1]
    by_cases h1' : 0 < v'
    · rw [if_pos h1']
      have hmid : v' / 2 ∈ Ioo 0 v' := ⟨by linarith, by linarith⟩
      calc sInf (C '' Ioo 0 (1 - s)) ≤ C (v' / 2) :=
            csInf_le ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC le_rfl le_rfl ⟨x, hx, rfl⟩).1⟩
              ⟨_, ⟨hmid.1, by linarith [hmid.2]⟩, rfl⟩
        _ ≤ sSup (C '' Ioo 0 v') :=
            le_csSup ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (center_image_sub hC le_rfl hv' ⟨x, hx, rfl⟩).2⟩
              ⟨_, hmid, rfl⟩
    · rw [if_neg h1']

theorem clamp_mem {s : ℝ} (hs : s < 1) (w : ℝ) :
    max 0 (min w (1 - s)) ∈ Icc (0:ℝ) (1 - s) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_mono {s : ℝ} {w w' : ℝ} (h : w ≤ w') :
    max 0 (min w (1 - s)) ≤ max 0 (min w' (1 - s)) :=
  max_le_max le_rfl (min_le_min h le_rfl)

def eF (D : Trial) (x : ℝ) : ℝ := expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x)

def gP (D : Trial) (x : ℝ) : ℝ := eF D x - 2 * (projIcc (0:ℝ) 1 zero_le_one x : ℝ)

def cR (D : Trial) (C : ℝ → ℝ) (w : ℝ) : ℝ :=
  centerRightTrace D.s C (max 0 (min w (1 - D.s)))

def cL (D : Trial) (C : ℝ → ℝ) (w : ℝ) : ℝ :=
  centerLeftTrace D.s C (max 0 (min w (1 - D.s)))

def hxF (D : Trial) (x : ℝ) : ℝ :=
  Paper.parisiCDF D.profile.val (projIcc (0:ℝ) 1 zero_le_one x) - D.s

def aP (D : Trial) (C : ℝ → ℝ) (y x : ℝ) : ℝ :=
  gP D x + (if y ≤ x then cR D C (hxF D x) else cL D C (hxF D x))

theorem eF_cont (D : Trial) : Continuous (eF D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)).comp continuous_projIcc

theorem gP_cont (D : Trial) : Continuous (gP D) := by
  unfold gP
  exact (eF_cont D).sub
    (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))

theorem eF_proj (D : Trial) (x : ℝ) :
    eF D (projIcc (0:ℝ) 1 zero_le_one x : ℝ) = eF D x := by
  unfold eF
  rw [projIcc_val]

theorem eF_bdd (D : Trial) : ∃ B : ℝ, ∀ x, |eF D x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (eF_cont D).continuousOn
  refine ⟨B, fun x => ?_⟩
  have h := hB (projIcc (0:ℝ) 1 zero_le_one x) (projIcc (0:ℝ) 1 zero_le_one x).2
  rw [eF_proj D x, Real.norm_eq_abs] at h
  exact h

theorem proj_mono : Monotone (projIcc (0:ℝ) 1 zero_le_one) := monotone_projIcc zero_le_one

theorem hxF_mono (D : Trial) : Monotone (hxF D) := by
  intro a b hab
  unfold hxF
  exact sub_le_sub_right (Paper.parisiCDF_monotone _ (proj_mono hab)) _

theorem s_lt_one (D : Trial) : D.s < 1 := by linarith [D.floorRange.2]

theorem one_sub_nonneg (D : Trial) : 0 ≤ 1 - D.s := by linarith [D.floorRange.2]

theorem cR_mono (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) : Monotone (cR D C) := by
  intro a b hab
  unfold cR
  exact cRT_mono hC (s_lt_one D) (le_max_left _ _) (clamp_mono hab)
    (max_le (one_sub_nonneg D) (min_le_right _ _))

theorem cL_mono (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) : Monotone (cL D C) := by
  intro a b hab
  unfold cL
  exact cLT_mono hC (s_lt_one D) (le_max_left _ _) (clamp_mono hab)
    (max_le (one_sub_nonneg D) (min_le_right _ _))

theorem cR_mem (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (w : ℝ) :
    cR D C w ∈ Icc (0:ℝ) 1 :=
  cRT_mem hC (s_lt_one D) (clamp_mem (s_lt_one D) w).1 (clamp_mem (s_lt_one D) w).2

theorem cL_mem (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (w : ℝ) :
    cL D C w ∈ Icc (0:ℝ) 1 :=
  cLT_mem hC (s_lt_one D) (clamp_mem (s_lt_one D) w).1 (clamp_mem (s_lt_one D) w).2

theorem aP_measurable (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : ℝ) :
    Measurable (aP D C y) := by
  unfold aP
  have h1 : Measurable (gP D) := (gP_cont D).measurable
  have hR : Measurable (fun x => cR D C (hxF D x)) :=
    ((cR_mono D C hC).comp (hxF_mono D)).measurable
  have hL : Measurable (fun x => cL D C (hxF D x)) :=
    ((cL_mono D C hC).comp (hxF_mono D)).measurable
  exact h1.add (Measurable.ite (measurableSet_le measurable_const measurable_id) hR hL)

theorem aP_bdd (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : ℝ) :
    ∃ B : ℝ, ∀ x, |aP D C y x| ≤ B := by
  obtain ⟨B1, hB1⟩ := eF_bdd D
  refine ⟨B1 + 2 + 1, fun x => ?_⟩
  have hp : (projIcc (0:ℝ) 1 zero_le_one x : ℝ) ∈ Icc (0:ℝ) 1 :=
    (projIcc (0:ℝ) 1 zero_le_one x).2
  have hg : |gP D x| ≤ B1 + 2 := by
    unfold gP
    have h2 : |2 * (projIcc (0:ℝ) 1 zero_le_one x : ℝ)| ≤ 2 := by
      rw [abs_mul]
      have : |(projIcc (0:ℝ) 1 zero_le_one x : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
      norm_num; linarith
    have := abs_sub (eF D x) (2 * (projIcc (0:ℝ) 1 zero_le_one x : ℝ))
    linarith [hB1 x]
  have hi : |(if y ≤ x then cR D C (hxF D x) else cL D C (hxF D x))| ≤ 1 := by
    split_ifs
    · rw [abs_le]; constructor <;> linarith [(cR_mem D C hC (hxF D x)).1, (cR_mem D C hC (hxF D x)).2]
    · rw [abs_le]; constructor <;> linarith [(cL_mem D C hC (hxF D x)).1, (cL_mem D C hC (hxF D x)).2]
  unfold aP
  calc |gP D x + (if y ≤ x then cR D C (hxF D x) else cL D C (hxF D x))|
      ≤ |gP D x| + |(if y ≤ x then cR D C (hxF D x) else cL D C (hxF D x))| := abs_add_le _ _
    _ ≤ B1 + 2 + 1 := by linarith

theorem aP_intervalIntegrable (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y a b : ℝ) :
    IntervalIntegrable (aP D C y) volume a b := by
  obtain ⟨B, hB⟩ := aP_bdd D C hC y
  have key : ∀ c d : ℝ, IntegrableOn (aP D C y) (Ioc c d) volume := fun c d =>
    IntegrableOn.of_bound (measure_Ioc_lt_top)
      (aP_measurable D C hC y).aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)
  exact ⟨key a b, key b a⟩

theorem proj_coe_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (projIcc (0:ℝ) 1 zero_le_one x : ℝ) = x := by
  rw [projIcc_of_mem zero_le_one hx]

theorem cdf_bounds (D : Trial) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    D.s ≤ Paper.parisiCDF D.profile.val x ∧ Paper.parisiCDF D.profile.val x ≤ 1 :=
  ⟨QuantitativePaper.scalarFloor_cdf_lower D.profile.property hx.1,
    Paper.parisiCDF_le_one _ _⟩

theorem hxF_clamp (D : Trial) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    max 0 (min (hxF D x) (1 - D.s)) = hxF D x := by
  have hp : (projIcc (0:ℝ) 1 zero_le_one x : ℝ) = x := proj_coe_of_mem hx
  have hb := cdf_bounds D hx
  have h1 : hxF D x = Paper.parisiCDF D.profile.val x - D.s := by
    unfold hxF; rw [hp]
  have hw0 : 0 ≤ Paper.parisiCDF D.profile.val x - D.s := by linarith [hb.1]
  have hw1 : Paper.parisiCDF D.profile.val x - D.s ≤ 1 - D.s := by linarith [hb.2]
  rw [h1, min_eq_left hw1, max_eq_right hw0]

theorem aP_eq_on (D : Trial) (C : ℝ → ℝ) (y : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    aP D C y x = expectedSelfOverlap D (projIcc (0:ℝ) 1 (by norm_num) x) - 2 * x +
      (if y ≤ x then centerRightTrace D.s C (cdf D x - D.s)
        else centerLeftTrace D.s C (cdf D x - D.s)) := by
  have hp : (projIcc (0:ℝ) 1 zero_le_one x : ℝ) = x := proj_coe_of_mem hx
  have hc : cdf D x - D.s = hxF D x := by
    unfold hxF cdf; rw [hp]
  unfold aP gP eF cR cL
  rw [hp, hc, hxF_clamp D hx]

theorem ioc_inter_Ici_ae {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (Ioc (0:ℝ) 1 ∩ Ici c) =ᵐ[volume] Ioc c 1 := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ (measure_singleton c), measure_mono_null ?_ (measure_singleton c)⟩
  · rintro x ⟨⟨⟨hx0, hx1⟩, hxc⟩, hnt⟩
    rw [mem_singleton_iff]
    by_contra hne
    exact hnt ⟨lt_of_le_of_ne hxc (Ne.symm hne), hx1⟩
  · rintro x ⟨⟨hcx, hx1⟩, hns⟩
    exact (hns ⟨⟨by linarith [hc.1], hx1⟩, le_of_lt hcx⟩).elim

theorem tail_indicator (f : ℝ → ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    ∫ x in Ioc (0:ℝ) 1, (Ici c).indicator f x = ∫ x in c..1, f x := by
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (ioc_inter_Ici_ae hc),
    intervalIntegral.integral_of_le hc.2]

theorem ind_abs_le (a b : Prop) [Decidable a] [Decidable b] :
    |(if a then (1:ℝ) else 0) - (if b then (1:ℝ) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

theorem ind_diff (f : ℝ → ℝ) (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) {y q : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    ∫ x in Ioc (0:ℝ) 1, f x * ((if y ≤ x then (1:ℝ) else 0) - (if q ≤ x then (1:ℝ) else 0))
      = ∫ x in y..q, f x := by
  have hsplit : ∀ x, f x * ((if y ≤ x then (1:ℝ) else 0) - (if q ≤ x then (1:ℝ) else 0))
      = (Ici y).indicator f x - (Ici q).indicator f x := by
    intro x
    by_cases h1 : y ≤ x <;> by_cases h2 : q ≤ x <;> simp [h1, h2, Set.indicator_apply]
  have hI : IntegrableOn f (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hf 0 1)
  simp only [hsplit]
  rw [integral_sub (hI.indicator measurableSet_Ici) (hI.indicator measurableSet_Ici),
    tail_indicator f hy, tail_indicator f hq]
  have h := intervalIntegral.integral_add_adjacent_intervals (hf y q) (hf q 1)
  linarith

theorem slide_integral (η : Measure Paper.Overlap) [IsFiniteMeasure η] (y : Paper.Overlap)
    (x : ℝ) :
    ∫ q, ((if (y:ℝ) ≤ x then (1:ℝ) else 0) - (if (q:ℝ) ≤ x then (1:ℝ) else 0)) ∂η
      = slideVelocity η y x := by
  have hm : MeasurableSet {q : Paper.Overlap | (q:ℝ) ≤ x} :=
    measurableSet_le continuous_subtype_val.measurable measurable_const
  have hind : (fun q : Paper.Overlap => if (q:ℝ) ≤ x then (1:ℝ) else 0)
      = {q : Paper.Overlap | (q:ℝ) ≤ x}.indicator 1 := by
    funext q
    by_cases h : (q:ℝ) ≤ x <;> simp [h, Set.indicator_apply]
  have hBint : Integrable (fun q : Paper.Overlap => if (q:ℝ) ≤ x then (1:ℝ) else 0) η := by
    rw [hind]; exact (integrable_const (1:ℝ)).indicator hm
  rw [integral_sub (integrable_const _) hBint, integral_const, hind, integral_indicator_one hm]
  unfold slideVelocity
  by_cases h : (y:ℝ) ≤ x <;> simp [h, smul_eq_mul]

theorem fubini_var (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : Paper.Overlap)
    (η : Measure Paper.Overlap) [IsFiniteMeasure η] :
    ∫ x in (0:ℝ)..1, aP D C (y:ℝ) x * slideVelocity η y x
      = ∫ q, (∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x) ∂η := by
  obtain ⟨B, hB⟩ := aP_bdd D C hC (y:ℝ)
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : Measurable (fun p : ℝ × Paper.Overlap => aP D C (y:ℝ) p.1 *
      ((if (y:ℝ) ≤ p.1 then (1:ℝ) else 0) - (if (p.2:ℝ) ≤ p.1 then (1:ℝ) else 0))) := by
    apply Measurable.mul
    · exact (aP_measurable D C hC (y:ℝ)).comp measurable_fst
    · apply Measurable.sub
      · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
          measurable_const measurable_const
      · exact Measurable.ite
          (measurableSet_le (continuous_subtype_val.measurable.comp measurable_snd) measurable_fst)
          measurable_const measurable_const
  have hH : Integrable (Function.uncurry fun (x : ℝ) (q : Paper.Overlap) =>
      aP D C (y:ℝ) x * ((if (y:ℝ) ≤ x then (1:ℝ) else 0) - (if (q:ℝ) ≤ x then (1:ℝ) else 0)))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod η) := by
    apply Integrable.of_bound (C := B)
    · exact hmeas.aestronglyMeasurable
    · refine ae_of_all _ (fun p => ?_)
      have h1 := hB p.1
      have h2 := ind_abs_le ((y:ℝ) ≤ p.1) ((p.2:ℝ) ≤ p.1)
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h1
      show ‖aP D C (y:ℝ) p.1 *
        ((if (y:ℝ) ≤ p.1 then (1:ℝ) else 0) - (if (p.2:ℝ) ≤ p.1 then (1:ℝ) else 0))‖ ≤ B
      rw [Real.norm_eq_abs, abs_mul]
      calc |aP D C (y:ℝ) p.1| * |(if (y:ℝ) ≤ p.1 then (1:ℝ) else 0) -
            (if (p.2:ℝ) ≤ p.1 then (1:ℝ) else 0)| ≤ B * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) hB0
        _ = B := mul_one B
  calc ∫ x in (0:ℝ)..1, aP D C (y:ℝ) x * slideVelocity η y x
      = ∫ x in Ioc (0:ℝ) 1, aP D C (y:ℝ) x * slideVelocity η y x :=
        intervalIntegral.integral_of_le zero_le_one
    _ = ∫ x in Ioc (0:ℝ) 1, (∫ q, aP D C (y:ℝ) x *
          ((if (y:ℝ) ≤ x then (1:ℝ) else 0) - (if (q:ℝ) ≤ x then (1:ℝ) else 0)) ∂η) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x _
        dsimp only
        rw [integral_const_mul, slide_integral]
    _ = ∫ q, (∫ x in Ioc (0:ℝ) 1, aP D C (y:ℝ) x *
          ((if (y:ℝ) ≤ x then (1:ℝ) else 0) - (if (q:ℝ) ≤ x then (1:ℝ) else 0))) ∂η :=
        integral_integral_swap hH
    _ = ∫ q, (∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x) ∂η := by
        congr 1
        funext q
        exact ind_diff (aP D C (y:ℝ)) (fun a b => aP_intervalIntegrable D C hC (y:ℝ) a b)
          y.2 q.2

theorem var_aP_form (D : Trial) (C : ℝ → ℝ) (y : Paper.Overlap) (η : Measure Paper.Overlap) :
    (∫ x in (0:ℝ)..1, (expectedSelfOverlap D (projIcc (0:ℝ) 1 (by norm_num) x) - 2 * x +
        (if (y:ℝ) ≤ x then centerRightTrace D.s C (cdf D x - D.s)
          else centerLeftTrace D.s C (cdf D x - D.s))) * slideVelocity η y x)
      = ∫ x in (0:ℝ)..1, aP D C (y:ℝ) x * slideVelocity η y x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [aP_eq_on D C (y:ℝ) hx]

theorem Phi_cont (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : Paper.Overlap) :
    Continuous (fun q : Paper.Overlap => ∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x) :=
  (intervalIntegral.continuous_primitive
    (fun a b => aP_intervalIntegrable D C hC (y:ℝ) a b) (y:ℝ)).comp continuous_subtype_val

theorem Phi_bdd (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : Paper.Overlap) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Paper.Overlap, |∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x| ≤ B := by
  obtain ⟨B, hB⟩ := aP_bdd D C hC (y:ℝ)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨B, hB0, fun q => ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (y:ℝ)) (b := (q:ℝ)) (C := B) (f := aP D C (y:ℝ))
    (fun x _ => by rw [Real.norm_eq_abs]; exact hB x)
  rw [Real.norm_eq_abs] at h
  have hd : |(q:ℝ) - (y:ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [q.2.1, q.2.2, y.2.1, y.2.2]
  calc |∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x| ≤ B * |(q:ℝ) - (y:ℝ)| := h
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hd hB0
    _ = B := mul_one B

theorem Phi_neg_null (D : Trial) (C : ℝ → ℝ) (hC : IsCenter D.s C) (y : Paper.Overlap)
    (hvar : ∀ η : Measure Paper.Overlap, η ≤ freeMeasure D →
      0 ≤ ∫ x in (0:ℝ)..1, aP D C (y:ℝ) x * slideVelocity η y x) :
    freeMeasure D {q | ∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x < 0} = 0 := by
  haveI : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  set Φ : Paper.Overlap → ℝ := fun q => ∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x with hΦ
  set A : Set Paper.Overlap := {q | Φ q < 0} with hAdef
  have hA : MeasurableSet A := measurableSet_lt (Phi_cont D C hC y).measurable measurable_const
  by_contra hne
  have hη : (freeMeasure D).restrict A ≤ freeMeasure D := Measure.restrict_le_self
  have hv := hvar _ hη
  rw [fubini_var D C hC y] at hv
  have hnonneg : 0 ≤ᵐ[(freeMeasure D).restrict A] (fun q => -Φ q) :=
    (ae_restrict_mem hA).mono (fun q hq => by
      have : Φ q < 0 := hq
      show 0 ≤ -Φ q
      linarith)
  obtain ⟨B, _, hB⟩ := Phi_bdd D C hC y
  have hint : IntegrableOn (fun q => -Φ q) A (freeMeasure D) :=
    Integrable.of_bound (C := B) (Phi_cont D C hC y).neg.aestronglyMeasurable
      (ae_of_all _ (fun q => by rw [norm_neg, Real.norm_eq_abs]; exact hB q))
  have hsub : A ⊆ Function.support (fun q => -Φ q) ∩ A := fun q hq =>
    ⟨Function.mem_support.2 (neg_ne_zero.2 (ne_of_lt hq)), hq⟩
  have hpos : 0 < ∫ q in A, -Φ q ∂(freeMeasure D) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono hsub)
  have hv' : 0 ≤ ∫ q in A, Φ q ∂(freeMeasure D) := hv
  have hneg : ∫ q in A, -Φ q ∂(freeMeasure D) = -∫ q in A, Φ q ∂(freeMeasure D) :=
    integral_neg _
  linarith

theorem eF_level (D : Trial) (q : Paper.Overlap) : eF D (q:ℝ) = expectedSelfOverlap D q := by
  unfold eF
  rw [projIcc_of_mem zero_le_one q.2]

theorem gP_level (D : Trial) (q : Paper.Overlap) :
    gP D (q:ℝ) = expectedSelfOverlap D q - 2 * (q:ℝ) := by
  unfold gP
  rw [eF_level, proj_coe_of_mem q.2]

theorem contact_ae (D : Trial) (C : ℝ → ℝ) (hcon : PenalizedContactOnFreeRanks D C) :
    ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo (0:ℝ) (1 - D.s) →
      C w = -gP D ((freeQuantile D w : Paper.Overlap) : ℝ) := by
  have h : ∀ᵐ w ∂(volume.restrict (Ioo (0:ℝ) (1 - D.s))),
      2 * ((freeQuantile D w : Paper.Overlap) : ℝ) =
        expectedSelfOverlap D (freeQuantile D w) + C w := hcon
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  filter_upwards [h] with w hw hwI
  rw [gP_level]
  linarith [hw hwI]

theorem exists_good_point {m b : ℝ} (hmb : m < b) (P : ℝ → Prop)
    (h : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo m b → P w) :
    ∃ w ∈ Ioo m b, P w := by
  by_contra hne
  push_neg at hne
  have hae : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ Ioo m b :=
    h.mono (fun w hw hmem => hne w hmem (hw hmem))
  have h0 : volume (Ioo m b) = 0 := by
    have h := ae_iff.1 hae
    convert h using 2
    ext w
    simp
  rw [Real.volume_Ioo] at h0
  exact absurd h0 (ne_of_gt (ENNReal.ofReal_pos.2 (by linarith)))

theorem ae_ne_const (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  apply ae_iff.2
  have : {x : ℝ | ¬ (x ≠ c)} = {c} := by ext x; simp
  rw [this]
  exact measure_singleton c

theorem approx_step (D : Trial) (C : ℝ → ℝ) (q δ ε w : ℝ) (hδc : ∀ ⦃x : ℝ⦄, dist x q < δ →
      dist (gP D x) (gP D q) < ε)
    (hδ : 0 < δ)
    (hCw : C w = -gP D ((freeQuantile D w : Paper.Overlap) : ℝ))
    (hlo : q - δ / 2 ≤ ((freeQuantile D w : Paper.Overlap) : ℝ))
    (hhi : ((freeQuantile D w : Paper.Overlap) : ℝ) ≤ q) :
    -gP D q - ε ≤ C w ∧ C w ≤ -gP D q + ε := by
  have hd : dist ((freeQuantile D w : Paper.Overlap) : ℝ) q < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h := hδc hd
  rw [Real.dist_eq, abs_lt] at h
  rw [hCw]
  constructor <;> linarith [h.1, h.2]

theorem core_approx (D : Trial) (C : ℝ → ℝ) (hcon : PenalizedContactOnFreeRanks D C)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (hGq : D.s < Paper.parisiCDF D.profile.val q)
    (hG : ∀ p : ℝ, 0 ≤ p → p < q → Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a0 : ℝ, a0 < Paper.parisiCDF D.profile.val q - D.s ∧
      ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo a0 (Paper.parisiCDF D.profile.val q - D.s) →
        0 < w → (-gP D q - ε ≤ C w ∧ C w ≤ -gP D q + ε) := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 ((gP_cont D).continuousAt (x := q)) ε hε
  have hFq : Paper.parisiCDF D.profile.val q ≤ 1 := Paper.parisiCDF_le_one _ _
  have hgood := contact_ae D C hcon
  have hs0 : (0:ℝ) ≤ D.s := le_of_lt D.floorRange.1
  by_cases hcase : 0 ≤ q - δ / 2
  · have ht' : q - δ / 2 ∈ Icc (0:ℝ) 1 := ⟨hcase, by linarith [hq.2]⟩
    refine ⟨Paper.parisiCDF D.profile.val (q - δ / 2) - D.s, by
      have := hG (q - δ / 2) hcase (by linarith); linarith, ?_⟩
    filter_upwards [hgood] with w hw
    intro hmem hw0
    have hwlt : w < Paper.parisiCDF D.profile.val q - D.s := hmem.2
    have hwa : Paper.parisiCDF D.profile.val (q - δ / 2) - D.s < w := hmem.1
    have hwI : w ∈ Ioc (0:ℝ) (1 - D.s) := ⟨hw0, by linarith⟩
    have hhi : ((freeQuantile D w : Paper.Overlap) : ℝ) ≤ q :=
      (gal_free D.profile.val hs0 hwI hq).2 (by linarith)
    have hlo : q - δ / 2 ≤ ((freeQuantile D w : Paper.Overlap) : ℝ) := by
      by_contra hc
      push_neg at hc
      have h1 := (gal_free D.profile.val hs0 hwI ht').1 hc.le
      linarith
    exact approx_step D C q δ ε w hδc hδ (hw ⟨hw0, by linarith⟩) hlo hhi
  · refine ⟨-1, by linarith [D.floorRange.1], ?_⟩
    filter_upwards [hgood] with w hw
    intro hmem hw0
    have hwlt : w < Paper.parisiCDF D.profile.val q - D.s := hmem.2
    have hwI : w ∈ Ioc (0:ℝ) (1 - D.s) := ⟨hw0, by linarith⟩
    have hhi : ((freeQuantile D w : Paper.Overlap) : ℝ) ≤ q :=
      (gal_free D.profile.val hs0 hwI hq).2 (by linarith)
    have hlo : q - δ / 2 ≤ ((freeQuantile D w : Paper.Overlap) : ℝ) := by
      have := (freeQuantile D w).2.1
      linarith
    exact approx_step D C q δ ε w hδc hδ (hw ⟨hw0, by linarith⟩) hlo hhi

theorem R_bound (D : Trial) (C : ℝ → ℝ) (hcon : PenalizedContactOnFreeRanks D C)
    (hC : IsCenter D.s C) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1)
    (hGq : D.s < Paper.parisiCDF D.profile.val q)
    (hG : ∀ p : ℝ, 0 ≤ p → p < q → Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val q)
    (x : ℝ) (hx0 : 0 ≤ x) (hxq : x < q) :
    cR D C (hxF D x) ≤ -gP D q := by
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨hx0, by linarith [hq.2]⟩
  have hb := cdf_bounds D hx
  have hwx : hxF D x = Paper.parisiCDF D.profile.val x - D.s := by
    unfold hxF; rw [proj_coe_of_mem hx]
  have hw0 : 0 ≤ hxF D x := by rw [hwx]; linarith [hb.1]
  have hwlt : hxF D x < Paper.parisiCDF D.profile.val q - D.s := by
    rw [hwx]; linarith [hG x hx0 hxq]
  have hF1 : Paper.parisiCDF D.profile.val q ≤ 1 := Paper.parisiCDF_le_one _ _
  have hw1 : hxF D x < 1 - D.s := by linarith
  have hcR : cR D C (hxF D x) = centerRightTrace D.s C (hxF D x) := by
    unfold cR; rw [hxF_clamp D hx]
  rw [hcR]
  unfold centerRightTrace
  rw [if_pos hw1]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a0, ha0, hgood⟩ := core_approx D C hcon q hq hGq hG ε hε
  have hm0 : 0 ≤ max a0 (hxF D x) := le_trans hw0 (le_max_right _ _)
  have hmb : max a0 (hxF D x) < Paper.parisiCDF D.profile.val q - D.s := max_lt ha0 hwlt
  obtain ⟨u, hu, hP⟩ := exists_good_point hmb
    (fun w => -gP D q - ε ≤ C w ∧ C w ≤ -gP D q + ε)
    (hgood.mono (fun w hw hmem =>
      hw ⟨lt_of_le_of_lt (le_max_left _ _) hmem.1, hmem.2⟩ (lt_of_le_of_lt hm0 hmem.1)))
  have hu1 : hxF D x < u := lt_of_le_of_lt (le_max_right _ _) hu.1
  have hu2 : u < 1 - D.s := lt_of_lt_of_le hu.2 (by linarith)
  have hbdd : BddBelow (C '' Ioo (hxF D x) (1 - D.s)) :=
    ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (center_image_sub hC hw0 le_rfl ⟨v, hv, rfl⟩).1⟩
  have hmem : C u ∈ C '' Ioo (hxF D x) (1 - D.s) := ⟨u, ⟨hu1, hu2⟩, rfl⟩
  have hle := csInf_le hbdd hmem
  have hPu : -gP D q - ε ≤ C u ∧ C u ≤ -gP D q + ε := hP
  linarith [hPu.2]

theorem L_bound (D : Trial) (C : ℝ → ℝ) (hcon : PenalizedContactOnFreeRanks D C)
    (hC : IsCenter D.s C) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1)
    (hGq : D.s < Paper.parisiCDF D.profile.val q)
    (hG : ∀ p : ℝ, 0 ≤ p → p < q → Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val q)
    (x : ℝ) (hqx : q < x) (hx1 : x ≤ 1) :
    -gP D q ≤ cL D C (hxF D x) := by
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.1], hx1⟩
  have hb := cdf_bounds D hx
  have hwx : hxF D x = Paper.parisiCDF D.profile.val x - D.s := by
    unfold hxF; rw [proj_coe_of_mem hx]
  have hFqx : Paper.parisiCDF D.profile.val q ≤ Paper.parisiCDF D.profile.val x :=
    Paper.parisiCDF_monotone _ hqx.le
  have hwpos : 0 < hxF D x := by rw [hwx]; linarith
  have hw1 : hxF D x ≤ 1 - D.s := by rw [hwx]; linarith [hb.2]
  have hcL : cL D C (hxF D x) = centerLeftTrace D.s C (hxF D x) := by
    unfold cL; rw [hxF_clamp D hx]
  rw [hcL]
  unfold centerLeftTrace
  rw [if_pos hwpos]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a0, ha0, hgood⟩ := core_approx D C hcon q hq hGq hG ε hε
  have hFpos : 0 < Paper.parisiCDF D.profile.val q - D.s := by linarith
  have hm : max a0 0 < Paper.parisiCDF D.profile.val q - D.s := max_lt ha0 hFpos
  obtain ⟨u, hu, hP⟩ := exists_good_point hm
    (fun w => -gP D q - ε ≤ C w ∧ C w ≤ -gP D q + ε)
    (hgood.mono (fun w hw hmem =>
      hw ⟨lt_of_le_of_lt (le_max_left _ _) hmem.1, hmem.2⟩ (lt_of_le_of_lt (le_max_right _ _) hmem.1)))
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_right _ _) hu.1
  have huW : u < hxF D x := lt_of_lt_of_le hu.2 (by linarith)
  have hmemS : C u ∈ C '' Ioo 0 (hxF D x) := ⟨u, ⟨hu0, huW⟩, rfl⟩
  have hbdd : BddAbove (C '' Ioo 0 (hxF D x)) :=
    ⟨1, by rintro _ ⟨v, hv, rfl⟩; exact (center_image_sub hC le_rfl hw1 ⟨v, hv, rfl⟩).2⟩
  have hle := le_csSup hbdd hmemS
  have hPu : -gP D q - ε ≤ C u ∧ C u ≤ -gP D q + ε := hP
  linarith [hPu.1]

theorem pointwise_ge (D : Trial) (C : ℝ → ℝ) (hcon : PenalizedContactOnFreeRanks D C)
    (hC : IsCenter D.s C) (y q : Paper.Overlap)
    (hGq : D.s < Paper.parisiCDF D.profile.val (q:ℝ))
    (hG : ∀ p : ℝ, 0 ≤ p → p < (q:ℝ) →
      Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val (q:ℝ)) :
    (∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x) ≤ ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D q) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => gP D x - gP D q) volume a b :=
    fun a b => ((gP_cont D).sub continuous_const).intervalIntegrable a b
  have haP := aP_intervalIntegrable D C hC (y:ℝ)
  have hsplit : (∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D q))
      - (∫ x in (y:ℝ)..(q:ℝ), aP D C (y:ℝ) x)
      = ∫ x in (y:ℝ)..(q:ℝ), ((gP D x - gP D q) - aP D C (y:ℝ) x) :=
    (intervalIntegral.integral_sub (hint _ _) (haP _ _)).symm
  have hnonneg : 0 ≤ ∫ x in (y:ℝ)..(q:ℝ), ((gP D x - gP D q) - aP D C (y:ℝ) x) := by
    rcases le_total (y:ℝ) (q:ℝ) with hyq | hqy
    · rw [intervalIntegral.integral_of_le hyq]
      apply setIntegral_nonneg_of_ae_restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_ne_const (q:ℝ))] with x hx hxq
      obtain ⟨hyx, hxq'⟩ := hx
      have hxlt : x < (q:ℝ) := lt_of_le_of_ne hxq' hxq
      have hRb := R_bound D C hcon hC (q:ℝ) q.2 hGq hG x (le_trans y.2.1 hyx.le) hxlt
      have hite : aP D C (y:ℝ) x = gP D x + cR D C (hxF D x) := by
        unfold aP; rw [if_pos hyx.le]
      show 0 ≤ (gP D x - gP D (q:ℝ)) - aP D C (y:ℝ) x
      rw [hite]
      linarith
    · rw [intervalIntegral.integral_symm (q:ℝ) (y:ℝ), intervalIntegral.integral_of_le hqy]
      have h2 : 0 ≤ ∫ x in Ioc (q:ℝ) (y:ℝ), -((gP D x - gP D (q:ℝ)) - aP D C (y:ℝ) x) := by
        apply setIntegral_nonneg_of_ae_restrict
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_ne_const (y:ℝ))] with x hx hxy
        obtain ⟨hqx, hxy'⟩ := hx
        have hxlt : x < (y:ℝ) := lt_of_le_of_ne hxy' hxy
        have hLb := L_bound D C hcon hC (q:ℝ) q.2 hGq hG x hqx (le_trans hxy' y.2.2)
        have hite : aP D C (y:ℝ) x = gP D x + cL D C (hxF D x) := by
          unfold aP; rw [if_neg (not_le.2 hxlt)]
        show 0 ≤ -((gP D x - gP D (q:ℝ)) - aP D C (y:ℝ) x)
        rw [hite]
        linarith
      rw [integral_neg] at h2
      linarith
  linarith [hsplit, hnonneg]

theorem null_V (μ : Paper.ParisiMeasure) (s : ℝ) (hs : 0 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    QuantitativeFollowup.parisiFreeMeasure μ s
      {q : Paper.Overlap | r < (q:ℝ) ∧ Paper.parisiCDF μ (q:ℝ) = Paper.parisiCDF μ r} = 0 := by
  have h1 : MeasurableSet {q : Paper.Overlap | r < (q:ℝ)} :=
    measurableSet_lt measurable_const continuous_subtype_val.measurable
  have hF : Measurable (fun q : Paper.Overlap => Paper.parisiCDF μ (q:ℝ)) :=
    (Paper.parisiCDF_monotone μ).measurable.comp continuous_subtype_val.measurable
  have h2 : MeasurableSet {q : Paper.Overlap | Paper.parisiCDF μ (q:ℝ) = Paper.parisiCDF μ r} :=
    measurableSet_eq_fun hF measurable_const
  have hV : MeasurableSet {q : Paper.Overlap | r < (q:ℝ) ∧ Paper.parisiCDF μ (q:ℝ) = Paper.parisiCDF μ r} :=
    h1.inter h2
  unfold QuantitativeFollowup.parisiFreeMeasure
  rw [Measure.map_apply (QuantitativeFollowup.parisiOverlapQuantile_measurable μ) hV,
    Measure.restrict_apply ((QuantitativeFollowup.parisiOverlapQuantile_measurable μ) hV)]
  refine measure_mono_null ?_ measure_empty
  rintro u ⟨⟨hr1, hFq⟩, hu⟩
  exfalso
  have hu01 : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have hQ01 := (QuantitativeFollowup.parisiOverlapQuantile μ u).2
  have hA : u ≤ Paper.parisiCDF μ ((QuantitativeFollowup.parisiOverlapQuantile μ u : Paper.Overlap) : ℝ) :=
    (gal_overlap μ hu01 hQ01).1 le_rfl
  have hr01 : r ∈ Icc (0:ℝ) 1 := ⟨hr, by linarith [hQ01.2]⟩
  have hB : ¬ (u ≤ Paper.parisiCDF μ r) := fun h =>
    (not_le.2 hr1) ((gal_overlap μ hu01 hr01).2 h)
  exact hB (hA.trans_eq hFq)

theorem good_compl_null (D : Trial) :
    freeMeasure D {q : Paper.Overlap | ¬ (D.s < Paper.parisiCDF D.profile.val (q:ℝ) ∧
      ∀ p : ℝ, 0 ≤ p → p < (q:ℝ) →
        Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val (q:ℝ))} = 0 := by
  have hs0 : 0 ≤ D.s := le_of_lt D.floorRange.1
  have hμs : D.profile.val ∈ QuantitativePaper.scalarFloor D.s := D.profile.property
  have hZ : freeMeasure D {q : Paper.Overlap | (q:ℝ) ≤ 0 ∧
      Paper.parisiCDF D.profile.val (q:ℝ) ≤ D.s} = 0 := by
    by_cases h0 : Paper.parisiCDF D.profile.val 0 ≤ D.s
    · refine measure_mono_null (t := {q : Paper.Overlap | (q:ℝ) ≤ 0}) (fun q hq => hq.1) ?_
      have hc := QuantitativeFollowup.parisiFreeMeasure_cdf D.profile.val D.s 0
        ⟨hs0, by linarith [D.floorRange.2]⟩ hμs ⟨le_rfl, zero_le_one⟩
      show QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
        {q : Paper.Overlap | (q:ℝ) ≤ 0} = 0
      rw [hc]
      exact ENNReal.ofReal_eq_zero.2 (by linarith)
    · refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro q ⟨hq0, hFq⟩
      exfalso
      have hmono : Paper.parisiCDF D.profile.val 0 ≤ Paper.parisiCDF D.profile.val (q:ℝ) :=
        Paper.parisiCDF_monotone _ q.2.1
      linarith
  have hV : ∀ r : ℚ, freeMeasure D {q : Paper.Overlap | (0:ℝ) ≤ (r:ℝ) ∧ (r:ℝ) < (q:ℝ) ∧
      Paper.parisiCDF D.profile.val (q:ℝ) = Paper.parisiCDF D.profile.val (r:ℝ)} = 0 := by
    intro r
    by_cases hr : (0:ℝ) ≤ (r:ℝ)
    · refine measure_mono_null ?_ (null_V D.profile.val D.s hs0 r hr)
      rintro q ⟨_, h2, h3⟩
      exact ⟨h2, h3⟩
    · refine measure_mono_null ?_ measure_empty
      rintro q ⟨h1, _⟩
      exact absurd h1 hr
  have hcover : {q : Paper.Overlap | ¬ (D.s < Paper.parisiCDF D.profile.val (q:ℝ) ∧
      ∀ p : ℝ, 0 ≤ p → p < (q:ℝ) →
        Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val (q:ℝ))} ⊆
      {q : Paper.Overlap | (q:ℝ) ≤ 0 ∧ Paper.parisiCDF D.profile.val (q:ℝ) ≤ D.s} ∪
        ⋃ r : ℚ, {q : Paper.Overlap | (0:ℝ) ≤ (r:ℝ) ∧ (r:ℝ) < (q:ℝ) ∧
          Paper.parisiCDF D.profile.val (q:ℝ) = Paper.parisiCDF D.profile.val (r:ℝ)} := by
    intro q hq
    by_cases hFs : Paper.parisiCDF D.profile.val (q:ℝ) ≤ D.s
    · by_cases hq0 : (q:ℝ) ≤ 0
      · exact Or.inl ⟨hq0, hFs⟩
      · push_neg at hq0
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq0
        right
        rw [Set.mem_iUnion]
        refine ⟨r, hr1.le, hr2, ?_⟩
        have hsr : D.s ≤ Paper.parisiCDF D.profile.val (r:ℝ) :=
          QuantitativePaper.scalarFloor_cdf_lower D.profile.property hr1.le
        have hrq : Paper.parisiCDF D.profile.val (r:ℝ) ≤ Paper.parisiCDF D.profile.val (q:ℝ) :=
          Paper.parisiCDF_monotone _ hr2.le
        exact le_antisymm (by linarith) hrq
    · right
      have hex : ∃ p : ℝ, 0 ≤ p ∧ p < (q:ℝ) ∧ Paper.parisiCDF D.profile.val (q:ℝ) ≤
          Paper.parisiCDF D.profile.val p := by
        by_contra hcon
        push_neg at hcon
        exact hq ⟨not_le.1 hFs, fun p hp0 hpq => hcon p hp0 hpq⟩
      obtain ⟨p, hp0, hpq, hFp⟩ := hex
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hpq
      rw [Set.mem_iUnion]
      refine ⟨r, ⟨hp0.trans hr1.le, hr2, ?_⟩⟩
      apply le_antisymm
      · exact hFp.trans (Paper.parisiCDF_monotone _ hr1.le)
      · exact Paper.parisiCDF_monotone _ hr2.le
  refine measure_mono_null hcover (measure_union_null hZ (measure_iUnion_null hV))

theorem psi_cont (D : Trial) (y : Paper.Overlap) :
    Continuous (fun q : Paper.Overlap => ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D (q:ℝ))) := by
  have hPc : Continuous (fun t : ℝ => ∫ x in (y:ℝ)..t, gP D x) :=
    intervalIntegral.continuous_primitive (fun a b => (gP_cont D).intervalIntegrable a b) _
  have hfun : (fun q : Paper.Overlap => ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D (q:ℝ))) =
      fun q : Paper.Overlap =>
        (∫ x in (y:ℝ)..(q:ℝ), gP D x) - ((q:ℝ) - (y:ℝ)) * gP D (q:ℝ) := by
    funext q
    rw [intervalIntegral.integral_sub ((gP_cont D).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hfun]
  exact (hPc.comp continuous_subtype_val).sub
    ((continuous_subtype_val.sub continuous_const).mul ((gP_cont D).comp continuous_subtype_val))

theorem main_proof :
    SKUpper.PenalizedAttainmentContactStatement → SKUpper.MassSlideObjectiveVariationStatement →
      SKUpper.MassSlideSupportPrimitiveStatement := by
  intro hcontact hvar D C hpen q hq y
  have hC : IsCenter D.s C := hpen.2.1
  have hcon : PenalizedContactOnFreeRanks D C := hcontact.2 D C hpen
  have hV : ∀ η : Measure Paper.Overlap, η ≤ freeMeasure D →
      0 ≤ ∫ x in (0:ℝ)..1, aP D C (y:ℝ) x * slideVelocity η y x := by
    intro η hη
    rw [← var_aP_form D C y η]
    exact hvar D C η y hpen hη
  have hA := Phi_neg_null D C hC y hV
  have hG := good_compl_null D
  have hK : IsClosed {q : Paper.Overlap | 0 ≤ ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D (q:ℝ))} :=
    isClosed_le continuous_const (psi_cont D y)
  have hK_ae : {q : Paper.Overlap | 0 ≤ ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D (q:ℝ))}
      ∈ ae (freeMeasure D) := by
    rw [mem_ae_iff]
    refine measure_mono_null ?_ (measure_union_null hG hA)
    intro q' hq'
    by_cases hg : (D.s < Paper.parisiCDF D.profile.val (q':ℝ) ∧
        ∀ p : ℝ, 0 ≤ p → p < (q':ℝ) →
          Paper.parisiCDF D.profile.val p < Paper.parisiCDF D.profile.val (q':ℝ))
    · right
      have hle := pointwise_ge D C hcon hC y q' hg.1 hg.2
      have hneg : ∫ x in (y:ℝ)..(q':ℝ), (gP D x - gP D (q':ℝ)) < 0 := not_le.1 hq'
      show ∫ x in (y:ℝ)..(q':ℝ), aP D C (y:ℝ) x < 0
      linarith
    · left
      exact hg
  have hsupp := MeasureTheory.Measure.support_subset_of_isClosed hK hK_ae
  have hfin : q ∈ {q' : Paper.Overlap | 0 ≤ ∫ x in (y:ℝ)..(q':ℝ), (gP D x - gP D (q':ℝ))} :=
    hsupp hq
  have hkey : ∫ x in (y:ℝ)..(q:ℝ), (gP D x - gP D (q:ℝ)) =
      ∫ x in (y:ℝ)..(q:ℝ), (expectedSelfOverlap D (projIcc (0:ℝ) 1 (by norm_num) x)
        - expectedSelfOverlap D q - 2 * (x - (q:ℝ))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx01 : x ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc y.2 q.2 hx
    dsimp only
    rw [gP_level]
    unfold gP eF
    rw [proj_coe_of_mem hx01]
    ring
  show 0 ≤ ∫ x in (y:ℝ)..(q:ℝ), (expectedSelfOverlap D (projIcc (0:ℝ) 1 (by norm_num) x)
        - expectedSelfOverlap D q - 2 * (x - (q:ℝ)))
  rw [← hkey]
  exact hfin

end KI56

public theorem SKUpper.W.K_I_5_6_4a04e427301a.main : SKUpper.PenalizedAttainmentContactStatement → SKUpper.MassSlideObjectiveVariationStatement → SKUpper.MassSlideSupportPrimitiveStatement :=
  KI56.main_proof
