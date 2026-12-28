module
public import SKPortable.RankSlices

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SKPortable

private lemma restrictedQuantile_monoOn (η : Measure RankLevel) :
    MonotoneOn (restrictedQuantile η) (Icc 0 (η.real univ)) := by
  let b := η.real univ
  let S := fun w : ℝ => {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}}
  have hb : η.real univ = b := rfl
  intro u hu v hv huv
  unfold restrictedQuantile
  apply monotone_projIcc
  have ht : BddBelow (S u) := ⟨0, fun x hx => hx.1.1⟩
  have hs : (S v).Nonempty := by
    refine ⟨1, ?_⟩
    constructor
    · norm_num
    · have heq : {q : RankLevel | (q : ℝ) ≤ (1 : ℝ)} = univ := by
        ext q
        simp only [mem_setOf_eq, mem_univ]
        exact ⟨fun _ => trivial, fun _ => q.2.2⟩
      rw [heq]
      exact hv.2
  have hsub : S v ⊆ S u := by
    intro x hx
    exact ⟨hx.1, huv.trans hx.2⟩
  exact csInf_le_csInf ht hs hsub

private lemma rankCDF_nonneg (η : Measure RankLevel) (x : ℝ) :
    0 ≤ η.real {q : RankLevel | (q : ℝ) ≤ x} := by
  exact ENNReal.toReal_nonneg

private lemma rankCDF_le_total (η : Measure RankLevel) (hfin : η univ < ⊤) (x : ℝ) :
    η.real {q : RankLevel | (q : ℝ) ≤ x} ≤ η.real univ := by
  letI : IsFiniteMeasure η := ⟨hfin⟩
  apply ENNReal.toReal_mono (measure_ne_top η _)
  exact measure_mono (subset_univ _)

private lemma restrictedQuantile_eq_zero_of_le_zero (η : Measure RankLevel) (w : ℝ)
    (hw : w ≤ 0) : restrictedQuantile η w = ⟨0, by constructor <;> norm_num⟩ := by
  let S := {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}}
  have hS : S = Icc 0 1 := by
    ext x
    simp only [Set.mem_setOf_eq, mem_Icc]
    constructor
    · intro hx
      exact hx.1
    · intro hx
      exact ⟨hx, hw.trans (rankCDF_nonneg η x)⟩
  unfold restrictedQuantile
  change Set.projIcc 0 1 zero_le_one (sInf S) = _
  rw [hS, csInf_Icc zero_le_one]
  apply Subtype.ext
  simp [Set.projIcc]

private lemma restrictedQuantile_eq_zero_of_total_lt (η : Measure RankLevel) (hfin : η univ < ⊤)
    (w : ℝ) (hw : η.real univ < w) : restrictedQuantile η w = ⟨0, by constructor <;> norm_num⟩ := by
  let S := {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}}
  have hS : S = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨_, hx⟩
    exact (not_le_of_gt hw) (hx.trans (rankCDF_le_total η hfin x))
  unfold restrictedQuantile
  change Set.projIcc 0 1 zero_le_one (sInf S) = _
  rw [hS, Real.sInf_empty]
  apply Subtype.ext
  simp [Set.projIcc]

private lemma restrictedQuantile_measurable (η : Measure RankLevel) (hfin : η univ < ⊤) :
    Measurable (restrictedQuantile η) := by
  let b := η.real univ
  have hmono := restrictedQuantile_monoOn η
  apply measurable_of_Ioi
  intro q
  apply (ordConnected_def.mpr ?_).measurableSet
  intro x hx y hy z hz
  change q < restrictedQuantile η x at hx
  change q < restrictedQuantile η y at hy
  have hxI : x ∈ Icc 0 b := by
    constructor
    · by_contra h
      have hx' : x < 0 := lt_of_not_ge h
      rw [restrictedQuantile_eq_zero_of_le_zero η x (le_of_lt hx')] at hx
      exact (not_lt_of_ge q.2.1) hx
    · by_contra h
      have hx' : b < x := lt_of_not_ge h
      rw [restrictedQuantile_eq_zero_of_total_lt η hfin x hx'] at hx
      exact (not_lt_of_ge q.2.1) hx
  have hyI : y ∈ Icc 0 b := by
    constructor
    · by_contra h
      have hy' : y < 0 := lt_of_not_ge h
      rw [restrictedQuantile_eq_zero_of_le_zero η y (le_of_lt hy')] at hy
      exact (not_lt_of_ge q.2.1) hy
    · by_contra h
      have hy' : b < y := lt_of_not_ge h
      rw [restrictedQuantile_eq_zero_of_total_lt η hfin y hy'] at hy
      exact (not_lt_of_ge q.2.1) hy
  have hzI : z ∈ Icc 0 b := ⟨hxI.1.trans hz.1, hz.2.trans hyI.2⟩
  exact lt_of_lt_of_le hx (hmono hxI hzI hz.1)

private lemma rankCDF_right_approx (η : Measure RankLevel) (hfin : η univ < ⊤)
    (q : RankLevel) (w : ℝ) (hw : rankCDF η q < w) :
    ∃ r : ℝ, (q : ℝ) < r ∧ η {p : RankLevel | (p : ℝ) ≤ r} < ENNReal.ofReal w := by
  let s : ℝ → Set RankLevel := fun r => {p | (p : ℝ) ≤ r}
  have hsetfin : η (Iic q) < ⊤ := lt_of_le_of_lt (measure_mono (subset_univ _)) hfin
  have hmass : η (Iic q) < ENNReal.ofReal w :=
    (ENNReal.lt_ofReal_iff_toReal_lt hsetfin.ne).2 hw
  have hinter : (⋂ r : ℝ, ⋂ (_ : r > (q : ℝ)), s r) = Iic q := by
    ext p
    simp only [Set.mem_iInter, mem_Iic]
    constructor
    · intro hp
      by_contra h
      obtain ⟨r, hqr, hrp⟩ := exists_between (lt_of_not_ge h)
      exact (not_lt_of_ge (hp r hqr)) hrp
    · intro hp r hr
      have hp' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp
      exact hp'.trans (le_of_lt (show (q : ℝ) < r from hr))
  have hT : Filter.Tendsto (η ∘ s) (nhdsWithin (q : ℝ) (Ioi (q : ℝ)))
      (nhds (η (Iic q))) := by
    have hbase := MeasureTheory.tendsto_measure_biInter_gt (μ := η) (s := s) (a := (q : ℝ))
      (fun r hr => (measurableSet_Iic.preimage measurable_subtype_coe).nullMeasurableSet)
      (fun i j _ hij p hp => hp.trans hij)
      ⟨(q : ℝ) + 1, by linarith, by
        apply ne_of_lt
        exact lt_of_le_of_lt (measure_mono (subset_univ _)) hfin⟩
    simpa only [hinter] using hbase
  have hev : ∀ᶠ r : ℝ in nhdsWithin (q : ℝ) (Ioi (q : ℝ)),
      η (s r) < ENNReal.ofReal w := hT.eventually (isOpen_Iio.mem_nhds hmass)
  have hself : ∀ᶠ r : ℝ in nhdsWithin (q : ℝ) (Ioi (q : ℝ)), (q : ℝ) < r :=
    self_mem_nhdsWithin
  obtain ⟨r, hr, hrq⟩ := (hev.and hself).exists
  exact ⟨r, hrq, by simpa only [s] using hr⟩

private lemma restrictedQuantile_le_iff (η : Measure RankLevel) (hfin : η univ < ⊤)
    (w : ℝ) (hwpos : 0 < w) (hwle : w ≤ η.real univ) (q : RankLevel) :
    restrictedQuantile η w ≤ q ↔ w ≤ rankCDF η q := by
  let S : Set ℝ := {x | x ∈ Icc 0 1 ∧ w ≤ η.real {p : RankLevel | (p : ℝ) ≤ x}}
  have htop : η.real {p : RankLevel | (p : ℝ) ≤ (1 : ℝ)} = η.real univ := by
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, mem_univ]
    exact ⟨fun _ => trivial, fun _ => p.2.2⟩
  have h1 : (1 : ℝ) ∈ S := by
    change 1 ∈ Icc 0 1 ∧ w ≤ η.real {p : RankLevel | (p : ℝ) ≤ 1}
    exact ⟨by norm_num, by rw [htop]; exact hwle⟩
  have hs : S.Nonempty := ⟨1, h1⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hlo : 0 ≤ sInf S := le_csInf hs (fun x hx => hx.1.1)
  have hhi : sInf S ≤ 1 := csInf_le hbdd h1
  have hproj : restrictedQuantile η w = ⟨sInf S, ⟨hlo, hhi⟩⟩ := by
    unfold restrictedQuantile
    change Set.projIcc 0 1 zero_le_one (sInf S) = _
    apply Subtype.ext
    change max 0 (min 1 (sInf S)) = sInf S
    rw [min_eq_right hhi, max_eq_right hlo]
  rw [hproj]
  constructor
  · intro h
    by_contra hnot
    have hlt : rankCDF η q < w := lt_of_not_ge hnot
    obtain ⟨r, hqr, hr⟩ := rankCDF_right_approx η hfin q w hlt
    have hlower : r ≤ sInf S := le_csInf hs (fun x hx => by
      by_contra hxr
      have hxr' : x < r := lt_of_not_ge hxr
      have hmeas : η {p : RankLevel | (p : ℝ) ≤ x} ≤ η {p : RankLevel | (p : ℝ) ≤ r} :=
        measure_mono (by intro p hp; exact hp.trans (le_of_lt hxr'))
      have hxfin : η {p : RankLevel | (p : ℝ) ≤ x} < ⊤ :=
        lt_of_le_of_lt (measure_mono (subset_univ _)) hfin
      have hxlt : η.real {p : RankLevel | (p : ℝ) ≤ x} < w :=
        (ENNReal.lt_ofReal_iff_toReal_lt hxfin.ne).1 (lt_of_le_of_lt hmeas hr)
      exact not_le_of_gt hxlt hx.2)
    exact (not_le_of_gt hqr) (le_trans hlower h)
  · intro h
    have hmem : (q : ℝ) ∈ S := by
      change (q : ℝ) ∈ Icc 0 1 ∧ w ≤ η.real {p : RankLevel | (p : ℝ) ≤ (q : ℝ)}
      exact ⟨q.2, by change w ≤ rankCDF η q; exact h⟩
    have hle : sInf S ≤ (q : ℝ) := csInf_le hbdd hmem
    exact hle

private lemma volume_Ioo_inter_Iic (a b c : ℝ) :
    volume (Iic c ∩ Ioo a b) = ENNReal.ofReal (min b c - a) := by
  have hae : Iic c ∩ Ioo a b =ᵐ[volume] Iio c ∩ Ioo a b := by
    exact Iio_ae_eq_Iic.symm.inter Filter.EventuallyEq.rfl
  rw [measure_congr hae]
  have hset : Iio c ∩ Ioo a b = Ioo a (min b c) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
    tauto
  rw [hset, Real.volume_Ioo]

private lemma rankSlice_cumulative (η : Measure RankLevel) (hfin : η univ < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ η.real univ) (q : RankLevel) :
    (rankSlice η a b) (Iic q) = ENNReal.ofReal (min b (rankCDF η q) - a) := by
  have hQ := restrictedQuantile_measurable η hfin
  have hpre : (restrictedQuantile η ⁻¹' Iic q) ∩ Ioo a b =
      Iic (rankCDF η q) ∩ Ioo a b := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
    constructor
    · rintro ⟨hQw, haw, hwb⟩
      have hwp : 0 < w := lt_of_le_of_lt ha haw
      have hwt : w ≤ η.real univ := (hwb.le).trans hb
      exact ⟨(restrictedQuantile_le_iff η hfin w hwp hwt q).1 hQw, haw, hwb⟩
    · rintro ⟨hwq, haw, hwb⟩
      have hwp : 0 < w := lt_of_le_of_lt ha haw
      have hwt : w ≤ η.real univ := (hwb.le).trans hb
      exact ⟨(restrictedQuantile_le_iff η hfin w hwp hwt q).2 hwq, haw, hwb⟩
  unfold rankSlice
  rw [Measure.map_apply hQ measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hQ), hpre,
    volume_Ioo_inter_Iic]

private lemma rankSlice_full (η : Measure RankLevel) (hfin : η univ < ⊤) :
    rankSlice η 0 (η.real univ) = η := by
  let b := η.real univ
  letI : IsFiniteMeasure η := ⟨hfin⟩
  have hqfinite (q : RankLevel) : η (Iic q) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) hfin
  have hsliceFinite : IsFiniteMeasure (rankSlice η 0 b) := by
    unfold rankSlice
    infer_instance
  letI := hsliceFinite
  apply Measure.ext_of_Iic
  intro q
  have hqle : rankCDF η q ≤ b := by
    dsimp [b]
    exact rankCDF_le_total η hfin q
  rw [rankSlice_cumulative η hfin 0 b (le_rfl) (ENNReal.toReal_nonneg)
    (by rfl) q, min_eq_right hqle, sub_zero]
  change ENNReal.ofReal (η (Iic q)).toReal = η (Iic q)
  exact ENNReal.ofReal_toReal (measure_ne_top η (Iic q))

private lemma volume_restrict_Ioo_add (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Ioo a b) + volume.restrict (Ioo b c) = volume.restrict (Ioo a c) := by
  have hsets : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext x
    simp only [mem_Ioc, mem_union]
    constructor
    · rintro ⟨hax, hxc⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hax, hxb⟩
      · exact Or.inr ⟨lt_of_not_ge hxb, hxc⟩
    · rintro (⟨hax, hxb⟩ | ⟨hbx, hxc⟩)
      · exact ⟨hax, hxb.trans hbc⟩
      · exact ⟨hab.trans_lt hbx, hxc⟩
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    rw [disjoint_left]
    rintro x ⟨_, hxb⟩ ⟨hbx, _⟩
    exact (not_lt_of_ge hxb) hbx
  calc
    volume.restrict (Ioo a b) + volume.restrict (Ioo b c)
        = volume.restrict (Ioc a b) + volume.restrict (Ioc b c) := by
          rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
            MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    _ = volume.restrict (Ioc a b ∪ Ioc b c) := (Measure.restrict_union hd measurableSet_Ioc).symm
    _ = volume.restrict (Ioc a c) := by rw [hsets]
    _ = volume.restrict (Ioo a c) := MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm

private lemma rankSlice_add (η : Measure RankLevel) (hfin : η univ < ⊤)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    rankSlice η a b + rankSlice η b c = rankSlice η a c := by
  have hQ := restrictedQuantile_measurable η hfin
  unfold rankSlice
  rw [← Measure.map_add _ _ hQ, volume_restrict_Ioo_add a b c hab hbc]

private lemma rankSlice_mass (η : Measure RankLevel) (hfin : η univ < ⊤)
    (a b : ℝ) : (rankSlice η a b) univ = ENNReal.ofReal (b - a) := by
  unfold rankSlice
  rw [Measure.map_apply (restrictedQuantile_measurable η hfin) MeasurableSet.univ]
  simp [Measure.restrict_apply, Real.volume_Ioo]

private lemma sliceMass_succ_double (b : ℝ) (j : ℕ) :
    2 * sliceMass b (j + 1) = sliceMass b j := by
  unfold sliceMass
  rw [pow_succ]
  field_simp

private lemma sliceMass_zero (b : ℝ) : sliceMass b 0 = b := by simp [sliceMass]

private lemma sliceMass_nonneg (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : 0 ≤ sliceMass b j :=
  div_nonneg hb (by positivity)

private lemma sliceMass_le_self (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : sliceMass b j ≤ b := by
  unfold sliceMass
  rw [div_le_iff₀ (by positivity)]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp hb]

private lemma dyadicSlice_mass (η : Measure RankLevel) (hfin : η univ < ⊤) (j : ℕ) :
    (dyadicSlice η j) univ = ENNReal.ofReal (sliceMass (η.real univ) j) := by
  unfold dyadicSlice
  rw [rankSlice_mass η hfin]
  congr 1
  ring

private lemma dyadicSlice_telescope (η : Measure RankLevel) (hfin : η univ < ⊤)
    (J : ℕ) :
    (∑ i ∈ Finset.range J, dyadicSlice η (i + 1)) =
      rankSlice η 0 (η.real univ - sliceMass (η.real univ) J) := by
  let b := η.real univ
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  induction J with
  | zero =>
      simp [sliceMass_zero, rankSlice, Real.volume_Ioo]
  | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      have hM : sliceMass b (J + 1) ≤ sliceMass b J := by
        have hnonneg := sliceMass_nonneg b hb (J + 1)
        nlinarith [sliceMass_succ_double b J]
      have hstep : b - sliceMass b J ≤ b - sliceMass b (J + 1) := by linarith
      have hstart : b - 2 * sliceMass b (J + 1) = b - sliceMass b J := by
        rw [sliceMass_succ_double]
      rw [dyadicSlice, hstart]
      exact rankSlice_add η hfin 0 (b - sliceMass b J) (b - sliceMass b (J + 1))
        (by dsimp [b]; linarith [sliceMass_le_self (η.real univ) (ENNReal.toReal_nonneg) J]) hstep

private lemma sliceMass_le_first (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    sliceMass b (n + 1) ≤ sliceMass b 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      have hn := sliceMass_nonneg b hb (n + 2)
      have hr := sliceMass_succ_double b (n + 1)
      nlinarith

private lemma dyadicSlice_shift_telescope (η : Measure RankLevel) (hfin : η univ < ⊤)
    (J : ℕ) :
    (∑ i ∈ Finset.range J, dyadicSlice η (i + 2)) =
      rankSlice η (η.real univ - sliceMass (η.real univ) 1)
        (η.real univ - sliceMass (η.real univ) (J + 1)) := by
  let b := η.real univ
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  induction J with
  | zero =>
      simp [rankSlice]
  | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      have hmass : sliceMass b (J + 2) ≤ sliceMass b (J + 1) := by
        have hn := sliceMass_nonneg b hb (J + 2)
        have hr := sliceMass_succ_double b (J + 1)
        nlinarith
      have hstep : b - sliceMass b (J + 1) ≤ b - sliceMass b (J + 2) := by linarith
      have hfirst : b - sliceMass b 1 ≤ b - sliceMass b (J + 1) := by
        have hm := sliceMass_le_first b hb J
        linarith
      have hstart : b - 2 * sliceMass b (J + 2) = b - sliceMass b (J + 1) := by
        have hr := sliceMass_succ_double b (J + 1)
        simpa [Nat.add_assoc] using congrArg (fun x : ℝ => b - x) hr
      rw [dyadicSlice, hstart]
      exact rankSlice_add η hfin (b - sliceMass b 1) (b - sliceMass b (J + 1))
        (b - sliceMass b (J + 2)) hfirst hstep

private lemma rt_dyadic_finite (η : Measure RankLevel) (hfin : η univ < ⊤) (j : ℕ) :
    IsFiniteMeasure (dyadicSlice η j) :=
  ⟨by
    rw [dyadicSlice_mass η hfin j]
    exact ENNReal.ofReal_lt_top⟩

private lemma rt_rankSlice_eq_zero_of_le (η : Measure RankLevel) (hfin : η univ < ⊤)
    {a c : ℝ} (h : c ≤ a) : rankSlice η a c = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [rankSlice_mass η hfin, ENNReal.ofReal_eq_zero]
  linarith

private lemma rt_rankSlice_le (η : Measure RankLevel) (hfin : η univ < ⊤)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ η.real univ) :
    rankSlice η a c ≤ η := by
  have h1 := rankSlice_add η hfin 0 a c ha hac
  have h2 := rankSlice_add η hfin 0 c (η.real univ) (ha.trans hac) hc
  rw [rankSlice_full η hfin] at h2
  calc rankSlice η a c ≤ rankSlice η 0 a + rankSlice η a c := Measure.le_add_left le_rfl
    _ = rankSlice η 0 c := h1
    _ ≤ rankSlice η 0 c + rankSlice η c (η.real univ) := Measure.le_add_right le_rfl
    _ = η := h2

private lemma rt_rect_snd (η : Measure RankLevel) (hfin : η univ < ⊤)
    (hpos : 0 < η.real univ) (j : ℕ) :
    (rectangleLaw η j).map Prod.snd = dyadicSlice η j := by
  have hm : 0 < sliceMass (η.real univ) (j + 1) := by
    unfold sliceMass
    exact div_pos hpos (by positivity)
  have hd0 : ENNReal.ofReal (sliceMass (η.real univ) (j + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hm).ne'
  have hdt : ENNReal.ofReal (sliceMass (η.real univ) (j + 1)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  haveI := rt_dyadic_finite η hfin (j + 1)
  haveI := rt_dyadic_finite η hfin j
  unfold rectangleLaw
  rw [Measure.map_smul, Measure.map_snd_prod, dyadicSlice_mass η hfin (j + 1), smul_smul,
    ENNReal.inv_mul_cancel hd0 hdt, one_smul]
  exact measurable_snd.aemeasurable

private lemma rt_rect_fst (η : Measure RankLevel) (hfin : η univ < ⊤)
    (hpos : 0 < η.real univ) (j : ℕ) :
    (rectangleLaw η j).map Prod.fst = (2 : ℝ≥0∞) • dyadicSlice η (j + 1) := by
  have hm : 0 < sliceMass (η.real univ) (j + 1) := by
    unfold sliceMass
    exact div_pos hpos (by positivity)
  have hd0 : ENNReal.ofReal (sliceMass (η.real univ) (j + 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hm).ne'
  have hdt : ENNReal.ofReal (sliceMass (η.real univ) (j + 1)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hc : (ENNReal.ofReal (sliceMass (η.real univ) (j + 1)))⁻¹ *
      ENNReal.ofReal (sliceMass (η.real univ) j) = 2 := by
    rw [← sliceMass_succ_double (η.real univ) j,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      mul_left_comm, ENNReal.inv_mul_cancel hd0 hdt, mul_one]
  haveI := rt_dyadic_finite η hfin (j + 1)
  haveI := rt_dyadic_finite η hfin j
  unfold rectangleLaw
  rw [Measure.map_smul, Measure.map_fst_prod, dyadicSlice_mass η hfin j, smul_smul, hc]
  exact measurable_fst.aemeasurable

private lemma rt_rect_zero (η : Measure RankLevel) (hfin : η univ < ⊤)
    (hb : η.real univ = 0) (j : ℕ) : rectangleLaw η j = 0 := by
  have h1 : dyadicSlice η j = 0 := Measure.measure_univ_eq_zero.mp (by
    rw [dyadicSlice_mass η hfin j, hb]
    simp [sliceMass])
  have h2 : dyadicSlice η (j + 1) = 0 := Measure.measure_univ_eq_zero.mp (by
    rw [dyadicSlice_mass η hfin (j + 1), hb]
    simp [sliceMass])
  unfold rectangleLaw
  rw [h1, h2]
  simp

private lemma rt_trunc_succ (η : Measure RankLevel) (J : ℕ) :
    truncatedRectangleLaw η (J + 1) =
      truncatedRectangleLaw η J + rectangleLaw η (J + 1) := by
  unfold truncatedRectangleLaw
  rw [Finset.sum_range_succ]

private lemma rt_map_trunc_snd (η : Measure RankLevel) (hfin : η univ < ⊤)
    (hpos : 0 < η.real univ) (J : ℕ) :
    (truncatedRectangleLaw η J).map Prod.snd =
      ∑ i ∈ Finset.range J, dyadicSlice η (i + 1) := by
  induction J with
  | zero => simp [truncatedRectangleLaw]
  | succ J ih =>
    rw [rt_trunc_succ, Measure.map_add _ _ measurable_snd, ih,
      rt_rect_snd η hfin hpos (J + 1), Finset.sum_range_succ]

private lemma rt_map_trunc_fst (η : Measure RankLevel) (hfin : η univ < ⊤)
    (hpos : 0 < η.real univ) (J : ℕ) :
    (truncatedRectangleLaw η J).map Prod.fst =
      ∑ i ∈ Finset.range J, (2 : ℝ≥0∞) • dyadicSlice η (i + 2) := by
  induction J with
  | zero => simp [truncatedRectangleLaw]
  | succ J ih =>
    rw [rt_trunc_succ, Measure.map_add _ _ measurable_fst, ih,
      rt_rect_fst η hfin hpos (J + 1), Finset.sum_range_succ]

namespace W

public theorem K_rank_rectangle_truncation_72d634b0dd2e.main :
    RectangleTruncationStatement := by
  unfold RectangleTruncationStatement
  intro η J hfin
  dsimp only
  by_cases hb : η.real univ = 0
  · have hη0 : η univ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hb with h | h
      · exact h
      · exact absurd h hfin.ne
    have hη : η = 0 := Measure.measure_univ_eq_zero.mp hη0
    have hm0 : sliceMass (η.real univ) J = 0 := by simp [sliceMass, hb]
    have hμ : truncatedRectangleLaw η J = 0 := by
      unfold truncatedRectangleLaw
      exact Finset.sum_eq_zero (fun i _ => rt_rect_zero η hfin hb (i + 1))
    have hR : rankSlice η (η.real univ - sliceMass (η.real univ) J) (η.real univ) = 0 :=
      rt_rankSlice_eq_zero_of_le η hfin (by simp [hm0])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hμ, Measure.map_zero, zero_add, hR, hη]
    · rw [hμ, Measure.map_zero]
      exact Measure.zero_le _
    · rw [hμ]
      simp [hb, sliceMass]
    · intro _
      exact ⟨fun _ => hη, fun _ => hμ⟩
  · have hpos : 0 < η.real univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    have hb0 : 0 ≤ η.real univ := ENNReal.toReal_nonneg
    have hsnd : (truncatedRectangleLaw η J).map Prod.snd =
        rankSlice η 0 (η.real univ - sliceMass (η.real univ) J) := by
      rw [rt_map_trunc_snd η hfin hpos J, dyadicSlice_telescope η hfin J]
    have hfstle : (truncatedRectangleLaw η J).map Prod.fst ≤ (2 : ℝ≥0∞) • η := by
      rw [rt_map_trunc_fst η hfin hpos J, ← Finset.smul_sum,
        dyadicSlice_shift_telescope η hfin J]
      have hle : rankSlice η (η.real univ - sliceMass (η.real univ) 1)
          (η.real univ - sliceMass (η.real univ) (J + 1)) ≤ η :=
        rt_rankSlice_le η hfin (by linarith [sliceMass_le_self _ hb0 1])
          (by linarith [sliceMass_le_first _ hb0 J])
          (by linarith [sliceMass_nonneg _ hb0 (J + 1)])
      refine Measure.le_iff'.2 fun s => ?_
      have hs := Measure.le_iff'.1 hle s
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      gcongr
    have hunivμ : (truncatedRectangleLaw η J) univ =
        ENNReal.ofReal (η.real univ - sliceMass (η.real univ) J) := by
      have hu : (truncatedRectangleLaw η J) univ =
          (truncatedRectangleLaw η J).map Prod.snd univ := by
        rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
      rw [hu, hsnd, rankSlice_mass η hfin, sub_zero]
    refine ⟨?_, hfstle, hunivμ, ?_⟩
    · rw [hsnd, rankSlice_add η hfin 0 (η.real univ - sliceMass (η.real univ) J)
        (η.real univ) (by linarith [sliceMass_le_self _ hb0 J])
        (by linarith [sliceMass_nonneg _ hb0 J]), rankSlice_full η hfin]
    · intro hJ
      constructor
      · intro h0
        exfalso
        have hu0 : (truncatedRectangleLaw η J) univ = 0 := by
          rw [h0]
          simp
        rw [hunivμ, ENNReal.ofReal_eq_zero] at hu0
        obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
        have h1 := sliceMass_le_first (η.real univ) hb0 n
        have h2 : sliceMass (η.real univ) 1 = η.real univ / 2 := by
          simp [sliceMass]
        linarith
      · intro h0
        exfalso
        have h00 : η.real univ = 0 := by
          rw [h0]
          simp [Measure.real]
        exact hpos.ne' h00

end W

end SKPortable
