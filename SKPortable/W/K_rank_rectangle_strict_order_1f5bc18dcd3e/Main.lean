module
public import SKPortable.RankSlices
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKPortable

noncomputable def rsoQset (η : Measure RankLevel) (w : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ w ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}}

lemma rsoQset_mem_iff {η : Measure RankLevel} {w x : ℝ} :
    x ∈ rsoQset η w ↔ x ∈ Icc (0 : ℝ) 1 ∧ w ≤ η.real {q : RankLevel | (q : ℝ) ≤ x} :=
  Iff.rfl

lemma rsoQset_bdd (η : Measure RankLevel) (w : ℝ) : BddBelow (rsoQset η w) :=
  ⟨0, fun _ hx => (rsoQset_mem_iff.1 hx).1.1⟩

lemma rsoOne_mem (η : Measure RankLevel) {w : ℝ} (hw : w ≤ η.real univ) :
    (1 : ℝ) ∈ rsoQset η w := by
  have huniv : {q : RankLevel | (q : ℝ) ≤ 1} = univ :=
    Set.eq_univ_of_forall fun q => q.2.2
  refine rsoQset_mem_iff.2 ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [huniv]
  exact hw

lemma rsoQset_anti {η : Measure RankLevel} {w w' : ℝ} (h : w ≤ w') :
    rsoQset η w' ⊆ rsoQset η w := by
  intro x hx
  obtain ⟨hI, hw⟩ := rsoQset_mem_iff.1 hx
  exact rsoQset_mem_iff.2 ⟨hI, h.trans hw⟩

lemma rsoSInf_mem {η : Measure RankLevel} {w : ℝ} (hw : w ≤ η.real univ) :
    sInf (rsoQset η w) ∈ Icc (0 : ℝ) 1 := by
  have hne : (rsoQset η w).Nonempty := ⟨1, rsoOne_mem η hw⟩
  exact ⟨le_csInf hne (fun x hx => (rsoQset_mem_iff.1 hx).1.1),
    csInf_le (rsoQset_bdd η w) (rsoOne_mem η hw)⟩

lemma rsoQ_val (η : Measure RankLevel) {w : ℝ} (hw : w ≤ η.real univ) :
    ((restrictedQuantile η w : RankLevel) : ℝ) = sInf (rsoQset η w) := by
  have h := rsoSInf_mem (η := η) hw
  show ((projIcc (0 : ℝ) 1 zero_le_one (sInf (rsoQset η w)) : RankLevel) : ℝ) = _
  rw [projIcc_of_mem zero_le_one h]

lemma rsoSInf_mono (η : Measure RankLevel) {u u' : ℝ} (h : u ≤ u') (hu' : u' ≤ η.real univ) :
    sInf (rsoQset η u) ≤ sInf (rsoQset η u') :=
  csInf_le_csInf (rsoQset_bdd η u) ⟨1, rsoOne_mem η hu'⟩ (rsoQset_anti h)

lemma rsoQ_mono (η : Measure RankLevel) {v u : ℝ} (hvu : v ≤ u) (hu : u ≤ η.real univ) :
    restrictedQuantile η v ≤ restrictedQuantile η u := by
  rw [← Subtype.coe_le_coe, rsoQ_val η (hvu.trans hu), rsoQ_val η hu]
  exact rsoSInf_mono η hvu hu

noncomputable def rsoQc (η : Measure RankLevel) (w : ℝ) : RankLevel :=
  restrictedQuantile η (min w (η.real univ))

lemma rsoQc_measurable (η : Measure RankLevel) : Measurable (rsoQc η) := by
  have hm : Monotone (fun w : ℝ => sInf (rsoQset η (min w (η.real univ)))) := fun w w' hww' =>
    rsoSInf_mono η (min_le_min_right _ hww') (min_le_right _ _)
  unfold rsoQc
  exact continuous_projIcc.measurable.comp hm.measurable

lemma rsoRankSlice_eq (η : Measure RankLevel) {a b : ℝ}
    (hab : ∀ w ∈ Ioo a b, w ≤ η.real univ) :
    rankSlice η a b = (volume.restrict (Ioo a b)).map (rsoQc η) := by
  unfold rankSlice
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo a b))] with w hw
  show restrictedQuantile η w = rsoQc η w
  unfold rsoQc
  rw [min_eq_left (hab w hw)]

lemma rsoAtt (η : Measure RankLevel) [IsFiniteMeasure η] {w : ℝ} (hw : w ≤ η.real univ) :
    w ≤ η.real {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w)} := by
  have hne : (rsoQset η w).Nonempty := ⟨1, rsoOne_mem η hw⟩
  have hslack : ∀ δ : ℝ, 0 < δ →
      w ≤ η.real {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w) + δ} := by
    intro δ hδ
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (rsoQset η w)) hδ)
    obtain ⟨_, hwx⟩ := rsoQset_mem_iff.1 hxS
    refine hwx.trans (measureReal_mono ?_)
    intro p hp
    exact le_trans hp hxlt.le
  have hanti : Antitone (fun n : ℕ =>
      {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((n : ℝ) + 1)}) := by
    intro m n hmn p hp
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hp' : (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((n : ℝ) + 1) := hp
    show (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((m : ℝ) + 1)
    linarith
  have hinter : (⋂ n : ℕ, {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((n : ℝ) + 1)}) =
      {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w)} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · intro h n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmeas : ∀ n : ℕ, NullMeasurableSet
      {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((n : ℝ) + 1)} η := fun n =>
    (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop (μ := η) hmeas hanti ⟨0, measure_ne_top _ _⟩
  have hge : ∀ n : ℕ, ENNReal.ofReal w ≤
      η {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w) + 1 / ((n : ℝ) + 1)} := fun n => by
    have h := hslack (1 / ((n : ℝ) + 1)) (by positivity)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h
  have hfin := ge_of_tendsto' hlim hge
  have hfin' : ENNReal.ofReal w ≤ η {p : RankLevel | (p : ℝ) ≤ sInf (rsoQset η w)} := by
    rw [← hinter]
    exact hfin
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hfin'

lemma rsoLower (η : Measure RankLevel) [IsFiniteMeasure η] {w : ℝ} (hw0 : 0 < w) {q : RankLevel}
    (hq : sInf (rsoQset η w) = (q : ℝ)) : η.real (Iio q) ≤ w := by
  have hstep : ∀ x : ℝ, x < q → η.real {p : RankLevel | (p : ℝ) ≤ x} < w := by
    intro x hx
    by_cases hx0 : 0 ≤ x
    · by_contra hcon
      push_neg at hcon
      have hxS : x ∈ rsoQset η w :=
        rsoQset_mem_iff.2 ⟨⟨hx0, by linarith [q.2.2]⟩, hcon⟩
      have hle : sInf (rsoQset η w) ≤ x := csInf_le (rsoQset_bdd η w) hxS
      linarith
    · push_neg at hx0
      have hempty : {p : RankLevel | (p : ℝ) ≤ x} = ∅ := by
        ext p
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        linarith [p.2.1]
      rw [hempty]
      simp [hw0]

  have hsub : Iio q = ⋃ n : ℕ, {p : RankLevel | (p : ℝ) ≤ (q : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_Iio, mem_iUnion, mem_setOf_eq]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (Subtype.coe_lt_coe.2 hp))
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Subtype.coe_lt_coe.1 (by linarith)
  have hmono : Monotone (fun n : ℕ =>
      {p : RankLevel | (p : ℝ) ≤ (q : ℝ) - 1 / ((n : ℝ) + 1)}) := by
    intro m n hmn p hp
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hp' : (p : ℝ) ≤ (q : ℝ) - 1 / ((m : ℝ) + 1) := hp
    show (p : ℝ) ≤ (q : ℝ) - 1 / ((n : ℝ) + 1)
    linarith
  have hbd : ∀ n : ℕ,
      η {p : RankLevel | (p : ℝ) ≤ (q : ℝ) - 1 / ((n : ℝ) + 1)} ≤ ENNReal.ofReal w := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := hstep ((q : ℝ) - 1 / ((n : ℝ) + 1)) (by linarith)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hw0.le).2 h.le
  have hlim := tendsto_measure_iUnion_atTop (μ := η) hmono
  have hU : η (⋃ n : ℕ, {p : RankLevel | (p : ℝ) ≤ (q : ℝ) - 1 / ((n : ℝ) + 1)})
      ≤ ENNReal.ofReal w := le_of_tendsto' hlim hbd
  rw [← hsub] at hU
  exact ENNReal.toReal_le_of_le_ofReal hw0.le hU

lemma rsoFiber (η : Measure RankLevel) [IsFiniteMeasure η]
    (hat : ∀ q : RankLevel, η {q} = 0) (q : RankLevel) :
    ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo 0 (η.real univ) → restrictedQuantile η w ≠ q := by
  have hUL : η.real (Iic q) = η.real (Iio q) := by
    have hset : Iic q = Iio q ∪ {q} := by
      ext p
      simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (Iio q) ({q} : Set RankLevel) :=
      Set.disjoint_singleton_right.2 (lt_irrefl q)
    have hmq : MeasurableSet ({q} : Set RankLevel) := measurableSet_singleton q
    rw [hset, measureReal_union hdisj hmq]
    simp [measureReal_def, hat q]
  have hUL' : η.real (Iic q) - η.real (Iio q) = 0 := by
    rw [hUL, sub_self]
  have hsub : {w : ℝ | w ∈ Ioo 0 (η.real univ) ∧ restrictedQuantile η w = q} ⊆
      Icc (η.real (Iio q)) (η.real (Iic q)) := by
    intro w hw
    obtain ⟨⟨hw0, hwb⟩, hwq⟩ := hw
    have hsInf : sInf (rsoQset η w) = (q : ℝ) := by
      have h := congrArg Subtype.val hwq
      rw [rsoQ_val η hwb.le] at h
      exact h
    refine ⟨rsoLower η hw0 hsInf, ?_⟩
    have h := rsoAtt η hwb.le
    rw [hsInf] at h
    have hset2 : {p : RankLevel | (p : ℝ) ≤ (q : ℝ)} = Iic q := by
      ext p
      simp
    rw [hset2] at h
    exact h
  have hvol : volume {w : ℝ | w ∈ Ioo 0 (η.real univ) ∧ restrictedQuantile η w = q} = 0 := by
    apply measure_mono_null hsub
    rw [Real.volume_Icc, hUL', ENNReal.ofReal_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hvol] with w hw hw' hq
  exact hw ⟨hw', hq⟩

lemma rsoProd_ae (η : Measure RankLevel) [IsFiniteMeasure η]
    (hat : ∀ q : RankLevel, η {q} = 0) (a₁ b₁ a₂ b₂ : ℝ)
    (h₁ : ∀ w ∈ Ioo a₁ b₁, 0 < w ∧ w < η.real univ)
    (h₂ : ∀ w ∈ Ioo a₂ b₂, 0 < w ∧ w < η.real univ)
    (hord : b₂ ≤ a₁) :
    ∀ᵐ z ∂(rankSlice η a₁ b₁).prod (rankSlice η a₂ b₂), z.2 < z.1 := by
  have hQ : Measurable (rsoQc η) := rsoQc_measurable η
  rw [rsoRankSlice_eq η (fun w hw => (h₁ w hw).2.le),
    rsoRankSlice_eq η (fun w hw => (h₂ w hw).2.le),
    Measure.map_prod_map _ _ hQ hQ]
  have hmeasS : MeasurableSet {z : RankLevel × RankLevel | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  refine (ae_map_iff (hQ.prodMap hQ).aemeasurable hmeasS).2 ?_
  have hmeasR : MeasurableSet {z : ℝ × ℝ | rsoQc η z.2 < rsoQc η z.1} :=
    measurableSet_lt (hQ.comp measurable_snd) (hQ.comp measurable_fst)
  have key : ∀ᵐ u ∂(volume.restrict (Ioo a₁ b₁)),
      ∀ᵐ v ∂(volume.restrict (Ioo a₂ b₂)), rsoQc η v < rsoQc η u := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo a₁ b₁))] with u hu
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo a₂ b₂)),
      ae_restrict_of_ae (s := Ioo a₂ b₂) (rsoFiber η hat (restrictedQuantile η u))] with v hv hnull
    have hvb := h₂ v hv
    have hub := h₁ u hu
    have hvu : v < u := hv.2.trans_le (hord.trans hu.1.le)
    have hcv : rsoQc η v = restrictedQuantile η v := by
      unfold rsoQc
      rw [min_eq_left hvb.2.le]
    have hcu : rsoQc η u = restrictedQuantile η u := by
      unfold rsoQc
      rw [min_eq_left hub.2.le]
    rw [hcv, hcu]
    exact lt_of_le_of_ne (rsoQ_mono η hvu.le hub.2.le) (hnull ⟨hvb.1, hvb.2⟩)
  have hfinal := (Measure.ae_prod_iff_ae_ae
    (p := fun z : ℝ × ℝ => rsoQc η z.2 < rsoQc η z.1) hmeasR).2 key
  filter_upwards [hfinal] with z hz
  exact hz

lemma rsoRectangle_ae (η : Measure RankLevel) (j : ℕ) (hfin : η univ < ⊤)
    (hpos : 0 < η.real univ) (hat : ∀ q : RankLevel, η {q} = 0) (hj : 1 ≤ j) :
    ∀ᵐ z ∂rectangleLaw η j, z.2 < z.1 := by
  haveI : IsFiniteMeasure η := ⟨hfin⟩
  have hsj : 0 < sliceMass (η.real univ) j := by
    unfold sliceMass
    positivity
  have hsj1 : 0 < sliceMass (η.real univ) (j + 1) := by
    unfold sliceMass
    positivity
  have hs : 2 * sliceMass (η.real univ) (j + 1) = sliceMass (η.real univ) j := by
    unfold sliceMass
    rw [pow_succ]
    field_simp
  have h2j : 2 * sliceMass (η.real univ) j ≤ η.real univ := by
    unfold sliceMass
    have h2 : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hdiv : η.real univ / 2 ^ j ≤ η.real univ / 2 :=
      div_le_div_of_nonneg_left hpos.le (by norm_num) h2
    linarith
  have hP : ∀ᵐ z ∂(dyadicSlice η (j + 1)).prod (dyadicSlice η j), z.2 < z.1 := by
    have e1 : dyadicSlice η (j + 1) = rankSlice η (η.real univ - 2 * sliceMass (η.real univ) (j + 1))
        (η.real univ - sliceMass (η.real univ) (j + 1)) := rfl
    have e2 : dyadicSlice η j = rankSlice η (η.real univ - 2 * sliceMass (η.real univ) j)
        (η.real univ - sliceMass (η.real univ) j) := rfl
    rw [e1, e2]
    apply rsoProd_ae η hat
    · intro w hw
      obtain ⟨hw1, hw2⟩ := hw
      constructor <;> linarith
    · intro w hw
      obtain ⟨hw1, hw2⟩ := hw
      constructor <;> linarith
    · linarith
  unfold rectangleLaw
  exact Measure.ae_smul_measure hP _

end SKPortable

public theorem SKPortable.W.K_rank_rectangle_strict_order_1f5bc18dcd3e.main :
    SKPortable.RectangleStrictOrderStatement := by
  intro η j hfin hpos hat hj
  have hR := SKPortable.rsoRectangle_ae η j hfin hpos hat hj
  refine ⟨hR, ?_⟩
  unfold normalizedRectangleLaw
  exact Measure.ae_smul_measure hR _
