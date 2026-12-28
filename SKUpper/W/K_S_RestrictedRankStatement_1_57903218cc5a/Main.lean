module
public import SKUpper.Statements.III.RestrictedRanks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SKUpper

private def quantileSet (η : Measure Level) (w : ℝ) : Set ℝ :=
  {x | x ∈ Icc 0 1 ∧ w ≤ η.real {q | (q : ℝ) ≤ x}}

private def quantileCDF (η : Measure Level) (x : ℝ) : ℝ :=
  η.real {q | (q : ℝ) ≤ x}

private theorem quantileCDF_mono (η : Measure Level) [IsFiniteMeasure η]
    {x y : ℝ} (hxy : x ≤ y) : quantileCDF η x ≤ quantileCDF η y := by
  apply measureReal_mono (μ := η) (s₁ := {q | (q : ℝ) ≤ x}) (s₂ := {q | (q : ℝ) ≤ y})
  intro q hq
  exact hq.trans hxy

private theorem quantileCDF_top (η : Measure Level) (x : ℝ) (hx : 1 ≤ x) :
    quantileCDF η x = η.real univ := by
  unfold quantileCDF
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact q.2.2.trans hx

private theorem restrictedQuantile_val_mono (η : Measure Level) [IsFiniteMeasure η]
    {w₁ w₂ : ℝ} (h₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ η.real univ) :
    (restrictedQuantile η w₁ : ℝ) ≤ (restrictedQuantile η w₂ : ℝ) := by
  change max 0 (min 1 (sInf (quantileSet η w₁))) ≤
    max 0 (min 1 (sInf (quantileSet η w₂)))
  apply max_le_max
  · exact le_rfl
  · apply min_le_min_left
    have hb : BddBelow (quantileSet η w₁) := ⟨0, by
      intro x hx
      exact hx.1.1⟩
    have hnonempty : (quantileSet η w₂).Nonempty := by
      refine ⟨1, ⟨⟨by norm_num, le_rfl⟩, ?_⟩⟩
      change w₂ ≤ quantileCDF η 1
      rw [quantileCDF_top η 1 le_rfl]
      exact hw₂
    exact csInf_le_csInf hb hnonempty (by
      intro x hx
      exact ⟨hx.1, h₁₂.trans hx.2⟩)

private theorem restrictedQuantile_val_zero_of_mass_lt (η : Measure Level)
    [IsFiniteMeasure η] {w : ℝ} (hw : η.real univ < w) :
    (restrictedQuantile η w : ℝ) = 0 := by
  have hempty : quantileSet η w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨hxi, hwx⟩
    have hcx : quantileCDF η x ≤ η.real univ := by
      rw [← quantileCDF_top η 1 le_rfl]
      exact quantileCDF_mono η hxi.2
    change w ≤ quantileCDF η x at hwx
    linarith
  change max 0 (min 1 (sInf (quantileSet η w))) = 0
  rw [hempty]
  simp

private theorem restrictedQuantile_measurable (η : Measure Level)
    [IsFiniteMeasure η] : Measurable (restrictedQuantile η) := by
  let m := η.real univ
  have hmono : Monotone (fun w : Iic m => (restrictedQuantile η w : ℝ)) := by
    intro w₁ w₂ h₁₂
    exact restrictedQuantile_val_mono η h₁₂ w₂.2
  have hsub : Measurable (fun w : ℝ => Set.projIic m w) := by
    change Measurable (fun w : ℝ => (⟨min m w, min_le_left m w⟩ : Iic m))
    exact Measurable.subtype_mk (measurable_const.min measurable_id)
  have hext : Measurable (fun w : ℝ =>
      (restrictedQuantile η (Set.projIic m w) : ℝ)) := by
    exact hmono.measurable.comp hsub
  have hIic : MeasurableSet {w : ℝ | w ≤ m} := measurableSet_Iic
  have hval : Measurable (fun w : ℝ =>
      if w ≤ m then (restrictedQuantile η (Set.projIic m w) : ℝ) else 0) := by
    exact Measurable.ite hIic hext measurable_const
  have hEq : (fun w : ℝ => (restrictedQuantile η w : ℝ)) =
      (fun w => if w ≤ m then (restrictedQuantile η (Set.projIic m w) : ℝ) else 0) := by
    funext w
    by_cases hw : w ≤ m
    · simp [hw, Set.projIic_of_mem, m]
    · have hzero : (restrictedQuantile η w : ℝ) = 0 :=
        restrictedQuantile_val_zero_of_mass_lt η (lt_of_not_ge hw)
      simp [hw, hzero]
  have hval' : Measurable (fun w : ℝ => (restrictedQuantile η w : ℝ)) := by
    rw [hEq]
    exact hval
  exact Measurable.subtype_mk hval'

private theorem restrictedQuantile_sublevel_iff (η : Measure Level)
    [IsFiniteMeasure η] {w : ℝ} (hwm : w ≤ η.real univ) (x : Level) :
    (restrictedQuantile η w : ℝ) ≤ x ↔ w ≤ quantileCDF η x := by
  let A := quantileSet η w
  have hA : A.Nonempty := by
    refine ⟨1, ?_⟩
    change 1 ∈ quantileSet η w
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change w ≤ quantileCDF η 1
    rw [quantileCDF_top η 1 le_rfl]
    exact hwm
  have hbA : BddBelow A := ⟨0, by
    intro y hy
    exact hy.1.1⟩
  have hlow : 0 ≤ sInf A := le_csInf hA (by
    intro y hy
    exact hy.1.1)
  have h1 : 1 ∈ A := by
    change 1 ∈ quantileSet η w
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change w ≤ quantileCDF η 1
    rw [quantileCDF_top η 1 le_rfl]
    exact hwm
  have hupp : sInf A ≤ 1 := csInf_le hbA h1
  have hproj : (restrictedQuantile η w : ℝ) = sInf A := by
    change (Set.projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) (sInf A) : ℝ) = sInf A
    rw [Set.projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1)
      (show sInf A ∈ Icc 0 1 from ⟨hlow, hupp⟩)]
  constructor
  · intro hq
    have hq' : sInf A ≤ x := by simpa [hproj] using hq
    by_contra hnot
    have hxF : quantileCDF η x < w := lt_of_not_ge hnot
    let S : ℕ → Set Level := fun n => {q | (q : ℝ) ≤ x + 1 / ((n:ℝ) + 1)}
    have hant : Antitone S := by
      intro n k hnk q hq
      have hden : (n:ℝ) + 1 ≤ (k:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
      have hrec : 1 / ((k:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hden
      change (q:ℝ) ≤ x + 1 / ((n:ℝ) + 1)
      have : (q:ℝ) ≤ x + 1 / ((k:ℝ) + 1) := hq
      linarith
    have hSmeas (n : ℕ) : MeasurableSet (S n) := by
      change MeasurableSet (Subtype.val ⁻¹' Iic (x + 1 / ((n:ℝ) + 1)))
      exact measurableSet_Iic.preimage measurable_subtype_coe
    have hinter : (⋂ n : ℕ, S n) = {q : Level | (q:ℝ) ≤ x} := by
      ext q
      simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hqx
        have hd : 0 < (q:ℝ) - x := sub_pos.mpr (lt_of_not_ge hqx)
        obtain ⟨n, hn⟩ := exists_nat_gt (((q:ℝ) - x)⁻¹)
        have hn0 : 0 < (n:ℝ) := by
          have hpos : 0 < (((q:ℝ) - x)⁻¹) := inv_pos.mpr hd
          exact lt_trans hpos hn
        have hrec : 1 / (n:ℝ) < (q:ℝ) - x := by
          have := one_div_lt_one_div_of_lt (inv_pos.mpr hd) hn
          simpa [one_div, inv_inv] using this
        have hrec' : 1 / ((n:ℝ) + 1) ≤ 1 / (n:ℝ) :=
          one_div_le_one_div_of_le hn0 (by linarith)
        have hqn := h n
        linarith
      · intro hq n
        have hnpos : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
        exact le_add_of_nonneg_right (by exact hnpos) |>.trans (by linarith [hq])
    have hfinS : ∃ n, η (S n) ≠ ⊤ := by
      refine ⟨0, ne_of_lt ?_⟩
      apply (measure_mono (subset_univ (S 0))).trans_lt
      exact IsFiniteMeasure.measure_univ_lt_top
    have hmeasI (n : ℕ) : NullMeasurableSet (S n) η := (hSmeas n).nullMeasurableSet
    have hcont := tendsto_measure_iInter_atTop (μ := η) (s := S) hmeasI hant hfinS
    have hfinLim : η (⋂ n, S n) ≠ ⊤ := by
      apply ne_of_lt
      apply (measure_mono (subset_univ _)).trans_lt
      exact IsFiniteMeasure.measure_univ_lt_top
    have hcontReal : Tendsto (fun n => (η (S n)).toReal) atTop
        (nhds (quantileCDF η x)) := by
      have hcont' := (ENNReal.tendsto_toReal hfinLim).comp hcont
      convert hcont' using 1
      · funext n
        rfl
      · rw [hinter]
        rfl
    have hbound (n : ℕ) : w ≤ (η (S n)).toReal := by
      have hsInf : sInf A < x + 1 / ((n:ℝ) + 1) := by
        apply lt_of_le_of_lt hq'
        have : 0 < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      obtain ⟨y, hyA, hyl⟩ := exists_lt_of_csInf_lt hA hsInf
      have hwy : w ≤ quantileCDF η y := by
        change y ∈ quantileSet η w at hyA
        exact hyA.2
      have hle : quantileCDF η y ≤ quantileCDF η (x + 1 / ((n:ℝ) + 1)) :=
        quantileCDF_mono η (le_of_lt hyl)
      have hwy' : w ≤ (η (S n)).toReal := by
        change w ≤ quantileCDF η (x + 1 / ((n:ℝ) + 1))
        exact hwy.trans hle
      exact hwy'
    have hlim : quantileCDF η x ∈ Ici w :=
      isClosed_Ici.mem_of_tendsto hcontReal (Filter.Eventually.of_forall hbound)
    exact not_lt_of_ge hlim hxF
  · intro hw
    rw [hproj]
    exact csInf_le hbA (by
      change (x : ℝ) ∈ quantileSet η w
      exact ⟨x.2, hw⟩)

public theorem quantileBorelAndPushforward_of_deps : QuantileBorelAndPushforwardStatement := by
  intro η hfinite hpositive
  haveI : IsFiniteMeasure η := ⟨hfinite⟩
  let m : ℝ := η.real univ
  have hqmeas : Measurable (restrictedQuantile η) := restrictedQuantile_measurable η
  have htop (x : ℝ) (hx : 1 ≤ x) : quantileCDF η x = m := by
    simpa [m] using quantileCDF_top η x hx
  have hFle (a : Level) : quantileCDF η (a : ℝ) ≤ m := by
    rw [← htop 1 le_rfl]
    exact quantileCDF_mono η a.property.2
  have hfiniteRank : IsFiniteMeasure (rankSlice η 0 m) := by
    refine ⟨?_⟩
    rw [rankSlice, Measure.map_apply hqmeas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (rankSlice η 0 m) := hfiniteRank
  have hpush : rankSlice η 0 m = η := by
    apply Measure.ext_of_Iic
    intro a
    have hFid : quantileCDF η (a : ℝ) = η.real (Iic a) := rfl
    by_cases hFm : quantileCDF η (a : ℝ) < m
    · have hpre : (restrictedQuantile η ⁻¹' Iic a) ∩ Ioo 0 m =
          Ioc 0 (quantileCDF η (a : ℝ)) := by
        ext w
        constructor
        · intro hw
          rcases hw with ⟨hqa, hwm⟩
          change (restrictedQuantile η w : ℝ) ≤ a at hqa
          have hwF := (restrictedQuantile_sublevel_iff η (le_of_lt hwm.2) a).mp hqa
          exact ⟨hwm.1, hwF⟩
        · intro hw
          rcases hw with ⟨hw0, hwF⟩
          constructor
          · change (restrictedQuantile η w : ℝ) ≤ a
            apply (restrictedQuantile_sublevel_iff η (le_trans hwF (le_of_lt hFm)) a).mpr
            exact hwF
          · exact ⟨hw0, lt_of_le_of_lt hwF hFm⟩
      rw [rankSlice, Measure.map_apply hqmeas measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hqmeas), hpre,
        Real.volume_Ioc, sub_zero]
      simp [hFid, MeasureTheory.ofReal_measureReal]
    · have hmF : quantileCDF η (a : ℝ) = m := le_antisymm (hFle a) (le_of_not_gt hFm)
      have hpre : (restrictedQuantile η ⁻¹' Iic a) ∩ Ioo 0 m = Ioo 0 m := by
        ext w
        constructor
        · exact fun hw => hw.2
        · intro hw
          constructor
          · change (restrictedQuantile η w : ℝ) ≤ a
            apply (restrictedQuantile_sublevel_iff η (le_of_lt hw.2) a).mpr
            rw [hmF]
            exact le_of_lt hw.2
          · exact hw
      rw [rankSlice, Measure.map_apply hqmeas measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hqmeas), hpre,
        Real.volume_Ioo, sub_zero, ← hmF, hFid, MeasureTheory.ofReal_measureReal]
  exact ⟨hqmeas, hpush⟩

end SKUpper
