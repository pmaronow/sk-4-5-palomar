module
public import SKUpper.Statements.II.VarianceMapTransportParts

@[expose] public section
noncomputable section

namespace SKUpper

private theorem clockAnchors_compact (D : Trial) : IsCompact (clockAnchors D) := by
  have hs : IsCompact (freeSupport D) :=
    isCompact_univ.of_isClosed_subset MeasureTheory.Measure.isClosed_support (Set.subset_univ _)
  have hi : IsCompact ((fun q : Level => (q : ℝ)) '' freeSupport D) :=
    hs.image continuous_subtype_val
  have he : IsCompact ({(0 : ℝ), 1} : Set ℝ) := (Set.toFinite _).isCompact
  simpa [clockAnchors] using hi.union he

private theorem clockAnchors_cases {D : Trial} {x : ℝ} (hx : x ∈ clockAnchors D) :
    x = 0 ∨ x = 1 ∨ ∃ q ∈ freeSupport D, (q : ℝ) = x := by
  change x ∈ ((fun q : Level => (q : ℝ)) '' freeSupport D) ∪ {0, 1} at hx
  rcases hx with himage | hend
  · rcases himage with ⟨q, hq, hqv⟩
    exact Or.inr (Or.inr ⟨q, hq, hqv⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hend
    rcases hend with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (Or.inl hone)

private theorem clockAnchors_zero (D : Trial) : (0 : ℝ) ∈ clockAnchors D := by
  simp [clockAnchors]

private theorem clockAnchors_one (D : Trial) : (1 : ℝ) ∈ clockAnchors D := by
  simp [clockAnchors]

private theorem anchorMean_support_eq (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0) (q : Level) (hq : q ∈ freeSupport D) :
    anchorMean D (q : ℝ) = expectedSelfOverlap D q := by
  by_cases hq0 : (q : ℝ) = 0
  · have hq' : q = 0 := Subtype.ext hq0
    subst q
    simp [anchorMean, hzero]
  · have hq1 : (q : ℝ) ≠ 1 := by
      intro h
      apply hdom.2
      have hq' : q = 1 := Subtype.ext h
      simpa [hq'] using hq
    simp [anchorMean, hq0, hq1, Set.projIcc_val]

private theorem anchorMean_zero (D : Trial) : anchorMean D 0 = 0 := by
  simp [anchorMean]

private theorem anchorMean_one (D : Trial) : anchorMean D 1 = 1 := by
  simp [anchorMean]

private theorem anchorMean_pair (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0)
    (hpt : ∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ 1 ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
      1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ)))
    (hpair : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
      0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ)))
    {x y : ℝ} (hx : x ∈ clockAnchors D) (hy : y ∈ clockAnchors D) (hxy : x ≤ y) :
    0 ≤ anchorMean D y - anchorMean D x ∧
      anchorMean D y - anchorMean D x ≤ 4 * (y - x) := by
  rcases clockAnchors_cases hx with hx0 | hx1 | ⟨p, hp, hpv⟩
  · rcases clockAnchors_cases hy with hy0 | hy1 | ⟨q, hq, hqv⟩
    · subst x; subst y
      norm_num [anchorMean]
    · subst x; subst y
      norm_num [anchorMean]
    · subst x
      rw [← hqv, anchorMean_support_eq D hdom hzero q hq]
      simp only [anchorMean_zero]
      simpa only [sub_zero] using ⟨(hpt q hq).1, (hpt q hq).2.2.1⟩
  · rcases clockAnchors_cases hy with hy0 | hy1 | ⟨q, hq, hqv⟩
    · subst x; subst y
      have : (1 : ℝ) ≤ 0 := hxy
      linarith
    · subst x; subst y
      norm_num [anchorMean]
    · subst x
      have hqvle : (1 : ℝ) ≤ (q : ℝ) := by rw [hqv]; exact hxy
      have hqle := q.2.2
      have hqone : q = 1 := Subtype.ext (le_antisymm hqle hqvle)
      have : (1 : Level) ∈ freeSupport D := hqone ▸ hq
      exact (hdom.2 this).elim
  · rcases clockAnchors_cases hy with hy0 | hy1 | ⟨q, hq, hqv⟩
    · subst y
      have hpval0 : (p : ℝ) ≤ 0 := by rw [hpv]; exact hxy
      have hp0 : p = 0 := Subtype.ext (le_antisymm hpval0 p.2.1)
      rw [← hpv, anchorMean_support_eq D hdom hzero p hp]
      rw [hp0, hzero]
      norm_num [anchorMean]
    · subst y
      rw [← hpv, anchorMean_support_eq D hdom hzero p hp]
      simp only [anchorMean_one]
      constructor
      · linarith [(hpt p hp).2.1]
      · linarith [(hpt p hp).2.2.2]
    · rw [← hpv, ← hqv, anchorMean_support_eq D hdom hzero p hp,
        anchorMean_support_eq D hdom hzero q hq]
      have hpqval : (p : ℝ) ≤ (q : ℝ) := by rw [hpv, hqv]; exact hxy
      have hpq : p ≤ q := by exact_mod_cast hpqval
      exact hpair p hp q hq hpq

private theorem extendedMean_anchor (D : Trial) {q : Level}
    (hq : (q : ℝ) ∈ clockAnchors D) : extendedMean D q = anchorMean D (q : ℝ) := by
  unfold extendedMean
  simp [hq]

private theorem extendedMean_gap_formula (D : Trial) {q : Level}
    (hq : (q : ℝ) ∉ clockAnchors D) :
    extendedMean D q =
      anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) +
        ((q : ℝ) - sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) /
          (sInf (clockAnchors D ∩ Set.Ici (q : ℝ)) -
            sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) *
          (anchorMean D (sInf (clockAnchors D ∩ Set.Ici (q : ℝ))) -
            anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) := by
  unfold extendedMean
  simp [hq]

private theorem clockCuts (D : Trial) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let l := sSup (clockAnchors D ∩ Set.Iic x)
    let r := sInf (clockAnchors D ∩ Set.Ici x)
    l ∈ clockAnchors D ∧ r ∈ clockAnchors D ∧ l ≤ x ∧ x ≤ r ∧
      (∀ z ∈ clockAnchors D, z ≤ x → z ≤ l) ∧
      (∀ z ∈ clockAnchors D, x ≤ z → r ≤ z) := by
  dsimp only
  have hleftc : IsCompact (clockAnchors D ∩ Set.Iic x) :=
    (clockAnchors_compact D).inter_right isClosed_Iic
  have hrightc : IsCompact (clockAnchors D ∩ Set.Ici x) :=
    (clockAnchors_compact D).inter_right isClosed_Ici
  have hleftne : (clockAnchors D ∩ Set.Iic x).Nonempty :=
    ⟨0, ⟨clockAnchors_zero D, hx0⟩⟩
  have hrightne : (clockAnchors D ∩ Set.Ici x).Nonempty :=
    ⟨1, ⟨clockAnchors_one D, hx1⟩⟩
  have hleft := hleftc.isGreatest_sSup hleftne
  have hright := hrightc.isLeast_sInf hrightne
  exact ⟨hleft.1.1, hright.1.1, hleft.1.2, hright.1.2,
    fun z hz hzx => hleft.2 ⟨hz, hzx⟩,
    fun z hz hxz => hright.2 ⟨hz, hxz⟩⟩

private theorem anchorMean_eq_coord (D : Trial) (hdom : VarianceMapDomain D)
    (hcontact : ∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ))
    {x : ℝ} (hx : x ∈ clockAnchors D) : anchorMean D x = x := by
  rcases clockAnchors_cases hx with hx0 | hx1 | ⟨q, hq, hqx⟩
  · subst x
    exact anchorMean_zero D
  · subst x
    exact anchorMean_one D
  · rw [← hqx]
    by_cases hq0 : (q : ℝ) = 0
    · have hq' : q = 0 := Subtype.ext hq0
      rw [hq']
      simp [anchorMean]
    · have hq1 : (q : ℝ) ≠ 1 := by
        intro h
        apply hdom.2
        have hq' : q = 1 := Subtype.ext h
        simpa [hq'] using hq
      rw [show anchorMean D (q : ℝ) = expectedSelfOverlap D q from by
        simp [anchorMean, hq0, hq1, Set.projIcc_val]]
      exact hcontact q hq

private theorem extendedMean_eq_coord_of_contact (D : Trial) (hdom : VarianceMapDomain D)
    (hcontact : ∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ))
    (q : Level) : extendedMean D q = (q : ℝ) := by
  by_cases hqa : (q : ℝ) ∈ clockAnchors D
  · rw [extendedMean_anchor D hqa, anchorMean_eq_coord D hdom hcontact hqa]
  · have hc := clockCuts D q.2.1 q.2.2
    dsimp only at hc
    rcases hc with ⟨hl, hr, hlx, hxr, hleft, hright⟩
    rw [extendedMean_gap_formula D hqa]
    rw [anchorMean_eq_coord D hdom hcontact hl,
      anchorMean_eq_coord D hdom hcontact hr]
    have hden :
        sInf (clockAnchors D ∩ Set.Ici (q : ℝ)) -
          sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) ≠ 0 := by
      intro h
      have hrl : sInf (clockAnchors D ∩ Set.Ici (q : ℝ)) =
          sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) := sub_eq_zero.mp h
      have hxl : (q : ℝ) ≤ sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) := by
        rw [← hrl]
        exact hxr
      have hxeq : (q : ℝ) = sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) := le_antisymm hxl hlx
      exact hqa (hxeq ▸ hl)
    field_simp [hden]
    ring

private theorem extendedMean_right_to_anchor (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0)
    (hpt : ∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ 1 ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
      1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ)))
    (hpair : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
      0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ)))
    {q : Level} {a : ℝ} (hqa : (q : ℝ) ≤ a) (ha : a ∈ clockAnchors D)
    (hno : ∀ z ∈ clockAnchors D, (q : ℝ) < z → z < a → False) :
    0 ≤ anchorMean D a - extendedMean D q ∧
      anchorMean D a - extendedMean D q ≤ 4 * (a - (q : ℝ)) := by
  by_cases hqA : (q : ℝ) ∈ clockAnchors D
  · rw [extendedMean_anchor D hqA]
    exact anchorMean_pair D hdom hzero hpt hpair hqA ha hqa
  · have hc := clockCuts D q.2.1 q.2.2
    dsimp only at hc
    rcases hc with ⟨hl, hr, hlx, hxr, hleft, hright⟩
    let l := sSup (clockAnchors D ∩ Set.Iic (q : ℝ))
    let r := sInf (clockAnchors D ∩ Set.Ici (q : ℝ))
    have hrle : r ≤ a := hright a ha hqa
    have hxrlt : (q : ℝ) < r := by
      have hrne : r ≠ (q : ℝ) := by
        intro heq
        exact hqA (heq ▸ hr)
      exact lt_of_le_of_ne hxr hrne.symm
    have hrEq : r = a := by
      rcases eq_or_lt_of_le hrle with heq | hlt
      · exact heq
      · exact (hno r hr hxrlt hlt).elim
    have hxl : l < (q : ℝ) := by
      have hlne : l ≠ (q : ℝ) := by
        intro heq
        exact hqA (heq ▸ hl)
      exact lt_of_le_of_ne hlx hlne
    have hden : 0 < a - l := by linarith
    have hseg := anchorMean_pair D hdom hzero hpt hpair hl ha (le_trans hlx hqa)
    have hdecomp : anchorMean D a - extendedMean D q =
        ((a - (q : ℝ)) / (a - l)) * (anchorMean D a - anchorMean D l) := by
      rw [extendedMean_gap_formula D hqA]
      have hrEq' : sInf (clockAnchors D ∩ Set.Ici (q : ℝ)) = a := by
        simpa only [r] using hrEq
      rw [hrEq']
      dsimp only [l]
      have hden' : -l + a ≠ 0 := by linarith
      have hrat : 1 - ((q : ℝ) - l) / (a - l) = (a - (q : ℝ)) / (a - l) := by
        field_simp [hden', ne_of_gt hden]
        <;> ring
      dsimp only [l] at hrat
      calc
        anchorMean D a - (anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) +
            ((q : ℝ) - sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) /
              (a - sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) *
              (anchorMean D a - anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) ) =
            (1 - ((q : ℝ) - sSup (clockAnchors D ∩ Set.Iic (q : ℝ))) /
              (a - sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) *
              (anchorMean D a - anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) := by ring
        _ = ((a - (q : ℝ)) / (a - sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) *
              (anchorMean D a - anchorMean D (sSup (clockAnchors D ∩ Set.Iic (q : ℝ)))) := by rw [hrat]
    have ht0 : 0 ≤ (a - (q : ℝ)) / (a - l) :=
      div_nonneg (sub_nonneg.mpr hqa) (le_of_lt hden)
    rw [hdecomp]
    constructor
    · exact mul_nonneg ht0 hseg.1
    · calc
        ((a - (q : ℝ)) / (a - l)) * (anchorMean D a - anchorMean D l) ≤
            ((a - (q : ℝ)) / (a - l)) * (4 * (a - l)) :=
          mul_le_mul_of_nonneg_left hseg.2 ht0
        _ = 4 * (a - (q : ℝ)) := by field_simp [ne_of_gt hden] <;> ring

private theorem extendedMean_left_from_anchor (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0)
    (hpt : ∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ 1 ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
      1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ)))
    (hpair : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
      0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ)))
    {b : ℝ} {q : Level} (hbq : b ≤ (q : ℝ)) (hb : b ∈ clockAnchors D)
    (hno : ∀ z ∈ clockAnchors D, b < z → z < (q : ℝ) → False) :
    0 ≤ extendedMean D q - anchorMean D b ∧
      extendedMean D q - anchorMean D b ≤ 4 * ((q : ℝ) - b) := by
  by_cases hqA : (q : ℝ) ∈ clockAnchors D
  · rw [extendedMean_anchor D hqA]
    exact anchorMean_pair D hdom hzero hpt hpair hb hqA hbq
  · have hc := clockCuts D q.2.1 q.2.2
    dsimp only at hc
    rcases hc with ⟨hl, hr, hlx, hxr, hleft, hright⟩
    let l := sSup (clockAnchors D ∩ Set.Iic (q : ℝ))
    let r := sInf (clockAnchors D ∩ Set.Ici (q : ℝ))
    have hble : b ≤ l := hleft b hb hbq
    have hly : l < (q : ℝ) := by
      have hlne : l ≠ (q : ℝ) := by
        intro heq
        exact hqA (heq ▸ hl)
      exact lt_of_le_of_ne hlx hlne
    have hlEq : l = b := by
      rcases eq_or_lt_of_le hble with heq | hlt
      · exact heq.symm
      · exact (hno l hl hlt hly).elim
    have hden : 0 < r - b := by linarith [hxr, hly]
    have hseg := anchorMean_pair D hdom hzero hpt hpair hb hr (le_trans hbq hxr)
    have hdecomp : extendedMean D q - anchorMean D b =
        (((q : ℝ) - b) / (r - b)) * (anchorMean D r - anchorMean D b) := by
      rw [extendedMean_gap_formula D hqA]
      have hlEq' : sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) = b := by
        simpa only [l] using hlEq
      rw [hlEq']
      dsimp only [r]
      have hden' : -b + r ≠ 0 := by linarith
      ring_nf
    have ht0 : 0 ≤ ((q : ℝ) - b) / (r - b) :=
      div_nonneg (sub_nonneg.mpr hbq) (le_of_lt hden)
    rw [hdecomp]
    constructor
    · exact mul_nonneg ht0 hseg.1
    · calc
        (((q : ℝ) - b) / (r - b)) * (anchorMean D r - anchorMean D b) ≤
            (((q : ℝ) - b) / (r - b)) * (4 * (r - b)) :=
          mul_le_mul_of_nonneg_left hseg.2 ht0
        _ = 4 * ((q : ℝ) - b) := by field_simp [ne_of_gt hden] <;> ring

private theorem extendedMean_pair (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0)
    (hpt : ∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ 1 ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
      1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ)))
    (hpair : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
      0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ)))
    {p q : Level} (hpq : p ≤ q) :
    0 ≤ extendedMean D q - extendedMean D p ∧
      extendedMean D q - extendedMean D p ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
  by_cases hpq' : p = q
  · subst q
    simp
  · have hpqlt : (p : ℝ) < (q : ℝ) := by
      have : p < q := lt_of_le_of_ne hpq hpq'
      exact_mod_cast this
    let S := clockAnchors D ∩ Set.Icc (p : ℝ) (q : ℝ)
    by_cases hSne : S.Nonempty
    · have hSc : IsCompact S := by
        dsimp [S]
        exact (clockAnchors_compact D).inter_right isClosed_Icc
      let a := sInf S
      let b := sSup S
      have haS : a ∈ S := hSc.isLeast_sInf hSne |>.1
      have hbS : b ∈ S := hSc.isGreatest_sSup hSne |>.1
      have ha : a ∈ clockAnchors D := haS.1
      have hb : b ∈ clockAnchors D := hbS.1
      have hpa : (p : ℝ) ≤ a := haS.2.1
      have haq : a ≤ (q : ℝ) := haS.2.2
      have hpb : (p : ℝ) ≤ b := hbS.2.1
      have hbq : b ≤ (q : ℝ) := hbS.2.2
      have hab : a ≤ b := (hSc.isLeast_sInf hSne).2 hbS
      have hnoLeft : ∀ z ∈ clockAnchors D, (p : ℝ) < z → z < a → False := by
        intro z hz hpz hza
        have hzS : z ∈ S := ⟨hz, hpz.le, hza.le.trans haq⟩
        exact (not_lt_of_ge ((hSc.isLeast_sInf hSne).2 hzS)) hza
      have hnoRight : ∀ z ∈ clockAnchors D, b < z → z < (q : ℝ) → False := by
        intro z hz hbz hzq
        have hzS : z ∈ S := ⟨hz, hpb.trans hbz.le, hzq.le⟩
        exact (not_lt_of_ge ((hSc.isGreatest_sSup hSne).2 hzS)) hbz
      have hleft := extendedMean_right_to_anchor D hdom hzero hpt hpair hpa ha hnoLeft
      have hright := extendedMean_left_from_anchor D hdom hzero hpt hpair hbq hb hnoRight
      have hmid := anchorMean_pair D hdom hzero hpt hpair ha hb hab
      constructor
      · linarith
      · have hsum : (q : ℝ) - (p : ℝ) = ((a - (p : ℝ)) + (b - a)) + ((q : ℝ) - b) := by ring
        linarith
    · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      have hleftEq : clockAnchors D ∩ Set.Iic (p : ℝ) =
          clockAnchors D ∩ Set.Iic (q : ℝ) := by
        ext z
        constructor
        · intro hz
          exact ⟨hz.1, hz.2.trans hpqlt.le⟩
        · intro hz
          rcases hz with ⟨hzA, hzq⟩
          refine ⟨hzA, ?_⟩
          by_contra hzp
          have hpz : (p : ℝ) < z := lt_of_not_ge hzp
          have hzS : z ∈ S := ⟨hzA, hpz.le, hzq⟩
          simpa [S, hSempty] using hzS
      have hrightEq : clockAnchors D ∩ Set.Ici (p : ℝ) =
          clockAnchors D ∩ Set.Ici (q : ℝ) := by
        ext z
        constructor
        · intro hz
          rcases hz with ⟨hzA, hzp⟩
          refine ⟨hzA, ?_⟩
          by_contra hzq
          have hzq' : z < (q : ℝ) := lt_of_not_ge hzq
          have hzS : z ∈ S := ⟨hzA, hzp, hzq'.le⟩
          simpa [S, hSempty] using hzS
        · intro hz
          exact ⟨hz.1, hpqlt.le.trans hz.2⟩
      have hpA : (p : ℝ) ∉ clockAnchors D := by
        intro hpA
        have : (p : ℝ) ∈ S := ⟨hpA, le_rfl, hpqlt.le⟩
        simpa [S, hSempty] using this
      have hqA : (q : ℝ) ∉ clockAnchors D := by
        intro hqA
        have : (q : ℝ) ∈ S := ⟨hqA, hpqlt.le, le_rfl⟩
        simpa [S, hSempty] using this
      have hpCuts := clockCuts D p.2.1 p.2.2
      have hqCuts := clockCuts D q.2.1 q.2.2
      dsimp only at hpCuts hqCuts
      rcases hpCuts with ⟨hlp, hrp, hlple, hprle, hleftp, hrightp⟩
      rcases hqCuts with ⟨hlq, hrq, hlqle, hqrle, hleftq, hrightq⟩
      have hlEq : sSup (clockAnchors D ∩ Set.Iic (p : ℝ)) =
          sSup (clockAnchors D ∩ Set.Iic (q : ℝ)) := congrArg sSup hleftEq
      have hrEq : sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) =
          sInf (clockAnchors D ∩ Set.Ici (q : ℝ)) := congrArg sInf hrightEq
      have hden : 0 < sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
          sSup (clockAnchors D ∩ Set.Iic (p : ℝ)) := by linarith
      have hseg := anchorMean_pair D hdom hzero hpt hpair hlp hrp (le_trans hlple hprle)
      have hdecomp : extendedMean D q - extendedMean D p =
          (((q : ℝ) - (p : ℝ)) /
            (sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
              sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) *
            (anchorMean D (sInf (clockAnchors D ∩ Set.Ici (p : ℝ))) -
              anchorMean D (sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) := by
        rw [extendedMean_gap_formula D hqA, extendedMean_gap_formula D hpA]
        rw [← hlEq, ← hrEq]
        field_simp [ne_of_gt hden]
        <;> ring
      have ht0 : 0 ≤ ((q : ℝ) - (p : ℝ)) /
          (sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
            sSup (clockAnchors D ∩ Set.Iic (p : ℝ))) :=
        div_nonneg (sub_nonneg.mpr hpqlt.le) (le_of_lt hden)
      rw [hdecomp]
      constructor
      · exact mul_nonneg ht0 hseg.1
      · calc
          (((q : ℝ) - (p : ℝ)) /
              (sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
                sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) *
              (anchorMean D (sInf (clockAnchors D ∩ Set.Ici (p : ℝ))) -
                anchorMean D (sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) ≤
              (((q : ℝ) - (p : ℝ)) /
                (sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
                  sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) *
                (4 * (sInf (clockAnchors D ∩ Set.Ici (p : ℝ)) -
                  sSup (clockAnchors D ∩ Set.Iic (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hseg.2 ht0
          _ = 4 * ((q : ℝ) - (p : ℝ)) := by field_simp [ne_of_gt hden] <;> ring

private theorem extendedMean_zero (D : Trial) : extendedMean D 0 = 0 := by
  have h : ((0 : Level) : ℝ) ∈ clockAnchors D := by
    simpa using clockAnchors_zero D
  rw [extendedMean_anchor D h]
  simp [anchorMean]

private theorem extendedMean_one (D : Trial) : extendedMean D 1 = 1 := by
  have h : ((1 : Level) : ℝ) ∈ clockAnchors D := by
    simpa using clockAnchors_one D
  rw [extendedMean_anchor D h]
  simp [anchorMean]

private theorem extendedMean_free_eq (D : Trial) (hdom : VarianceMapDomain D)
    (hzero : expectedSelfOverlap D 0 = 0) {q : Level} (hq : q ∈ freeSupport D) :
    extendedMean D q = expectedSelfOverlap D q := by
  have h : (q : ℝ) ∈ clockAnchors D := by
    unfold clockAnchors
    exact Set.mem_union_left _ ⟨q, hq, rfl⟩
  rw [extendedMean_anchor D h, anchorMean_support_eq D hdom hzero q hq]

private theorem fieldSpeed_pos (D : Trial) (hdom : VarianceMapDomain D) :
    0 < fieldSpeed D.β D.ρ := by
  unfold fieldSpeed
  exact mul_pos (pow_pos D.positiveBeta 2) hdom.1

private theorem incidentVariance_nonneg (D : Trial) (hρ1 : D.ρ ≤ 1) :
    0 ≤ incidentVariance D := by
  unfold incidentVariance oldTime
  have h1 : (0 : ℝ) ≤ 1 - D.ρ := by linarith
  have h2 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have h3 : (0 : ℝ) ≤ (D.N : ℝ) - 1 := by linarith
  have h4 : (0 : ℝ) < (D.N : ℝ) := by linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h1) h3) h4.le

private theorem scalarSpeed_pos (D : Trial) (hdom : VarianceMapDomain D) (hρ1 : D.ρ ≤ 1) :
    0 < scalarSpeed D := by
  have h1 := fieldSpeed_pos D hdom
  have h2 := incidentVariance_nonneg D hρ1
  unfold scalarSpeed
  linarith

private theorem clock_lower_pure {c a S x y u v : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hSca : S = c + a) (hxy : x ≤ y) (h0 : 0 ≤ v - u) :
    c / S * (y - x) ≤ (c * y + a * v) / S - (c * x + a * u) / S := by
  subst hSca
  have hS : 0 < c + a := by linarith
  have hSne : c + a ≠ 0 := hS.ne'
  have hq : (c * y + a * v) / (c + a) - (c * x + a * u) / (c + a)
      = (c * (y - x) + a * (v - u)) / (c + a) := by ring
  have e : c / (c + a) * (y - x) * (c + a) = c * (y - x) := by field_simp
  rw [hq, le_div_iff₀ hS, e]
  nlinarith [mul_nonneg ha.le h0]

private theorem clock_ratio_pure {c a S x y u v : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hSca : S = c + a) (hxy : x ≤ y) (h0 : 0 ≤ v - u) :
    v - u ≤ S / a * ((c * y + a * v) / S - (c * x + a * u) / S) := by
  subst hSca
  have hS : 0 < c + a := by linarith
  have hSne : c + a ≠ 0 := hS.ne'
  have hane : a ≠ 0 := ha.ne'
  have hq : (c * y + a * v) / (c + a) - (c * x + a * u) / (c + a)
      = (c * (y - x) + a * (v - u)) / (c + a) := by ring
  have e : (c + a) / a * ((c * (y - x) + a * (v - u)) / (c + a))
      = (c * (y - x) + a * (v - u)) / a := by field_simp
  rw [hq, e, le_div_iff₀ ha]
  nlinarith [mul_nonneg hc (sub_nonneg.2 hxy)]

private theorem clock_bounds_pure {c a S x y u v : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hSca : S = c + a) (hxy : x ≤ y) (h0 : 0 ≤ v - u) (h4 : v - u ≤ 4 * (y - x)) :
    0 ≤ (c * y + a * v) / S - (c * x + a * u) / S ∧
      (c * y + a * v) / S - (c * x + a * u) / S ≤ 4 * (y - x) := by
  subst hSca
  have hS : 0 < c + a := by linarith
  have hq : (c * y + a * v) / (c + a) - (c * x + a * u) / (c + a)
      = (c * (y - x) + a * (v - u)) / (c + a) := by ring
  rw [hq]
  constructor
  · refine div_nonneg ?_ hS.le
    nlinarith [mul_nonneg hc (sub_nonneg.2 hxy), mul_nonneg ha.le h0]
  · rw [div_le_iff₀ hS]
    nlinarith [mul_nonneg hc (sub_nonneg.2 hxy), mul_le_mul_of_nonneg_left h4 ha.le]

private theorem clock_abs_pure {c a S x y u v : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hSca : S = c + a) (hxy : x ≤ y) (h0 : 0 ≤ v - u) (h4 : v - u ≤ 4 * (y - x)) :
    |v - u| ≤ S / a * |(c * y + a * v) / S - (c * x + a * u) / S| := by
  obtain ⟨g1, -⟩ := clock_bounds_pure hc ha hSca hxy h0 h4
  rw [abs_of_nonneg h0, abs_of_nonneg g1]
  exact clock_ratio_pure hc ha hSca hxy h0

private theorem abs_swap_le {A B C D' k : ℝ} (h : |B - A| ≤ k * |D' - C|) :
    |A - B| ≤ k * |C - D'| := by
  rwa [abs_sub_comm A B, abs_sub_comm C D']

private theorem clock_strict_pure {c a S x y u v : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hSca : S = c + a) (hxy : x < y) (h0 : 0 ≤ v - u) :
    (c * x + a * u) / S < (c * y + a * v) / S := by
  have hS : 0 < S := by rw [hSca]; linarith
  have h := clock_lower_pure hc ha hSca hxy.le h0
  have hpos : 0 < c / S * (y - x) := mul_pos (div_pos hc hS) (sub_pos.2 hxy)
  linarith

private theorem clockGeometry_of_support (D : Trial) (hdom : VarianceMapDomain D)
    (hN : 2 ≤ D.N) (hrho : D.ρ ≤ 1 / 2)
    (hzero : expectedSelfOverlap D 0 = 0)
    (hpt : ∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ 1 ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
      1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ)))
    (hpair : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
      0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ))) :
    VarianceClockGeometry D := by
  haveI : CompactSpace Level := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : PreconnectedSpace Level := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hN2 : (2 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hβ2 : 0 < D.β ^ 2 := pow_pos D.positiveBeta 2
  have hρpos : 0 < D.ρ := hdom.1
  have hc : 0 < fieldSpeed D.β D.ρ := by
    unfold fieldSpeed; exact mul_pos hβ2 hρpos
  have hha : incidentVariance D = D.β ^ 2 * ((1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ))) := by
    unfold incidentVariance oldTime; ring
  have hhalf : (1 / 2 : ℝ) ≤ ((D.N : ℝ) - 1) / (D.N : ℝ) := by
    rw [le_div_iff₀ hNpos]; linarith
  have hone : (1 / 2 : ℝ) ≤ 1 - D.ρ := by linarith
  have hX : (1 / 4 : ℝ) ≤ (1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ)) := by
    have := mul_le_mul hone hhalf (by norm_num) (by linarith)
    linarith
  have ha : 0 < incidentVariance D := by
    rw [hha]; exact mul_pos hβ2 (by linarith)
  have hSca : scalarSpeed D = fieldSpeed D.β D.ρ + incidentVariance D := rfl
  have hS : 0 < scalarSpeed D := by rw [hSca]; linarith
  have hSne : scalarSpeed D ≠ 0 := hS.ne'
  have hSne2 : fieldSpeed D.β D.ρ + incidentVariance D ≠ 0 :=
    (show (0 : ℝ) < fieldSpeed D.β D.ρ + incidentVariance D by linarith).ne'
  have hane : incidentVariance D ≠ 0 := ha.ne'
  have hcle : fieldSpeed D.β D.ρ ≤ 3 * incidentVariance D := by
    have hfs : fieldSpeed D.β D.ρ = D.β ^ 2 * D.ρ := rfl
    have h3 : D.ρ ≤ 3 * ((1 - D.ρ) * (((D.N : ℝ) - 1) / (D.N : ℝ))) := by linarith
    rw [hfs, hha]
    nlinarith [mul_le_mul_of_nonneg_left h3 hβ2.le]
  have hSle : scalarSpeed D ≤ 4 * incidentVariance D := by rw [hSca]; linarith
  have hEzero := extendedMean_zero D
  have hEone := extendedMean_one D
  have h0c : ((0 : Level) : ℝ) = 0 := by simp
  have h1c : ((1 : Level) : ℝ) = 1 := by simp
  have hEmono : ∀ p q : Level, p ≤ q →
      0 ≤ extendedMean D q - extendedMean D p ∧
      extendedMean D q - extendedMean D p ≤ 4 * ((q : ℝ) - (p : ℝ)) :=
    fun p q h => extendedMean_pair D hdom hzero hpt hpair h
  have hstep : ∀ p q : Level, p ≤ q →
      0 ≤ (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
        - (fieldSpeed D.β D.ρ * (p : ℝ) + incidentVariance D * extendedMean D p) / scalarSpeed D ∧
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
        - (fieldSpeed D.β D.ρ * (p : ℝ) + incidentVariance D * extendedMean D p) / scalarSpeed D
        ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
    intro p q h
    exact clock_bounds_pure hc.le ha hSca (Subtype.coe_le_coe.mpr h)
      (hEmono p q h).1 (hEmono p q h).2
  have hG0 : (fieldSpeed D.β D.ρ * ((0 : Level) : ℝ) + incidentVariance D * extendedMean D 0)
      / scalarSpeed D = 0 := by
    rw [hEzero, h0c]; simp
  have hG1 : (fieldSpeed D.β D.ρ * ((1 : Level) : ℝ) + incidentVariance D * extendedMean D 1)
      / scalarSpeed D = 1 := by
    rw [hEone, h1c, mul_one, mul_one, hSca]
    exact div_self hSne2
  have hzle : ∀ q : Level, (0 : Level) ≤ q :=
    fun q => Subtype.coe_le_coe.mp (by rw [h0c]; exact q.2.1)
  have hleone : ∀ q : Level, q ≤ (1 : Level) :=
    fun q => Subtype.coe_le_coe.mp (by rw [h1c]; exact q.2.2)
  have hbounds : ∀ q : Level,
      0 ≤ (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D ∧
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D ≤ 1 := by
    intro q
    obtain ⟨h1a, -⟩ := hstep 0 q (hzle q)
    obtain ⟨h2a, -⟩ := hstep q 1 (hleone q)
    rw [hG0] at h1a
    rw [hG1] at h2a
    constructor <;> linarith
  have hval : ∀ q : Level, (varianceMap D q : ℝ) =
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D := by
    intro q
    obtain ⟨g0, g1⟩ := hbounds q
    unfold varianceMap
    rw [Set.projIcc_of_mem _ ⟨g0, g1⟩]
  have hstrict : StrictMono (varianceMap D) := by
    intro p q hpq
    apply Subtype.coe_lt_coe.mp
    rw [hval p, hval q]
    exact clock_strict_pure hc ha hSca (Subtype.coe_lt_coe.mpr hpq) (hEmono p q hpq.le).1
  have hcont : Continuous (varianceMap D) := by
    have hd : ∀ x y : Level, dist x y = |(x : ℝ) - (y : ℝ)| := fun x y => by
      rw [Subtype.dist_eq, Real.dist_eq]
    refine (LipschitzWith.of_dist_le' (f := varianceMap D) (K := 4) ?_).continuous
    intro p q
    rw [hd, hd, hval p, hval q]
    rcases le_total p q with h | h
    · obtain ⟨h1, h2⟩ := hstep p q h
      have e1 : |(p : ℝ) - (q : ℝ)| = (q : ℝ) - (p : ℝ) := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.mpr h))
      rw [e1, abs_le]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hstep q p h
      have e1 : |(p : ℝ) - (q : ℝ)| = (p : ℝ) - (q : ℝ) :=
        abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.mpr h))
      rw [e1, abs_le]
      constructor <;> linarith
  have hsurj : Function.Surjective (varianceMap D) := by
    intro y
    have hF : Continuous (fun q : Level => ((varianceMap D q : Level) : ℝ)) :=
      continuous_subtype_val.comp hcont
    have hy : (y : ℝ) ∈ Set.Icc ((varianceMap D 0 : Level) : ℝ) ((varianceMap D 1 : Level) : ℝ) := by
      rw [hval 0, hval 1, hG0, hG1]
      exact y.2
    obtain ⟨q, hq⟩ := intermediate_value_univ (0 : Level) 1 hF hy
    exact ⟨q, Subtype.ext hq⟩
  have hf0 : varianceMap D 0 = 0 := Subtype.ext (by rw [hval 0, hG0, h0c])
  have hf1 : varianceMap D 1 = 1 := Subtype.ext (by rw [hval 1, hG1, h1c])
  have hbound8 : ∀ p q : Level, p < q →
      fieldSpeed D.β D.ρ / scalarSpeed D * ((q : ℝ) - (p : ℝ)) ≤
        (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ∧
      (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
    intro p q hpq
    rw [hval q, hval p]
    exact ⟨clock_lower_pure hc ha hSca (Subtype.coe_le_coe.mpr hpq.le) (hEmono p q hpq.le).1,
      (hstep p q hpq.le).2⟩
  have hbound10 : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D,
      |expectedSelfOverlap D q - expectedSelfOverlap D p| ≤
        scalarSpeed D / incidentVariance D * |(varianceMap D q : ℝ) - (varianceMap D p : ℝ)| := by
    intro p hp q hq
    rw [← extendedMean_free_eq D hdom hzero hp, ← extendedMean_free_eq D hdom hzero hq,
      hval p, hval q]
    rcases le_total p q with h | h
    · exact clock_abs_pure hc.le ha hSca (Subtype.coe_le_coe.mpr h)
        (hEmono p q h).1 (hEmono p q h).2
    · exact abs_swap_le (clock_abs_pure hc.le ha hSca (Subtype.coe_le_coe.mpr h)
        (hEmono q p h).1 (hEmono q p h).2)
  have hbound11 : ∀ q ∈ freeSupport D,
      extendedMean D q = expectedSelfOverlap D q ∧
      expectedSelfOverlap D q ≤ scalarSpeed D / incidentVariance D * (varianceMap D q : ℝ) ∧
      (varianceMap D q : ℝ) - (q : ℝ) =
        (incidentVariance D / scalarSpeed D) * (expectedSelfOverlap D q - (q : ℝ)) := by
    intro q hq
    have hE := extendedMean_free_eq D hdom hzero hq
    refine ⟨hE, ?_, ?_⟩
    · rw [← hE, hval q]
      have e : scalarSpeed D / incidentVariance D *
          ((fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D)
          = (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q)
            / incidentVariance D := by
        field_simp
      rw [e, le_div_iff₀ ha]
      nlinarith [mul_nonneg hc.le q.2.1]
    · rw [← hE, hval q, hSca]
      field_simp
      ring
  have hlast : scalarSpeed D / incidentVariance D ≤ 4 := by
    rw [div_le_iff₀ ha]; linarith
  unfold VarianceClockGeometry
  exact ⟨hdom, ha, hS,
    ⟨Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (varianceMap D) ⟨hstrict.injective, hsurj⟩) hcont,
      fun q => rfl⟩,
    hstrict, hf0, hf1, hbound8, hval,
    hbound10, hbound11, hlast⟩

private theorem varianceMap_eq_id_of_contact (D : Trial) (hdom : VarianceMapDomain D)
    (hcontact : ∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ)) :
    varianceMap D = id := by
  have hS : 0 < scalarSpeed D := scalarSpeed_pos D hdom D.timeRange.2
  have hSne : scalarSpeed D ≠ 0 := hS.ne'
  funext q
  have hm : extendedMean D q = (q : ℝ) := extendedMean_eq_coord_of_contact D hdom hcontact q
  have hG : (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q)
      / scalarSpeed D = (q : ℝ) := by
    rw [hm, div_eq_iff hSne]
    unfold scalarSpeed
    ring
  have hval : (varianceMap D q : ℝ) = (q : ℝ) := by
    unfold varianceMap
    rw [hG, Set.projIcc_of_mem _ ⟨q.2.1, q.2.2⟩]
  exact Subtype.ext hval

public theorem varianceMapTransportAnchorExtension_of_deps :
    VarianceMapTransportAnchorExtensionStatement := by
  unfold VarianceMapTransportAnchorExtensionStatement
  refine ⟨?_, ?_⟩
  · intro D h
    unfold VarianceClockSupport at h
    obtain ⟨hdom, hN, hrho, hzero, hpt, hpair⟩ := h
    exact clockGeometry_of_support D hdom hN hrho hzero hpt hpair
  · intro D hdom hcontact
    exact varianceMap_eq_id_of_contact D hdom hcontact

end SKUpper
