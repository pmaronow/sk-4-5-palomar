module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.UpperFlank SKSharp.History

private theorem hist_rev_pairwise {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (w : Word) :
    List.Pairwise (· ≤ ·) (upperHistoryShifts r A w).reverse := by
  induction w with
  | nil => simp [upperHistoryShifts]
  | cons b v ih =>
    rw [upperHistoryShifts, List.reverse_cons, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    have h1 := upperHistoryShifts_before hr hA (List.mem_reverse.mp ha)
    have h2 := upperRankShift_pos hr hA v.length
    have h3 : upperRankShift r A v.length / 2 ≤ upperChoiceShift r A v.length b := by
      cases b <;> simp [upperChoiceShift] <;> linarith
    exact h1.2.trans h3

private theorem hist_length {r A : ℝ} (w : Word) :
    (upperHistoryShifts r A w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b v ih => simp [upperHistoryShifts, ih]

private theorem hist_le_last {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (b : Bool) (v : Word)
    {c : ℝ} (hc : c ∈ upperHistoryShifts r A (b :: v)) :
    c ≤ upperChoiceShift r A v.length b := by
  simp only [upperHistoryShifts, List.mem_cons] at hc
  rcases hc with hc | hc
  · exact hc.le
  · have h1 := upperHistoryShifts_before hr hA hc
    have h2 := upperRankShift_pos hr hA v.length
    have h3 : upperRankShift r A v.length / 2 ≤ upperChoiceShift r A v.length b := by
      cases b <;> simp [upperChoiceShift] <;> linarith
    exact h1.2.trans h3

private theorem rank_mono_shift {ζ : Measure Level} [IsFiniteMeasure ζ] {y a b : ℝ}
    (hab : a ≤ b) (hb : y + b ∈ Ioo 0 (ζ.real univ)) :
    rankMark ζ a y ≤ rankMark ζ b y := by
  have hy : y + a ≤ y + b := by linarith
  have h1 : y + a ∈ Iic (ζ.real univ) := mem_Iic.mpr (by linarith [hb.2])
  have h2 : y + b ∈ Iic (ζ.real univ) := mem_Iic.mpr hb.2.le
  exact quantile_monoOn h1 h2 hy

private theorem pair_le {T : Type} [MeasurableSpace T] {ζ : Measure Level} [IsFiniteMeasure ζ]
    {x : T → ℝ} {q : T → Level} {z : T} {L : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) L, x z + t ∈ Ioo 0 (ζ.real univ))
    (hq : q z ≤ rankMark ζ 0 (x z)) {a b : Option ℝ}
    (ha : ∀ c, a = some c → c ∈ Icc (0:ℝ) L) (hb : ∀ c, b = some c → c ∈ Icc (0:ℝ) L)
    (hsome : ∀ c, a = some c → ∃ d, b = some d)
    (hab : ∀ c d, a = some c → b = some d → c ≤ d) :
    rankHistoryMark ζ x q a z ≤ rankHistoryMark ζ x q b z := by
  cases a with
  | none =>
    cases b with
    | none => exact le_rfl
    | some d =>
      have hd := hb d rfl
      exact hq.trans (rank_mono_shift hd.1 (hpos d hd))
  | some c =>
    obtain ⟨d, hd⟩ := hsome c rfl
    subst hd
    have hc' : c ≤ d := hab c d rfl rfl
    have hdm := hb d rfl
    exact rank_mono_shift hc' (hpos d hdm)

private theorem physInt_Ioo {q : Level} (hq : q ∈ physicalInterior) :
    q ∈ Ioo (0:Level) 1 := by
  obtain ⟨h0, h1⟩ := hq
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private theorem ae_level_good {ζ μ : Measure Level} [IsFiniteMeasure ζ] {T : Set Level}
    (hζ : ζ ≤ μ.restrict T) (hT : ∀ q ∈ T, q ∈ Ioo (0:Level) 1) :
    ∀ᵐ q ∂ζ, q ∈ Ioo (0:Level) 1 ∩ μ.support := by
  have hE : MeasurableSet (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) :=
    (Measure.isClosed_support (μ := μ)).measurableSet.compl.union measurableSet_Ioo.compl
  have h0 : ζ (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) = 0 := by
    refine le_antisymm ?_ zero_le
    calc ζ (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ)
        ≤ μ.restrict T (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) := hζ _
      _ = μ ((μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) ∩ T) := Measure.restrict_apply hE
      _ ≤ μ μ.supportᶜ := by
          apply measure_mono
          rintro q ⟨hq | hq, hqT⟩
          · exact hq
          · exact absurd (hT q hqT) hq
      _ = 0 := Measure.measure_compl_support
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro q hq
  simp only [Set.mem_ofPred_eq, mem_inter_iff, not_and] at hq
  by_cases h1 : q ∈ Ioo (0:Level) 1
  · exact Or.inl (hq h1)
  · exact Or.inr h1

private theorem ae_mark_mem {T : Type} [MeasurableSpace T] {ζ : Measure Level}
    [IsFiniteMeasure ζ] {χ : Measure T} {x : T → ℝ} {q : T → Level} {W : ℝ}
    (hG : ShortGrowthList ζ χ x q W) {S : Set Level} (hS : ∀ᵐ p ∂ζ, p ∈ S) {L : ℝ}
    (hpos : ∀ᵐ z ∂χ, ∀ t ∈ Icc (0:ℝ) L, x z + t ∈ Ioo 0 (ζ.real univ))
    (a : Option ℝ) (ha : ∀ c, a = some c → c ∈ Icc (0:ℝ) L) :
    ∀ᵐ z ∂χ, rankHistoryMark ζ x q a z ∈ S := by
  cases a with
  | none => exact ae_of_ae_map hG.markMeas.aemeasurable (hS.filter_mono (ae_mono hG.markDom))
  | some c => exact rankMark_list_ae hG.rankMeas hG.rankDom (hpos.mono fun z hz => hz c (ha c rfl)) hS

private theorem measurable_mark {T : Type} [MeasurableSpace T] {ζ : Measure Level}
    [IsFiniteMeasure ζ] {x : T → ℝ} {q : T → Level} (hx : Measurable x) (hq : Measurable q)
    (a : Option ℝ) : Measurable (rankHistoryMark ζ x q a) := by
  cases a with
  | none => exact hq
  | some c => exact (rankMark_measurable ζ c).comp hx

private theorem marks_main {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) (w : Word)
    (hw : w.length ≤ x.d+1) : u.Marks w := by
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hU : 0 < upperRankShift x.r x.A x.d := upperRankShift_pos hr hA x.d
  have : IsFiniteMeasure u.ζ := hu.finite
  obtain ⟨b₀, hcap⟩ := hu.caps

  have hsch : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j :=
    ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j)).filter_mono
        (ae_mono hu.scheduled))
  have hpos : ∀ᵐ z ∂u.χ, ∀ t ∈ Icc (0:ℝ) (2*upperRankShift x.r x.A x.d),
      u.o z + t ∈ Ioo 0 (u.ζ.real univ) :=
    hsch.mono fun z hz t ht => (goodRanks_shift hz).1 t ht
  have hspan : ∀ᵐ z ∂u.χ, u.q z ≤ rankMark u.ζ 0 (u.o z) :=
    hu.spans.mono fun z hz => hz.1
  have hS : ∀ᵐ p ∂u.ζ, p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_level_good (hcap.sub.trans x.geometry.2.2.2.2.2.1) fun q hq => physInt_Ioo hq.2

  have hseed2 : u.later = true → u.seed = 2 := by
    intro h
    have hm := hu.shape.2 h
    simp [ShortRun.seed, hm]
  have off_lt : ∀ i : Fin (u.len w), i.val < u.seed →
      u.offsets w i = if u.later && decide (i.val = 1) then some 0 else none := by
    intro i hi
    unfold ShortRun.offsets
    simp [hi]
  have off_ge : ∀ i : Fin (u.len w), u.seed ≤ i.val →
      u.offsets w i = (upperHistoryShifts x.r x.A w).reverse[i.val - u.seed]? := by
    intro i hi
    unfold ShortRun.offsets
    simp [not_lt.mpr hi]
  have hmemH : ∀ (i : Fin (u.len w)) (c : ℝ), u.seed ≤ i.val → u.offsets w i = some c →
      c ∈ upperHistoryShifts x.r x.A w := by
    intro i c hi hc
    rw [off_ge i hi] at hc
    exact List.mem_reverse.mp (List.mem_of_getElem? hc)
  have hO1 : ∀ (i : Fin (u.len w)) (c : ℝ), u.offsets w i = some c →
      c ∈ Icc (0:ℝ) (2*upperRankShift x.r x.A x.d) := by
    intro i c hc
    by_cases hi : u.seed ≤ i.val
    · exact upperHistoryShifts_mem hr hA (d := x.d) hw (hmemH i c hi hc)
    · rw [off_lt i (not_le.mp hi)] at hc
      split_ifs at hc
      cases hc
      exact ⟨le_rfl, by linarith⟩
  have hLast : ∀ c : ℝ, u.last w = some c → c ∈ Icc (0:ℝ) (2*upperRankShift x.r x.A x.d) := by
    intro c hc
    cases w with
    | nil =>
      simp only [ShortRun.last] at hc
      split_ifs at hc
      cases hc
      exact ⟨le_rfl, by linarith⟩
    | cons b v =>
      simp only [ShortRun.last, Option.some.injEq] at hc
      have hv : v.length ≤ x.d := by simp at hw; omega
      rw [← hc]
      exact upperChoiceShift_mem hr hA hv b
  have hsmall : ∀ i : Fin (u.len w), i.val < u.seed → ∀ c : ℝ, u.offsets w i = some c → c = 0 := by
    intro i hi c hc
    rw [off_lt i hi] at hc
    split_ifs at hc
    cases hc
    rfl
  have hgetR : ∀ i j : Fin (u.len w), u.seed ≤ i.val → i.val < j.val →
      ∀ c d : ℝ, u.offsets w i = some c → u.offsets w j = some d → c ≤ d := by
    intro i j hi hij c d hc hd
    have hi' : i.val < w.length + u.seed := i.isLt
    have hj' : j.val < w.length + u.seed := j.isLt
    have hlt : i.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [List.length_reverse, hist_length]; omega
    have hlt' : j.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [List.length_reverse, hist_length]; omega
    have hp := (List.pairwise_iff_getElem.mp (hist_rev_pairwise hr hA w))
      (i.val - u.seed) (j.val - u.seed) hlt hlt' (by omega)
    rw [off_ge i hi, List.getElem?_eq_getElem hlt] at hc
    rw [off_ge j (by omega), List.getElem?_eq_getElem hlt'] at hd
    cases hc
    cases hd
    exact hp
  have hexists : ∀ j : Fin (u.len w), u.seed ≤ j.val → ∃ d, u.offsets w j = some d := by
    intro j hj
    rw [off_ge j hj]
    have hj' : j.val < w.length + u.seed := j.isLt
    have hlt : j.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [List.length_reverse, hist_length]; omega
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  have hsomeF : ∀ i j : Fin (u.len w), i < j → ∀ c : ℝ, u.offsets w i = some c →
      ∃ d, u.offsets w j = some d := by
    intro i j hij c hc
    have hij' : i.val < j.val := hij
    by_cases hi : u.seed ≤ i.val
    · exact hexists j (by omega)
    · rw [off_lt i (not_le.mp hi)] at hc
      split_ifs at hc with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hs2 := hseed2 h.1
      exact hexists j (by omega)
  have habF : ∀ i j : Fin (u.len w), i < j → ∀ c d : ℝ, u.offsets w i = some c →
      u.offsets w j = some d → c ≤ d := by
    intro i j hij c d hc hd
    by_cases hi : u.seed ≤ i.val
    · exact hgetR i j hi hij c d hc hd
    · have hc0 := hsmall i (not_le.mp hi) c hc
      rw [hc0]
      exact (hO1 j d hd).1
  have hsomeBase : ∀ i : Fin (u.len w), ∀ c : ℝ, u.offsets w i = some c →
      ∃ d, u.last w = some d := by
    intro i c hc
    cases w with
    | nil =>
      by_cases hi : u.seed ≤ i.val
      · exfalso
        have : i.val < 0 + u.seed := i.isLt
        omega
      · rw [off_lt i (not_le.mp hi)] at hc
        split_ifs at hc with h
        simp only [Bool.and_eq_true] at h
        exact ⟨0, by simp [ShortRun.last, h.1]⟩
    | cons b v => exact ⟨_, rfl⟩
  have habBase : ∀ i : Fin (u.len w), ∀ c d : ℝ, u.offsets w i = some c →
      u.last w = some d → c ≤ d := by
    intro i c d hc hd
    by_cases hi : u.seed ≤ i.val
    · cases w with
      | nil =>
        exfalso
        have : i.val < 0 + u.seed := i.isLt
        omega
      | cons b v =>
        have hcmem : c ∈ upperHistoryShifts x.r x.A (b :: v) := hmemH i c hi hc
        have hdv : upperChoiceShift x.r x.A v.length b = d := by
          simp only [ShortRun.last, Option.some.injEq] at hd
          exact hd
        rw [← hdv]
        exact hist_le_last hr hA b v hcmem
    · have hc0 := hsmall i (not_le.mp hi) c hc
      rw [hc0]
      exact (hLast d hd).1

  have hPastS : ∀ᵐ z ∂u.χ, ∀ i : Fin (u.len w), u.past w z i ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_all_iff.mpr fun i => ae_mark_mem hu.growth hS hpos (u.offsets w i) (fun c hc => hO1 i c hc)
  have hBaseS : ∀ᵐ z ∂u.χ, u.base w z ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_mark_mem hu.growth hS hpos (u.last w) hLast

  have hex : ∃ i : Fin (u.len w), u.offsets w i = u.last w := by
    cases w with
    | nil =>
      cases hl : u.later with
      | true =>
        have hs2 := hseed2 hl
        refine ⟨⟨1, by simp [ShortRun.len]; omega⟩, ?_⟩
        rw [off_lt _ (by show 1 < u.seed; omega)]
        simp [ShortRun.last, hl]
      | false =>
        have hpos1 : 0 < u.seed := by
          unfold ShortRun.seed
          split <;> simp
        refine ⟨⟨0, by simp [ShortRun.len]; omega⟩, ?_⟩
        rw [off_lt _ (by show 0 < u.seed; omega)]
        simp [ShortRun.last, hl]
    | cons b v =>
      refine ⟨⟨v.length + u.seed, by simp [ShortRun.len]⟩, ?_⟩
      rw [off_ge _ (by simp)]
      simp [ShortRun.last, upperHistoryShifts, hist_length]

  unfold ShortRun.Marks
  refine ⟨fun i => ?_, ?_, fun i => ?_, ?_, ?_⟩
  · cases h : u.offsets w i with
    | none => simp [rankHistoryActive]
    | some c =>
      show ∀ᵐ z ∂u.χ, u.o z + c ∈ Ioo 0 (u.ζ.real univ)
      exact hpos.mono fun z hz => hz c (hO1 i c h)
  · cases h : u.last w with
    | none => simp [rankHistoryActive]
    | some c =>
      show ∀ᵐ z ∂u.χ, u.o z + c ∈ Ioo 0 (u.ζ.real univ)
      exact hpos.mono fun z hz => hz c (hLast c h)
  · exact measurable_mark hu.growth.rankMeas hu.growth.markMeas _
  · exact measurable_mark hu.growth.rankMeas hu.growth.markMeas _
  · filter_upwards [hpos, hspan, hPastS, hBaseS] with z hz1 hz2 hz3 hz4
    refine ⟨?_, ?_, ?_⟩
    · show List.Pairwise (· ≤ ·)
          (List.ofFn (u.lower w z).1 ++ [(u.lower w z).2]) ∧
        ∀ p ∈ List.ofFn (u.lower w z).1 ++ [(u.lower w z).2],
          p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D
      refine ⟨List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩, ?_⟩
      · refine List.pairwise_ofFn.mpr fun i j hij => ?_
        exact pair_le (a := u.offsets w i) (b := u.offsets w j) hz1 hz2
          (fun c hc => hO1 i c hc) (fun c hc => hO1 j c hc) (hsomeF i j hij)
          (habF i j hij)
      · intro p hp q' hq'
        rw [List.mem_singleton] at hq'
        subst hq'
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
        exact pair_le (a := u.offsets w i) (b := u.last w) hz1 hz2
          (fun c hc => hO1 i c hc) hLast (hsomeBase i) (habBase i)
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
          exact hz3 i
        · rw [List.mem_singleton] at hp
          subst hp
          exact hz4
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp only [ShortRun.base, ShortRun.past, hi]⟩
    · intro i
      exact pair_le (a := u.offsets w i) (b := u.last w) hz1 hz2
        (fun c hc => hO1 i c hc) hLast (hsomeBase i) (habBase i)

public theorem ShortMarks : SKSharp.ShortMarksStatement := by
  unfold SKSharp.ShortMarksStatement
  intro s n x Z _ u hu w hw
  exact marks_main u hu w hw

end SKSharp.Short.Proofs
