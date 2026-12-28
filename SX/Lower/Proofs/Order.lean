module
public import SX.Lower.Statements.Start
public import LowerDepthScale
public import SidesStage
public import LowerMarkMarginal

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Low
open SKSharp.LowerFork SKSharp.Sides

private theorem stage_lift {r : ℝ} {d d' : ℕ} {u W : ℝ}
    (hdd : d ≤ d') (h : Stage r d u W) : Stage r d' u W := by
  rcases h with h | ⟨i, hi, hu, hW⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi.trans hdd, hu, hW⟩

private theorem sample_stages {P : Parameters} (X : Sample P) :
    ∀ s : History.Word,
      (∀ i, Stage X.r (depth s) (X.offsets s i) (X.widths s i)) ∧
      (∀ e, Stage X.r (depth s) (X.offset s e) (X.width s)) := by
  have hnX : 0 < X.n := by
    have h := X.hn
    omega
  intro s
  induction s with
  | nil =>
      constructor
      · intro i
        exact Fin.elim0 i
      · intro e
        exact Or.inl ⟨rfl, rfl⟩
  | cons a s ih =>
      have hdepth : depth s ≤ depth (a :: s) := by
        simp [depth]
      constructor
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa only [Sample.offsets, Sample.widths, Fin.snoc_castSucc] using
            stage_lift hdepth (ih.1 j)
        · simpa only [Sample.offsets, Sample.widths, Fin.snoc_last] using
            stage_lift hdepth (ih.2 a)
      · intro e
        cases s with
        | nil =>
            refine Or.inr ⟨0, by simp [depth], ?_, ?_⟩
            · cases e
              · change LowerFork.shift X.r 0 ∈ Icc (0 : ℝ)
                  (2 * LowerFork.shift X.r 0)
                have hrX : 0 ≤ X.r := (SKSharp.radius_pos hnX).le
                have hn := LowerFork.shift_nonneg hrX 0
                exact ⟨hn, by nlinarith⟩
              · change 2 * LowerFork.shift X.r 0 ∈ Icc (0 : ℝ)
                  (2 * LowerFork.shift X.r 0)
                have hrX : 0 ≤ X.r := (SKSharp.radius_pos hnX).le
                exact ⟨by positivity [LowerFork.shift_nonneg hrX 0], le_rfl⟩
            · rfl
        | cons b t =>
            refine Or.inr ⟨(b :: t).length, by simp [depth], ?_, ?_⟩
            · cases e
              · change LowerFork.shift X.r (b :: t).length ∈
                  Icc (0 : ℝ) (2 * LowerFork.shift X.r (b :: t).length)
                have hrX : 0 ≤ X.r := (SKSharp.radius_pos hnX).le
                have hn := LowerFork.shift_nonneg hrX (b :: t).length
                exact ⟨hn, by nlinarith⟩
              · change 2 * LowerFork.shift X.r (b :: t).length ∈
                  Icc (0 : ℝ) (2 * LowerFork.shift X.r (b :: t).length)
                have hs := LowerFork.shift_nonneg (SKSharp.radius_pos hnX).le (b :: t).length
                exact ⟨by positivity [hs], le_rfl⟩
            · rfl

private theorem radius_le_shift_zero {r : ℝ} (hr : 0 ≤ r) :
    r ≤ LowerFork.shift r 0 := by
  unfold LowerFork.shift
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (32 * (0 + 1) ^ 2) := by norm_num
  calc
    r ≤ 1024 * r := by nlinarith
    _ ≤ 1024 * r * (2 : ℝ) ^ (32 * (0 + 1) ^ 2) :=
      le_mul_of_one_le_right (by positivity) hp

private theorem offset_false_le {P : Parameters} (X : Sample P)
    (s : History.Word) (e : Bool) : X.offset s false ≤ X.offset s e := by
  have hnX : 0 < X.n := by
    have h := X.hn
    omega
  cases s with
  | nil => simp [Sample.offset]
  | cons a t =>
      cases e
      · rfl
      · change LowerFork.shift X.r t.length ≤
          2 * LowerFork.shift X.r t.length
        have hrX : 0 ≤ X.r := (SKSharp.radius_pos hnX).le
        have h := LowerFork.shift_nonneg hrX t.length
        nlinarith

private theorem sample_order {P : Parameters} (X : Sample P) (hr : 0 < X.r) :
    ∀ s : History.Word,
      StrictMono (X.offsets s) ∧
      (∀ i, X.offsets s i + X.r ≤ X.offset s false) := by
  intro s
  induction s with
  | nil =>
      constructor
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | cons a s ih =>
      constructor
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | hi
          · have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij
            simpa only [Sample.offsets, Fin.snoc_castSucc] using ih.1 hij'
          · rw [hi] at hij
            have hfalse : False := (not_lt_of_ge (Fin.le_last j'.castSucc)) hij
            exact hfalse.elim
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | hi
          · have hgap := ih.2 i'
            have hlt : X.offsets s i' < X.offset s a := by
              have hfa := offset_false_le X s a
              linarith
            simpa only [Sample.offsets, Fin.snoc_castSucc, Fin.snoc_last] using hlt
          · rw [hi] at hij
            have hfalse : False := (lt_irrefl _ hij)
            exact hfalse.elim
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hgap := ih.2 j
          have hnext : X.offset s false ≤ X.offset (a :: s) false := by
            cases s with
            | nil =>
                simp only [Sample.offset]
                have hnX : 0 < X.n := by have h := X.hn; omega
                exact LowerFork.shift_nonneg (SKSharp.radius_pos hnX).le 0
            | cons b t =>
                change LowerFork.shift X.r t.length ≤
                  LowerFork.shift X.r (t.length + 1)
                exact LowerFork.shift_mono_public hr.le (by omega)
          simpa only [Sample.offsets, Fin.snoc_castSucc] using le_trans hgap hnext
        · cases s with
          | nil =>
              change X.offset [] a + X.r ≤ X.offset [a] false
              simpa [Sample.offset] using radius_le_shift_zero hr.le
          | cons b t =>
              have hstep := LowerFork.shift_step_gap hr.le
                (i := t.length) (j := t.length + 1) (by omega)
              have hbound : X.offset (b :: t) a ≤
                  2 * LowerFork.shift X.r t.length := by
                cases a
                · change LowerFork.shift X.r t.length ≤
                    2 * LowerFork.shift X.r t.length
                  have h := LowerFork.shift_nonneg hr.le t.length
                  nlinarith
                · change 2 * LowerFork.shift X.r t.length ≤
                    2 * LowerFork.shift X.r t.length
                  exact le_rfl
              have hfinal : X.offset (b :: t) a + X.r ≤
                  LowerFork.shift X.r (t.length + 1) := by linarith
              simpa [Sample.offsets, Fin.snoc_last, Sample.offset, List.length_cons] using
                hfinal

private theorem mark_data {P : Parameters} {C : ℕ} (X : Sample P)
    (hG : X.Geo C) {x : ℝ} (hx : x ∈ X.region) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 2 * LowerFork.shift X.r X.d) :
    (LowerFork.translatedMark u x ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D) ∧
      x + u ∈ Icc (0 : ℝ) 1 := by
  have hs := hG.supp x hx (x + u) ⟨by linarith, by linarith⟩
  have hunit : x + u ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith [P.J.start, hs.1.1]
    · linarith [P.J.interior, P.J.top.2, hs.1.2]
  refine ⟨?_, hunit⟩
  have hIoo : LowerFork.translatedMark u x ∈ Ioo (0 : Level) 1 := by
    change (0 : ℝ) < (LowerFork.translatedMark u x : ℝ) ∧
      (LowerFork.translatedMark u x : ℝ) < 1
    rw [LowerFork.translatedMark_val hunit]
    exact ⟨P.J.start.trans hs.1.1,
      hs.1.2.trans (P.J.interior.trans P.J.top.2)⟩
  refine ⟨hIoo, ?_⟩
  · simpa [LowerFork.translatedMark] using hs.2.1

private theorem translatedMark_strict {u v x : ℝ}
    (hu : x + u ∈ Icc (0 : ℝ) 1) (hv : x + v ∈ Icc (0 : ℝ) 1)
    (huv : u < v) : LowerFork.translatedMark u x < LowerFork.translatedMark v x := by
  rw [← Subtype.coe_lt_coe]
  rw [LowerFork.translatedMark_val hu, LowerFork.translatedMark_val hv]
  linarith

private theorem times_domain {P : Parameters} {C : ℕ} (X : Sample P)
    (hG : X.Geo C) (hr : 0 < X.r) (s : History.Word)
    (hd : depth s ≤ X.d) (e : Bool) {x : ℝ} (hx : x ∈ X.region) :
    X.times s e x ∈ jointDomain X.D s.length (· < ·) := by
  have hst := sample_stages X s
  have horder := sample_order X hr s
  have hbound (u W : ℝ) (h : Stage X.r (depth s) u W) :
      0 ≤ u ∧ u ≤ 2 * LowerFork.shift X.r X.d := by
    rcases h with h | ⟨i, hi, hu, _⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, mul_nonneg (by norm_num) (LowerFork.shift_nonneg hr.le X.d)⟩
    · refine ⟨hu.1, hu.2.trans ?_⟩
      have hm := LowerFork.shift_mono_public hr.le (hi.trans hd)
      nlinarith
  change List.Pairwise (· < ·)
      (List.ofFn (fun i => LowerFork.translatedMark (X.offsets s i) x) ++
        [LowerFork.translatedMark (X.offset s e) x]) ∧
    ∀ p ∈ List.ofFn (fun i => LowerFork.translatedMark (X.offsets s i) x) ++
      [LowerFork.translatedMark (X.offset s e) x],
      p ∈ Ioo (0 : Level) 1 ∩ freeSupport X.D
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_ofFn.mpr (fun i j hij => ?_), by simp, ?_⟩
    · have bi := hbound _ _ (hst.1 i)
      have bj := hbound _ _ (hst.1 j)
      exact translatedMark_strict (mark_data X hG hx bi.1 bi.2).2
        (mark_data X hG hx bj.1 bj.2).2 (horder.1 hij)
    · intro p hp q hq
      simp only [List.mem_singleton] at hq
      subst q
      simp only [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      have bi := hbound _ _ (hst.1 i)
      have bc := hbound _ _ (hst.2 e)
      have hfalse := offset_false_le X s e
      have hgap := horder.2 i
      have hlt : X.offsets s i < X.offset s e := by
        have := add_lt_add_right hr (X.offsets s i)
        linarith
      exact translatedMark_strict (mark_data X hG hx bi.1 bi.2).2
        (mark_data X hG hx bc.1 bc.2).2 hlt
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact (mark_data X hG hx (hbound _ _ (hst.1 i)).1
        (hbound _ _ (hst.1 i)).2).1
    · simp only [List.mem_singleton] at hp
      subst p
      exact (mark_data X hG hx (hbound _ _ (hst.2 e)).1
        (hbound _ _ (hst.2 e)).2).1

public theorem Order : SKSharp.Low.OrderStatement := by
  intro hGeometry P
  obtain ⟨C, hAlong⟩ := hGeometry P
  filter_upwards [hAlong] with b hb
  filter_upwards [hb] with n hn
  intro X hxb hxn
  have hG : X.Geo C := hn X hxb hxn
  have hnX : 0 < X.n := by
    have h := X.hn
    omega
  have hr : 0 < X.r := by
    rw [Sample.r]
    exact SKSharp.radius_pos hnX
  refine ⟨?_, ?_, ?_⟩
  · intro s hd e x hx
    exact times_domain X hG hr s hd e hx
  · intro s hd
    have hst := sample_stages X s
    exact ⟨hst.1, hst.2⟩
  · intro s hd
    exact sample_order X hr s

end SKSharp.Lower.Proofs
