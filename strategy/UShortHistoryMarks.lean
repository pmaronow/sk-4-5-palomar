module
public import USelectedStage
public import UShortActualWeightedHistory
public import History

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.History

def upperChoiceShift (r A : ℝ) (i : ℕ) (b : Bool) : ℝ :=
  (if b then 2 else 1)*upperRankShift r A i

def upperHistoryShifts (r A : ℝ) : Word → List ℝ
  | [] => []
  | b::w => upperChoiceShift r A w.length b :: upperHistoryShifts r A w

theorem upperChoiceShift_mem {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {i d : ℕ}
    (hi : i ≤ d) (b : Bool) : upperChoiceShift r A i b ∈ Icc 0 (2*upperRankShift r A d) := by
  have h₀ := upperRankShift_pos hr hA i
  have h := upperRankShift_mono hr.le hA.le hi
  cases b
  · simp only [upperChoiceShift,Bool.false_eq_true,ite_false,one_mul,mem_Icc]
    exact ⟨h₀.le,h.trans (by linarith only [upperRankShift_pos hr hA d])⟩
  · simp only [upperChoiceShift,ite_true,mem_Icc]
    exact ⟨mul_nonneg (by norm_num) h₀.le,mul_le_mul_of_nonneg_left h (by norm_num)⟩

theorem upperHistoryShifts_mem {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {w : Word} {d : ℕ}
    (hd : w.length ≤ d+1) {s : ℝ} (hs : s∈upperHistoryShifts r A w) :
    s∈Icc 0 (2*upperRankShift r A d) := by
  induction w with
  | nil => simp [upperHistoryShifts] at hs
  | cons b w ih =>
    simp only [upperHistoryShifts,List.mem_cons] at hs
    rcases hs with rfl | hs
    · apply upperChoiceShift_mem hr hA _ b
      simp only [List.length_cons] at hd
      omega
    · exact ih (by simp only [List.length_cons] at hd; omega) hs

theorem upperHistoryShifts_before {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {w : Word}
    {s : ℝ} (hs : s∈upperHistoryShifts r A w) :
    s∈Icc 0 (upperRankShift r A w.length/2) := by
  cases w with
  | nil => simp [upperHistoryShifts] at hs
  | cons b w =>
    have h := upperHistoryShifts_mem hr hA (show (b::w).length ≤ w.length+1 by simp) hs
    exact ⟨h.1,h.2.trans (upperRankShift_next hr.le hA.le (by simp))⟩

theorem SelectedHistoryGeometry.shift_admissible {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {π χ : Measure (Level×Level)} {r A W v : ℝ} {d i : ℕ}
    (g : SelectedHistoryGeometry ζ π χ r A W d i) (hCar : ∀ᵐ q ∂ζ, q ∈ pinCarrier D v)
    {s : Option ℝ} (hs : ∀ a, s=some a → a ∈ Icc 0 (2*upperRankShift r A d)) :
    rankHistoryActive ζ (pairRank ζ) χ s ∧
      χ.map (rankHistoryMark ζ (pairRank ζ) Prod.snd s) ≤ ζ ∧
      (∀ᵐ z ∂χ, rankHistoryMark ζ (pairRank ζ) Prod.snd s z ∈ pinCarrier D v) := by
  cases s with
  | none =>
    exact ⟨by simp [rankHistoryActive],g.earlierMarginal,
      ae_of_ae_map measurable_snd.aemeasurable (hCar.filter_mono (ae_mono g.earlierMarginal))⟩
  | some s =>
    obtain ⟨hS,hDom⟩ := g.rank_shift (hs s rfl)
    exact ⟨hS,hDom,ae_of_ae_map ((rankMark_measurable ζ s).comp g.rankMeas).aemeasurable
      (hCar.filter_mono (ae_mono hDom))⟩

theorem SelectedHistoryGeometry.word_admissible {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {π χ : Measure (Level×Level)} {r A W v : ℝ} {d i : ℕ}
    (g : SelectedHistoryGeometry ζ π χ r A W d i) (hCar : ∀ᵐ q ∂ζ, q ∈ pinCarrier D v)
    (hr : 0 < r) (hA : 0 < A) {w : Word} (hd : w.length ≤ d+1) :
    ∀ s ∈ upperHistoryShifts r A w,
      rankHistoryActive ζ (pairRank ζ) χ (some s) ∧
        χ.map (rankMark ζ s ∘ pairRank ζ) ≤ ζ ∧
        (∀ᵐ z ∂χ, rankMark ζ s (pairRank ζ z) ∈ pinCarrier D v) := by
  intro s hs
  exact g.shift_admissible hCar fun t he => Option.some.inj he ▸ upperHistoryShifts_mem hr hA hd hs

end
end SKSharp.UpperFlank
