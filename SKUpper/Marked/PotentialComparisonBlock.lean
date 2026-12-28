module
public import SKUpper.Marked.PotentialComparisonStep
public import FourPapersCommon.FiniteStateCascadeZeroInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

def rowClockIncrement {m : ℕ} (R : CascadeRow m) (a b : Level) : ℝ :=
  ∑ i, (R.clock i b - R.clock i a)

theorem rowClockIncrement_nonneg {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    0 ≤ rowClockIncrement R a b :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i hab)

theorem rowClockIncrement_add {m : ℕ} (R : CascadeRow m) (a b c : Level) :
    rowClockIncrement R a b + rowClockIncrement R b c = rowClockIncrement R a c := by
  rw [rowClockIncrement, rowClockIncrement, rowClockIncrement, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem rowClockIncrement_self {m : ℕ} (R : CascadeRow m) (a : Level) :
    rowClockIncrement R a a = 0 := by
  simp [rowClockIncrement]

@[simp] theorem rowGaussianInput_self {m : ℕ} (R : CascadeRow m) (a : Level) :
    rowGaussianInput R a a = 0 := by
  have h : rowGaussianDiagonal (fun i => (R.clock i a - R.clock i a).toNNReal) = 0 := by
    ext z i
    simp
  rw [rowGaussianInput, h, ContinuousLinearMap.comp_zero]

theorem rowGaussianBlock_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (V : Configuration m → ℝ)
    (q : ℕ → Level) (hq : Antitone q) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n j : ℕ) (mass δ : ℝ) (hmass : 0 ≤ mass)
    (hδ : ∀ k < j, |w (n + k) - mass| ≤ δ)
    (x : FiniteStateField (Configuration m)) :
    let U := finiteStateGaussianTerminalCascade V w (fun i => rowGaussianInput R (q (i + 1)) (q i))
    |U (n + j) x - finiteStateGaussianStep mass (rowGaussianInput R (q (n + j)) (q n)) (U n) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * rowClockIncrement R (q (n + j)) (q n) * δ := by
  let L := fun i => rowGaussianInput R (q (i + 1)) (q i)
  let U := finiteStateGaussianTerminalCascade V w L
  have hlip (k : ℕ) : LipschitzWith 1 (U k) :=
    finiteStateGaussianTerminalCascade_lipschitz V w hw L k
  have hC1 (k : ℕ) : ContDiff ℝ 1 (U k) :=
    contDiff_one_finiteStateGaussianTerminalCascade V w hw L k
  change |U (n + j) x - finiteStateGaussianStep mass (rowGaussianInput R (q (n + j)) (q n)) (U n) x| ≤ _
  induction j generalizing x with
  | zero =>
    simp [finiteStateGaussianStep_zero_input]
  | succ j ih =>
    let a := q (n + j + 1)
    let b := q (n + j)
    let c := q n
    let G := finiteStateGaussianStep mass (rowGaussianInput R b c) (U n)
    let K := ‖rowGaussianEnergy m‖ ^ 2
    have hab : a ≤ b := hq (Nat.le_succ _)
    have hbc : b ≤ c := hq (Nat.le_add_right _ _)
    have hG : LipschitzWith 1 G :=
      finiteStateGaussianStep_lipschitz _ (hlip n) mass hmass _
    have hGC : ContDiff ℝ 1 G :=
      contDiff_one_finiteStateGaussianStep mass _ (U n) (hC1 n) 1
        (fun y => norm_fderiv_le_of_lipschitz ℝ (hlip n) (x₀ := y))
    have hprev : ∀ y, |U (n + j) y - G y| ≤ K * rowClockIncrement R b c * δ :=
      ih (fun k hk => hδ k (hk.trans (Nat.lt_succ_self j)))
    have hfirst := rowGaussianStep_input_abs_sub_le R a b (U (n + j)) G
      (hlip _) hG x (w (n + j)) (hw _) _ hprev
    have hlast := rowGaussianStep_mass_abs_sub_le R hc hab G hG hGC x (w (n + j)) mass (hw _) hmass
    have hlast' : |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x -
        finiteStateGaussianStep mass (rowGaussianInput R a b) G x| ≤ K * rowClockIncrement R a b * δ :=
      hlast.trans (mul_le_mul_of_nonneg_left (hδ j (Nat.lt_succ_self j))
        (mul_nonneg (sq_nonneg _) (rowClockIncrement_nonneg R hc hab)))
    have he : finiteStateGaussianStep mass (rowGaussianInput R a b) G =
        finiteStateGaussianStep mass (rowGaussianInput R a c) (U n) :=
      rowGaussianStep_split R hc hab hbc mass _ (hlip n)
    change |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) (U (n + j)) x -
      finiteStateGaussianStep mass (rowGaussianInput R a c) (U n) x| ≤ K * rowClockIncrement R a c * δ
    rw [← he]
    calc
      _ ≤ |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) (U (n + j)) x -
          finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x| +
        |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x -
          finiteStateGaussianStep mass (rowGaussianInput R a b) G x| := abs_sub_le _ _ _
      _ ≤ K * rowClockIncrement R b c * δ + K * rowClockIncrement R a b * δ := add_le_add hfirst hlast'
      _ = K * (rowClockIncrement R a b + rowClockIncrement R b c) * δ := by ring
      _ = _ := by rw [rowClockIncrement_add]

theorem rowGaussianStep_zero_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F)
    (x : FiniteStateField (Configuration m)) :
    |finiteStateGaussianStep 0 (rowGaussianInput R a b) F x - F x| ≤
      ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockIncrement R a b) *
        (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
  let L := rowGaussianInput R a b
  let P := stdGaussian (Field m)
  let B := ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockIncrement R a b)
  let g := fun z : Field m => F (x + L z)
  have hi : Integrable (fun z : Field m => ‖z‖) P := IsGaussian.integrable_id.norm
  have hbound (z : Field m) : |g z - F x| ≤ B * ‖z‖ := by
    have h := hF.norm_sub_le (x + L z) x
    rw [Real.norm_eq_abs, add_sub_cancel_left, NNReal.coe_one, one_mul] at h
    exact h.trans ((L.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (rowGaussianInput_norm_le R hc hab) (norm_nonneg _)))
  have hm : Measurable g :=
    (hF.continuous.comp (continuous_const.add L.continuous)).measurable
  have hi' : Integrable (fun z => g z - F x) P :=
    (hi.const_mul B).mono' (hm.sub measurable_const).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  have hig : Integrable g P := by
    convert hi'.add (integrable_const (F x)) using 1
    funext z
    exact (sub_add_cancel (g z) (F x)).symm
  simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, ite_true]
  change |(∫ z, g z ∂P) - F x| ≤ B * ∫ z, ‖z‖ ∂P
  rw [← show (∫ _z : Field m, F x ∂P) = F x by simp [P], ← integral_sub hig (integrable_const _)]
  calc
    _ ≤ ∫ z, |g z - F x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * ‖z‖ ∂P := integral_mono hi'.abs (hi.const_mul B) hbound
    _ = _ := integral_const_mul _ _

end SKUpper.Marked
