module
public import SKUpper.Route.Marked.ClockCofactorRows
public import SKUpper.Route.Marked.ClockContactDegree
public import SKUpper.Marked.RankedSchedule
import all SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private integrableOn_weighted_probeFutureSquare from SKUpper.MarkedAdapters.CompensatingClockFiniteEntry

theorem clockNativeContactAndFuture_eq_of_integrable (D : Trial) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (q : ℕ → Level) (hq : Antitone q) (hq0 : q 0 = 1) (hq1 : q 1 = 1)
    (n : ℕ) (hMass : ∀ p < n, (R.μ : Measure Level) (Ioo (q (p+1)) (q p)) = 0)
    (K : Configuration m → ℝ) (α : ℝ) (g : Couplings m) (x : Fin m → ℝ)
    (hI : IntegrableOn (fun r => sourceFutureSquare R g (q n) r x K * (α * extendedMean D r))
      (Ioi (q n)) (parisiFreeMeasure R.μ R.s)) :
    let a := fun p => Paper.parisiCDF R.μ (q (p+1))
    let Q := fun p => α * extendedMean D (q p)
    let u := sourceConditionalMean R g (q n) x K
    (∑ p ∈ Finset.range n, (a p-a (p+1))*sourceFutureSquare R g (q n) (q (p+1)) x K*Q (p+1)) +
      Q n*a n*u^2 =
    Paper.parisiCDF R.μ (q n)*Q n*u^2 +
      ∫ r in Ioi (q n), sourceFutureSquare R g (q n) r x K*(α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s := by
  intro a Q u
  let F (r : Level) := sourceFutureSquare R g (q n) r x K * (α * extendedMean D r)
  have h := clockContactAndFuture_eq_finiteProfile R hR q hq hq0 hq1 n hMass F hI
  dsimp only at h
  change (∑ p ∈ Finset.range n, (a p-a (p+1))*F (q (p+1))) + a n*F (q n) =
    Paper.parisiCDF R.μ (q n)*F (q n) + _ at h
  have atContact : F (q n) = u^2 * Q n := by
    unfold F
    rw [sourceFutureSquare_eq_sameCut]
  have hc : a n * F (q n) = Q n * a n * u^2 := by
    rw [atContact]
    ring
  have hc' : Paper.parisiCDF R.μ (q n) * F (q n) = Paper.parisiCDF R.μ (q n) * Q n * u^2 := by
    rw [atContact]
    ring
  have hSum : (∑ p ∈ Finset.range n, (a p-a (p+1))*F (q (p+1))) =
      ∑ p ∈ Finset.range n, (a p-a (p+1))*sourceFutureSquare R g (q n) (q (p+1)) x K*Q (p+1) := by
    apply Finset.sum_congr rfl
    intro p _
    exact (mul_assoc (a p-a (p+1)) (sourceFutureSquare R g (q n) (q (p+1)) x K) (Q (p+1))).symm
  rw [hSum, hc, hc'] at h
  exact h

theorem clockNativeContactAndFuture_eq_finiteProfile (D : Trial) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (q : ℕ → Level) (hq : Antitone q) (hq0 : q 0 = 1) (hq1 : q 1 = 1)
    (n : ℕ) (hMass : ∀ p < n, (R.μ : Measure Level) (Ioo (q (p+1)) (q p)) = 0)
    (i : Fin m) (α : ℝ) (g : Couplings m) (x : Fin m → ℝ) :
    let a := fun p => Paper.parisiCDF R.μ (q (p+1))
    let Q := fun p => α * extendedMean D (q p)
    let K := fun σ : Configuration m => Paper.spinSign (σ i)
    let u := sourceConditionalMean R g (q n) x K
    (∑ p ∈ Finset.range n, (a p-a (p+1))*sourceFutureSquare R g (q n) (q (p+1)) x K*Q (p+1)) +
      Q n*a n*u^2 =
    Paper.parisiCDF R.μ (q n)*Q n*u^2 +
      ∫ r in Ioi (q n), sourceFutureSquare R g (q n) r x K*(α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s := by
  intro a Q K u
  apply clockNativeContactAndFuture_eq_of_integrable D R hR q hq hq0 hq1 n hMass K α g x
  let w (r : Level) := α * extendedMean D r
  have hw : Measurable w := (measurable_extendedMean D).const_mul α
  have hb (r : Level) : |w r| ≤ |α| := by
    change |α * extendedMean D r| ≤ |α|
    rw [abs_mul, abs_of_nonneg (extendedMean_mem_unit D r).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (extendedMean_mem_unit D r).2
  have h := integrableOn_weighted_probeFutureSquare R hR g (q n) x i w hw |α| hb
  change IntegrableOn (fun r => sourceFutureSquare R g (q n) r x K * w r) (Ioi (q n)) (parisiFreeMeasure R.μ R.s)
  simpa only [mul_comm] using h

theorem clockNativeRecordCofactor_eq_contactRows (D : Trial) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (q : ℕ → Level) (hq : Antitone q)
    (hq0 : q 0 = 1) (hq1 : q 1 = 1) (hqd : q d = 0)
    (hMass : ∀ p < d, (R.μ : Measure Level) (Ioo (q (p+1)) (q p)) = 0)
    (color : Fin 2) (α : ℝ) (z : RawSample ((D.N-1)+2) T) :
    let Q := fun n => α * extendedMean D (q n)
    let K := finiteClockSiteFeature (probeSite D color)
    let a := fun n => Paper.parisiCDF R.μ (q (n+1))
    let x := fun w => (nativeGraftEntranceV4 R q w z).2
    let leaves := observationLeaves T
    let charges := finiteCascadeVertexCharges a R.s T
    let f (i : Fin leaves.length) := K (observationLeafSpin T leaves[i.val] z.2)
    let t (i : Fin leaves.length) := observationLeafVertex T leaves[i.val]
    let c (p : Fin charges.length) := charges[p.val].1
    let v (p : Fin charges.length) := charges[p.val].2
    let mean (w : FiniteCascadeRecordVertex T) := sourceConditionalMean R z.1 (q w.depth) (x w) K
    let pair (w : FiniteCascadeRecordVertex T) (r : Level) := sourceFutureSquare R z.1 (q w.depth) r (x w) K
    let weight (w y : FiniteCascadeRecordVertex T) := Q (finiteCascadeCommonPathDepth T w y)
    clockNativeRecordCofactor R q T K Q z = α*R.s +
      ((∑ i, ∑ l, if i=l then 0 else f i*f l*weight (t i) (t l)) -
        2*(∑ i, ∑ p, f i*(c p*mean (v p))*weight (t i) (v p)) +
        (∑ p, ∑ r, (c p*mean (v p))*(c r*mean (v r))*weight (v p) (v r)) +
        (∑ p, c p*(Paper.parisiCDF R.μ (q (v p).depth)*Q (v p).depth*(mean (v p))^2)) +
        (∑ p, c p*∫ r in Ioi (q (v p).depth), pair (v p) r*(α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s)) := by
  intro Q K a x leaves charges f t c v mean pair weight
  let contact (p : Fin charges.length) := Q (v p).depth * a (v p).depth * (mean (v p))^2
  let future (p : Fin charges.length) := ∑ n ∈ Finset.range (v p).depth,
    (a n-a (n+1))*pair (v p) (q (n+1))*Q (n+1)
  let same (p : Fin charges.length) := Paper.parisiCDF R.μ (q (v p).depth)*Q (v p).depth*(mean (v p))^2
  let strict (p : Fin charges.length) :=
    ∫ r in Ioi (q (v p).depth), pair (v p) r*(α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s
  have price (p : Fin charges.length) : contact p + future p = same p + strict p := by
    have he : future p + contact p = same p + strict p :=
      clockNativeContactAndFuture_eq_finiteProfile D R hR q hq hq0 hq1 (v p).depth
        (fun n hn => hMass n (hn.trans_le (v p).depth_le)) (probeSite D color) α z.1 (x (v p))
    exact (add_comm (contact p) (future p)).trans he
  have tail : (∑ p, c p*contact p) + (∑ p, c p*future p) =
      (∑ p, c p*same p) + (∑ p, c p*strict p) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl (fun p _ => congrArg (c p * ·) (price p))
  have hex := clockNativeRecordCofactor_eq_paidRows D T R q hq0 hqd color α z
  dsimp only at hex
  rw [hex]
  let common := (∑ i, ∑ l, if i=l then 0 else f i*f l*weight (t i) (t l)) -
    2*(∑ i, ∑ p, f i*(c p*mean (v p))*weight (t i) (v p)) +
    (∑ p, ∑ r, (c p*mean (v p))*(c r*mean (v r))*weight (v p) (v r))
  change α*R.s + (common + (∑ p, c p*contact p) + (∑ p, c p*future p)) =
    α*R.s + (common + (∑ p, c p*same p) + (∑ p, c p*strict p))
  rw [add_assoc common, tail, ← add_assoc common]

end SKUpper.Route.MarkedHeat
