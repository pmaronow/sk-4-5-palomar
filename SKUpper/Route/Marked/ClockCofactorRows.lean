module
public import SKUpper.Route.Marked.ClockNativeRecordScore
public import SKUpper.Marked.Clocks
public import SKUpper.MarkedAdapters.FiniteClockEntryScores
public import FourPapersCommon.FiniteCascadeVertexWeights
public import QuantitativeFollowup.FollowupCavityNativeSixStreamingEdgeSelectedGeometry

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def clockCofactorPaidRows (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (Q : ℕ → ℝ) (spin : ObservationLeaf T → ℝ) (mean : FiniteCascadeRecordVertex T → ℝ)
    (pair : FiniteCascadeRecordVertex T → ℕ → ℝ) : ℝ :=
  let leaves := observationLeaves T
  let charges := finiteCascadeVertexCharges a s T
  let t (i : Fin leaves.length) := observationLeafVertex T leaves[i.val]
  let f (i : Fin leaves.length) := spin leaves[i.val]
  let c (p : Fin charges.length) := charges[p.val].1
  let v (p : Fin charges.length) := charges[p.val].2
  (∑ i, ∑ l, if i = l then 0 else f i * f l * Q (finiteCascadeCommonPathDepth T (t i) (t l))) -
    2 * (∑ i, ∑ p, f i * (c p * mean (v p)) * Q (finiteCascadeCommonPathDepth T (t i) (v p))) +
    (∑ p, ∑ r, (c p * mean (v p)) * (c r * mean (v r)) * Q (finiteCascadeCommonPathDepth T (v p) (v r))) +
    (∑ p, c p * (Q (v p).depth * a (v p).depth * (mean (v p))^2)) +
    (∑ p, c p * ∑ n ∈ Finset.range (v p).depth, (a n - a (n+1)) * pair (v p) n * Q (n+1))

private theorem listMapSum_eq_fin {X : Type} (xs : List X) (f : X → ℝ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

theorem clockRecordCofactor_eq_paidRows (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (Q : ℕ → ℝ) (spin : ObservationLeaf T → ℝ) (mean : FiniteCascadeRecordVertex T → ℝ)
    (pair : FiniteCascadeRecordVertex T → ℕ → ℝ) (α : ℝ) (hQd : Q d = 0) (hQ0 : Q 0 = α)
    (hsq : ∀ l, (spin l)^2 = 1) :
    clockRecordCofactor a s T Q spin mean pair = α*s + clockCofactorPaidRows a s T Q spin mean pair := by
  let leaves := observationLeaves T
  let charges := finiteCascadeVertexCharges a s T
  let t (i : Fin leaves.length) := observationLeafVertex T leaves[i.val]
  let f (i : Fin leaves.length) := spin leaves[i.val]
  let c (p : Fin charges.length) := charges[p.val].1
  let v (p : Fin charges.length) := charges[p.val].2
  let weight (x y : FiniteCascadeRecordVertex T) := Q (finiteCascadeCommonPathDepth T x y)
  let future (w : FiniteCascadeRecordVertex T) := ∑ n ∈ Finset.range w.depth,
    (a n-a (n+1)) * pair w n * Q (n+1)
  let contact (w : FiniteCascadeRecordVertex T) := Q w.depth * a w.depth * (mean w)^2
  have terminal (i : Fin leaves.length) : f i * f i * weight (t i) (t i) = α := by
    simp only [weight, t, f, observationLeaf_commonPathDepth, observationCommonLevel_self, hQ0, ← pow_two, hsq, one_mul]
  have splitLeaf (i l : Fin leaves.length) : f i * f l * weight (t i) (t l) =
      (if i = l then 0 else f i * f l * weight (t i) (t l)) + (if i = l then α else 0) := by
    by_cases h : i = l
    · subst l
      simp only [ite_true, zero_add, terminal]
    · simp [h]
  have diagonal (i : Fin leaves.length) : (∑ l : Fin leaves.length, if i = l then α else 0) = α := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne
      simp [Ne.symm ne]
    · simp
  have oldPair : (∑ i, ∑ l, f i * f l * weight (t i) (t l)) =
      (∑ i, ∑ l, if i = l then 0 else f i * f l * weight (t i) (t l)) + (leaves.length : ℝ)*α := by
    calc
      _ = ∑ i, ∑ l, ((if i = l then 0 else f i * f l * weight (t i) (t l)) + (if i = l then α else 0)) := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => splitLeaf i l))
      _ = _ := by
        simp only [Finset.sum_add_distrib, diagonal, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have mixedForward : (∑ i, ∑ p, f i * (-c p * mean (v p)) * weight (t i) (v p)) =
      -(∑ i, ∑ p, f i * (c p * mean (v p)) * weight (t i) (v p)) := by
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
  have mixedReverse : (∑ p, ∑ i, (-c p * mean (v p)) * f i * weight (v p) (t i)) =
      -(∑ i, ∑ p, f i * (c p * mean (v p)) * weight (t i) (v p)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have hs : weight (v p) (t i) = weight (t i) (v p) :=
      congrArg Q (nativeStreamingSelectedGeometry_commonPathDepth_symm T (v p) (t i))
    rw [hs]
    ring
  have twoCharges : (∑ p, ∑ r, (-c p * mean (v p)) * (-c r * mean (v r)) * weight (v p) (v r)) =
      (∑ p, ∑ r, (c p * mean (v p)) * (c r * mean (v r)) * weight (v p) (v r)) := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have mass : (∑ p, c p) = (leaves.length : ℝ) - s := by
    change (∑ p : Fin charges.length, charges[p.val].1) = _
    rw [← listMapSum_eq_fin charges Prod.fst, finiteCascadeVertexCharges_sum, observationLeaves_length]
  have correction : (charges.map (fun w => w.1 * (α - future w.2 - contact w.2))).sum =
      ((leaves.length : ℝ)-s)*α - (∑ p, c p * future (v p)) - (∑ p, c p * contact (v p)) := by
    rw [listMapSum_eq_fin]
    change (∑ p, c p * (α - future (v p) - contact (v p))) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, mass]
  unfold clockRecordCofactor clockCofactorPaidRows
  simp only [hQd, hQ0, sub_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  change (∑ i, ∑ l, f i * f l * weight (t i) (t l)) +
      (∑ p, ∑ i, (-c p * mean (v p)) * f i * weight (v p) (t i)) +
      ((∑ i, ∑ p, f i * (-c p * mean (v p)) * weight (t i) (v p)) +
        (∑ p, ∑ r, (-c p * mean (v p)) * (-c r * mean (v r)) * weight (v p) (v r))) -
      (charges.map (fun w => w.1 * (α - future w.2 - contact w.2))).sum =
    α*s + ((∑ i, ∑ l, if i = l then 0 else f i * f l * weight (t i) (t l)) -
      2 * (∑ i, ∑ p, f i * (c p * mean (v p)) * weight (t i) (v p)) +
      (∑ p, ∑ r, (c p * mean (v p)) * (c r * mean (v r)) * weight (v p) (v r)) +
      (∑ p, c p * contact (v p)) + (∑ p, c p * future (v p)))
  rw [oldPair, mixedForward, mixedReverse, twoCharges, correction]
  ring

theorem clockNativeRecordCofactor_eq_paidRows (D : Trial) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (R : CascadeRow ((D.N-1)+2)) (q : ℕ → Level) (hq0 : q 0 = 1) (hqd : q d = 0)
    (color : Fin 2) (α : ℝ) (z : RawSample ((D.N-1)+2) T) :
    let Q := fun n => α * extendedMean D (q n)
    let K := finiteClockSiteFeature (probeSite D color)
    let a := fun n => Paper.parisiCDF R.μ (q (n+1))
    let x := fun v => (nativeGraftEntranceV4 R q v z).2
    clockNativeRecordCofactor R q T K Q z = α*R.s + clockCofactorPaidRows a R.s T Q
      (fun i => K (observationLeafSpin T i z.2))
      (fun v => sourceConditionalMean R z.1 (q v.depth) (x v) K)
      (fun v p => sourceFutureSquare R z.1 (q v.depth) (q (p+1)) (x v) K) := by
  intro Q K a x
  unfold clockNativeRecordCofactor
  apply clockRecordCofactor_eq_paidRows
  · simp [Q,hqd,extendedMean_zero]
  · simp [Q,hq0,extendedMean_one]
  · intro l
    exact Paper.spinSign_sq _

theorem sourceFutureSquare_eq_sameCut {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (r : Level) (x : Fin m → ℝ) (K : Configuration m → ℝ) :
    sourceFutureSquare R g r r x K = (sourceConditionalMean R g r x K)^2 := by
  simp [sourceFutureSquare, edgeField_self]

end SKUpper.Route.MarkedHeat
