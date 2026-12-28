module
public import SKUpper.Route.TaggedSingleChildScore
public import SKUpper.Route.TaggedScoreIntegral
public import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.RouteTiedTaggedRecordScore
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route
open private imageCDF_eq_left_of_pos from SKUpper.Assemblies.III.RouteTiedTaggedRecordScore
open private ancestryLevel_le from SKUpper.Assemblies.III.TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def taggedChildFieldRead {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ) (x : ℝ)
    (a : TreeAddress v) : ℝ :=
  let q := varianceMap D a.2
  let y := if a.2 = T.level a.1 then x + offset a.1 else
    edgeField (responseScalarRow D) (varianceMap D (T.level (T.parent a.1)))
      (fun _ => x + offset (T.parent a.1)) (w a.1) q 0
  scalarColumnGradient D q y

theorem taggedChildFieldRead_vertex {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ) (x : ℝ)
    (i : Fin (v+1)) :
    taggedChildFieldRead D T w offset x (i,T.level i) =
      scalarColumnGradient D (varianceMap D (T.level i)) (x + offset i) := by
  unfold taggedChildFieldRead
  dsimp only
  rw [ite_eq_left rfl]

def taggedChildLogLikelihood {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (w : Fin (v+1) → VectorBrownianSample 1)
    (offset : Fin (v+1) → ℝ) (σ : Fin k → Bool) (x : ℝ) : ℝ :=
  (∑ i, if onAncestry T child i then scalarResponseEdgeExponent D (varianceMap D (T.level (T.parent i)))
    (varianceMap D (T.level i)) (w i) (x + offset (T.parent i)) else 0) +
  ∑ l, if onAncestry T child (T.terminal l) then
    Paper.spinSign (σ l) * (x + offset (T.terminal l)) -
      (Real.log 2 + Real.log (Real.cosh (x + offset (T.terminal l)))) else 0

private theorem child_ancestry_not_root {v k : ℕ} (T : MarkedSkeleton v k)
    {child : Fin (v+1)} (hc : child ≠ 0) : ¬onAncestry T child 0 := by
  rintro ⟨n,_,hn⟩
  exact hc (hn.symm.trans (T.ascend_eq_root 0 n (by simp)))

private theorem child_ancestry_not_parent {v k : ℕ} (T : MarkedSkeleton v k)
    {child : Fin (v+1)} (hc : child ≠ 0) : ¬onAncestry T child (T.parent child) :=
  fun h => (T.parentEarlier child hc).2.not_ge (ancestryLevel_le h)

private theorem taggedChildScore_telescopes {v k : ℕ} (T : MarkedSkeleton v k)
    (child : Fin (v+1)) (hc : child ≠ 0)
    (field edgeRank : Fin (v+1) → ℝ) (spin : Fin k → ℝ) :
    (∑ i, if onAncestry T child i then field i - field (T.parent i) - edgeRank i else 0) +
      (∑ l, if onAncestry T child (T.terminal l) then spin l - field (T.terminal l) else 0) =
    (∑ l, if onAncestry T child (T.terminal l) then spin l else 0) -
      (∑ i, if onAncestry T child i then ((outgoingCount T i : ℝ)-1) * field i else 0) -
      (∑ i, if onAncestry T child i then edgeRank i else 0) - field (T.parent child) := by
  let cut (f : Fin (v+1) → ℝ) (i : Fin (v+1)) := if onAncestry T child i then f i else 0
  let labels (l : Fin k) := if onAncestry T child (T.terminal l) then spin l else 0
  have noRoot := child_ancestry_not_root T hc
  have noParent := child_ancestry_not_parent T hc
  have h := taggedTreeScore_telescopes T (cut field) (cut edgeRank) labels
  have hedge (i : Fin (v+1)) :
      (if i ≠ 0 then cut field i - cut field (T.parent i) - cut edgeRank i else 0) =
        (if onAncestry T child i then field i - field (T.parent i) - edgeRank i else 0) +
          (if i = child then field (T.parent child) else 0) := by
    by_cases hi : onAncestry T child i
    · have hn : i ≠ 0 := fun e => noRoot (e ▸ hi)
      by_cases he : i = child
      · subst i
        simp [cut, hc, hi, noParent]
        ring
      · have hp := Subdivision.ancestry_parent_of_ne T hi (Ne.symm he)
        simp [cut, hn, hi, hp, he]
    · have hp : ¬onAncestry T child (T.parent i) :=
        fun e => hi (Subdivision.ancestry_trans T e (Subdivision.ancestry_parent T i))
      have ne : i ≠ child := fun e => hi (e ▸ Subdivision.ancestry_refl T child)
      simp [cut, hi, hp, ne]
  have hlabel (l : Fin k) : labels l - cut field (T.terminal l) =
      if onAncestry T child (T.terminal l) then spin l - field (T.terminal l) else 0 := by
    by_cases hl : onAncestry T child (T.terminal l) <;> simp [labels,cut,hl]
  have hfield (i : Fin (v+1)) : ((outgoingCount T i : ℝ)-1) * cut field i =
      if onAncestry T child i then ((outgoingCount T i : ℝ)-1) * field i else 0 := by
    by_cases hi : onAncestry T child i <;> simp [cut,hi]
  have hrank (i : Fin (v+1)) : (if i ≠ 0 then cut edgeRank i else 0) =
      if onAncestry T child i then edgeRank i else 0 := by
    by_cases hi : i = 0
    · simp [hi,noRoot]
    · simp [hi,cut]
  simp only [hedge, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hlabel, hfield, hrank, show cut field 0 = 0 from ite_eq_right noRoot, labels, add_zero] at h
  linarith only [h]

private theorem freeMeasure_open_map {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (a b : Level) :
    ((freeMeasure D).restrict (Ioo a b)).map (varianceMap D) =
      (parisiFreeMeasure (imageProfile D) D.s).restrict (Ioo (varianceMap D a) (varianceMap D b)) := by
  have hmono := clock.2.2.2.2.1
  have hp : varianceMap D ⁻¹' Ioo (varianceMap D a) (varianceMap D b) = Ioo a b := by
    ext q
    exact and_congr hmono.lt_iff_lt hmono.lt_iff_lt
  rw [← hp, ← Measure.restrict_map hmono.monotone.measurable measurableSet_Ioo]
  exact congrArg (fun μ : Measure Level => μ.restrict _) mass.2.2.1

theorem taggedChildLogLikelihood_hasDerivAt {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (child : Fin (v+1)) (hc : child ≠ 0)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ)
    (σ : Fin k → Bool) (x : ℝ)
    (hoffset : ∀ i, onAncestry T child i → offset i = edgeField (responseScalarRow D)
      (varianceMap D (T.level (T.parent i))) (fun _ => offset (T.parent i))
      (w i) (varianceMap D (T.level i)) 0) :
    HasDerivAt (taggedChildLogLikelihood D T child w offset σ)
      (taggedChildCenteredScore D T child (fun l => Paper.spinSign (σ l))
        (taggedChildFieldRead D T w offset x)) x := by
  let R := responseScalarRow D
  let B := fun i => varianceMap D (T.level i)
  let u := scalarColumnGradient D
  let field := fun i => cdf D (T.level i) * u (B i) (x + offset i)
  let rank := fun i => ∫ q in Ioo (T.level (T.parent i)) (T.level i),
    taggedChildFieldRead D T w offset x (i,q) ∂freeMeasure D
  let spin := fun l => Paper.spinSign (σ l)
  have mono := clock.2.2.2.2.1
  have hedge (i : Fin (v+1)) :
      HasDerivAt (fun y => if onAncestry T child i then
        scalarResponseEdgeExponent D (B (T.parent i)) (B i) (w i) (y + offset (T.parent i)) else 0)
      (if onAncestry T child i then field i - field (T.parent i) - rank i else 0) x := by
    by_cases hi : onAncestry T child i
    · have hn : i ≠ 0 := fun e => child_ancestry_not_root T hc (e ▸ hi)
      have strict : B (T.parent i) < B i := mono (T.parentEarlier i hn).2
      have positive : 0 < B i := (B (T.parent i)).property.1.trans_lt strict
      let start := fun y => edgeField R (B (T.parent i)) (fun _ => x + offset (T.parent i)) (w i) y 0
      have hstart : start (B i) = x + offset i := by
        rw [hoffset i hi]
        simp only [start,edgeField]
        ring
      have hμ : (∫ t in Ioo (B (T.parent i)) (B i), u t (start t) ∂parisiFreeMeasure R.μ R.s) = rank i := by
        have hm : Measurable (fun t : Level => u t (start t)) := by
          apply Continuous.measurable
          apply (Paper.continuous_parisiGradient _ _).comp (continuous_subtype_val.prodMk ?_)
          change Continuous (fun t : Level => x + offset (T.parent i) +
            Paper.canonicalBrownian ((scalarSpeed D * (t : ℝ) - scalarSpeed D * (B (T.parent i) : ℝ)).toNNReal) (w i 0))
          exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i 0)).comp
            (continuous_real_toNNReal.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
        change (∫ t in Ioo (B (T.parent i)) (B i), u t (start t)
          ∂parisiFreeMeasure (imageProfile D) D.s) = _
        rw [← freeMeasure_open_map clock mass, integral_map mono.monotone.measurable.aemeasurable
          hm.aestronglyMeasurable]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        simp [taggedChildFieldRead,B,start,R,u,ht.2.ne]
      have hscore : scalarResponseEdgeInputScore D (B (T.parent i)) (B i) (w i)
          (x + offset (T.parent i)) = field i - field (T.parent i) - rank i := by
        unfold scalarResponseEdgeInputScore
        rw [ite_eq_right strict.ne]
        change (imageProfile D : Measure Level).real (Iio (B i)) * u (B i) (start (B i)) -
          imageCDF D (B (T.parent i)) * u (B (T.parent i)) (x + offset (T.parent i)) -
          (∫ t in Ioo (B (T.parent i)) (B i), u t (start t) ∂parisiFreeMeasure R.μ R.s) = _
        rw [hμ,hstart,imageCDF_eq_left_of_pos D mass positive]
        change imageCDF D (varianceMap D (T.level i)) * u (B i) (x + offset i) -
          imageCDF D (varianceMap D (T.level (T.parent i))) *
            u (B (T.parent i)) (x + offset (T.parent i)) - rank i = _
        rw [(mass.1 (T.level i)).1,(mass.1 (T.level (T.parent i))).1]
      simpa only [ite_eq_left hi, Function.comp_def, id_eq, mul_one, hscore] using
        (scalarResponseEdgeExponent_hasDerivAt D clock mass (B (T.parent i)) (B i) (w i)
          (x + offset (T.parent i))).comp x ((hasDerivAt_id x).add_const (offset (T.parent i)))
    · simpa only [ite_eq_right hi] using hasDerivAt_const x (0 : ℝ)
  have hlabel (l : Fin k) :
      HasDerivAt (fun y => if onAncestry T child (T.terminal l) then
        spin l * (y + offset (T.terminal l)) -
          (Real.log 2 + Real.log (Real.cosh (y + offset (T.terminal l)))) else 0)
      (if onAncestry T child (T.terminal l) then spin l - field (T.terminal l) else 0) x := by
    by_cases hl : onAncestry T child (T.terminal l)
    · let y := x + offset (T.terminal l)
      have hy := (hasDerivAt_id x).add_const (offset (T.terminal l))
      have hlog := (((Paper.hasDerivAt_log_cosh y).comp x hy).const_add (Real.log 2))
      have hfield : field (T.terminal l) = Real.tanh y := by
        simp only [field,B,T.ends,clock.2.2.2.2.2.2.1]
        rw [show cdf D (1 : Level) = 1 from Paper.parisiCDF_eq_one_of_one_le _ le_rfl,one_mul]
        exact Paper.parisiGradient_terminal _ _ _
      rw [ite_eq_left hl,hfield]
      convert (hy.const_mul (spin l)).sub hlog using 1
      · funext z
        rw [ite_eq_left hl]
        rfl
      · simp [y]
    · simpa only [ite_eq_right hl] using hasDerivAt_const x (0 : ℝ)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hedge i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hlabel l))
  rw [taggedChildScore_telescopes T child hc field rank spin] at h
  convert h using 1
  · funext y
    rfl
  · simp only [taggedChildCenteredScore,taggedChildRecordScore,taggedChildFieldRead_vertex,
      field, mul_assoc]
    rfl

end SKUpper.Route
