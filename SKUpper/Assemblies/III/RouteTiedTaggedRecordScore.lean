module
public import SKUpper.Assemblies.III.RouteTiedTaggedEdgeScore
public import SKUpper.Assemblies.III.RouteTiedTaggedScoreTelescoping
import QuantitativeFollowup.ConcentratingSegment
import QuantitativeFollowup.FollowupCavityNativeSixStreamingBranchMass

public section
noncomputable section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators Classical

namespace SKUpper.Route

@[expose] def scalarTreeRecordExponent {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ)
    (σ : Fin k → Bool) (x : ℝ) : ℝ :=
  (∑ i, if i ≠ 0 then scalarResponseEdgeExponent D (T.level (T.parent i)) (T.level i)
    (w i) (x + offset (T.parent i)) else 0) +
  ∑ l, (Paper.spinSign (σ l) * (x + offset (T.terminal l)) -
    (Real.log 2 + Real.log (Real.cosh (x + offset (T.terminal l)))))

@[expose] def scalarTreeRecordInputScore {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ)
    (σ : Fin k → Bool) (x : ℝ) : ℝ :=
  let R := responseScalarRow D
  let field := fun i => Paper.parisiCDF R.μ (T.level i) *
    scalarColumnGradient D (T.level i) (x + offset i)
  let ranks := fun i => ∫ q in Ioo (T.level (T.parent i)) (T.level i),
    scalarColumnGradient D q
      (edgeField R (T.level (T.parent i)) (fun _ => x + offset (T.parent i)) (w i) q 0)
    ∂parisiFreeMeasure R.μ R.s
  (∑ l, Paper.spinSign (σ l)) -
    (∑ i, ((outgoingCount T i : ℝ) - 1) * field i) -
    (∑ i, if i ≠ 0 then ranks i else 0) - field 0

private theorem imageCDF_eq_left_of_pos (D : Trial) (mass : VarianceClockMassTransport D)
    {q : Level} (hq : 0 < q) :
    (imageProfile D : Measure Level).real (Iio q) = Paper.parisiCDF (imageProfile D) q := by
  have hne : q ≠ zeroOverlap := hq.ne'
  have hatom : (imageProfile D : Measure Level).real {q} = 0 := by
    rw [nativeStreaming_free_atom_root_split (imageProfile D) D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ mass.2.1 q,
      ← mass.2.2.1, Measure.real_def, mass.2.2.2.2.2.1 q,
      ENNReal.toReal_zero, ite_eq_right hne, zero_add]
  rw [nativeStreaming_cdf_left_atom,hatom,add_zero]

theorem scalarTreeRecordDensity_hasDerivAt {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (w : Fin (v+1) → VectorBrownianSample 1) (offset : Fin (v+1) → ℝ)
    (σ : Fin k → Bool) (x : ℝ)
    (offsets : ∀ i, i ≠ 0 → offset i =
      edgeField (responseScalarRow D) (T.level (T.parent i)) (fun _ => offset (T.parent i))
        (w i) (T.level i) 0) :
    HasDerivAt (fun y => Real.exp (scalarTreeRecordExponent D T w offset σ y))
      (Real.exp (scalarTreeRecordExponent D T w offset σ x) *
        scalarTreeRecordInputScore D T w offset σ x) x := by
  let R := responseScalarRow D
  let field := fun i => Paper.parisiCDF R.μ (T.level i) *
    scalarColumnGradient D (T.level i) (x + offset i)
  let ranks := fun i => ∫ q in Ioo (T.level (T.parent i)) (T.level i),
    scalarColumnGradient D q
      (edgeField R (T.level (T.parent i)) (fun _ => x + offset (T.parent i)) (w i) q 0)
    ∂parisiFreeMeasure R.μ R.s
  let spin := fun l => Paper.spinSign (σ l)
  have hEdge (i : Fin (v+1)) :
      HasDerivAt (fun y => if i ≠ 0 then
        scalarResponseEdgeExponent D (T.level (T.parent i)) (T.level i) (w i) (y + offset (T.parent i))
        else 0) (if i ≠ 0 then field i - field (T.parent i) - ranks i else 0) x := by
    by_cases hi : i = 0
    · simp [hi, hasDerivAt_const]
    have earlier := (T.parentEarlier i hi).2
    have base := scalarResponseEdgeExponent_hasDerivAt D clock mass
      (T.level (T.parent i)) (T.level i) (w i) (x + offset (T.parent i))
    have d := base.comp x ((hasDerivAt_id x).add_const (offset (T.parent i)))
    have shift :
        edgeField R (T.level (T.parent i)) (fun _ => x + offset (T.parent i)) (w i)
          (T.level i) 0 = x + offset i := by
      rw [offsets i hi]
      simp only [edgeField]
      ring
    have score : scalarResponseEdgeInputScore D (T.level (T.parent i)) (T.level i)
        (w i) (x + offset (T.parent i)) = field i - field (T.parent i) - ranks i := by
      unfold scalarResponseEdgeInputScore
      rw [ite_eq_right earlier.ne]
      change (imageProfile D : Measure Level).real (Iio (T.level i)) *
          scalarColumnGradient D (T.level i)
            (edgeField R (T.level (T.parent i)) (fun _ => x + offset (T.parent i)) (w i) (T.level i) 0) -
        field (T.parent i) - ranks i = _
      rw [imageCDF_eq_left_of_pos D mass ((T.level (T.parent i)).property.1.trans_lt earlier), shift]
      rfl
    simpa only [ite_eq_left hi, Function.comp_def, id_eq, mul_one, score] using d
  have hTerm (l : Fin k) :
      HasDerivAt (fun y => spin l * (y + offset (T.terminal l)) -
        (Real.log 2 + Real.log (Real.cosh (y + offset (T.terminal l)))))
        (spin l - field (T.terminal l)) x := by
    let u := x + offset (T.terminal l)
    have d := (hasDerivAt_id x).add_const (offset (T.terminal l))
    have dh := (((Paper.hasDerivAt_log_cosh u).comp x d).const_add (Real.log 2))
    have massOne : Paper.parisiCDF R.μ (T.level (T.terminal l)) = 1 := by
      rw [T.ends]
      exact parisiCDF_one_of_one_le R.μ 1 le_rfl
    have hfield : field (T.terminal l) = Real.tanh u := by
      dsimp [field]
      rw [massOne,T.ends,one_mul]
      exact Paper.parisiGradient_terminal _ _ u
    rw [hfield]
    convert (d.const_mul (spin l)).sub dh using 1
    · rfl
    · simp
  have d :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hEdge i)).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hTerm l))
  have hsum := taggedTreeScore_telescopes T field ranks spin
  have eq :
      (∑ i, if i ≠ 0 then field i - field (T.parent i) - ranks i else 0) +
        (∑ l, (spin l - field (T.terminal l))) = scalarTreeRecordInputScore D T w offset σ x := by
    change _ = (∑ l, spin l) - (∑ i, ((outgoingCount T i : ℝ) - 1) * field i) -
      (∑ i, if i ≠ 0 then ranks i else 0) - field 0
    rw [eq_sub_iff_add_eq]
    exact hsum
  rw [eq] at d
  exact d.exp

end SKUpper.Route
