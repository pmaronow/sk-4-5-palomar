module
public import SX.Expand.Assembly.StrictBase
public import SX.Expand.Statements.StrictLinear

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

theorem expStrictCharge_of_parts (affine : expStrictAffineStatement)
    (pairMean : ExpPhysPairStatement) : expStrictChargeStatement := by
  intro D m hm hN ht hc hν j i G c U ho hl
  by_cases hs : U.shareLeaf (mark i false) (mark i true)
  · simp only [observedCharge,hs,ite_true,and_self]
  have hd : U.labels.Nodup := hl.symm ▸ (active {i}).nodup
  have he := pairMean D m hm hN ht hc hν _ U ho hd _ _ (mark_distinct i)
    (by rw [hl]; exact (active_mark _ _ _).mpr (Finset.mem_singleton_self _))
    (by rw [hl]; exact (active_mark _ _ _).mpr (Finset.mem_singleton_self _)) hs
  have ha := affine D ht.1 _ U (atPair i) (fun z => G (old z)) _ c he
  simp only [observedCharge,hs,ite_false]
  exact ha.2.2.2.2

theorem expStrictOff_of_parts (charge : expStrictChargeStatement)
    (liftRun : expStrictOffLiftStatement) : expStrictOffStatement := by
  intro D m hm hN ht hc hν j x chart pool G c Q L
  have h (i : ℕ) := liftRun D ht.1 m Q j x chart i G c (charge D m hm hN ht hc hν j i G c)
  constructor
  · have hz (A : Labels) :
        linearResponseOff D ht.1 Q (fun _ : JointName j → Configuration D.N => 1)
          (none,false) (none,true) (jointTree x) (combMark A) x.2 = 0 := (h _).1
    simp only [L,combLinear,poolAverage,hz,Finset.sum_const_zero,mul_zero]
  · exact congrArg (fun z => Q.alpha / 2 * z)
      (combPool_congr pool 1 (fun A _ => (h (combMark A)).2))

theorem expStrictTieSplit_of_frame (frame : expStrictFrameStatement) : expStrictTieSplitStatement := by
  intro D m hm hN ht hc mass j x hx chart G hG i Q a b
  obtain ⟨he,ho,hr,hl,hex,l,hq,hw⟩ := frame D hc j x hx chart
  have hab : a ≠ b := by simp [a,b]
  have hν : parisiFreeMeasure (imageProfile D) D.s {varianceMap D x.2} = 0 := by
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 _
  have hdiag := scalarLinearTie_eq_value_of_noAtom D hc ht.1 G a b hab hG i (imageProfile D)
    mass.2.1 l _ 1 hq hν (expStrictSpine D x) hex _ he ho hr hl hw
  rw [linearResponse_eq_scalarLinearFull D hm hN ht hc mass G a b hab i _ chart.ordered
        chart.before chart.names,
      linearResponseOff_eq_scalarLinearOff D hm hN ht hc mass G a b hab i _ chart.ordered
        chart.before chart.names,
      scalarLinearOff_eq_full_sub_tie,hdiag,sub_sub_cancel]

theorem expStrictTieRead_of_parts (swap : expStrictSwapStatement)
    (affine : expStrictAffineStatement) (current : expStrictCurrentStatement) :
    expStrictTieReadStatement := by
  intro D m hm hN ht hc hν j x chart G hG i Y X
  have hb := current D m hm hN ht hc hν j x chart
  let B (z : Name (JointName j) → Configuration D.N) :=
    overlap D.N (z (.inl (none,false))) (z (.inl (none,true)))
  have h := affine D ht.1 _ (jointTree x) B (fun z => G (old z)) _ 0 hb
  have hscale : 0 < scalarSpeed D := hc.2.2.1
  change scalarClockResponse D hc ht.1 G i
    ((expStrictSpine D x).pairChart (mark i false) (mark i true) (varianceMap D x.2)) * _ = _
  rw [swap D hc ht.1 j x chart G hG i]
  refine congrArg₂ (· * ·) h.2.2.2.1 ?_
  unfold siteScalarBeta imageMultiplier
  rw [Real.sq_sqrt hscale.le,HexagonPaper.scalarVarianceK_eq_GammaPrime _ hscale]

theorem expStrictTie_of_parts (splitTie : expStrictTieSplitStatement)
    (readTie : expStrictTieReadStatement) : expStrictTieStatement := by
  intro D m hm hN ht hc mass hν hα j x hx chart pool hpool G hG Q Y X
  let C := X - expectedSelfOverlap D x.2 * Y
  let K := imageMultiplier D (varianceMap D x.2)
  let f := fun A : Labels =>
    linearResponse D ht.1 Q G (pair (none,false) (none,true)) (jointTree x) (combMark A) -
    linearResponseOff D ht.1 Q G (none,false) (none,true) (jointTree x) (combMark A) x.2
  have hf : f = fun _ => C * (2 * K / scalarSpeed D) := funext fun A =>
    (splitTie D m hm hN ht hc mass j x hx chart G hG (combMark A)).trans
      (readTie D m hm hN ht hc hν j x chart G hG (combMark A))
  change Q.alpha / 2 * poolAverage pool 1 f = blend D * K * C
  rw [hf,poolAverage_const pool hpool,show Q.alpha = incidentVariance D from hα]
  unfold blend
  ring

end
end SKSharp
