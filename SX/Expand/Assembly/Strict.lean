module
public import SX.Expand.Assembly.StrictLinear
public import SX.Expand.Statements.Strict

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

theorem expStrictSum : expStrictSumStatement := by
  intro r
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change r 0 + (r 1 + (r 2 + (r 3 + (r 4 + (r 5 + (r 6 + (r 7 + 0))))))) = _
  ring

theorem expStrictBase : expStrictBaseStatement := by
  intro D m hm hN ht hc j x chart G
  exact congrArg (fun z => z * jointExpect D ht.1 (jointTree x) G)
    (comb_scalar_base D hm hN ht hc (none,false) (none,true) (by simp)
      (jointTree x) chart.ordered chart.names chart.separate chart.level)

theorem expStrictRaw_of_sum (sum8 : expStrictSumStatement) : expStrictRawStatement := by
  intro D m hm hN ht hc hν j k pool hk hpool x chart F G G' hcast hi Q a b T R X E
  obtain ⟨he,hprice⟩ := comb_physical_expansion D hm hN ht hc hν a b F G G' hcast hi T
    chart.ordered chart.names chart.supported chart.live chart.interior.1 chart.interior.2 pool hk hpool
  refine ⟨?_,hprice⟩
  rw [sum8 R]
  exact he

theorem expStrictExpansion_of_parts (norm : PhysicalNormalizationStatement)
    (charts : expStrictChartStatement) (base : expStrictBaseStatement)
    (off : expStrictOffStatement) (tie : expStrictTieStatement) (raw : expStrictRawStatement) :
    StrictExpansionStatement := by
  intro D m hm hN ht hc mass j k pool hk hpool x hx F G G' hcast hi hG Q a b T R Y X E
  obtain ⟨_,_,hν,_,_,_,hα,_,_⟩ := norm D m hm hN ht hc mass
  have chart := charts D j x hx
  refine ⟨chart.ordered,chart.live,chart.names,chart.supported,base D m hm hN ht hc j x chart G',
    ?_,tie D m hm hN ht hc mass hν hα j x hx chart pool (by omega) G' hG,
    raw D m hm hN ht hc hν j k pool hk hpool x chart F G G' hcast hi⟩
  intro hone
  change combLinear D ht.1 Q a b G' T x.2 pool = 0
  rw [show G' = fun _ => 1 from funext hone]
  exact (off D m hm hN ht hc hν j x chart pool G' 0).1

theorem expStrictSignedAlgebra_of_sum (sum8 : expStrictSumStatement) :
    expStrictSignedAlgebraStatement := by
  intro r X E he high
  rw [sum8 r] at he
  unfold high
  constructor
  · intro Γ h₀ h₁ h₂
    rw [h₀,h₁,h₂] at he
    linear_combination he
  · intro κ rN k δ h₀ h₂ hd
    rw [h₀,h₂] at he
    constructor
    · linear_combination he
    · linear_combination he + k * X * hd

theorem expStrictSignedRows_of_parts (norm : NormalizeStatement) (charts : expStrictChartStatement)
    (affine : expStrictAffineStatement) (current : expStrictCurrentStatement)
    (off : expStrictOffStatement) (strict : StrictExpansionStatement)
    (algebra : expStrictSignedAlgebraStatement) : expStrictSignedRowsStatement := by
  intro D m hm hN ht hc mass j k pool hk hpool x hx F₀ F G G' hcast hi hG
    Q a b T g Y X C G₀ G₀' K K' R₀ R E₀ E price high
  have chart := charts D j x hx
  have hν := (norm.1 D m hm hN ht hc mass).2.2.1
  have hb := current D m hm hN ht hc hν j x chart
  let B (z : Name (JointName j) → Configuration D.N) :=
    overlap D.N (z (.inl a)) (z (.inl b))
  have ha := affine D ht.1 _ T B (fun z => G' (old z)) g Y hb
  have hu : jointExpect D ht.1 T G₀' = 1 := ha.1
  have hcur : jointExpect D ht.1 T (timesOverlap G₀' a b) = g := by
    have hf : timesOverlap G₀' a b = fun z => overlap D.N (z a) (z b) := by
      funext z
      exact one_mul _
    rw [hf]
    exact hb
  have hY : jointExpect D ht.1 T K' = 0 := ha.2.1.trans (sub_self Y)
  have hX : jointExpect D ht.1 T (timesOverlap K' a b) = C := ha.2.2.1
  have full := strict D m hm hN ht hc mass j k pool hk hpool x hx
  obtain ⟨_,_,_,_,hm₀,hm₁,hm₂,hmrow,hmp⟩ := full F₀ G₀ G₀' (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hmLin : R₀ 1 = 0 := hm₁ (fun _ => rfl)
  have hmBase : R₀ 0 = imageGamma D (varianceMap D x.2) :=
    hm₀.trans (by rw [hu,mul_one])
  have hmTie : R₀ 2 = 0 := hm₂.trans (by rw [hcur,hu,mul_one,sub_self,mul_zero])
  have hmEq := (algebra R₀ g E₀ (hcur.symm.trans hmrow)).1 _ hmBase hmLin hmTie
  have hkc : Casts D hN K K' := fun z => congrArg (· - Y) (hcast z)
  have hki : Invariant K := fun π z => congrArg (· - Y) (hi π z)
  have hkg : IgnoresMovingPair (D := D) K' a b := fun z z' he =>
    congrArg (· - Y) (hG z z' he)
  obtain ⟨_,_,_,_,hc₀,_,hc₂,hcrow,hcp⟩ := full F K K' hkc hki hkg
  have hcBase : R 0 = 0 := hc₀.trans (by rw [hY,mul_zero])
  have hcOff : R 1 = jointTerms D ht.1 Q pool k x G' 1 :=
    (off D m hm hN ht hc hν j x chart pool G' Y).2
  have hcTie : R 2 = blend D * imageMultiplier D (varianceMap D x.2) * C :=
    hc₂.trans (by rw [hX,hY,mul_zero,sub_zero])
  have hcEq := (algebra R C E (hX.symm.trans hcrow)).2 (blend D) (responseFactor D)
    (imageMultiplier D (varianceMap D x.2)) _ hcBase hcTie (norm.2 D ht.1).2.1
  exact ⟨hmLin,hmTie,hmEq,hmp,hY,hX,hcBase,hcOff,hcTie,hcEq.1,hcEq.2,hcp⟩

theorem expStrictResult_of_parts (norm : NormalizeStatement)
    (names : ExpPhysLabelsStatement) (pairMean : ExpPhysPairStatement)
    (forks : ExpChartForksStatement) (retime : ExpRetimeChartStatement)
    (shape : expStrictShapeStatement) (window : expStrictWindowStatement)
    (affine : expStrictAffineStatement) (swap : expStrictSwapStatement)
    (liftRun : expStrictOffLiftStatement) : expStrictResultStatement := by
  have charts := expStrictChart_of_parts shape names forks
  have frame := expStrictFrame_of_parts window retime
  have current := expStrictCurrent_of_pair pairMean
  have off := expStrictOff_of_parts (expStrictCharge_of_parts affine pairMean) liftRun
  have tie := expStrictTie_of_parts (expStrictTieSplit_of_frame frame)
    (expStrictTieRead_of_parts swap affine current)
  have strict := expStrictExpansion_of_parts norm.1 charts expStrictBase off tie
    (expStrictRaw_of_sum expStrictSum)
  exact ⟨strict, expStrictSignedRows_of_parts norm charts affine current off strict
    (expStrictSignedAlgebra_of_sum expStrictSum)⟩

end
end SKSharp
