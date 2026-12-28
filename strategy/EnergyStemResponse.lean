module
public import EnergySpineStemKernel
public import EnergyStemMean

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Path SKSharp.Energy SKSharp.Thermal
open scoped Classical InnerProductSpace MatrixOrder
namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

variable {X : Type}

private theorem stemLeaf_raw_marginal (D : Trial) (hρ : 0 < D.ρ) (z : Level) (e : X) :
    let E := forestShapeOf (stemLeaf e)
    ∀ᵐ ω ∂Path.law D, (trialPathForest D z E.1 E.2 ω).map
      (forestReadName (Configuration D.N) E.1 e) = Path.draw D z ω := by
  let E := forestShapeOf (stemLeaf e)
  have hE : forestClockOrdered z E.1 E.2 := ⟨trivial,trivial⟩
  exact trialPathForest_readName_marginal D hρ z E.1 E.2 hE e (by
    simp [E,CompactTree.twig,forestShapeOf,shapeOf,forestShapeLabels,shapeLabels])

private theorem stem_pair_projection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q : Level) (x y : X) (hxy : x ≠ y) (w : ℝ) (j : ℕ) :
    let t := min p q
    let R := forestShapeOf (sideForest x y p q)
    (fun ω => ∫ l, localPower D q w j
      (forestReadName (Configuration D.N) R.1 x l,forestReadName (Configuration D.N) R.1 y l)
      ∂trialPathForest D t R.1 R.2 ω) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D q w j|Path.past D t] := by
  let F : PairSpin D → ℝ := localPower D q w j
  change trialNamedForestRead D (min p q) (sideForest x y p q) {x,y} (namedPairTest D x y F) =ᵐ[Path.law D] _
  have he : pathPairRead D q F = Path.sidePair D q w j := funext (pathPairRead_power D q w j)
  by_cases hpq : p < q
  · rw [sideForest,ite_eq_left hpq,min_eq_left hpq.le]
    have hh := trialNamedForest_pair_projection D hN hρ hpq.le x y hxy F
    rwa [he] at hh
  · have hqp := le_of_not_gt hpq
    rw [sideForest,ite_eq_right hpq,min_eq_right hqp]
    have hh := trialNamedForest_pair_projection_direct D hN hρ q x y hxy F
    rwa [he] at hh

private theorem stem_response_of_factor (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q z : Level) (w g : ℝ) (j : ℕ) (r m d c e x y : X) (hxy : x ≠ y)
    (S : Spine X) (A : CompactForest X) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (hClock : (S.plug (.fork p A)).forward 0) (hNodup : (S.plug (.fork p A)).labels.Nodup)
    (hSide : ∀ v ∈ ({e,x,y} : Finset X), v ∈ forestShapeLabels S.sideShape)
    (hTrim : A.trimKeep (fun v => v ∈ ({r,m,d,c} : Finset X)) = activeForest r m d c U)
    (hActive : ∀ v ∈ ({r,m,d,c} : Finset X), (forestShapeLabels (forestShapeOf A).1).count v = 1)
    (hFactor : ∀ (ω : Sample D) (F : PairSpin D → ℝ) (G : Configuration D.N → ℝ),
      let R := forestShapeOf (sideForest x y p q)
      let E := forestShapeOf (stemLeaf e)
      (∫ v, F (readSideName D S v x,readSideName D S v y)*G (readSideName D S v e) ∂S.trialSideKernel D ω) =
        (∫ l, F (forestReadName (Configuration D.N) R.1 x l,forestReadName (Configuration D.N) R.1 y l)
          ∂trialPathForest D (min p q) R.1 R.2 ω)*
        (∫ a, G (forestReadName (Configuration D.N) E.1 e a)
          ∂trialPathForest D z E.1 E.2 ω)) :
    (S.plug (.fork p A)).namedEval (trialCompleted D hρ) D.profile.val D.s
      (exteriorPayoff D q w g j r m d c e x y) = stemMean D z (min p q) q p U w j := by
  let B : Finset X := {e,x,y}
  let C : Finset X := {r,m,d,c}
  let H : PairSpin D → ℝ := localPower D q w j
  let test (v : Assignment (Configuration D.N) B) (a : Assignment (Configuration D.N) C) : ℝ :=
    H (v ⟨x,by simp [B]⟩,v ⟨y,by simp [B]⟩) *
      activeNamedTest D r m d c (selectedExteriorOverlap D (v ⟨e,by simp [B]⟩) g) a
  have hMem (v : X) (hv : v ∈ C) : v ∈ forestShapeLabels (forestShapeOf A).1 :=
    Multiset.count_pos.mp (by rw [hActive v hv]; exact Nat.zero_lt_one)
  have hNamed := S.trialFork_namedEval_separate D hρ p A B C test hClock hNodup hSide hMem
  change (S.plug (.fork p A)).namedEval (trialCompleted D hρ) D.profile.val D.s
    (fun σ => test (fun v : B => σ v) (fun a : C => σ a)) = _
  rw [hNamed]
  let G (ω : Sample D) (σ : Configuration D.N) :=
    trialNamedForestRead D p A C (activeNamedTest D r m d c (selectedExteriorOverlap D σ g)) ω
  have hInner (ω : Sample D) (v : SideOutcome D.N S) :
      (∫ a, test (readNames B (.fork S.sideShape) v) (readNames C (.fork (forestShapeOf A).1) a)
        ∂trialPathForest D p (forestShapeOf A).1 (forestShapeOf A).2 ω) =
      H (readSideName D S v x,readSideName D S v y)*G ω (readSideName D S v e) := by
    change (∫ a, H (readSideName D S v x,readSideName D S v y)*
      activeNamedTest D r m d c (selectedExteriorOverlap D (readSideName D S v e) g)
        (readNames C (.fork (forestShapeOf A).1) a) ∂trialPathForest D p (forestShapeOf A).1 (forestShapeOf A).2 ω) = _
    exact integral_const_mul _ _
  simp_rw [hInner]
  simp_rw [hFactor]
  let E := forestShapeOf (stemLeaf e)
  let K := trialPathForest D z E.1 E.2
  let Ext := forestReadName (Configuration D.N) E.1 e
  let W : ForestOutcome (Configuration D.N) E.1 → ℝ := fun _ => 1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) E.1
  let _ : IsMarkovKernel K := trialPathForest_markov D z E.1 E.2
  have hA : A.forward p := ((clockOrdered_plug _ _ _).mp hClock).2.2.2
  have hRead : ∀ᵐ ω ∂Path.law D, ∀ σ, G ω σ =
      (∫ v, selectedExteriorOverlap D σ g v ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))) :=
    ae_all_iff.mpr fun σ => trialActiveRead_trim D hρ p r m d c U A hA hTrim hActive (selectedExteriorOverlap D σ g)
  have hCorr := detachedNamedCorrection_eq D hN hρ z p U hU K Ext W (stemLeaf_raw_marginal D hρ z e) g
  have hPair := stem_pair_projection D hN hρ p q x y hxy w j
  let R := forestShapeOf (sideForest x y p q)
  let A₀ (ω : Sample D) := ∫ l,
    H (forestReadName (Configuration D.N) R.1 x l,forestReadName (Configuration D.N) R.1 y l)
      ∂trialPathForest D (min p q) R.1 R.2 ω
  let B₀ (ω : Sample D) := ∫ a, G ω (Ext a) ∂K ω
  let _ := forestOutcomeSingleton (S:=Configuration D.N) R.1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf A).1
  let _ := trialPathForest_markov D p (forestShapeOf A).1 (forestShapeOf A).2
  have hA₀ : Measurable A₀ := (measurable_of_finite _).stronglyMeasurable.integral_kernel.measurable
  have hB₀ : Measurable B₀ := joined_measurable K
    (trialPathForest D p (forestShapeOf A).1 (forestShapeOf A).2)
    (fun a v => activeNamedTest D r m d c (selectedExteriorOverlap D (Ext a) g)
      (readNames C (.fork (forestShapeOf A).1) v))
  have hRaw : Measurable (fun ω : Sample D => A₀ ω*B₀ ω) := hA₀.mul hB₀
  unfold stemMean
  change (∫ ω : Sample D, A₀ ω*B₀ ω ∂physicalLaw D) = _
  refine (Thermal.integralCompletion (physicalLaw D) hRaw).symm.trans ?_
  change (∫ ω : Path.Point D, A₀ ω*B₀ ω ∂Path.law D) = _
  apply integral_congr_ae
  filter_upwards [hPair,hRead,hCorr] with ω hP hAct hC
  change A₀ ω = _ at hP
  rw [hP]
  congr 1
  have : IsProbabilityMeasure (K ω) := IsMarkovKernel.isProbabilityMeasure _
  have hOne : (∫ v, W v ∂K ω) = 1 := by simp [W]
  change detachedNamedCorrection D p U K Ext W g ω = (∫ v, W v ∂K ω)*_ at hC
  rw [hOne,one_mul] at hC
  rw [← hC]
  unfold detachedNamedCorrection B₀
  rw [hOne,one_mul]
  exact integral_congr_ae (.of_forall (fun a => hAct (Ext a)))

private theorem sideForest_shape_labels (p q : Level) (x y : X) :
    forestShapeLabels (forestShapeOf (sideForest x y p q)).1 = ({x,y} : Multiset X) := by
  unfold sideForest
  split_ifs <;> simp [two,CompactTree.twig,forestShapeOf,shapeOf,forestShapeLabels,shapeLabels]

private theorem stem_frame_nameCount (p : Level) (A : CompactForest X) (S : Spine X)
    (h : (S.plug (.fork p A)).labels.Nodup) (v : X) : (forestShapeLabels S.sideShape).count v ≤ 1 := by
  have hv := Multiset.nodup_iff_count_le_one.mp h v
  rw [Spine.plug_labels,Multiset.count_add,← Spine.sideShape_labels] at hv
  omega

theorem exterior_lb_eq_stem (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q z : Level) (w g : ℝ) (j : ℕ) (r m d c e x y : X) (hxy : x ≠ y)
    (A : CompactForest X) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (hClock : (((frame x y p q).lb e z).plug (.fork p A)).forward 0)
    (hNodup : (((frame x y p q).lb e z).plug (.fork p A)).labels.Nodup)
    (hTrim : A.trimKeep (fun v => v ∈ ({r,m,d,c} : Finset X)) = activeForest r m d c U)
    (hActive : ∀ v ∈ ({r,m,d,c} : Finset X), (forestShapeLabels (forestShapeOf A).1).count v = 1) :
    (((frame x y p q).lb e z).plug (.fork p A)).namedEval (trialCompleted D hρ) D.profile.val D.s
      (exteriorPayoff D q w g j r m d c e x y) = stemMean D z (min p q) q p U w j := by
  let R := sideForest x y p q
  let S := (frame x y p q).lb e z
  have hR := sideForest_shape_labels p q x y
  have hx : x ∈ forestShapeLabels (forestShapeOf R).1 := by rw [hR]; simp
  have hy : y ∈ forestShapeLabels (forestShapeOf R).1 := by rw [hR]; simp
  have hSide (v : X) (hv : v ∈ ({e,x,y} : Finset X)) : v ∈ forestShapeLabels S.sideShape := by
    have hh : forestShapeLabels S.sideShape = ({e} : Multiset X)+({x,y} : Multiset X) := by
      change ((0:Multiset X) + (({e} : Multiset X)+(forestShapeLabels (forestShapeOf R).1+0))) = _
      rw [hR,zero_add,add_zero]
    rw [hh]
    simpa [or_comm,or_left_comm,or_assoc] using hv
  exact stem_response_of_factor D hN hρ p q z w g j r m d c e x y hxy S A U hU hClock hNodup
    hSide hTrim hActive (stem_before_side_factor D (min p q) z R e x y hx hy (stem_frame_nameCount p A S hNodup))

theorem exterior_onEdge_eq_stem (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q z : Level) (w g : ℝ) (j : ℕ) (r m d c e x y : X) (hxy : x ≠ y)
    (A : CompactForest X) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (hClock : (((frame x y p q).onEdge e z).plug (.fork p A)).forward 0)
    (hNodup : (((frame x y p q).onEdge e z).plug (.fork p A)).labels.Nodup)
    (hTrim : A.trimKeep (fun v => v ∈ ({r,m,d,c} : Finset X)) = activeForest r m d c U)
    (hActive : ∀ v ∈ ({r,m,d,c} : Finset X), (forestShapeLabels (forestShapeOf A).1).count v = 1) :
    (((frame x y p q).onEdge e z).plug (.fork p A)).namedEval (trialCompleted D hρ) D.profile.val D.s
      (exteriorPayoff D q w g j r m d c e x y) = stemMean D z (min p q) q p U w j := by
  let R := sideForest x y p q
  let S := (frame x y p q).onEdge e z
  have hR := sideForest_shape_labels p q x y
  have hx : x ∈ forestShapeLabels (forestShapeOf R).1 := by rw [hR]; simp
  have hy : y ∈ forestShapeLabels (forestShapeOf R).1 := by rw [hR]; simp
  have hSide (v : X) (hv : v ∈ ({e,x,y} : Finset X)) : v ∈ forestShapeLabels S.sideShape := by
    have hh : forestShapeLabels S.sideShape = ({x,y} : Multiset X)+({e} : Multiset X) := by
      change forestShapeLabels (forestShapeOf R).1+(0+((0:Multiset X)+(({e} : Multiset X)+0))) = _
      rw [hR,zero_add,zero_add,add_zero]
    rw [hh,add_comm]
    simpa [or_comm,or_left_comm,or_assoc] using hv
  exact stem_response_of_factor D hN hρ p q z w g j r m d c e x y hxy S A U hU hClock hNodup
    hSide hTrim hActive (stem_after_side_factor D (min p q) z R e x y hx hy (stem_frame_nameCount p A S hNodup))

end
end SKSharp.Heat.Sites
