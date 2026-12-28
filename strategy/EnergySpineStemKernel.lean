module
public import SitesDetached

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape SKSharp.Heat.Sites SKSharp.Path
open scoped Classical InnerProductSpace MatrixOrder
namespace SKSharp.Heat.Spine
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

abbrev readSideName (D : Trial) (S : Spine X) (v : SideOutcome D.N S) (x : X) : Configuration D.N :=
  readName (.fork S.sideShape) v x

private theorem readSideName_left (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (v : SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf L).1)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    readSideName D (.fork a L S R) v x = forestReadName (Configuration D.N) (forestShapeOf L).1 x v.1 := by
  have hL : (forestShapeLabels (forestShapeOf L).1).count x ≤ 1 := by
    simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add] at hc
    omega
  obtain ⟨σ,hσ⟩ := occursForest_exists x (forestShapeOf L).1 v.1 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inl hσ)).trans
    (readName_of_occurs (.fork (forestShapeOf L).1) v.1 x hL hσ).symm

private theorem readSideName_right (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (v : SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    readSideName D (.fork a L S R) v x = forestReadName (Configuration D.N) (forestShapeOf R).1 x v.2.1 := by
  have hR : (forestShapeLabels (forestShapeOf R).1).count x ≤ 1 := by
    simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add] at hc
    omega
  obtain ⟨σ,hσ⟩ := occursForest_exists x (forestShapeOf R).1 v.2.1 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inr (.inl hσ))).trans
    (readName_of_occurs (.fork (forestShapeOf R).1) v.2.1 x hR hσ).symm

private theorem readSideName_next (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (v : SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels S.sideShape)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    readSideName D (.fork a L S R) v x = readSideName D S v.2.2 x := by
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    simp only [sideShape,forestShapeLabels,shapeLabels,Multiset.count_add] at hc
    omega
  obtain ⟨σ,hσ⟩ := occursForest_exists x S.sideShape v.2.2 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inr (.inr hσ))).trans
    (readName_of_occurs (.fork S.sideShape) v.2.2 x hS hσ).symm

abbrev stemLeaf (e : X) : CompactForest X := .cons (.twig e) .nil

private theorem sideFork_integral_mul (D : Trial) (a : Level) (L R : CompactForest X) (S : Spine X)
    (ω : Sample D) (F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → ℝ)
    (G : ForestOutcome (Configuration D.N) (forestShapeOf R).1 → ℝ) (H : SideOutcome D.N S → ℝ) :
    (∫ v : SideOutcome D.N (.fork a L S R), F v.1*(G v.2.1*H v.2.2) ∂(Spine.fork a L S R).trialSideKernel D ω) =
      (∫ l, F l ∂trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2 ω)*
        ((∫ r, G r ∂trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2 ω)*
          (∫ s, H s ∂S.trialSideKernel D ω)) := by
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf L).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf R).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) S.sideShape
  let _ := trialPathForest_markov D a (forestShapeOf L).1 (forestShapeOf L).2
  let _ := trialPathForest_markov D a (forestShapeOf R).1 (forestShapeOf R).2
  let _ := S.trialSideKernel_markov D
  let KL := trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2
  let KR := trialPathForest D a (forestShapeOf R).1 (forestShapeOf R).2
  let KS := S.trialSideKernel D
  let J : ForestOutcome (Configuration D.N) (forestShapeOf R).1 × SideOutcome D.N S → ℝ :=
    fun v => G v.1*H v.2
  change (∫ v : ForestOutcome (Configuration D.N) (forestShapeOf L).1 ×
    (ForestOutcome (Configuration D.N) (forestShapeOf R).1 × SideOutcome D.N S),
    F v.1*J v.2 ∂(KL ×ₖ (KR ×ₖ KS)) ω) = _
  rw [Kernel.prod_apply]
  refine (integral_prod_mul F J).trans ?_
  rw [Kernel.prod_apply]
  exact congrArg (fun r => (∫ l, F l ∂KL ω)*r) (integral_prod_mul G H)

private theorem sideFrame_left_read (D : Trial) (t : Level) (R : CompactForest X)
    (v : SideOutcome D.N (sideFrame t R)) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : (forestShapeLabels (sideFrame t R).sideShape).count x ≤ 1) :
    readSideName D (sideFrame t R) v x = forestReadName (Configuration D.N) (forestShapeOf R).1 x v.1 :=
  readSideName_left D t R .nil .hole v x hx hc

private theorem sideFrame_left_integral (D : Trial) (t : Level) (R : CompactForest X) (ω : Sample D)
    (F : ForestOutcome (Configuration D.N) (forestShapeOf R).1 → ℝ) :
    (∫ v : SideOutcome D.N (sideFrame t R), F v.1 ∂(sideFrame t R).trialSideKernel D ω) =
      ∫ l, F l ∂trialPathForest D t (forestShapeOf R).1 (forestShapeOf R).2 ω := by
  let _ := trialPathForest_markov D t (forestShapeOf (.nil : CompactForest X)).1 (forestShapeOf (.nil : CompactForest X)).2
  let _ := (Spine.hole : Spine X).trialSideKernel_markov D
  simpa only [mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
    sideFork_integral_mul D t R .nil .hole ω F (fun _ => 1) (fun _ => 1)

private theorem stemRight_integral (D : Trial) (z : Level) (e : X) (ω : Sample D)
    (G : ForestOutcome (Configuration D.N) (forestShapeOf (stemLeaf e)).1 → ℝ) :
    (∫ v : SideOutcome D.N ((Spine.hole : Spine X).lb e z), G v.2.1 ∂((Spine.hole : Spine X).lb e z).trialSideKernel D ω) =
      ∫ r, G r ∂trialPathForest D z (forestShapeOf (stemLeaf e)).1 (forestShapeOf (stemLeaf e)).2 ω := by
  let _ := trialPathForest_markov D z (forestShapeOf (.nil : CompactForest X)).1 (forestShapeOf (.nil : CompactForest X)).2
  let _ := (Spine.hole : Spine X).trialSideKernel_markov D
  simpa only [lb,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using
    sideFork_integral_mul D z .nil (stemLeaf e) .hole ω (fun _ => 1) G (fun _ => 1)

theorem stem_before_side_factor (D : Trial) (t z : Level) (R : CompactForest X) (e x y : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1) (hy : y ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : ∀ v, (forestShapeLabels ((sideFrame t R).lb e z).sideShape).count v ≤ 1)
    (ω : Sample D) (F : PairSpin D → ℝ) (G : Configuration D.N → ℝ) :
    let S := (sideFrame t R).lb e z
    let P := (forestShapeOf R).1
    let E := (forestShapeOf (stemLeaf e)).1
    (∫ v, F (readSideName D S v x,readSideName D S v y)*G (readSideName D S v e) ∂S.trialSideKernel D ω) =
      (∫ l, F (forestReadName (Configuration D.N) P x l,forestReadName (Configuration D.N) P y l)
        ∂trialPathForest D t P (forestShapeOf R).2 ω)*
      (∫ r, G (forestReadName (Configuration D.N) E e r)
        ∂trialPathForest D z E (forestShapeOf (stemLeaf e)).2 ω) := by
  let S := sideFrame t R
  let T := stemLeaf e
  let S' := Spine.fork z .nil S T
  let P := (forestShapeOf R).1
  let E := (forestShapeOf T).1
  let F' : ForestOutcome (Configuration D.N) P → ℝ := fun l =>
    F (forestReadName (Configuration D.N) P x l,forestReadName (Configuration D.N) P y l)
  let G' : ForestOutcome (Configuration D.N) E → ℝ := fun r => G (forestReadName (Configuration D.N) E e r)
  have he : e ∈ forestShapeLabels E := by simp [E,T,CompactTree.twig,forestShapeOf,shapeOf,forestShapeLabels,shapeLabels]
  have hS : forestShapeLabels S.sideShape = forestShapeLabels P := by simp [S,sideShape,P,forestShapeLabels,shapeLabels,forestShapeOf]
  have hcount (v : X) : (forestShapeLabels S.sideShape).count v ≤ 1 := by
    have h := hc v
    change (forestShapeLabels (forestShapeOf (.nil : CompactForest X)).1 +
      (forestShapeLabels E+forestShapeLabels S.sideShape)).count v ≤ 1 at h
    simp only [Multiset.count_add] at h
    omega
  have hv (v : SideOutcome D.N S') :
      F (readSideName D S' v x,readSideName D S' v y)*G (readSideName D S' v e) = 1*(G' v.2.1*F' v.2.2.1) := by
    rw [readSideName_next D z .nil T S v x (hS.symm ▸ hx) (hc x),
      readSideName_next D z .nil T S v y (hS.symm ▸ hy) (hc y),readSideName_right D z .nil T S v e he (hc e),
      sideFrame_left_read D t R v.2.2 x hx (hcount x),sideFrame_left_read D t R v.2.2 y hy (hcount y)]
    simp only [F',G',P,E,one_mul,mul_comm]
  change (∫ v, F (readSideName D S' v x,readSideName D S' v y)*G (readSideName D S' v e) ∂S'.trialSideKernel D ω) = _
  rw [integral_congr_ae (.of_forall hv)]
  let _ := trialPathForest_markov D z (forestShapeOf (.nil : CompactForest X)).1 (forestShapeOf (.nil : CompactForest X)).2
  have hF := sideFork_integral_mul D z .nil T S ω (fun _ => 1) G' (fun v => F' v.1)
  change _ = (∫ l, F' l ∂trialPathForest D t P (forestShapeOf R).2 ω)*
    (∫ r, G' r ∂trialPathForest D z E (forestShapeOf T).2 ω)
  exact hF.trans (by
    rw [integral_const,probReal_univ,smul_eq_mul,one_mul,one_mul,
      sideFrame_left_integral D t R ω F']
    exact mul_comm _ _)

theorem stem_after_side_factor (D : Trial) (t z : Level) (R : CompactForest X) (e x y : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1) (hy : y ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : ∀ v, (forestShapeLabels ((sideFrame t R).onEdge e z).sideShape).count v ≤ 1)
    (ω : Sample D) (F : PairSpin D → ℝ) (G : Configuration D.N → ℝ) :
    let S := (sideFrame t R).onEdge e z
    let P := (forestShapeOf R).1
    let E := (forestShapeOf (stemLeaf e)).1
    (∫ v, F (readSideName D S v x,readSideName D S v y)*G (readSideName D S v e) ∂S.trialSideKernel D ω) =
      (∫ l, F (forestReadName (Configuration D.N) P x l,forestReadName (Configuration D.N) P y l)
        ∂trialPathForest D t P (forestShapeOf R).2 ω)*
      (∫ r, G (forestReadName (Configuration D.N) E e r)
        ∂trialPathForest D z E (forestShapeOf (stemLeaf e)).2 ω) := by
  let T := stemLeaf e
  let S := Spine.fork z .nil .hole T
  let S' := Spine.fork t R S .nil
  let P := (forestShapeOf R).1
  let E := (forestShapeOf T).1
  let F' : ForestOutcome (Configuration D.N) P → ℝ := fun l =>
    F (forestReadName (Configuration D.N) P x l,forestReadName (Configuration D.N) P y l)
  let G' : ForestOutcome (Configuration D.N) E → ℝ := fun r => G (forestReadName (Configuration D.N) E e r)
  have he : e ∈ forestShapeLabels E := by simp [E,T,CompactTree.twig,forestShapeOf,shapeOf,forestShapeLabels,shapeLabels]
  have hS : forestShapeLabels S.sideShape = forestShapeLabels E := by
    simp [S,sideShape,E,T,forestShapeLabels,shapeLabels,forestShapeOf]
  have hcount (v : X) : (forestShapeLabels S.sideShape).count v ≤ 1 := by
    have h := hc v
    change (forestShapeLabels P+(forestShapeLabels (forestShapeOf (.nil : CompactForest X)).1+
      forestShapeLabels S.sideShape)).count v ≤ 1 at h
    simp only [Multiset.count_add] at h
    omega
  have hv (v : SideOutcome D.N S') :
      F (readSideName D S' v x,readSideName D S' v y)*G (readSideName D S' v e) = F' v.1*(1*G' v.2.2.2.1) := by
    rw [readSideName_left D t R .nil S v x hx (hc x),readSideName_left D t R .nil S v y hy (hc y),
      readSideName_next D t R .nil S v e (hS.symm ▸ he) (hc e),
      readSideName_right D z .nil T .hole v.2.2 e he (hcount e)]
    simp only [F',G',P,E,one_mul]
  change (∫ v, F (readSideName D S' v x,readSideName D S' v y)*G (readSideName D S' v e) ∂S'.trialSideKernel D ω) = _
  rw [integral_congr_ae (.of_forall hv)]
  let _ := trialPathForest_markov D t (forestShapeOf (.nil : CompactForest X)).1 (forestShapeOf (.nil : CompactForest X)).2
  have hF := sideFork_integral_mul D t R .nil S ω F' (fun _ => 1) (fun v => G' v.2.1)
  change _ = (∫ l, F' l ∂trialPathForest D t P (forestShapeOf R).2 ω)*
    (∫ r, G' r ∂trialPathForest D z E (forestShapeOf T).2 ω)
  exact hF.trans (by
    rw [integral_const,probReal_univ,smul_eq_mul,one_mul,one_mul]
    exact congrArg (fun v => (∫ l, F' l ∂trialPathForest D t P (forestShapeOf R).2 ω)*v)
      (stemRight_integral D z e ω G'))

end
end SKSharp.Heat.Spine
