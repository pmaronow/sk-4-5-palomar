module
public import UHeightComponents
public import UActualCurvatureRemoval

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal Classical Topology

namespace SKSharp
noncomputable section

def signedHeightTest (D : Trial) (I : Set Level) (H ξ : ℝ) : Set Level :=
  {p ∈ I \ curvatureSelection D I H |
    ∃ G, (SignedHeightComponent ξ (fun x : Level => imageMultiplier D x) I G ∨
      SignedHeightComponent ξ (fun x : Level => 2-imageMultiplier D x) I G) ∧ p ∈ G}

private theorem reflected_height_geometry {D : Trial} {I : Set Level} {v C : ℝ}
    (h : HeightBandGeometryOn D I v C) :
    SignedHeightGeometryOn (fun p : Level => 2-imageMultiplier D p)
      (fun p : Level => -rightCurvature D p) I v C := by
  have he : eVariationOn (fun p : Level => -rightCurvature D p) (closure I) =
      eVariationOn (rightCurvature D) (closure I) := by
    unfold eVariationOn
    congr 1
    funext P
    apply Finset.sum_congr rfl
    intro j _
    rw [edist_dist,edist_dist,dist_neg_neg]
  refine ⟨h.1,continuousOn_const.sub h.2.1,h.2.2.1,he ▸ h.2.2.2.1,?_,?_⟩
  · rw [he]
    exact h.2.2.2.2.1
  · intro x hx y hy hxy
    obtain ⟨hInt,hId⟩ := h.2.2.2.2.2 x hx y hy hxy
    refine ⟨hInt.neg,?_⟩
    simp only [intervalIntegral.integral_neg]
    linarith only [hId]

private theorem component_point {ξ : ℝ} {f : Level → ℝ} {I G : Set Level}
    (hG : SignedHeightComponent ξ f I G) {p : Level} (hp : p ∈ G) :
    ξ/8 < f p-1 := by
  obtain ⟨a,_,_,_,rfl⟩ := hG
  exact (connectedComponentIn_subset _ _ hp).2

private theorem height_component_slope {D : Trial} {I A : Set Level} {ξ C v : ℝ}
    (hBand : HeightBandGeometryOn D I v C)
    (hCurv : ScalarNearCurvatureOn D I C v)
    (hAI : A ⊆ I) (hA : IsIntervalPart A)
    (hsign : (∀ p ∈ A, ξ/8 < imageMultiplier D p-1) ∨
      (∀ p ∈ A, ξ/8 < -(imageMultiplier D p-1))) :
    ∀ x ∈ A, ∀ y ∈ A, x ≤ y →
      ξ/8*((y : ℝ)-x) ≤ |scalarDisplacement D y-scalarDisplacement D x| := by
  intro x hx y hy hxy
  rw [(hCurv.2.2.2.2.2.2 x (subset_closure (hAI hx)) y (subset_closure (hAI hy)) hxy).2]
  have hproj : ∀ p ∈ Icc (x:ℝ) (y:ℝ), projIcc 0 1 zero_le_one p ∈ A ∧
      ((projIcc 0 1 zero_le_one p : Level) : ℝ) = p := by
    intro p hp
    rw [projIcc_of_mem _ ⟨x.2.1.trans hp.1,hp.2.trans y.2.2⟩]
    exact ⟨hA x hx y hy ⟨Subtype.mk_le_mk.mpr hp.1,Subtype.mk_le_mk.mpr hp.2⟩,rfl⟩
  have hc : ContinuousOn (imageMultiplier D) (Icc (x:ℝ) (y:ℝ)) := by
    have h := hBand.2.1.comp continuous_projIcc.continuousOn
      (fun p hp => subset_closure (hAI (hproj p hp).1))
    exact h.congr (fun p hp => congrArg (imageMultiplier D) (hproj p hp).2.symm)
  have hxy' : (x:ℝ) ≤ (y:ℝ) := hxy
  have hInt : IntervalIntegrable (fun p => imageMultiplier D p-1) volume (x:ℝ) (y:ℝ) :=
    (hc.sub continuousOn_const).intervalIntegrable_of_Icc hxy'
  have hConst : ξ/8*((y:ℝ)-x) = ∫ _ in (x:ℝ)..(y:ℝ), ξ/8 := by
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [hConst]
  rcases hsign with hsign | hsign
  · refine (intervalIntegral.integral_mono_on hxy' intervalIntegrable_const hInt
      (fun p hp => ?_)).trans (le_abs_self _)
    have h := hsign _ (hproj p hp).1
    rw [(hproj p hp).2] at h
    exact h.le
  · have h : (∫ _ in (x:ℝ)..(y:ℝ), ξ/8) ≤
        ∫ p in (x:ℝ)..(y:ℝ), -(imageMultiplier D p-1) := by
      apply intervalIntegral.integral_mono_on hxy' intervalIntegrable_const hInt.neg
      intro p hp
      have h := hsign _ (hproj p hp).1
      rw [(hproj p hp).2] at h
      exact h.le
    rw [intervalIntegral.integral_neg] at h
    exact h.trans (neg_le_abs _)

theorem actualHeightGeometry {D : Trial} {I : Set Level} {H ξ v C : ℝ}
    (hH : 0 < H) (hξ : 0 < ξ) (hv : 0 < v) (hC : 0 < C)
    (hCurv : ScalarNearCurvatureOn D I C v)
    (hHeight : HeightBandGeometryOn D I v C) :
    ∃ parts : List (Set Level),
      listedParts parts = signedHeightTest D I H ξ ∧
      (∀ A ∈ parts, MeasurableSet A ∧ IsIntervalPart A ∧ A ⊆ I) ∧
      parts.Pairwise (fun A B => Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, x ≤ y) ∧
      (parts.length : ℝ) ≤ (25+40*C)*(1+v/H+v/Real.sqrt ξ) ∧
      (∀ A ∈ parts, ∀ x ∈ A, ∀ y ∈ A, x ≤ y →
        ξ/8*((y:ℝ)-x) ≤ |scalarDisplacement D y-scalarDisplacement D x|) ∧
      (∀ p ∈ I \ (curvatureSelection D I H ∪ signedHeightTest D I H ξ),
        |imageMultiplier D p-1| ≤ ξ/4) := by
  let f (x : Level) := imageMultiplier D x
  let g (x : Level) := 2-imageMultiplier D x
  obtain ⟨pos,hPos⟩ := signedHeightComponents ξ f (rightCurvature D) I v C hξ hv hC hHeight
  obtain ⟨neg,hNeg⟩ := signedHeightComponents ξ g (fun p => -rightCurvature D p)
    I v C hξ hv hC (reflected_height_geometry hHeight)
  obtain ⟨base,hBase,hBaseCount⟩ := (curvatureCutsVariationThresholdMesh_of_deps
    D I C v hC hv hCurv).2.2.2 H hH
  let components := pos ++ neg
  let generators := base.indices.toList.map (variationCell D I H) ++ components
  let positions := Geometry.generatorPositions generators
  let parts := Geometry.ownedParts I generators positions (fun _ => true)
  let owner := Geometry.ownedOwner I generators positions (fun _ => true)
  let J := signedHeightTest D I H ξ
  let tested := parts.filter (fun A => decide (A ⊆ J))
  have hMem (G : Set Level) : G ∈ components ↔ SignedHeightComponent ξ f I G ∨
      SignedHeightComponent ξ g I G := by
    rw [List.mem_append,hPos.2.1 G,hNeg.2.1 G]
  have hGen : ∀ G ∈ generators, IsIntervalPart G := by
    intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hG
      exact (hBase.2.1 j (Finset.mem_toList.mp hj)).2.1
    · rcases List.mem_append.1 hG with hG | hG
      · exact (hPos.2.2.1 G hG).2.1
      · exact (hNeg.2.2.1 G hG).2.1
  have hRef : Geometry.OwnedRefinementV2 I generators positions parts owner (fun _ => true) :=
    Geometry.ownedRefinement_v2 (Geometry.ownedRefinement hHeight.1
      (Geometry.cutMembershipOn_of_ends hGen le_rfl))
  have hContains (A : Set Level) (hA : A ∈ parts) (p : Level) (hp : p ∈ A) (hpJ : p ∈ J) :
      A ⊆ J := by
    intro q hq
    have hSame := (hRef.2.2.2.1 A hA p hp q hq).1
    obtain ⟨⟨hpI,hpKeep⟩,G,hG,hpG⟩ := hpJ
    have hqG := (hSame G (List.mem_append.2 (Or.inr ((hMem G).2 hG)))).1 hpG
    have hqI : q ∈ I := by
      rw [← hRef.2.1]
      exact mem_iUnion₂.2 ⟨A,hA,hq⟩
    refine ⟨⟨hqI,?_⟩,G,hG,hqG⟩
    rintro ⟨j,hqj,z,hz,hBad⟩
    have hj := (hBase.1 j).2 ⟨q,hqj⟩
    have hCell := hSame _ (List.mem_append.2 (Or.inl (List.mem_map_of_mem (Finset.mem_toList.mpr hj))))
    exact hpKeep ⟨j,hCell.2 hqj,z,hz,hBad⟩
  have hCover : listedParts tested = J := by
    ext q
    simp only [tested,listedParts,mem_iUnion,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨A,⟨_,hAJ⟩,hqA⟩
      exact hAJ hqA
    · intro hq
      have hqCover : q ∈ listedParts parts := by rw [hRef.2.1]; exact hq.1.1
      obtain ⟨A,hA,hqA⟩ := mem_iUnion₂.mp hqCover
      exact ⟨A,⟨hA,hContains A hA q hqA hq⟩,hqA⟩
  have hParts : ∀ A ∈ tested, MeasurableSet A ∧ IsIntervalPart A ∧ A ⊆ I := by
    intro A hA
    have hA' := (List.mem_filter.1 hA).1
    exact ⟨Geometry.ownedParts_borel hHeight.1 A hA', (hRef.1.1 A hA').2,
      fun p hp => ((of_decide_eq_true (List.mem_filter.1 hA).2 : A ⊆ J) hp).1.1⟩
  refine ⟨tested,hCover,hParts,?_,?_,?_,?_⟩
  · have hOrd : parts.Pairwise (fun A B => Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, x ≤ y) := by
      apply List.pairwise_iff_get.2
      intro i j hij
      exact ⟨hRef.1.2.1 i j hij.ne,hRef.1.2.2 i j hij⟩
    exact hOrd.filter _
  · have hPosCount : (positions.card : ℝ) ≤ 2*generators.length := by
      exact_mod_cast Geometry.generatorPositions_count generators
    have hPartCount : (parts.length : ℝ) ≤ 2*positions.card+1 := by
      exact_mod_cast hRef.count (fun x hx y hy _ _ => hHeight.1 x hx y hy)
    have hTestCount : (tested.length : ℝ) ≤ parts.length := by
      exact_mod_cast List.length_filter_le _ _
    have hGenCount : (generators.length : ℝ) ≤
        (1+4*C*v/H)+2*((2+5*C)*(1+v/Real.sqrt ξ)) := by
      simp only [generators,components,List.length_append,List.length_map,Finset.length_toList,Nat.cast_add]
      linarith only [hPos.2.2.2.2.2,hNeg.2.2.2.2.2,hBaseCount]
    have hnH : 0 ≤ v/H := div_nonneg hv.le hH.le
    have hnξ : 0 ≤ v/Real.sqrt ξ := div_nonneg hv.le (Real.sqrt_nonneg _)
    have hPrice : 4*((1+4*C*v/H)+2*((2+5*C)*(1+v/Real.sqrt ξ)))+1 ≤
        (25+40*C)*(1+v/H+v/Real.sqrt ξ) := by
      rw [mul_div_assoc]
      nlinarith only [hnH,hnξ,hC,mul_nonneg hC.le hnH]
    linarith only [hPosCount,hPartCount,hTestCount,hGenCount,hPrice]
  · intro A hA
    have hA' := (List.mem_filter.1 hA).1
    obtain ⟨p,hp⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.2 (hRef.1.1 A hA').1
    have hpJ := (of_decide_eq_true (List.mem_filter.1 hA).2 : A ⊆ J) hp
    obtain ⟨_,G,hG,hpG⟩ := hpJ
    have hAG : A ⊆ G := fun q hq =>
      ((hRef.2.2.2.1 A hA' p hp q hq).1 G (List.mem_append.2 (Or.inr ((hMem G).2 hG)))).1 hpG
    apply height_component_slope hHeight hCurv (hParts A hA).2.2 (hParts A hA).2.1
    rcases hG with hG | hG
    · exact Or.inl fun q hq => component_point hG (hAG hq)
    · refine Or.inr fun q hq => ?_
      have h := component_point hG (hAG hq)
      change ξ/8 < (2-imageMultiplier D q)-1 at h
      linarith only [h]
  · intro p hp
    have hnot := fun h : p ∈ J => hp.2 (Or.inr h)
    have hKeep := fun h : p ∈ curvatureSelection D I H => hp.2 (Or.inl h)
    apply abs_le.2
    constructor
    · by_contra! hn
      have h₁ : ξ/8 < g p-1 := by dsimp [g]; linarith only [hn,hξ]
      have h₂ : ξ/4 ≤ g p-1 := by dsimp [g]; linarith only [hn]
      let G := connectedComponentIn (I ∩ {x | ξ/8 < g x-1}) p
      exact hnot ⟨⟨hp.1,hKeep⟩,G,Or.inr ⟨p,hp.1,h₁,h₂,rfl⟩,mem_connectedComponentIn ⟨hp.1,h₁⟩⟩
    · by_contra! hn
      have h₁ : ξ/8 < f p-1 := by dsimp [f]; linarith only [hn,hξ]
      have h₂ : ξ/4 ≤ f p-1 := hn.le
      let G := connectedComponentIn (I ∩ {x | ξ/8 < f x-1}) p
      exact hnot ⟨⟨hp.1,hKeep⟩,G,Or.inl ⟨p,hp.1,h₁,h₂,rfl⟩,mem_connectedComponentIn ⟨hp.1,h₁⟩⟩

end
end SKSharp
