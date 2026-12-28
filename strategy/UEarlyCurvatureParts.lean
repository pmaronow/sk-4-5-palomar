module
public import UEarlyHeightParts

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

private theorem variationCell_order {D : Trial} {I : Set Level} {b : ℝ} (hb : 0 < b)
    (hMono : MonotoneOn (nearVariation D I) (closure I))
    {j k : ℕ} (hjk : j < k) {x y : Level}
    (hx : x ∈ variationCell D I b j) (hy : y ∈ variationCell D I b k) : x < y := by
  apply lt_of_not_ge
  intro hyx
  have h := hMono (subset_closure hy.1) (subset_closure hx.1) hyx
  have hidx : (((j+1:ℕ):ℝ)) ≤ (k:ℝ) := by exact_mod_cast hjk
  exact (not_lt_of_ge h) (hx.2.2.trans_le ((mul_le_mul_of_nonneg_right hidx (by positivity)).trans hy.2.1))

set_option maxHeartbeats 2500000 in

theorem actual_curvatureParts (D : Trial) {I : Set Level} {Cv v b : ℝ}
    (hCv : 0 < Cv) (hv : 0 < v) (hb : 0 < b) (hNear : ScalarNearCurvatureOn D I Cv v)
    (P : Level → ℝ) (hP : eVariationOn P univ < ⊤) :
    ∃ n : ℕ, ∃ U : Fin n → Set Level,
      (∀ j, MeasurableSet (U j)) ∧ Pairwise (fun j k => Disjoint (U j) (U k)) ∧
      (⋃ j, U j) = testedVariationUnion D I b ∧
      (n:ℝ) ≤ 2+8*Cv*v/b ∧
      (∀ j x y, x ∈ U j → y ∈ U j → x ≤ y →
        (3*b/8)*((y:ℝ)-(x:ℝ))^2 ≤ |scalarDisplacement D y-scalarDisplacement D x|) ∧
      (∑ j, cutVariation P (U j)) ≤ 2*cutVariation P univ := by
  obtain ⟨_,hMono,_,mesh⟩ := curvatureCutsVariationThresholdMesh_of_deps D I Cv v hCv hv hNear
  obtain ⟨A,hA,hN⟩ := mesh b hb
  obtain ⟨_,_,legs⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps Cv hCv
  obtain ⟨_,_,_,_,_,tests⟩ := legs D I b v hb hv hNear
  let L := A.indices.sort (· ≤ ·)
  let idx (i : Fin L.length) := L[i.1]
  let cell (i : Fin L.length) := variationCell D I b (idx i)
  let V (i : Fin L.length × Bool) := if variationCellHits D I b (idx i.1)
    then variationLeg D (cell i.1) i.2 else ∅
  let e := Fintype.equivFin (Fin L.length × Bool)
  let U (i : Fin (Fintype.card (Fin L.length × Bool))) := V (e.symm i)
  have hOrd : L.Pairwise (· < ·) := A.indices.sortedLT_sort.pairwise
  have hCellOrd : (L.map (variationCell D I b)).Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y) := by
    rw [List.pairwise_map]
    exact hOrd.imp fun h x hx y hy => (variationCell_order hb hMono h hx hy).le
  have hVS (j : Fin L.length × Bool) : V j ⊆ cell j.1 := by
    unfold V
    split
    · exact inter_subset_left
    · exact empty_subset _
  have hLeg (j : Fin L.length × Bool) : MeasurableSet (V j) ∧
      ∀ x ∈ V j, ∀ y ∈ V j, x ≤ y →
        (3*b/8)*((y:ℝ)-(x:ℝ))^2 ≤ |scalarDisplacement D y-scalarDisplacement D x| := by
    unfold V
    split
    next h =>
      have hL := ((tests b hb).2.2 _ h).2.2
      have hs : variationLeg D (cell j.1) j.2 ∈
          ({variationLeg D (cell j.1) false,variationLeg D (cell j.1) true} : Set (Set Level)) := by
        cases j.2 <;> simp
      have hPart := hL.2.2.1 _ hs
      exact ⟨hPart.1,hPart.2.2⟩
    · simp
  refine ⟨_,U,fun j => (hLeg (e.symm j)).1,?_,?_,?_,fun j x y hx hy hxy => (hLeg (e.symm j)).2 x hx y hy hxy,?_⟩
  · intro j k hjk
    change Disjoint (V (e.symm j)) (V (e.symm k))
    have hne := e.symm.injective.ne hjk
    generalize e.symm j = x at hne ⊢
    generalize e.symm k = y at hne ⊢
    change Disjoint (V x) (V y)
    by_cases hxy : x.1 = y.1
    · have hsign : x.2 ≠ y.2 := fun h => hne (Prod.ext hxy h)
      have hVx : V x = if variationCellHits D I b (idx x.1) then variationLeg D (cell x.1) x.2 else ∅ := rfl
      have hVy : V y = if variationCellHits D I b (idx x.1) then variationLeg D (cell x.1) y.2 else ∅ := by
        simp [V,hxy]
      rw [hVx,hVy]
      split
      next h =>
        have hL := ((tests b hb).2.2 _ h).2.2
        cases hx : x.2 <;> cases hy : y.2
        · exact (hsign (hx.trans hy.symm)).elim
        · exact hL.2.1
        · exact hL.2.1.symm
        · exact (hsign (hx.trans hy.symm)).elim
      · simp
    · rw [Set.disjoint_left]
      intro p hx hy
      rcases lt_or_gt_of_ne hxy with hxy | hxy
      · exact (lt_irrefl p) (variationCell_order hb hMono (hOrd.rel_get_of_lt hxy) (hVS _ hx) (hVS _ hy))
      · exact (lt_irrefl p) (variationCell_order hb hMono (hOrd.rel_get_of_lt hxy) (hVS _ hy) (hVS _ hx))
  · ext p
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      change p ∈ V (e.symm j) at hj
      refine ⟨idx (e.symm j).1,hVS _ hj,?_⟩
      by_contra hn
      change p ∈ (if variationCellHits D I b (idx (e.symm j).1) then _ else ∅) at hj
      split at hj
      · exact hn ‹variationCellHits D I b (idx (e.symm j).1)›
      · exact hj
    · rintro ⟨j,hj,hHit⟩
      have hjA := (hA.1 j).2 ⟨p,hj⟩
      have hjL : j ∈ L := (Finset.mem_sort _).2 hjA
      obtain ⟨k,hk,hEq⟩ := List.mem_iff_getElem.mp hjL
      let k' : Fin L.length := ⟨k,hk⟩
      have hIdx : idx k' = j := hEq
      have hHit' : variationCellHits D I b (idx k') := hIdx.symm ▸ hHit
      have hp : p ∈ cell k' := by
        unfold cell; rwa [hIdx]
      have hJoin := ((tests b hb).2.2 _ hHit').2.2.1
      have hpL : p ∈ variationLeg D (cell k') false ∪ variationLeg D (cell k') true := hJoin.symm ▸ hp
      rcases hpL with hL | hR
      · exact mem_iUnion.mpr ⟨e (k',false),by simp [U,V,hHit',hL]⟩
      · exact mem_iUnion.mpr ⟨e (k',true),by simp [U,V,hHit',hR]⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul]
    change (L.length:ℝ)*2 ≤ _
    rw [show L.length=A.indices.card from Finset.length_sort _]
    calc _ ≤ (1+4*Cv*v/b)*2 := mul_le_mul_of_nonneg_right hN (by norm_num)
      _ = _ := by ring
  · have hVar (j : Fin L.length × Bool) : cutVariation P (V j) ≤ cutVariation P (cell j.1) :=
      cutVariation_mono hP (hVS j)
    have hEq : (∑ j, cutVariation P (U j)) = ∑ j, cutVariation P (V j) :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hEq]
    calc _ ≤ ∑ j : Fin L.length × Bool, cutVariation P (cell j.1) :=
      Finset.sum_le_sum fun j _ => hVar j
      _ = 2*(∑ j : Fin L.length, cutVariation P (cell j)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum,two_mul]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        convert ordered_cutVariation_sum P hP (L.map (variationCell D I b)) hCellOrd using 1
        change (∑ j : Fin L.length, (cutVariation P ∘ variationCell D I b) L[j.1]) = _
        rw [Fin.sum_univ_fun_getElem,Fin.sum_univ_fun_getElem,List.map_map]

set_option maxHeartbeats 1800000 in
theorem actual_clippedCurvature_price (D : Trial) (hD : MomentTrial D)
    (clock : VarianceClockGeometry D) (i : ℕ) {far Cv b : ℝ}
    (hCv : 0 < Cv) (hb : 0 < b) (hNear : ScalarNearBandOn D i far Cv)
    (P : Level → ℝ) (hP : eVariationOn P univ < ⊤)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    (hCover : ∀ᵐ q ∂η, varianceMap D q ∈ testedVariationUnion D (scalarNearBand D i far) b)
    {G : ℝ} (hG : 0 ≤ G) (hAllHull : ∀ᵐ q : Level ∂η, (varianceMap D q:ℝ) ≤ G*bandValue D.s i)
    (hErr : Integrable (cutMeanError D P) η) {τ : ℝ} (hτ : 0 < τ) (H : ℝ) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ*v
    let C := (512:ℝ)*4^(2/3:ℝ)
    let c := 2+8*Cv*v/b
    let L := Real.sqrt (c*(8/(3*b)*(2*τ*c+2*cutVariation P univ)))
    let e := ∫ q, cutMeanError D P q ∂η
    (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤
      (1024*c/M)*Real.log (1+(2*v)*H^2*M/(512*c))+
      (1024/M)*Real.log (1+(2*v)*H^2*M/512)+
      C*M^(-(2/3:ℝ))*(L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ)) := by
  intro v M C c L e
  have hv := Geometry.bandValue_pos D i
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,U,hU,hd,hUnion,hCount,hSlope,hVsum⟩ :=
    actual_curvatureParts D hCv hv hb hNear.1 P hP
  let width (j : Fin n) := Real.sqrt (8/(3*b)*(2*τ+cutVariation P (U j)))
  have hWidth (j : Fin n) : 0 ≤ width j := Real.sqrt_nonneg _
  have hDiam (j) (x y : Level) (hx : x ∈ U j) (hy : y ∈ U j)
      (hxE : |scalarDisplacement D x-P x| ≤ τ) (hyE : |scalarDisplacement D y-P y| ≤ τ) :
      |(y:ℝ)-(x:ℝ)| ≤ width j := by
    have hloc := displacementDifference_le_cutVariation D hP hx hy hxE hyE
    have hxy : 3*b/8*|(y:ℝ)-(x:ℝ)|^2 ≤ 2*τ+cutVariation P (U j) := by
      rcases le_total x y with hxy | hyx
      · rw [sq_abs]
        exact (hSlope j x y hx hy hxy).trans hloc
      · rw [abs_sub_comm (y:ℝ) (x:ℝ),sq_abs]
        exact (hSlope j y x hy hx hyx).trans (by rwa [abs_sub_comm])
    apply Real.le_sqrt_of_sq_le
    calc _ = (8/(3*b))*(3*b/8*|(y:ℝ)-(x:ℝ)|^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hQ (j : Fin n) : 0 ≤ 8/(3*b)*(2*τ+cutVariation P (U j)) := by
    positivity [cutVariation_nonneg P (U j)]
  have hLen : ∑ j, width j ≤ L := by
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1:ℝ)) width
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    refine h.trans ?_
    unfold width
    simp_rw [Real.sq_sqrt (hQ _)]
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm (2*τ) c]
    have hVS₀ : 0 ≤ ∑ j, cutVariation P (U j) :=
      Finset.sum_nonneg fun j _ => cutVariation_nonneg P (U j)
    gcongr
  exact actual_clippedSublevel_price D hD clock i P hη hG hAllHull hErr hτ U hU hd
    (hUnion.symm ▸ hCover) width hWidth hDiam hLen hc hCount

end
end SKSharp.UpperFlank
