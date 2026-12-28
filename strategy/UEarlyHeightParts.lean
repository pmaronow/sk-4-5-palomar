module
public import UEarlyCutHulls
public import UActualHeightGeometry

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

def cutVariation (P : Level → ℝ) (U : Set Level) : ℝ :=
  (eVariationOn P U).toReal

theorem cutVariation_nonneg (P : Level → ℝ) (U : Set Level) : 0 ≤ cutVariation P U :=
  ENNReal.toReal_nonneg

theorem cutVariation_mono {P : Level → ℝ} (hP : eVariationOn P univ < ⊤)
    {U V : Set Level} (hUV : U ⊆ V) : cutVariation P U ≤ cutVariation P V :=
  ENNReal.toReal_mono ((eVariationOn.mono P (subset_univ V)).trans_lt hP).ne
    (eVariationOn.mono P hUV)

theorem scalarDifference_le_cutVariation {P : Level → ℝ} (hP : eVariationOn P univ < ⊤)
    {U : Set Level} {x y : Level} (hx : x ∈ U) (hy : y ∈ U) :
    |P y-P x| ≤ cutVariation P U := by
  have h := ENNReal.toReal_mono ((eVariationOn.mono P (subset_univ U)).trans_lt hP).ne
    (eVariationOn.edist_le P hy hx)
  simpa [cutVariation,edist_dist,Real.dist_eq] using h

theorem displacementDifference_le_cutVariation (D : Trial) {P : Level → ℝ}
    (hP : eVariationOn P univ < ⊤) {U : Set Level} {x y : Level} (hx : x ∈ U) (hy : y ∈ U)
    {τ : ℝ} (hxE : |scalarDisplacement D x-P x| ≤ τ)
    (hyE : |scalarDisplacement D y-P y| ≤ τ) :
    |scalarDisplacement D y-scalarDisplacement D x| ≤ 2*τ+cutVariation P U := by
  rw [show scalarDisplacement D y-scalarDisplacement D x =
    (scalarDisplacement D y-P y)+(P y-P x)-(scalarDisplacement D x-P x) by ring]
  have h := (abs_sub ((scalarDisplacement D y-P y)+(P y-P x)) (scalarDisplacement D x-P x)).trans
    (add_le_add (abs_add_le (scalarDisplacement D y-P y) (P y-P x))
      (le_refl |scalarDisplacement D x-P x|))
  linarith only [h,hyE,hxE,scalarDifference_le_cutVariation hP hx hy]

private theorem ordered_eVariation_list (P : Level → ℝ) : ∀ (L : List (Set Level)),
    L.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y) →
    (L.map (fun A => eVariationOn P A)).sum ≤ eVariationOn P (⋃ A ∈ L, A)
  | [], _ => by simp
  | A :: L, h => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons,List.sum_cons,show (⋃ B ∈ A :: L,B) = A ∪ ⋃ B ∈ L,B by ext x; simp]
    exact (add_le_add (le_refl (eVariationOn P A)) (ordered_eVariation_list P L h.2)).trans
      (eVariationOn.add_le_union P (fun x hx y hy => by
        obtain ⟨B,hB,hyB⟩ := mem_iUnion₂.mp hy
        exact h.1 B hB x hx y hyB))

theorem ordered_cutVariation_sum (P : Level → ℝ) (hP : eVariationOn P univ < ⊤)
    (L : List (Set Level)) (hL : L.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y)) :
    ∑ j : Fin L.length, cutVariation P L[j.1] ≤ cutVariation P univ := by
  unfold cutVariation
  rw [← ENNReal.toReal_sum (fun j _ => ((eVariationOn.mono P (subset_univ L[j.1])).trans_lt hP).ne)]
  apply ENNReal.toReal_mono hP.ne
  rw [Fin.sum_univ_fun_getElem L (fun U => eVariationOn P U)]
  exact (ordered_eVariation_list P L hL).trans (eVariationOn.mono P (subset_univ _))

set_option maxHeartbeats 1400000 in

theorem actual_clippedHeight_price (D : Trial) (hD : MomentTrial D)
    (clock : VarianceClockGeometry D) (i : ℕ) {far Cv b ξ : ℝ}
    (hCv : 0 < Cv) (hb : 0 < b) (hξ : 0 < ξ)
    (hNear : ScalarNearBandOn D i far Cv)
    (hHeight : HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) Cv)
    (P : Level → ℝ) (hP : eVariationOn P univ < ⊤)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    (hCover : ∀ᵐ q ∂η, varianceMap D q ∈ signedHeightTest D (scalarNearBand D i far) b ξ)
    {G : ℝ} (hG : 0 ≤ G) (hAllHull : ∀ᵐ q : Level ∂η, (varianceMap D q:ℝ) ≤ G*bandValue D.s i)
    (hErr : Integrable (cutMeanError D P) η) {τ : ℝ} (hτ : 0 < τ) (H : ℝ) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ*v
    let C := (512:ℝ)*4^(2/3:ℝ)
    let c := (25+40*Cv)*(1+v/b+v/Real.sqrt ξ)
    let L := 8/ξ*(2*τ*c+cutVariation P univ)
    let e := ∫ q, cutMeanError D P q ∂η
    (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤
      (1024*c/M)*Real.log (1+(2*v)*H^2*M/(512*c))+
      (1024/M)*Real.log (1+(2*v)*H^2*M/512)+
      C*M^(-(2/3:ℝ))*(L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ)) := by
  intro v M C c L e
  have hv := Geometry.bandValue_pos D i
  obtain ⟨parts,hJoin,hParts,hOrd,hCount,hSlope,_⟩ := actualHeightGeometry hb hξ hv hCv hNear.1 hHeight
  let U (j : Fin parts.length) := parts[j.1]
  let width (j : Fin parts.length) := 8/ξ*(2*τ+cutVariation P (U j))
  have hU (j : Fin parts.length) : MeasurableSet (U j) :=
    (hParts _ (List.getElem_mem j.isLt)).1
  have hd : Pairwise (fun j k => Disjoint (U j) (U k)) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hjk | hjk
    · exact (hOrd.rel_get_of_lt hjk).1
    · exact (hOrd.rel_get_of_lt hjk).1.symm
  have hCov : ∀ᵐ q ∂η, varianceMap D q ∈ ⋃ j, U j := by
    filter_upwards [hCover] with q hq
    rw [← hJoin, listedParts] at hq
    obtain ⟨V,hV,hq⟩ := mem_iUnion₂.mp hq
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hV
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hq⟩
  have hWidth (j : Fin parts.length) : 0 ≤ width j := by
    unfold width
    positivity [cutVariation_nonneg P (U j)]
  have hDiam (j) (x y : Level) (hx : x ∈ U j) (hy : y ∈ U j)
      (hxE : |scalarDisplacement D x-P x| ≤ τ) (hyE : |scalarDisplacement D y-P y| ≤ τ) :
      |(y:ℝ)-(x:ℝ)| ≤ width j := by
    have h := hSlope (U j) (List.getElem_mem j.isLt)
    have hloc := displacementDifference_le_cutVariation D hP hx hy hxE hyE
    have hxy : ξ/8*|(y:ℝ)-(x:ℝ)| ≤ 2*τ+cutVariation P (U j) := by
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ (y:ℝ) from hxy))]
        exact (h x hx y hy hxy).trans hloc
      · rw [abs_sub_comm (y:ℝ) (x:ℝ),abs_of_nonneg (sub_nonneg.mpr (show (y:ℝ) ≤ (x:ℝ) from hyx))]
        exact (h y hy x hx hyx).trans (by rwa [abs_sub_comm])
    unfold width
    calc _ = (8/ξ)*(ξ/8*|(y:ℝ)-(x:ℝ)|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hLen : ∑ j, width j ≤ L := by
    unfold width L
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · rw [mul_comm (2*τ) c]
      exact mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2*τ by positivity)
    · exact ordered_cutVariation_sum P hP parts (hOrd.imp fun h => h.2)
  exact actual_clippedSublevel_price D hD clock i P hη hG hAllHull hErr hτ U hU hd hCov
    width hWidth hDiam hLen (show 0 < c by unfold c; positivity) hCount

end
end SKSharp.UpperFlank
