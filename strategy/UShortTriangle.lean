module
public import UShortCutPartition
public import UShortSquareLedger

@[expose] public section

open Set MeasureTheory

namespace SKSharp.UpperFlank
noncomputable section

theorem cut_prefix_price {T : Type*} [MeasurableSpace T] {R B : ℝ} (hR : 0 < R)
    {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x) (J : ℕ)
    (χ : Measure T) (ν : Measure ℝ) [IsFiniteMeasure χ] [IsFiniteMeasure ν]
    (f : T×ℝ → ℝ) (hf : Integrable f (χ.prod ν)) {D E : ℝ}
    (hGood : ∀ᵐ z ∂χ, z ∈ cutScope R B t x)
    (hRows : let N := cellIndex R B+1
      ∀ n : Fin J, (∑ ij : Fin N × Fin (2^n.val),
        |∫ z in cutRect R t x (⟨n,ij⟩ : CutAddress J N), f z ∂χ.prod ν|) ≤ D)
    (hLast : |∫ z in cutLast R t x J, f z ∂χ.prod ν| ≤ E) :
    |∫ z in cutPrefix R t x, f z ∂χ.prod ν| ≤ (J:ℝ)*D+E := by
  let N := cellIndex R B+1
  let G := cutScope R B t x ×ˢ (univ : Set ℝ)
  have hGoodP : ∀ᵐ z ∂χ.prod ν, z ∈ G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((cutScope_measurable R B ht hx).prod MeasurableSet.univ)).mpr
    filter_upwards [hGood] with z hz
    exact .of_forall fun y => ⟨hz,mem_univ y⟩
  have hInt (S : Set (T×ℝ)) : (∫ z in G ∩ S,f z ∂χ.prod ν) = ∫ z in S,f z ∂χ.prod ν := by
    apply setIntegral_congr_set
    exact hGoodP.mono fun _ hz => propext ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩
  have hPart := cut_partition_integral (B:=B) hR ht hx J χ ν f hf
  change (∫ z in G ∩ cutPrefix R t x,f z ∂χ.prod ν) =
    (∑ a : CutAddress J N, ∫ z in G ∩ cutRect R t x a,f z ∂χ.prod ν)+∫ z in G ∩ cutLast R t x J,f z ∂χ.prod ν at hPart
  simp_rw [hInt] at hPart
  rw [hPart]
  refine (abs_add_le _ _).trans (add_le_add ?_ hLast)
  calc
    _ ≤ ∑ a : CutAddress J N, |∫ z in cutRect R t x a,f z ∂χ.prod ν| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ n : Fin J, ∑ ij : Fin N × Fin (2^n.val),
        |∫ z in cutRect R t x (⟨n,ij⟩ : CutAddress J N),f z ∂χ.prod ν| := by
      exact Fintype.sum_sigma _
    _ ≤ ∑ _n : Fin J, D := Finset.sum_le_sum fun n _ => hRows n
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def cutTriangle {T : Type*} (t x : T → ℝ) : Set (T×ℝ) := {z | z.2 ∈ Ico (t z.1) (x z.1)}

theorem cut_triangle_difference {T : Type*} [MeasurableSpace T] {R B : ℝ} (hR : 0 < R)
    {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x)
    (χ : Measure T) (ν : Measure ℝ) [IsFiniteMeasure χ] [IsFiniteMeasure ν]
    (f : T×ℝ → ℝ) (hf : Integrable f (χ.prod ν)) (hGood : ∀ᵐ z ∂χ, z ∈ cutScope R B t x) :
    (∫ z in cutTriangle t x, f z ∂χ.prod ν) =
      (∫ z in cutPrefix R t x, f z ∂χ.prod ν)-(∫ z in cutPrefix R t t, f z ∂χ.prod ν) := by
  let G := cutScope R B t x ×ˢ (univ : Set ℝ)
  have hGoodP : ∀ᵐ z ∂χ.prod ν, z ∈ G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ((cutScope_measurable R B ht hx).prod MeasurableSet.univ)).mpr
    filter_upwards [hGood] with z hz
    exact .of_forall fun y => ⟨hz,mem_univ y⟩
  have hInt (S : Set (T×ℝ)) : (∫ z in G ∩ S,f z ∂χ.prod ν) = ∫ z in S,f z ∂χ.prod ν := by
    apply setIntegral_congr_set
    exact hGoodP.mono fun _ hz => propext ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩
  have hPart : (G ∩ cutPrefix R t t) ∪ (G ∩ cutTriangle t x) = G ∩ cutPrefix R t x := by
    ext z
    rw [← inter_union_distrib_left]
    rcases em (z ∈ G) with hz|hz
    · simp only [mem_inter_iff,hz,true_and,cutPrefix,cutTriangle,mem_union,mem_ofPred_eq]
      have hScope : z.1 ∈ cutScope R B t x := hz.1
      have hAnchor : cutAnchor R (t z.1) ≤ t z.1 := (mem_cellIndex_bin hR hScope.1).1
      rw [← mem_union,Ico_union_Ico_eq_Ico hAnchor hScope.2.2.1]
    · simp only [mem_inter_iff,hz,false_and]
  have hDisj : Disjoint (G ∩ cutPrefix R t t) (G ∩ cutTriangle t x) := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (not_lt_of_ge h₂.2.1) h₁.2.2
  have hRight : MeasurableSet (G ∩ cutTriangle t x) :=
    ((cutScope_measurable R B ht hx).prod MeasurableSet.univ).inter
      ((measurableSet_le (ht.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hx.comp measurable_fst)))
  have h := setIntegral_union hDisj hRight hf.restrict hf.restrict
  rw [hPart,hInt,hInt,hInt] at h
  linarith only [h]

end
end SKSharp.UpperFlank
