module
public import UPairBins

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def commonCellKey {I : Type*} [Fintype I] (f : I → Level → ℝ) (W : I → ℝ) (q : Level) : ℕ :=
  ∑ a, cellIndex (W a) (f a q)

def commonCellCount {I : Type*} [Fintype I] (W R : I → ℝ) : ℕ :=
  (∑ a, cellIndex (W a) (R a))+1

def commonCell {I : Type*} [Fintype I]
    (f : I → Level → ℝ) (W : I → ℝ) (S : Set Level) (i : ℕ) : Set Level :=
  S ∩ (commonCellKey f W) ⁻¹' {i}

theorem commonCell_measurable {I : Type*} [Fintype I] {f : I → Level → ℝ} {W : I → ℝ}
    {S : Set Level} (hF : ∀ a, Measurable (f a)) (hS : MeasurableSet S) (i : ℕ) :
    MeasurableSet (commonCell f W S i) :=
  hS.inter <| (Finset.measurable_sum _ fun a _ => (cellIndex_measurable (W a)).comp (hF a))
    (measurableSet_singleton i)

theorem commonCell_disjoint {I : Type*} [Fintype I] (f : I → Level → ℝ) (W : I → ℝ)
    (S : Set Level) : Pairwise (fun i j => Disjoint (commonCell f W S i) (commonCell f W S j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hq hq' => hij ((mem_singleton_iff.mp hq.2).symm.trans (mem_singleton_iff.mp hq'.2))

theorem commonCell_cover {I : Type*} [Fintype I] {f : I → Level → ℝ} {W R : I → ℝ}
    {S : Set Level} (hW : ∀ a, 0 ≤ W a) (hBound : ∀ q ∈ S, ∀ a, f a q ≤ R a) :
    (⋃ i : Fin (commonCellCount W R), commonCell f W S i.val) = S := by
  ext q
  refine ⟨fun hq => ?_,fun hq => ?_⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact hi.1
  · have hKey : commonCellKey f W q ≤ ∑ a, cellIndex (W a) (R a) :=
      Finset.sum_le_sum fun a _ => cellIndex_mono (hW a) (hBound q hq a)
    exact mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le hKey⟩,hq,mem_singleton _⟩

theorem commonCell_count {I : Type*} [Fintype I] {W R : I → ℝ}
    (hW : ∀ a, 0 ≤ W a) (hR : ∀ a, 0 ≤ R a) :
    (commonCellCount W R:ℝ) ≤ 1+∑ a, R a/W a := by
  unfold commonCellCount
  push_cast
  have hh : (∑ a, (cellIndex (W a) (R a):ℝ)) ≤ ∑ a, R a/W a :=
    Finset.sum_le_sum fun a _ => Nat.floor_le (div_nonneg (hR a) (hW a))
  linarith only [hh]

theorem commonCell_span {I : Type*} [Fintype I] {f : I → Level → ℝ} {W : I → ℝ}
    {S : Set Level} (hW : ∀ a, 0 < W a) (hF : ∀ a, MonotoneOn (f a) S)
    (h₀ : ∀ q ∈ S, ∀ a, 0 ≤ f a q) {i : ℕ} {q p : Level}
    (hq : q ∈ commonCell f W S i) (hp : p ∈ commonCell f W S i) :
    ∀ a, |f a p-f a q| ≤ W a := by
  have he : commonCellKey f W q = commonCellKey f W p :=
    (mem_singleton_iff.mp hq.2).trans (mem_singleton_iff.mp hp.2).symm
  have hEq {x y : Level} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y)
      (hKeys : commonCellKey f W x = commonCellKey f W y) (a : I) :
      cellIndex (W a) (f a x) = cellIndex (W a) (f a y) := by
    have hLe (b : I) : cellIndex (W b) (f b x) ≤ cellIndex (W b) (f b y) :=
      cellIndex_mono (hW b).le (hF b hx hy hxy)
    refine (hLe a).antisymm (le_of_not_gt fun h => ?_)
    classical
    exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => hLe i) ⟨a,Finset.mem_univ a,h⟩)) hKeys
  have hi (a : I) : cellIndex (W a) (f a q) = cellIndex (W a) (f a p) := by
    rcases le_total q p with h|h
    · exact hEq hq.1 hp.1 h he a
    · exact (hEq hp.1 hq.1 h he.symm a).symm
  intro a
  have hQ := mem_cellIndex_bin (hW a) (h₀ q hq.1 a)
  have hP := mem_cellIndex_bin (hW a) (h₀ p hp.1 a)
  rw [hi a] at hQ
  exact abs_le.mpr ⟨by linarith only [hP.1,hQ.2],by linarith only [hQ.1,hP.2]⟩

end
end SKSharp.UpperFlank
