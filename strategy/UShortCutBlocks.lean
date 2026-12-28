module
public import UShortDyadicCut

@[expose] public section

open Set

namespace SKSharp.UpperFlank
noncomputable section

def cutAnchor (R t : ℝ) : ℝ := (cellIndex R t:ℝ)*R

def cutListRect {T : Type*} (R : ℝ) (t x : T → ℝ) (n i k : ℕ) : Set T :=
  {z | cellIndex R (t z) = i ∧ cutIndex ((i:ℝ)*R) (2*R) (n+1) (x z) = 2*k+1}

def cutLevelRect (R : ℝ) (n i k : ℕ) : Set ℝ := cutHalf ((i:ℝ)*R) (2*R) n k

def cutLast {T : Type*} (R : ℝ) (t x : T → ℝ) (J : ℕ) : Set (T×ℝ) :=
  {z | z.2 ∈ Ico (cutPoint (cutAnchor R (t z.1)) (2*R) J (x z.1)) (x z.1)}

theorem cutIndex_measurable (a L : ℝ) (n : ℕ) : Measurable (cutIndex a L n) :=
  (cellIndex_measurable _).comp (measurable_id.sub_const a)

theorem cutListRect_measurable {T : Type*} [MeasurableSpace T] (R : ℝ) {t x : T → ℝ}
    (ht : Measurable t) (hx : Measurable x) (n i k : ℕ) : MeasurableSet (cutListRect R t x n i k) :=
  (measurableSet_eq_fun ((cellIndex_measurable R).comp ht) measurable_const).inter
    (measurableSet_eq_fun ((cutIndex_measurable _ _ _).comp hx) measurable_const)

theorem cutPoint_measurable {T : Type*} [MeasurableSpace T] {a x : T → ℝ}
    (ha : Measurable a) (hx : Measurable x) (L : ℝ) (n : ℕ) :
    Measurable (fun z => cutPoint (a z) L n (x z)) := by
  let j : T → ℕ := fun z => cellIndex (cutMesh L n) (x z-a z)
  have hj : Measurable j := (cellIndex_measurable _).comp (hx.sub ha)
  exact ha.add (((measurable_of_countable fun j : ℕ => (j:ℝ)).comp hj).mul_const _)

theorem cutLast_measurable {T : Type*} [MeasurableSpace T] (R : ℝ) {t x : T → ℝ}
    (ht : Measurable t) (hx : Measurable x) (J : ℕ) : MeasurableSet (cutLast R t x J) := by
  have hA : Measurable (fun z => cutAnchor R (t z)) :=
    ((measurable_of_countable fun j : ℕ => (j:ℝ)).comp ((cellIndex_measurable R).comp ht)).mul_const _
  exact (measurableSet_le ((cutPoint_measurable hA hx (2*R) J).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hx.comp measurable_fst))

theorem cutListRect_disjoint {T : Type*} (R : ℝ) (t x : T → ℝ) (n : ℕ) :
    Pairwise (fun u v : ℕ×ℕ => Disjoint (cutListRect R t x n u.1 u.2) (cutListRect R t x n v.1 v.2)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro z hz hw
  have hi := hz.1.symm.trans hw.1
  have hk := hz.2.symm.trans (by simpa only [hi] using hw.2)
  exact huv (Prod.ext hi (by omega))

theorem cut_anchor_scope {R t x : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (hx : x ∈ Icc t (t+R)) :
    x ∈ Ico (cutAnchor R t) (cutAnchor R t+2*R) := by
  have hBin := mem_cellIndex_bin hR ht
  change cutAnchor R t ≤ t ∧ t < ((cellIndex R t:ℝ)+1)*R at hBin
  refine ⟨hBin.1.trans hx.1,?_⟩
  unfold cutAnchor
  linarith only [hx.2,hBin.2]

theorem cut_block_partition {T : Type*} {R : ℝ} (hR : 0 < R) {t x : T → ℝ} {z : T} {y : ℝ}
    (ht : 0 ≤ t z) (hx : x z ∈ Icc (t z) (t z+R)) (J : ℕ) :
    y ∈ Ico (cutAnchor R (t z)) (x z) ↔
      (∃ n < J, ∃ i k : ℕ, k < 2^n ∧ z ∈ cutListRect R t x n i k ∧ y ∈ cutLevelRect R n i k) ∨
      (z,y) ∈ cutLast R t x J := by
  have hAnchor := cut_anchor_scope hR ht hx
  rw [cut_staircase (by positivity : 0 < 2*R) hAnchor J]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨n,hn,k,hk,hidx,hy⟩
    exact ⟨n,hn,cellIndex R (t z),k,hk,⟨rfl,hidx⟩,hy⟩
  · rintro ⟨n,hn,i,k,hk,hz,hy⟩
    have hi := hz.1
    subst i
    exact ⟨n,hn,k,hk,hz.2,hy⟩

theorem cut_last_vertical {R t x : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (hx : x ∈ Icc t (t+R)) (J : ℕ) :
    x-cutPoint (cutAnchor R t) (2*R) J x ≤ cutMesh (2*R) J := by
  have h := (cutPoint_mem (by positivity : 0 < 2*R) (cut_anchor_scope hR ht hx).1 J).2
  linarith only [h]

theorem cut_last_horizontal {T : Type*} {R : ℝ} (hR : 0 < R) {t x : T → ℝ} {z : T} {y : ℝ}
    (ht : 0 ≤ t z) (hx : x z ∈ Icc (t z) (t z+R)) {J : ℕ} (hy : (z,y) ∈ cutLast R t x J) :
    t z ∈ Ioc (y-R) (y+R) := by
  have hAnchor := cut_anchor_scope hR ht hx
  have hMono := cutPoint_mono (a:=cutAnchor R (t z)) (x:=x z) (by positivity : 0 < 2*R) (Nat.zero_le J)
  have hLow : cutAnchor R (t z) ≤ y := by
    change cutPoint (cutAnchor R (t z)) (2*R) 0 (x z) ≤ cutPoint (cutAnchor R (t z)) (2*R) J (x z) at hMono
    rw [cutPoint_zero (by positivity : 0 < 2*R) hAnchor] at hMono
    exact hMono.trans hy.1
  have hBin := mem_cellIndex_bin hR ht
  change cutAnchor R (t z) ≤ t z ∧ t z < ((cellIndex R (t z):ℝ)+1)*R at hBin
  have hUp : t z < cutAnchor R (t z)+R := by unfold cutAnchor; linarith only [hBin.2]
  have hyx : y < x z := hy.2
  exact ⟨by linarith only [hx.2,hyx],by linarith only [hUp,hLow]⟩

end
end SKSharp.UpperFlank
