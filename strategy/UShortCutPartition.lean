module
public import UShortCutDisjoint

@[expose] public section

open Set MeasureTheory

namespace SKSharp.UpperFlank
noncomputable section

def CutAddress (J N : ℕ) := Σ n : Fin J, Fin N × Fin (2^n.val)

instance (J N : ℕ) : Fintype (CutAddress J N) := inferInstanceAs (Fintype (Σ n : Fin J, Fin N × Fin (2^n.val)))

def cutScope {T : Type*} (R B : ℝ) (t x : T → ℝ) : Set T :=
  {z | 0 ≤ t z ∧ t z ≤ B ∧ x z ∈ Icc (t z) (t z+R)}

def cutPrefix {T : Type*} (R : ℝ) (t x : T → ℝ) : Set (T×ℝ) :=
  {z | z.2 ∈ Ico (cutAnchor R (t z.1)) (x z.1)}

def cutRect {T : Type*} (R : ℝ) (t x : T → ℝ) {J N : ℕ} (a : CutAddress J N) : Set (T×ℝ) :=
  cutListRect R t x a.1.val a.2.1.val a.2.2.val ×ˢ cutLevelRect R a.1.val a.2.1.val a.2.2.val

theorem cutScope_measurable {T : Type*} [MeasurableSpace T] (R B : ℝ) {t x : T → ℝ}
    (ht : Measurable t) (hx : Measurable x) : MeasurableSet (cutScope R B t x) :=
  (measurableSet_le measurable_const ht).inter ((measurableSet_le ht measurable_const).inter
    ((measurableSet_le ht hx).inter (measurableSet_le hx (ht.add_const R))))

theorem cutRect_measurable {T : Type*} [MeasurableSpace T] (R : ℝ) {t x : T → ℝ}
    (ht : Measurable t) (hx : Measurable x) {J N : ℕ} (a : CutAddress J N) :
    MeasurableSet (cutRect R t x a) := (cutListRect_measurable R ht hx _ _ _).prod measurableSet_Ico

theorem mem_cutRect_strip {T : Type*} {R : ℝ} {t x : T → ℝ} {J N : ℕ}
    {a : CutAddress J N} {z : T×ℝ} (hz : z ∈ cutRect R t x a) :
    z.2 ∈ Ico (cutPoint (cutAnchor R (t z.1)) (2*R) a.1.val (x z.1))
      (cutPoint (cutAnchor R (t z.1)) (2*R) (a.1.val+1) (x z.1)) := by
  rcases hz with ⟨hList,hLevel⟩
  have hI : cellIndex R (t z.1) = a.2.1.val := hList.1
  unfold cutAnchor
  rw [hI,cutHalf_membership _ _ _ _]
  exact ⟨a.2.2.val,hList.2,hLevel⟩

theorem cutRects_disjoint {T : Type*} {R : ℝ} (hR : 0 < R) (t x : T → ℝ) (J N : ℕ) :
    Pairwise (fun a b : CutAddress J N => Disjoint (cutRect R t x a) (cutRect R t x b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro z ha hb
  have H : 0 < 2*R := by positivity
  rcases lt_trichotomy a.1.val b.1.val with h|h|h
  · exact cut_depth_disjoint H h (mem_cutRect_strip ha) (mem_cutRect_strip hb)
  · have hEq : a.1 = b.1 := Fin.ext h
    rcases a with ⟨an,ai,ak⟩
    rcases b with ⟨bn,bi,bk⟩
    change an = bn at hEq
    subst bn
    have ha' : (z.1 : T) ∈ cutListRect R t x an.val ai.val ak.val := ha.1
    have hb' : (z.1 : T) ∈ cutListRect R t x an.val bi.val bk.val := hb.1
    have hi : ai.val = bi.val := ha'.1.symm.trans hb'.1
    have hk := ha'.2.symm.trans (by simpa only [hi] using hb'.2)
    have he : ak.val = bk.val := by omega
    exact hab (by rw [Fin.ext hi,Fin.ext he])
  · exact cut_depth_disjoint H h (mem_cutRect_strip hb) (mem_cutRect_strip ha)

theorem cutRects_last_disjoint {T : Type*} {R : ℝ} (hR : 0 < R) (t x : T → ℝ) {J N : ℕ}
    (a : CutAddress J N) : Disjoint (cutRect R t x a) (cutLast R t x J) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact cut_last_disjoint (by positivity : 0 < 2*R) a.1.isLt (mem_cutRect_strip hz) hz'

theorem cut_partition_integral {T : Type*} [MeasurableSpace T] {R B : ℝ} (hR : 0 < R)
    {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x) (J : ℕ)
    (χ : Measure T) (ν : Measure ℝ) [IsFiniteMeasure χ] [IsFiniteMeasure ν]
    (f : T×ℝ → ℝ) (hf : Integrable f (χ.prod ν)) :
    let N := cellIndex R B+1
    let G := cutScope R B t x ×ˢ (univ : Set ℝ)
    (∫ z in G ∩ cutPrefix R t x, f z ∂χ.prod ν) =
      (∑ a : CutAddress J N, ∫ z in G ∩ cutRect R t x a, f z ∂χ.prod ν)+
        ∫ z in G ∩ cutLast R t x J, f z ∂χ.prod ν := by
  let N := cellIndex R B+1
  let G := cutScope R B t x ×ˢ (univ : Set ℝ)
  let S (a : CutAddress J N) := G ∩ cutRect R t x a
  have hG : MeasurableSet G := (cutScope_measurable R B ht hx).prod MeasurableSet.univ
  have hDisj : Pairwise (fun a b => Disjoint (S a) (S b)) := fun a b hab =>
    (cutRects_disjoint hR t x J N hab).mono inter_subset_right inter_subset_right
  have hLast : MeasurableSet (G ∩ cutLast R t x J) := hG.inter (cutLast_measurable R ht hx J)
  have hDisjLast : Disjoint (⋃ a, S a) (G ∩ cutLast R t x J) :=
    disjoint_iUnion_left.mpr fun a => (cutRects_last_disjoint hR t x a).mono inter_subset_right inter_subset_right
  have he : G ∩ cutPrefix R t x = (⋃ a, S a) ∪ (G ∩ cutLast R t x J) := by
    ext z
    constructor
    · rintro ⟨hGood,hIn⟩
      have hCut : z.2 ∈ Ico (cutAnchor R (t z.1)) (x z.1) := hIn
      rcases (cut_block_partition hR hGood.1.1 hGood.1.2.2 J).mp hCut with ⟨n,hn,i,k,hk,hl,hr⟩ | hLast'
      · have hi : i < N := by
          have h := cellIndex_mono hR.le hGood.1.2.1
          rw [hl.1] at h
          exact Nat.lt_succ_of_le h
        let a : CutAddress J N := ⟨⟨n,hn⟩,⟨i,hi⟩,⟨k,hk⟩⟩
        exact Or.inl (mem_iUnion.mpr ⟨a,hGood,hl,hr⟩)
      · exact Or.inr ⟨hGood,hLast'⟩
    · rintro (he|⟨hGood,hLast'⟩)
      · obtain ⟨a,hGood,hr⟩ := mem_iUnion.mp he
        exact ⟨hGood,(cut_block_partition hR hGood.1.1 hGood.1.2.2 J).mpr
          (Or.inl ⟨a.1.val,a.1.isLt,a.2.1.val,a.2.2.val,a.2.2.isLt,hr.1,hr.2⟩)⟩
      · exact ⟨hGood,(cut_block_partition hR hGood.1.1 hGood.1.2.2 J).mpr (Or.inr hLast')⟩
  change (∫ z in G ∩ cutPrefix R t x, f z ∂χ.prod ν) = _
  rw [he,setIntegral_union hDisjLast hLast hf.restrict hf.restrict,
    integral_iUnion_fintype (fun a => hG.inter (cutRect_measurable R ht hx a)) hDisj (fun _ => hf.restrict)]

end
end SKSharp.UpperFlank
