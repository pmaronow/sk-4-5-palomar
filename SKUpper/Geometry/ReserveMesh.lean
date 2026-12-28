module
public import SKUpper.Geometry.ReserveWindows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical

namespace SKUpper

def middleMeshCount (a b U : ℝ) : ℕ := ⌈(b-a)/U⌉₊

theorem middleMeshCount_pos {a b U : ℝ} (hab : a < b) (hU : 0 < U) :
    0 < middleMeshCount a b U :=
  Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hab) hU)

theorem middleMeshCount_bound {a b U : ℝ} (hab : a < b) (hU : 0 < U) :
    (middleMeshCount a b U : ℝ) < 1 + (b-a)/U := by
  rw [add_comm 1]
  exact Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab.le) hU.le)

theorem middleMesh_left_lt {a b U : ℝ} (hU : 0 < U)
    (j : Fin (middleMeshCount a b U)) : a + (j.val : ℝ)*U < b := by
  have hj : (j.val : ℝ) < (b-a)/U := Nat.lt_ceil.mp j.isLt
  linarith [(lt_div_iff₀ hU).mp hj]

theorem middleMesh_right_ge {a b U : ℝ} (hU : 0 < U) :
    b ≤ a + (middleMeshCount a b U : ℝ)*U := by
  have h : (b-a)/U ≤ (middleMeshCount a b U : ℝ) := Nat.le_ceil _
  linarith [(div_le_iff₀ hU).mp h]

theorem middleMesh_cell_pos {a b U : ℝ} (hU : 0 < U) (j : Fin (middleMeshCount a b U)) :
    a + (j.val : ℝ)*U < min b (a + ((j.val+1 : ℕ) : ℝ)*U) := by
  apply lt_min (middleMesh_left_lt hU j)
  push_cast
  nlinarith

def middleMeshCell (a b U : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hU : 0 < U)
    (j : Fin (middleMeshCount a b U)) : OwnedInterval :=
  let lo := a + (j.val : ℝ)*U
  let hi := min b (a + ((j.val+1 : ℕ) : ℝ)*U)
  have h₀ : 0 ≤ lo := add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hU.le)
  have h₁ : lo < hi := middleMesh_cell_pos hU j
  have h₂ : hi ≤ 1 := (min_le_left _ _).trans hb
  ⟨⟨lo, h₀, h₁.le.trans h₂⟩, ⟨hi, h₀.trans h₁.le, h₂⟩, h₁.le,
    true, decide (j.val+1 = middleMeshCount a b U)⟩

def middleMeshCells (a b U : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hU : 0 < U) :
    List OwnedInterval :=
  List.ofFn (middleMeshCell a b U ha hb hU)

theorem middleMeshCell_mem {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U}
    {j : Fin (middleMeshCount a b U)} {q : Level} :
    q ∈ ownedLevels (middleMeshCell a b U ha hb hU j) ↔
      a + (j.val : ℝ)*U ≤ (q : ℝ) ∧
        ((q : ℝ) < min b (a + ((j.val+1 : ℕ) : ℝ)*U) ∨
          j.val+1 = middleMeshCount a b U ∧ (q : ℝ) = b) := by
  have hend : j.val+1 = middleMeshCount a b U →
      min b (a + ((j.val+1 : ℕ) : ℝ)*U) = b := by
    intro h
    rw [h, min_eq_left (middleMesh_right_ge hU)]
  change ((a+(j.val : ℝ)*U < (q : ℝ) ∨ (true : Bool) = true ∧
    (middleMeshCell a b U ha hb hU j).lo = q) ∧
    ((q : ℝ) < min b (a + ((j.val+1 : ℕ) : ℝ)*U) ∨
      decide (j.val+1 = middleMeshCount a b U) = true ∧
        q = (middleMeshCell a b U ha hb hU j).hi)) ↔ _
  simp only [Subtype.ext_iff, middleMeshCell, true_and, decide_eq_true_eq]
  rw [← le_iff_lt_or_eq]
  by_cases h : j.val+1 = middleMeshCount a b U
  · rw [hend h]
  · simp [h]

theorem middleMeshCells_length {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U} :
    (middleMeshCells a b U ha hb hU).length = middleMeshCount a b U := List.length_ofFn

theorem middleMeshCells_get {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U}
    (j : Fin (middleMeshCells a b U ha hb hU).length) :
    (middleMeshCells a b U ha hb hU)[j.val]'j.isLt =
      middleMeshCell a b U ha hb hU ⟨j.val, middleMeshCells_length ▸ j.isLt⟩ := by
  simp [middleMeshCells]

theorem middleMeshCell_increasing {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U}
    {i j : Fin (middleMeshCount a b U)} (hij : i < j)
    {x y : Level} (hx : x ∈ ownedLevels (middleMeshCell a b U ha hb hU i))
    (hy : y ∈ ownedLevels (middleMeshCell a b U ha hb hU j)) : x < y := by
  rw [middleMeshCell_mem] at hx hy
  rcases hx.2 with hlt | ⟨hLast, _⟩
  · change (x : ℝ) < (y : ℝ)
    apply (hlt.trans_le (min_le_right _ _)).trans_le
    apply le_trans _ hy.1
    have h : ((i.val+1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hij
    linarith [mul_le_mul_of_nonneg_right h hU.le]
  · have hij' : i.val < j.val := hij
    have hj := j.isLt
    omega

theorem middleMeshCell_cover {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U}
    (hab : a < b) (q : Level) :
    (∃ j : Fin (middleMeshCount a b U), q ∈ ownedLevels (middleMeshCell a b U ha hb hU j)) ↔
      (q : ℝ) ∈ Icc a b := by
  constructor
  · rintro ⟨j, hj⟩
    rw [middleMeshCell_mem] at hj
    refine ⟨le_trans ?_ hj.1, hj.2.elim (fun h => h.le.trans (min_le_left _ _))
      (fun h => h.2.le)⟩
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hU.le)
  · rintro ⟨hqa, hqb⟩
    rcases hqb.eq_or_lt with he | hlt
    · let j : Fin (middleMeshCount a b U) :=
        ⟨middleMeshCount a b U-1, by have := middleMeshCount_pos hab hU; omega⟩
      refine ⟨j, middleMeshCell_mem.mpr ⟨?_, Or.inr ⟨?_, he⟩⟩⟩
      · exact (middleMesh_left_lt hU j).le.trans he.symm.le
      · have := middleMeshCount_pos hab hU
        change middleMeshCount a b U-1+1 = middleMeshCount a b U
        omega
    · let n := ⌊((q : ℝ)-a)/U⌋₊
      have hd : 0 ≤ ((q : ℝ)-a)/U := div_nonneg (sub_nonneg.mpr hqa) hU.le
      have hf := Nat.floor_le hd
      have hj : n < middleMeshCount a b U := Nat.lt_ceil.mpr (hf.trans_lt
        (div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hU))
      refine ⟨⟨n, hj⟩, middleMeshCell_mem.mpr ⟨?_, Or.inl (lt_min hlt ?_)⟩⟩
      · change a + (n : ℝ)*U ≤ (q : ℝ)
        linarith [(le_div_iff₀ hU).mp hf]
      · have hn := Nat.lt_floor_add_one (((q : ℝ)-a)/U)
        change (q : ℝ) < a + ((n+1 : ℕ) : ℝ)*U
        push_cast
        linarith [(div_lt_iff₀ hU).mp hn]

theorem reserve_ownedLevels_ordConnected_mesh (cell : OwnedInterval) :
    IsIntervalPart (ownedLevels cell) := by
  intro a ha b hb q hq
  rcases ha with ⟨ha, _⟩
  rcases hb with ⟨_, hb⟩
  have h₁ := hq.1
  have h₂ := hq.2
  change
    (cell.lo < q ∨ cell.ownsLo = true ∧ cell.lo = q) ∧
    (q < cell.hi ∨ cell.ownsHi = true ∧ q = cell.hi)
  grind

theorem middleMeshCells_ordered {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U} :
    OrderedParts ((middleMeshCells a b U ha hb hU).map ownedLevels) := by
  let f := middleMeshCell a b U ha hb hU
  change OrderedParts ((List.ofFn f).map ownedLevels)
  rw [List.map_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨Set.nonempty_iff_ne_empty.mp ⟨(f j).lo, middleMeshCell_mem.mpr
      ⟨le_rfl, Or.inl (middleMesh_cell_pos hU j)⟩⟩,
      (reserve_ownedLevels_ordConnected_mesh (f j))⟩
  · intro i j hne
    simp only [List.getElem_ofFn]
    let i' : Fin (middleMeshCount a b U) := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    let j' : Fin (middleMeshCount a b U) := ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩
    change Disjoint (ownedLevels (f i')) (ownedLevels (f j'))
    have hne' : i' ≠ j' := fun h => hne (Fin.ext (congrArg (fun j : Fin (middleMeshCount a b U) => j.val) h))
    rw [Set.disjoint_left]
    intro q hi hj
    rcases lt_or_gt_of_ne hne' with hij | hji
    · exact (middleMeshCell_increasing hij hi hj).false
    · exact (middleMeshCell_increasing hji hj hi).false
  · intro i j hij x hx y hy
    simp only [List.getElem_ofFn] at hx hy
    exact (middleMeshCell_increasing (show i.val < j.val from hij) hx hy).le

theorem middleMeshCells_cover {a b U : ℝ} {ha : 0 ≤ a} {hb : b ≤ 1} {hU : 0 < U}
    (hab : a < b) :
    listedParts ((middleMeshCells a b U ha hb hU).map ownedLevels) =
      {q : Level | (q : ℝ) ∈ Icc a b} := by
  unfold middleMeshCells
  rw [List.map_ofFn]
  ext q
  simp only [listedParts, mem_iUnion, List.mem_ofFn, mem_ofPred_eq]
  rw [← middleMeshCell_cover (ha := ha) (hb := hb) hab q (hU := hU)]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hq⟩
    exact ⟨j, hq⟩
  · rintro ⟨j, hq⟩
    exact ⟨_, ⟨j, rfl⟩, hq⟩

theorem physicalOccupiedHull_ae (μ : Measure Level) :
    ∀ᵐ q : Level ∂μ, (q : ℝ) ∈ occupiedHull μ (fun x => (x : ℝ)) := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [occupiedHull, ite_eq_right hμ]
    have hboundedBelow : IsBoundedUnder (· ≥ ·) (ae μ) (fun q : Level => (q : ℝ)) :=
      ⟨0, ae_of_all _ fun q => q.property.1⟩
    have hboundedAbove : IsBoundedUnder (· ≤ ·) (ae μ) (fun q : Level => (q : ℝ)) :=
      ⟨1, ae_of_all _ fun q => q.property.2⟩
    filter_upwards [ae_essInf_le hboundedBelow, ae_le_essSup hboundedAbove] with q hl hr
    exact ⟨hl, hr⟩

theorem physicalOccupiedHull_ends (μ : Measure Level) (hμ : μ ≠ 0)
    (hatom : ∀ q : Level, μ {q} = 0) :
    let a := essInf (fun q : Level => (q : ℝ)) μ
    let b := essSup (fun q : Level => (q : ℝ)) μ
    0 ≤ a ∧ a < b ∧ b ≤ 1 := by
  dsimp only
  let f := fun q : Level => (q : ℝ)
  let a := essInf f μ
  let b := essSup f μ
  have : NeBot (ae μ) := ae_neBot.mpr hμ
  have hboundedBelow : IsBoundedUnder (· ≥ ·) (ae μ) f :=
    ⟨0, ae_of_all _ fun q => q.property.1⟩
  have hboundedAbove : IsBoundedUnder (· ≤ ·) (ae μ) f :=
    ⟨1, ae_of_all _ fun q => q.property.2⟩
  have ha : 0 ≤ a := le_essInf_of_ae_le 0 (ae_of_all _ fun q : Level => q.property.1)
    hboundedAbove.isCoboundedUnder_flip
  have hb : b ≤ 1 := essSup_le_of_ae_le 1 (ae_of_all _ fun q : Level => q.property.2)
    hboundedBelow.isCoboundedUnder_flip
  have hh : ∀ᵐ q ∂μ, f q ∈ Icc a b := by
    simpa only [occupiedHull, ite_eq_right hμ] using physicalOccupiedHull_ae μ
  obtain ⟨q, hq⟩ := hh.exists
  have hab : a ≤ b := hq.1.trans hq.2
  refine ⟨ha, lt_of_le_of_ne hab ?_, hb⟩
  intro he
  have hall : ∀ᵐ x ∂μ, x ∈ ({q} : Set Level) := by
    filter_upwards [hh] with x hx
    exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm
      (hx.2.trans (he.ge.trans hq.1)) (hq.2.trans (he.ge.trans hx.1))))
  have hnone : ∀ᵐ x ∂μ, x ∉ ({q} : Set Level) :=
    mem_ae_iff.mpr (by simpa using hatom q)
  have hfalse : ∀ᵐ x ∂μ, False := (hall.and hnone).mono (fun _ h => h.2 h.1)
  exact hfalse.exists.elim (fun _ hv => hv)

def occupiedMiddleMesh (μ : Measure Level) (U : ℝ)
    (hatom : ∀ q : Level, μ {q} = 0) (hU : 0 < U) : List OwnedInterval :=
  if hμ : μ = 0 then [] else
    let h := physicalOccupiedHull_ends μ hμ hatom
    middleMeshCells (essInf (fun q : Level => (q : ℝ)) μ) (essSup (fun q : Level => (q : ℝ)) μ)
      U h.1 h.2.2 hU

theorem occupiedMiddleMesh_null (μ : Measure Level) (U : ℝ)
    (hatom : ∀ q : Level, μ {q} = 0) (hU : 0 < U) :
    occupiedMiddleMesh μ U hatom hU = [] ↔ μ = 0 := by
  by_cases hμ : μ = 0
  · simp [occupiedMiddleMesh, hμ]
  · have h := physicalOccupiedHull_ends μ hμ hatom
    have hp := middleMeshCount_pos h.2.1 hU
    have hlen : (occupiedMiddleMesh μ U hatom hU).length > 0 := by
      rw [occupiedMiddleMesh, dite_eq_right hμ, middleMeshCells_length]
      exact hp
    exact iff_of_false (fun hnil => by simp [hnil] at hlen) hμ

theorem occupiedMiddleMesh_on (C : CutData) (U : ℝ)
    (hatom : ∀ q : Level, C.ambient {q} = 0) (hU : 0 < U)
    (hHull : C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ)))
    (G : ReserveGrid) (hG : G.cells = occupiedMiddleMesh C.ambient U hatom hU) :
    MiddleMesh C U G := by
  have hzero := occupiedMiddleMesh_null C.ambient U hatom hU
  refine ⟨hU, (by rw [hG]; exact hzero.symm), ?_, ?_, ?_⟩
  · rw [hG, occupiedMiddleMesh]
    split_ifs with h
    · simp [OrderedParts]
    · exact middleMeshCells_ordered
  · rw [hHull, hG, occupiedMiddleMesh, occupiedHull]
    split_ifs with h
    · ext q
      simp [listedParts]
    · exact middleMeshCells_cover (physicalOccupiedHull_ends C.ambient h hatom).2.1
  · intro hμ
    let a := essInf (fun q : Level => (q : ℝ)) C.ambient
    let b := essSup (fun q : Level => (q : ℝ)) C.ambient
    have h := physicalOccupiedHull_ends C.ambient hμ hatom
    have hc : G.cells = middleMeshCells a b U h.1 h.2.2 hU := by
      rw [hG, occupiedMiddleMesh, dite_eq_right hμ]
    refine ⟨a, b, by rw [hHull, occupiedHull, ite_eq_right hμ], h.2.1, ?_, ?_⟩
    · rw [hc, middleMeshCells_length]
      exact middleMeshCount_pos h.2.1 hU
    · intro j
      have hn : G.cells.length = middleMeshCount a b U := (congrArg List.length hc).trans middleMeshCells_length
      have hj : j.val < middleMeshCount a b U := hn ▸ j.isLt
      have hget : G.cells[j.val]'j.isLt = middleMeshCell a b U h.1 h.2.2 hU ⟨j.val, hj⟩ := by
        apply Option.some.inj
        calc
          some G.cells[j.val] = G.cells[j.val]? := (List.getElem?_eq_getElem j.isLt).symm
          _ = some (middleMeshCell a b U h.1 h.2.2 hU ⟨j.val, hj⟩) := by
            rw [congrArg (fun l : List OwnedInterval => l[j.val]?) hc]
            simp [middleMeshCells, hj]
      simp only [hget, middleMeshCell, decide_eq_true_eq, hn, true_and]
      exact ⟨middleMesh_cell_pos hU ⟨j.val, hj⟩, trivial⟩

end SKUpper
