module
public import HeatGridCompact
public import HeatRankLimit
public import HeatSKSchedule

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical ENNReal

namespace SKSharp.Heat
noncomputable section

open SpinGlass.Targets QuantitativePaper Paper

structure GridNodes where
  nodes : Finset ClockLevel
  zero_mem : (0 : ClockLevel) ∈ nodes
  one_mem : (1 : ClockLevel) ∈ nodes

namespace GridNodes
variable (S : GridNodes)

abbrev height : ℕ := S.nodes.card

theorem height_ge : 2 ≤ S.height := by
  have h : ({0,1} : Finset ClockLevel) ⊆ S.nodes := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact S.zero_mem
    · exact S.one_mem
  simpa using Finset.card_le_card h

abbrev index : Fin S.height ↪o ClockLevel := S.nodes.orderEmbOfFin rfl

theorem index_mem (i : Fin S.height) : S.index i ∈ S.nodes :=
  (S.nodes.orderIsoOfFin rfl i).property

theorem exists_index {q : ClockLevel} (hq : q ∈ S.nodes) : ∃ i, S.index i = q := by
  let e := S.nodes.orderIsoOfFin rfl
  refine ⟨e.symm ⟨q,hq⟩,?_⟩
  change (e (e.symm _)).val = _
  simp

def upward (i : ℕ) : ClockLevel :=
  S.index ⟨min (i-1) (S.height-1), by have h := S.height_ge; omega⟩

theorem upward_mem (i : ℕ) : S.upward i ∈ S.nodes := S.index_mem _

theorem upward_mono : Monotone S.upward := fun _ _ h =>
  S.index.monotone (min_le_min_right _ (Nat.sub_le_sub_right h 1))

theorem upward_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ S.height) :
    S.upward i < S.upward j := by
  apply S.index.strictMono
  change min (i-1) (S.height-1) < min (j-1) (S.height-1)
  omega

theorem upward_index {i : ℕ} (hi : 0 < i) (hS : i ≤ S.height) :
    S.upward i = S.index ⟨i-1,by omega⟩ := by
  unfold upward
  congr 1
  exact Fin.ext (min_eq_left (by omega))

theorem upward_one : S.upward 1 = 0 := by
  obtain ⟨i,hi⟩ := S.exists_index S.zero_mem
  apply le_antisymm
  · rw [← hi]
    apply S.index.monotone
    change min (1-1) _ ≤ i.val
    simp
  · exact (S.upward 1).property.1

theorem upward_zero : S.upward 0 = 0 := by
  rw [← S.upward_one]
  rfl

theorem upward_height : S.upward S.height = 1 := by
  obtain ⟨i,hi⟩ := S.exists_index S.one_mem
  apply le_antisymm (show S.upward S.height ≤ (1:ClockLevel) from (S.upward S.height).property.2)
  rw [← hi]
  apply S.index.monotone
  change i.val ≤ min (S.height-1) (S.height-1)
  have := i.isLt
  omega

def clock (h : ℕ) : ClockLevel := S.upward (S.height+1-h)

theorem clock_antitone : Antitone S.clock := fun _ _ h =>
  S.upward_mono (Nat.sub_le_sub_left h _)

theorem clock_strict {h j : ℕ} (hh : 0 < h) (hj : h < j) (hS : j ≤ S.height) :
    S.clock j < S.clock h := by
  apply S.upward_strict <;> omega

theorem clock_one : S.clock 1 = 1 := by
  rw [clock,Nat.add_sub_cancel,S.upward_height]

theorem clock_height : S.clock S.height = 0 := by
  rw [clock,show S.height+1-S.height=1 by omega,S.upward_one]

theorem clock_mem (h : ℕ) : S.clock h ∈ S.nodes := S.upward_mem _

theorem clock_index {h : ℕ} (hh : 0 < h) (hS : h ≤ S.height) :
    S.clock h = S.index ⟨S.height-h,by omega⟩ := by
  unfold clock
  rw [S.upward_index (by omega) (by omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem exists_clock {q : ClockLevel} (hq : q ∈ S.nodes) :
    ∃ h, 0 < h ∧ h ≤ S.height ∧ S.clock h = q := by
  obtain ⟨i,hi⟩ := S.exists_index hq
  have h := i.isLt
  refine ⟨S.height-i.val,by omega,by omega,?_⟩
  rw [S.clock_index (by omega) (by omega),← hi]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem outside_gap {h : ℕ} (hh : 0 < h) (hS : h < S.height) {q : ClockLevel} (hq : q ∈ S.nodes) :
    q ∉ Ioo (S.clock (h+1)) (S.clock h) := by
  obtain ⟨i,hi⟩ := S.exists_index hq
  rw [← hi,S.clock_index (by omega : 0 < h+1) (by omega : h+1 ≤ S.height),S.clock_index hh hS.le]
  intro hp
  have hl := S.index.lt_iff_lt.mp hp.1
  have hu := S.index.lt_iff_lt.mp hp.2
  change S.height-(h+1) < i.val at hl
  change i.val < S.height-h at hu
  omega

end GridNodes
end
end SKSharp.Heat
