module
public import HeatCompactMeasure

@[expose] public section

open MeasureTheory Filter Multiset
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type} {L : Type*} {l : Filter L}

structure TreeTests (l : Filter L) (X : Type) where
  grid : L → CompactTree X → ℝ
  limit : CompactTree X → ℝ
  measurable : ∀ k t, Measurable (fun q : clocks t => grid k (realize t q))
  bounded : ∀ m, ∃ C ≥ 0, ∀ k t, t.size ≤ m → ‖grid k t‖ ≤ C
  converge : ∀ t {q : L → clocks t} {Q : clocks t}, clockTendsto l t q Q →
    Tendsto (fun k => grid k (realize t (q k))) l (𝓝 (limit (realize t Q)))

structure ForestTests (l : Filter L) (X : Type) where
  grid : L → CompactForest X → ℝ
  limit : CompactForest X → ℝ
  measurable : ∀ k ts, Measurable (fun q : forestClocks ts => grid k (realizeForest ts q))
  bounded : ∀ m, ∃ C ≥ 0, ∀ k ts, ts.size ≤ m → ‖grid k ts‖ ≤ C
  converge : ∀ ts {q : L → forestClocks ts} {Q : forestClocks ts}, forestClockTendsto l ts q Q →
    Tendsto (fun k => grid k (realizeForest ts (q k))) l (𝓝 (limit (realizeForest ts Q)))

namespace TreeTests

def fork (F : TreeTests l X) {q : L → ClockLevel} {Q : ClockLevel} (hq : Tendsto q l (𝓝 Q)) : ForestTests l X where
  grid k ts := F.grid k (.fork (q k) ts)
  limit ts := F.limit (.fork Q ts)
  measurable k ts := by
    let φ : forestClocks ts → clocks (.fork ts) := fun r => (q k,r)
    have hφ : Measurable φ := measurable_const.prodMk measurable_id
    exact (F.measurable k (.fork ts)).comp hφ
  bounded m := by
    obtain ⟨C,hC,h⟩ := F.bounded (1+m)
    exact ⟨C,hC,fun k ts ht => h k (.fork (q k) ts) (Nat.add_le_add_left ht 1)⟩
  converge ts q' Q' hr := F.converge (.fork ts) (q := fun k => (q k,q' k)) (Q := (Q,Q')) ⟨hq,hr⟩

def birthShape (t : CompactShape X) (x : X) : CompactShape X := .fork (.cons t (.cons (.leaf (x ::ₘ 0)) .nil))

def birthClocks (t : CompactShape X) (x : X) (q : clocks t) (r : ClockLevel) : clocks (birthShape t x) :=
  (r,(q,((),())))

theorem birth_measurable (F : TreeTests l X) (k : L) (t : CompactShape X) (q : clocks t) (x : X) :
    Measurable (fun r => F.grid k (CompactTree.branchAt r x (realize t q))) := by
  let φ := birthClocks t x q
  have hφ : Measurable φ := measurable_id.prodMk measurable_const
  exact (F.measurable k (birthShape t x)).comp hφ

theorem birth_converge (F : TreeTests l X) (t : CompactShape X) {q : L → clocks t} {Q : clocks t}
    (hq : clockTendsto l t q Q) {r : L → ClockLevel} {R : ClockLevel} (hr : Tendsto r l (𝓝 R)) (x : X) :
    Tendsto (fun k => F.grid k (CompactTree.branchAt (r k) x (realize t (q k)))) l
      (𝓝 (F.limit (CompactTree.branchAt R x (realize t Q)))) := by
  have h : clockTendsto l (birthShape t x) (fun k => birthClocks t x (q k) (r k)) (birthClocks t x Q R) :=
    ⟨hr,hq,trivial,trivial⟩
  exact F.converge (birthShape t x) h

theorem forkBirth_converge (F : TreeTests l X) (ts : CompactForestShape X)
    {q : L → forestClocks ts} {Q : forestClocks ts} (hq : forestClockTendsto l ts q Q)
    {r : L → ClockLevel} {R : ClockLevel} (hr : Tendsto r l (𝓝 R)) (x : X) :
    Tendsto (fun k => F.grid k (.fork (r k) (.cons (CompactTree.twig x) (realizeForest ts (q k))))) l
      (𝓝 (F.limit (.fork R (.cons (CompactTree.twig x) (realizeForest ts Q))))) :=
  F.converge (.fork (.cons (.leaf (x ::ₘ 0)) ts))
    (q := fun k => (r k,((),q k))) (Q := (R,((),Q))) ⟨hr,trivial,hq⟩

end TreeTests

namespace ForestTests

def head (F : ForestTests l X) (ts : CompactForestShape X) {q : L → forestClocks ts} {Q : forestClocks ts}
    (hq : forestClockTendsto l ts q Q) : TreeTests l X where
  grid k t := F.grid k (.cons t (realizeForest ts (q k)))
  limit t := F.limit (.cons t (realizeForest ts Q))
  measurable k t := by
    let φ : clocks t → forestClocks (.cons t ts) := fun r => (r,q k)
    have hφ : Measurable φ := measurable_id.prodMk measurable_const
    exact (F.measurable k (.cons t ts)).comp hφ
  bounded m := by
    obtain ⟨C,hC,h⟩ := F.bounded (m+forestSize ts)
    refine ⟨C,hC,fun k t ht => h k (.cons t (realizeForest ts (q k))) ?_⟩
    simp only [CompactForest.size,forestSize_realize]
    exact Nat.add_le_add_right ht _
  converge t q' Q' hr := F.converge (.cons t ts) (q := fun k => (q' k,q k)) (Q := (Q',Q)) ⟨hr,hq⟩

def tail (F : ForestTests l X) (t : CompactShape X) {q : L → clocks t} {Q : clocks t}
    (hq : clockTendsto l t q Q) : ForestTests l X where
  grid k ts := F.grid k (.cons (realize t (q k)) ts)
  limit ts := F.limit (.cons (realize t Q) ts)
  measurable k ts := by
    let φ : forestClocks ts → forestClocks (.cons t ts) := fun r => (q k,r)
    have hφ : Measurable φ := measurable_const.prodMk measurable_id
    exact (F.measurable k (.cons t ts)).comp hφ
  bounded m := by
    obtain ⟨C,hC,h⟩ := F.bounded (t.size+m)
    refine ⟨C,hC,fun k ts ht => h k (.cons (realize t (q k)) ts) ?_⟩
    simp only [CompactForest.size,size_realize]
    exact Nat.add_le_add_left ht _
  converge ts q' Q' hr := F.converge (.cons t ts) (q := fun k => (q k,q' k)) (Q := (Q,Q')) ⟨hq,hr⟩

end ForestTests
end
end SKSharp.Heat
