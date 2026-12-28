module
public import KCompactRetimingTrim
public import KScalarNativeWeights

@[expose] public section

open MeasureTheory Set Paper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

private theorem mapClock_Ioo_preimage (φ : ClockLevel → ClockLevel) (hm : StrictMono φ) (a b : ClockLevel) :
    φ ⁻¹' Ioo (φ a) (φ b) = Ioo a b := by
  ext r
  exact and_congr (hm.lt_iff_lt) (hm.lt_iff_lt)

private theorem mapClock_Ioc_preimage (φ : ClockLevel → ClockLevel) (hm : StrictMono φ) (a b : ClockLevel) :
    φ ⁻¹' Ioc (φ a) (φ b) = Ioc a b := by
  ext r
  exact and_congr (hm.lt_iff_lt) (hm.le_iff_le)

private theorem signedEdge_map (φ : ClockLevel → ClockLevel) (hφ : MeasurableEmbedding φ)
    (ν : Measure ClockLevel) (I : Set ClockLevel) (hI : MeasurableSet I)
    (f : CompactTree X → ℝ) (T : CompactTree X) (x : X) :
    (∫ r in φ ⁻¹' I, f ((CompactTree.branchAt r x T).retimeClocks φ) ∂ν) =
      ∫ r in I, f (CompactTree.branchAt r x (T.retimeClocks φ)) ∂ν.map φ := by
  rw [Measure.restrict_map hφ.measurable hI,hφ.integral_map]
  simp only [CompactTree.retimeBranch]

structure PushesSignedWeights (φ : ClockLevel → ClockLevel) (w W : CompactWeights) : Prop where
  embedding : MeasurableEmbedding φ
  monotone : StrictMono φ
  top : φ 1 = 1
  free : W.free = w.free.map φ
  left : ∀ r, W.left (φ r) = w.left r
  right : ∀ r, W.right (φ r) = w.right r

namespace PushesSignedWeights

variable {φ : ClockLevel → ClockLevel} {w W : CompactWeights}

mutual
  theorem choose (h : PushesSignedWeights φ w W) (x : X) (a : ClockLevel) (T : CompactTree X)
      (f : CompactTree X → ℝ) :
      T.choose w x a (fun U => f (U.retimeClocks φ)) =
        (T.retimeClocks φ).choose W x (φ a) f := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choose,CompactTree.retimeClocks,h.free]
      have hI : φ ⁻¹' Ioc (φ a) (1:ClockLevel) = Ioc a 1 := by
        rw [←h.top,mapClock_Ioc_preimage φ h.monotone,h.top]
      have he := signedEdge_map φ h.embedding w.free (Ioc (φ a) 1) measurableSet_Ioc f (CompactTree.leaf A) x
      rw [hI] at he
      rw [he]
      rfl
    | fork q cs =>
      simp only [CompactTree.choose,CompactTree.retimeClocks]
      rw [chooseForest h x q cs (fun ds => f (.fork (φ q) ds))]
      have he := signedEdge_map φ h.embedding w.free (Ioo (φ a) (φ q)) measurableSet_Ioo f
        (CompactTree.fork q cs) x
      rw [mapClock_Ioo_preimage φ h.monotone] at he
      rw [he]
      simp only [h.free,h.left,h.right,CompactTree.retimeClocks,CompactForest.retimeClocks,
        CompactForest.retimeLength,CompactTree.retimeTwig]
  termination_by structural T

  theorem chooseForest (h : PushesSignedWeights φ w W) (x : X) (a : ClockLevel) (cs : CompactForest X)
      (f : CompactForest X → ℝ) :
      CompactTree.chooseChildren w x a cs (fun ds => f (ds.retimeClocks φ)) =
        CompactTree.chooseChildren W x (φ a) (cs.retimeClocks φ) f := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks,CompactTree.chooseChildren]
      rw [choose h x a T (fun U => f (.cons U (ts.retimeClocks φ))),
        chooseForest h x a ts (fun us => f (.cons (T.retimeClocks φ) us))]
  termination_by structural cs
end

theorem run (h : PushesSignedWeights φ w W) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f : CompactTree X → ℝ) :
    T.run w a xs (fun U => f (U.retimeClocks φ)) = (T.retimeClocks φ).run W (φ a) xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [CompactTree.run]
    simp_rw [ih]
    exact h.choose x a T (fun U => U.run W (φ a) xs f)

theorem ofFree (φ : ClockLevel → ClockLevel) (hφ : Continuous φ) (hm : StrictMono φ) (h1 : φ 1 = 1)
    (s : ℝ) (ν : Measure ClockLevel) :
    PushesSignedWeights φ (.ofFree s ν) (.ofFree s (ν.map φ)) where
  embedding := (hφ.isClosedEmbedding hm.injective).measurableEmbedding
  monotone := hm
  top := h1
  free := rfl
  left := fun q => by
    change s+(ν.map φ).real (Iio (φ q)) = s+ν.real (Iio q)
    have he : φ ⁻¹' Iio (φ q) = Iio q := Set.ext fun r => hm.lt_iff_lt
    rw [map_measureReal_apply hφ.measurable measurableSet_Iio,he]
  right := fun q => by
    change s+(ν.map φ).real (Iic (φ q)) = s+ν.real (Iic q)
    have he : φ ⁻¹' Iic (φ q) = Iic q := Set.ext fun r => hm.le_iff_le
    rw [map_measureReal_apply hφ.measurable measurableSet_Iic,he]

end PushesSignedWeights

end
end SKSharp.Heat
