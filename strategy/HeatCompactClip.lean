module
public import HeatCompactMeasure

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type}

mutual

  def clip (lower : ClockLevel) : (t : CompactShape X) → clocks t → clocks t
    | .leaf _, q => q
    | .fork ts, q => let r := max lower q.1; (r, clipForest r ts q.2)
  def clipForest (lower : ClockLevel) : (ts : CompactForestShape X) → forestClocks ts → forestClocks ts
    | .nil, q => q
    | .cons t ts, q => (clip lower t q.1, clipForest lower ts q.2)
end

mutual
  theorem clip_ordered (lower : ClockLevel) : (t : CompactShape X) → (q : clocks t) →
      clockOrdered lower t (clip lower t q)
    | .leaf _, _ => trivial
    | .fork ts, q => ⟨le_max_left _ _,clipForest_ordered _ ts q.2⟩
  theorem clipForest_ordered (lower : ClockLevel) : (ts : CompactForestShape X) → (q : forestClocks ts) →
      forestClockOrdered lower ts (clipForest lower ts q)
    | .nil, _ => trivial
    | .cons t ts, q => ⟨clip_ordered _ t q.1,clipForest_ordered _ ts q.2⟩
end

mutual
  theorem clip_eq : (t : CompactShape X) → (lower : ClockLevel) → (q : clocks t) →
      clockOrdered lower t q → clip lower t q = q
    | .leaf _, _, _, _ => rfl
    | .fork ts, lower, q, h => by
      have h := h
      change lower ≤ q.1 ∧ forestClockOrdered q.1 ts q.2 at h
      simp only [clip,max_eq_right h.1,clipForest_eq ts q.1 q.2 h.2]
  theorem clipForest_eq : (ts : CompactForestShape X) → (lower : ClockLevel) → (q : forestClocks ts) →
      forestClockOrdered lower ts q → clipForest lower ts q = q
    | .nil, _, _, _ => rfl
    | .cons t ts, lower, q, h => by
      have h := h
      change clockOrdered lower t q.1 ∧ forestClockOrdered lower ts q.2 at h
      simp only [clipForest,clip_eq t lower q.1 h.1,clipForest_eq ts lower q.2 h.2]
end

mutual
  theorem continuous_clip : (t : CompactShape X) → Continuous (fun p : ClockLevel × clocks t => clip p.1 t p.2)
    | .leaf _ => continuous_snd
    | .fork ts => by
      have h : Continuous (fun p : ClockLevel × (ClockLevel × forestClocks ts) => max p.1 p.2.1) :=
        continuous_fst.max (continuous_fst.comp continuous_snd)
      exact h.prodMk ((continuous_clipForest ts).comp (h.prodMk (continuous_snd.comp continuous_snd)))
  theorem continuous_clipForest : (ts : CompactForestShape X) →
      Continuous (fun p : ClockLevel × forestClocks ts => clipForest p.1 ts p.2)
    | .nil => continuous_snd
    | .cons t ts =>
      ((continuous_clip t).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_clipForest ts).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
end

mutual
  theorem shapeOf_realize : (t : CompactShape X) → (q : clocks t) →
      shapeOf (realize t q) = ⟨t,q⟩
    | .leaf A, q => by cases q; rfl
    | .fork ts, q => by
      exact congrArg
        (fun d : (u : CompactForestShape X) ×' forestClocks u =>
          (⟨.fork d.1,(q.1,d.2)⟩ : (v : CompactShape X) ×' clocks v)) (forestShapeOf_realize ts q.2)
  theorem forestShapeOf_realize : (ts : CompactForestShape X) → (q : forestClocks ts) →
      forestShapeOf (realizeForest ts q) = ⟨ts,q⟩
    | .nil, q => by cases q; rfl
    | .cons t ts, q => by
      exact congrArg₂
        (fun (d : (u : CompactShape X) ×' clocks u) (e : (v : CompactForestShape X) ×' forestClocks v) =>
          (⟨.cons d.1 e.1,(d.2,e.2)⟩ : (w : CompactForestShape X) ×' forestClocks w))
        (shapeOf_realize t q.1) (forestShapeOf_realize ts q.2)
end

mutual
  def mapClocks (φ : ClockLevel → ClockLevel) : (t : CompactShape X) → clocks t → clocks t
    | .leaf _, q => q
    | .fork ts, q => (φ q.1,mapForestClocks φ ts q.2)
  def mapForestClocks (φ : ClockLevel → ClockLevel) : (ts : CompactForestShape X) → forestClocks ts → forestClocks ts
    | .nil, q => q
    | .cons t ts, q => (mapClocks φ t q.1,mapForestClocks φ ts q.2)
end

mutual
  theorem mapClocks_ordered {φ : ClockLevel → ClockLevel} (hφ : Monotone φ) :
      (t : CompactShape X) → (a : ClockLevel) → (q : clocks t) →
      clockOrdered a t q → clockOrdered (φ a) t (mapClocks φ t q)
    | .leaf _, _, _, _ => trivial
    | .fork ts, a, q, h => by
      have h := h
      change a ≤ q.1 ∧ forestClockOrdered q.1 ts q.2 at h
      exact ⟨hφ h.1,mapForestClocks_ordered hφ ts _ _ h.2⟩
  theorem mapForestClocks_ordered {φ : ClockLevel → ClockLevel} (hφ : Monotone φ) :
      (ts : CompactForestShape X) → (a : ClockLevel) → (q : forestClocks ts) →
      forestClockOrdered a ts q → forestClockOrdered (φ a) ts (mapForestClocks φ ts q)
    | .nil, _, _, _ => trivial
    | .cons t ts, a, q, h => by
      have h := h
      change clockOrdered a t q.1 ∧ forestClockOrdered a ts q.2 at h
      exact ⟨mapClocks_ordered hφ t _ _ h.1,mapForestClocks_ordered hφ ts _ _ h.2⟩
end

mutual
  theorem continuous_mapClocks {φ : ClockLevel → ClockLevel} (hφ : Continuous φ) :
      (t : CompactShape X) → Continuous (mapClocks φ t)
    | .leaf _ => continuous_id
    | .fork ts => (hφ.comp continuous_fst).prodMk ((continuous_mapForestClocks hφ ts).comp continuous_snd)
  theorem continuous_mapForestClocks {φ : ClockLevel → ClockLevel} (hφ : Continuous φ) :
      (ts : CompactForestShape X) → Continuous (mapForestClocks φ ts)
    | .nil => continuous_id
    | .cons t ts => ((continuous_mapClocks hφ t).comp continuous_fst).prodMk
        ((continuous_mapForestClocks hφ ts).comp continuous_snd)
end

end
end SKSharp.Heat.CompactShape
