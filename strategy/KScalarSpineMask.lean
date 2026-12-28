module
public import KSpineDescendantGate
public import KScalarMovingTie

@[expose] public section

open MeasureTheory Set Multiset Paper SKSharp.Heat CompactTree
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem maskedScalarForest_eq_one_of_unselected (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (keep : X→Bool) (cs : CompactForest X) (h : ∀ z∈forestLabels cs,keep z=false) (x : ℝ) :
    maskedScalarForest β μ q keep cs x=1 := by
  unfold maskedScalarForest
  rw [selectForestMarks_congr keep (fun _ => false) cs h]
  exact maskedScalarForest_empty β μ q cs x

theorem maskedScalarTree_compactTransition (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a≤b) (keep : X→Bool) (T : CompactTree X)
    (hT : ∀ c cs,T=.fork c cs→b≤c) (x : ℝ) :
    compactTransition β μ a b (maskedScalarTree β μ b keep T) x=maskedScalarTree β μ a keep T x := by
  unfold maskedScalarTree
  apply scalarTree_compactTransition β hβ μ a b hab
  cases T with
  | leaf A => rintro c cs ⟨⟩
  | fork r ts =>
    intro c cs e
    have he : r=c := (CompactTree.fork.inj e).1
    exact he ▸ hT r ts rfl

theorem scalarSpineOrdered_le_cut (a : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) :
    a≤S.cut a := by
  induction S generalizing a with
  | hole => exact le_rfl
  | fork p L S R ih => exact hS.1.trans (ih p hS.2)

theorem maskedScalarTree_spine_unselected (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (S : Spine X) (hSo : scalarSpineOrdered a S)
    (keep : X→Bool) (hK : ∀ z∈S.labels,keep z=false) (T : CompactTree X)
    (hT : Sites.Before (S.cut a) T) (x : ℝ) :
    maskedScalarTree β μ a keep (S.plug T) x=maskedScalarTree β μ a keep T x := by
  induction S generalizing a x with
  | hole => rfl
  | fork p L S R ih =>
    have hp : a≤p := hSo.1
    have hL (z : X) (hz : z∈forestLabels L) : keep z=false := hK z (mem_add.mpr (.inl (mem_add.mpr (.inl hz))))
    have hR (z : X) (hz : z∈forestLabels R) : keep z=false := hK z (mem_add.mpr (.inr hz))
    have hS (z : X) (hz : z∈S.labels) : keep z=false := hK z (mem_add.mpr (.inl (mem_add.mpr (.inr hz))))
    change compactTransition β μ a p (maskedScalarForest β μ (max a p) keep (L.append (.cons (S.plug T) R))) x=_
    rw [max_eq_right hp]
    have hF (y : ℝ) : maskedScalarForest β μ p keep (L.append (.cons (S.plug T) R)) y=
        maskedScalarTree β μ p keep T y := by
      rw [maskedScalarForest_append]
      change maskedScalarForest β μ p keep L y *
        (maskedScalarTree β μ p keep (S.plug T) y*maskedScalarForest β μ p keep R y)=_
      rw [maskedScalarForest_eq_one_of_unselected β μ p keep L hL,
        maskedScalarForest_eq_one_of_unselected β μ p keep R hR,one_mul,mul_one,ih p hSo.2 hS hT]
    rw [funext hF]
    exact maskedScalarTree_compactTransition β hβ μ a p hp keep T
      (fun c cs e => (scalarSpineOrdered_le_cut p S hSo.2).trans ((hT c cs e).le)) x

theorem scalarCovariance_spine_unselected (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (S : Spine X) (hS : scalarSpineOrdered 0 S)
    (k₁ k₂ : X→Bool) (h₁ : ∀ z∈S.labels,k₁ z=false) (h₂ : ∀ z∈S.labels,k₂ z=false)
    (T : CompactTree X) (hT : Sites.Before (S.cut 0) T) :
    scalarCovariance β μ k₁ k₂ (S.plug T)=scalarCovariance β μ k₁ k₂ T := by
  unfold scalarCovariance scalarSelected
  rw [maskedScalarTree_spine_unselected β hβ μ 0 S hS k₁ h₁ T hT,
    maskedScalarTree_spine_unselected β hβ μ 0 S hS k₂ h₂ T hT,
    maskedScalarTree_spine_unselected β hβ μ 0 S hS (fun z => k₁ z || k₂ z)
      (fun z hz => by rw [h₁ z hz,h₂ z hz]; rfl) T hT]

end
end SKSharp.Scalar
