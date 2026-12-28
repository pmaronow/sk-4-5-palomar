module
public import ShortMixedScalarCurvature
public import KScalarSymbolicSlot

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

set_option maxHeartbeats 1000000

theorem spineRetime_labels (φ : ClockLevel → ClockLevel) (S : Spine X) :
    (S.retimeClocks φ).labels=S.labels := by
  induction S with
  | hole => rfl
  | fork q L S R ih => simp [Spine.retimeClocks,Spine.labels,ih]

theorem maskedScalarForest_noSelected (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (keep : X → Bool) (P : CompactForest X) (h : ∀ a∈CompactTree.forestLabels P, keep a=false) (v : ℝ) :
    maskedScalarForest β μ q keep P v=1 := by
  unfold maskedScalarForest
  rw [selectForestMarks_congr keep (fun _ => false) P h]
  exact maskedScalarForest_empty β μ q P v

theorem scalarSpineOrdered_cut_ge (a : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) :
    a≤S.cut a := by
  induction S generalizing a with
  | hole => exact le_rfl
  | fork p L S R ih => exact hS.1.trans (ih p hS.2)

theorem maskedScalarTree_plug_omit (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (K : X → Bool) (a : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S)
    (hK : ∀ z∈S.labels,K z=false) (T : CompactTree X)
    (hT : ∀ r P, T = .fork r P → S.cut a≤r) (v : ℝ) :
    maskedScalarTree β μ a K (S.plug T) v=maskedScalarTree β μ a K T v := by
  induction S generalizing a v with
  | hole => rfl
  | fork p L S R ih =>
    have ha : a≤p := hS.1
    have hLa (z : X) (hz : z∈CompactTree.forestLabels L) : K z=false := by
      apply hK
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hz)))
    have hSa (z : X) (hz : z∈S.labels) : K z=false := by
      apply hK
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hz)))
    have hRa (z : X) (hz : z∈CompactTree.forestLabels R) : K z=false := by
      apply hK
      exact Multiset.mem_add.mpr (.inr hz)
    have hFun (x : ℝ) : maskedScalarForest β μ p K (L.append (.cons (S.plug T) R)) x =
        maskedScalarTree β μ p K T x := by
      rw [maskedScalarForest_append]
      change maskedScalarForest β μ p K L x *
        (maskedScalarTree β μ p K (S.plug T) x*maskedScalarForest β μ p K R x)=_
      rw [maskedScalarForest_noSelected β μ p K L hLa,maskedScalarForest_noSelected β μ p K R hRa,
        ih p hS.2 hSa hT,one_mul,mul_one]
    change compactTransition β μ a p
      (maskedScalarForest β μ (max a p) K (L.append (.cons (S.plug T) R))) v=_
    rw [max_eq_right ha,funext hFun,maskedTree_compactTransition β hβ μ a p ha K T]
    intro r P hr
    exact (scalarSpineOrdered_cut_ge p S hS.2).trans (hT r P hr)

theorem scalarSelected_plug_omit (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (K : X → Bool) (S : Spine X) (hK : ∀ z∈S.labels,K z=false) (T : CompactTree X)
    (ho : (S.plug T).orderedForks) :
    scalarSelected β μ K (S.plug T)=scalarSelected β μ K T := by
  obtain ⟨hS,hT⟩ := S.ordered_plug_split 0 T (Deletion.from_strict ho)
  have hRoot (r : ClockLevel) (P : CompactForest X) (hr : T = .fork r P) : S.cut 0≤r := by
    rw [hr] at hT
    exact hT.1
  exact maskedScalarTree_plug_omit β hβ μ K 0 S hS hK T hRoot 0

theorem scalarThreeConnected_plug_omit (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B C : X → Bool) (S : Spine X) (hK : ∀ z∈S.labels,A z=false ∧ B z=false ∧ C z=false)
    (T : CompactTree X) (ho : (S.plug T).orderedForks) :
    scalarThreeConnected β μ A B C (S.plug T)=scalarThreeConnected β μ A B C T := by
  have hABC (z : X) (hz : z∈S.labels) : ((A z || B z) || C z)=false := by simp [(hK z hz).1,(hK z hz).2.1,(hK z hz).2.2]
  have hAB (z : X) (hz : z∈S.labels) : (A z || B z)=false := by simp [(hK z hz).1,(hK z hz).2.1]
  have hAC (z : X) (hz : z∈S.labels) : (A z || C z)=false := by simp [(hK z hz).1,(hK z hz).2.2]
  have hBC (z : X) (hz : z∈S.labels) : (B z || C z)=false := by simp [(hK z hz).2.1,(hK z hz).2.2]
  unfold scalarThreeConnected
  rw [scalarSelected_plug_omit β hβ μ _ S hABC T ho,scalarSelected_plug_omit β hβ μ _ S hAB T ho,
    scalarSelected_plug_omit β hβ μ _ S hAC T ho,scalarSelected_plug_omit β hβ μ _ S hBC T ho,
    scalarSelected_plug_omit β hβ μ A S (fun z hz => (hK z hz).1) T ho,
    scalarSelected_plug_omit β hβ μ B S (fun z hz => (hK z hz).2.1) T ho,
    scalarSelected_plug_omit β hβ μ C S (fun z hz => (hK z hz).2.2) T ho]

end
end SKSharp.Scalar
