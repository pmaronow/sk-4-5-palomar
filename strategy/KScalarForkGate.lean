module
public import KScalarMovingFork

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical BigOperators Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type} {n : ℕ}

theorem maskedTree_compactTransition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : ClockLevel) (hab : a ≤ b) (keep : X → Bool) (T : CompactTree X)
    (hT : ∀ c cs, T = .fork c cs → b ≤ c) (x : ℝ) :
    compactTransition β μ a b (maskedScalarTree β μ b keep T) x = maskedScalarTree β μ a keep T x := by
  apply scalarTree_compactTransition β hβ μ a b hab (selectTreeMarks keep T) _ x
  intro r ds hr
  cases T with
  | leaf A => cases hr
  | fork c cs =>
    change CompactTree.fork c (selectForestMarks keep cs) = CompactTree.fork r ds at hr
    rw [←(CompactTree.fork.inj hr).1]
    exact hT c cs rfl

theorem maskedTree_indexedFork_enter (β : ℝ) (μ : Paper.ParisiMeasure)
    (a q : ClockLevel) (haq : a ≤ q) (keep : X → Bool) (T : Fin n → CompactTree X) (x : ℝ) :
    maskedScalarTree β μ a keep (indexedFork q T) x =
      compactTransition β μ a q (fun y => ∏ i, maskedScalarTree β μ q keep (T i) y) x := by
  change scalarTreeValue β μ a (.fork q (selectForestMarks keep (indexedForest T))) x = _
  simp only [scalarTreeValue,max_eq_right haq,←maskedForest_indexed β μ q keep T]
  rfl

set_option maxHeartbeats 900000 in

theorem hasDerivAt_maskedIndexedFork_analytic (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : ClockLevel) (T : Fin n → CompactTree X) (hT : ∀ i r cs, T i = .fork r cs → c ≤ r)
    (keep : X → Bool) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
    HasDerivAt (fun u => maskedScalarTree β μ a keep (indexedFork (kernelLevel u) T) x)
      (indexedPayoffVelocity β μ a (kernelLevel t) (kernelLevel t) c
        (fun i => scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))) x) t := by
  let V (i : Fin n) := maskedScalarTree β μ c keep (T i)
  let j (i : Fin n) := scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))
  have hF (u : ℝ) (hu : u ∈ Ioo (a:ℝ) (c:ℝ)) :
      indexedPayoffMean β μ a c V x u = maskedScalarTree β μ a keep (indexedFork (kernelLevel u) T) x := by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans hu.1.le,hu.2.le.trans c.property.2⟩
    have hp : kernelLevel u = ⟨u,hu'⟩ := projIcc_of_mem zero_le_one hu'
    have hp' : (kernelLevel u:ℝ) = u := by rw [hp]
    have ha : a ≤ kernelLevel u := by change (a:ℝ) ≤ kernelLevel u; rw [hp']; exact hu.1.le
    have hc : kernelLevel u ≤ c := by change (kernelLevel u:ℝ) ≤ c; rw [hp']; exact hu.2.le
    have hm := indexedPayoffMean_eval β μ a (kernelLevel u) c ha V x
    rw [hp'] at hm
    rw [hm,maskedTree_indexedFork_enter β μ a (kernelLevel u) ha keep T x]
    exact congrArg (fun H => compactTransition β μ a (kernelLevel u) H x) (funext fun y =>
      Finset.prod_congr rfl fun i _ => maskedTree_compactTransition β hβ μ _ c hc keep (T i) (hT i) y)
  have heq : (fun u => maskedScalarTree β μ a keep (indexedFork (kernelLevel u) T) x) =ᶠ[𝓝 t]
      indexedPayoffMean β μ a c V x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (hF u hu).symm
  exact (hasDerivAt_indexedPayoffMean β hβ μ a c j x ht).congr_of_eventuallyEq heq

set_option maxHeartbeats 1250000 in

theorem hasDerivAt_maskedIndexedFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a c lower : ClockLevel)
    {t : ℝ} (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) (q : ClockLevel) (hq : (q:ℝ) = t)
    (hμq : (μ:Measure Paper.Overlap) {q} = 0)
    (T : Fin n → CompactTree X) (hT : ∀ i r cs, T i = .fork r cs → c ≤ r)
    (hAfter : ∀ i, (T i).forksAfter q) (hOrd : ∀ i, CompactTree.orderedForest q (.cons (T i) .nil))
    (o p : X) (hop : o ≠ p) (ho : ∀ i, o ∉ (T i).labels) (hp : ∀ i, p ∉ (T i).labels)
    (keep : X → Bool) (hko : keep o = true) (hkp : keep p = true) (x : ℝ) :
    HasDerivAt (fun u => maskedScalarTree β μ a keep (indexedFork (kernelLevel u) T) x)
      (β^2/2*compactTransition β μ a q (fun y =>
        CompactTree.run (nativeScalarWeights μ s) lower [o,p] (indexedFork q T)
          (retainedSplitTest q o p (fun U => maskedScalarTree β μ q keep U y))) x) t := by
  let V (i : Fin n) := maskedScalarTree β μ c keep (T i)
  let j (i : Fin n) := scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))
  have hπq : kernelLevel t = q := by
    rw [←hq,kernelLevel,projIcc_of_mem zero_le_one q.property]
  have haq : a ≤ q := by change (a:ℝ) ≤ q; rw [hq]; exact ht.1.le
  have hqc : q ≤ c := by change (q:ℝ) ≤ c; rw [hq]; exact ht.2.le
  have hq1 : q < 1 := by change (q:ℝ)<1; rw [hq]; exact ht.2.trans_le c.property.2
  have hD (i : Fin n) (v : ℝ) : payoffDerivative β μ (j i) q (max q c) v =
      (scalarTreePayoffJet β hβ μ q (selectTreeMarks keep (T i))).first v := by
    have hd := hasDerivAt_compactTransition β hβ μ q c hqc (j i).hasFirst (j i).bounded (j i).firstBounded v
    have he : compactTransition β μ q c (V i) = maskedScalarTree β μ q keep (T i) :=
      funext (maskedTree_compactTransition β hβ μ q c hqc keep (T i) (hT i))
    change HasDerivAt (compactTransition β μ q c (V i)) _ _ at hd
    rw [he] at hd
    rw [max_eq_right hqc]
    exact hd.unique ((scalarTreePayoffJet β hβ μ q (selectTreeMarks keep (T i))).hasFirst v)
  have hTg (v : ℝ) : indexedPayoffDensity β μ q c j v =
      β^2/2*CompactTree.run (nativeScalarWeights μ s) lower [o,p] (indexedFork q T)
        (retainedSplitTest q o p (fun U => maskedScalarTree β μ q keep U v)) := by
    rw [scalarRun_retained_indexed_masked_all β hβ μ s hs hμ lower q hq1 hμq T o p hop ho hp hAfter hOrd keep v]
    simp only [indexedPayoffDensity,maskedChildSlope,hko,hkp,ite_true,hD]
    apply congrArg ((β^2/2) * ·)
    congr 1
    funext i
    exact maskedTree_compactTransition β hβ μ q c hqc keep (T i) (hT i) v
  have he := hasDerivAt_maskedIndexedFork_analytic β hβ μ a c T hT keep x ht
  rw [hπq,indexedPayoffVelocity,funext hTg,compactTransition_mulConst] at he
  exact he

end
end SKSharp.Scalar
