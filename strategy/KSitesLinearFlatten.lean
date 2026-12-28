module
public import WeakClock
public import KSitesLinearCell
public import KCompactRunLinearSized
public import KCompactSupportTrim

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar Multiset

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

theorem scalarOffPhysical_same_trim (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (q : ClockLevel) (T U : CompactTree (Name O))
    (hTo : T.orderedForks) (hUo : U.orderedForks)
    (hT : T.labels.Nodup) (hU : U.labels.Nodup)
    (hTM : ∀ z ∈ movingObserved a b i, z∈T.labels) (hUM : ∀ z ∈ movingObserved a b i, z∈U.labels)
    (he : T.trimKeep (fun z => z∈movingObserved a b i)=U.trimKeep (fun z => z∈movingObserved a b i)) :
    scalarOffPhysical D clock ht G i q T=scalarOffPhysical D clock ht G i q U := by
  let M := movingObserved a b i
  let x : Name O := mark i false
  let y : Name O := mark i true
  have hx : x∈M := movingObserved_mark a b i false
  have hy : y∈M := movingObserved_mark a b i true
  obtain ⟨V,hV,_,_,_,_⟩ := T.trim_selected hTo hT M ⟨x,hx⟩ hTM
  have hV' : U.trimKeep (fun z => z∈M)=some V := he.symm.trans hV
  have h1 := T.trim_pair_geometry (fun z => z∈M) V hTo hx hy
    (count_eq_one_of_mem hT (hTM x hx)) (count_eq_one_of_mem hT (hTM y hy)) hV
  have h2 := U.trim_pair_geometry (fun z => z∈M) V hUo hx hy
    (count_eq_one_of_mem hU (hUM x hx)) (count_eq_one_of_mem hU (hUM y hy)) hV'
  have hShare := h1.1.trans h2.1.symm
  have hLevel := h1.2.trans h2.2.symm
  have hR := scalarClockResponse_same_trim D clock ht G a b hG i T U hTo hUo hT hU hTM hUM he hShare
  unfold scalarOffPhysical
  rw [show T.sharedLevel (mark i false) (mark i true)=U.sharedLevel (mark i false) (mark i true) from hLevel,hR]

omit [Fintype O] in
theorem scalar_gateProduct_mul (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (q : ClockLevel)
    (F : CompactTree (Name O) → ℝ) (U : CompactTree (Name O)) :
    clockGateProduct (hardClockGate q) [(mark i false,mark i true,false),(mark j false,mark j true,true)] U *
      (scalarClockResponse D clock ht G i U*F U) =
    scalarOffPhysical D clock ht G i q U * retainedSplitTest q (mark j false) (mark j true) F U := by
  classical
  by_cases hsi : U.shareLeaf (mark i false) (mark i true) <;>
    by_cases hqi : U.sharedLevel (mark i false) (mark i true)=q <;>
    by_cases hsj : U.shareLeaf (mark j false) (mark j true) <;>
    by_cases hqj : U.sharedLevel (mark j false) (mark j true)=q <;>
    simp [clockGateProduct,clockGateFactor,hardClockGate,scalarOffPhysical,retainedSplitTest,
      scalarClockResponse,hsi,hqi,hsj,hqj]

set_option maxHeartbeats 1800000 in
theorem scalarLinearDerivativeNested_eq (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hG : IgnoresMovingPair G a b)
    (i j : ℕ) (hij : i≠j) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (hTo : T.orderedForks) (hTl : T.labels=(active ∅).val)
    (q : ClockLevel) :
    scalarLinearDerivativeNested D clock ht G a b i j μ T q=
      scalarLinearDerivative D clock ht G a b i j μ T q := by
  let w := nativeScalarWeights μ D.s
  let M := movingObserved a b i
  let R := scalarOffPhysical D clock ht G i (q:ℝ)
  let F : CompactTree (Name O) → ℝ := scalarThreeConnected (siteScalarBeta D) μ
    (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true))
  let B := retainedSplitTest q (mark j false) (mark j true) F
  unfold scalarLinearDerivativeNested scalarLinearDerivative
  change T.run w 0 (marks i) (fun U => R U * (siteScalarBeta D^2/2*U.run w 0 (marks j) B)) = _
  rw [CompactTree.run_append]
  rw [← T.run_mulConst]
  apply T.run_congr_support w ∅ measure_empty 0 (marks i) hTo
  intro U hU
  rw [←mul_assoc,mul_comm (R U) (siteScalarBeta D^2/2),mul_assoc]
  congr 1
  rw [←U.run_mulConst]
  apply U.run_congr_support_trim w ∅ measure_empty 0 (marks j) hU.1 (fun z=>z∈M)
  · intro z hz hzM
    have hm : z∈active (O := O) {i} := movingObserved_subset a b i hzM
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> exact hij.symm (Finset.mem_singleton.mp ((active_mark {i} _ _).mp hm))
  · intro V hV hTrim
    have hlU := markedTree_insert_labels T U hTl hU.2.2.1
    have hlV := markedTree_insert_second_labels U V hij hlU hV.2.2.1
    have hVU := scalarOffPhysical_same_trim D clock ht G a b hG i q U V hU.1 hV.1
      (hlU.symm ▸ (active {i}).nodup) (hlV.symm ▸ (active {i,j}).nodup)
      (fun z hz => hlU.symm ▸ movingObserved_subset a b i hz)
      (fun z hz => hlV.symm ▸ (active_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)))
          (movingObserved_subset a b i hz))
      hTrim.symm
    rw [show R U=R V from hVU]
    exact (scalar_gateProduct_mul D clock ht G i j q F V).symm

end
end SKSharp.Heat.Sites
