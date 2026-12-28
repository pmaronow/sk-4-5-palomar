module
public import UQScalarSingleton
public import KSitesScalarMask
public import HeatTwoRaw

@[expose] public section

open MeasureTheory Set Multiset Paper FRSB SKUpper
open SKSharp.Heat SKSharp.Scalar SKSharp.Thermal SKSharp.Cavity CompactShape CompactTree MarkedNames
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Type}

theorem scalarThreeConnected_from_marginal_bounds (β : ℝ) (μ : Paper.ParisiMeasure)
    (T : CompactTree X) (A B C : X → Bool) {b : ℝ}
    (hA : |scalarSelected β μ A T| ≤ b) (hB : |scalarSelected β μ B T| ≤ b)
    (hC : |scalarSelected β μ C T| ≤ b)
    (hABC : |scalarSelected β μ (fun z => (A z || B z) || C z) T| ≤ b) :
    |scalarThreeConnected β μ A B C T| ≤ 6*b := by
  let P (keep : X → Bool) := scalarSelected β μ keep T
  let AB := fun z => A z || B z
  let AC := fun z => A z || C z
  let BC := fun z => B z || C z
  let ABC := fun z => (A z || B z) || C z
  have h (keep) : |P keep| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le (scalarSelected_bound β μ keep T)
  have h₁ : |P A*P BC| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h BC)).trans hA
  have h₂ : |P B*P AC| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h AC)).trans hB
  have h₃ : |P AB*P C| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h AB)).trans hC
  have h₄ : |2*(P A*P B*P C)| ≤ 2*b := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left (((mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h C)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (h B))).trans hA) (by norm_num)
  have h₀ : |P ABC-P A*P BC-P B*P AC-P AB*P C| ≤ b+b+b+b :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hABC h₁)) h₂)) h₃)
  exact ((abs_add_le _ _).trans (add_le_add h₀ h₄)).trans_eq (by ring)

end
end SKSharp.UpperFlank

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.UpperFlank Placement

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {O : Type} [Fintype O] {n k : ℕ}

theorem scalarFactor_distinct_prescribed_price (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (a b : O) (hab : a ≠ b) (i j : ℕ) (hij : i ≠ j)
    (V : CompactTree (Name O)) (hV : V.forward 0) (hn : V.labels = (active {i,j}).val)
    (ho : (V.retimeClocks Q.levelClock).orderedForks)
    (S : Spine (Name O)) (hS : scalarSpineOrdered 0 S) (q : ClockLevel) (hCut : S.cut 0 ≤ q)
    (T : Fin k → CompactTree (Name O)) (he : V.retimeClocks Q.levelClock = S.plug (indexedFork q T))
    {r s : Fin k} (hrs : r ≠ s)
    {v : ℝ} (hv : (q:ℝ) ≤ v)
    (hOld : ¬(V.retimeClocks Q.levelClock).shareLeaf (Sum.inl a) (Sum.inl b) ∧
      ((V.retimeClocks Q.levelClock).sharedLevel (Sum.inl a) (Sum.inl b):ℝ) ≤ v)
    (hI : ¬(V.retimeClocks Q.levelClock).shareLeaf (markLeft i) (markRight i) ∧
      ((V.retimeClocks Q.levelClock).sharedLevel (markLeft i) (markRight i):ℝ) ≤ v)
    (hJ : ¬(V.retimeClocks Q.levelClock).shareLeaf (markLeft j) (markRight j) ∧
      ((V.retimeClocks Q.levelClock).sharedLevel (markLeft j) (markRight j):ℝ) ≤ v) :
    let keep := fun z => (keepPair (Sum.inl a) (Sum.inl b) z || keepPair (markLeft i) (markRight i) z)
      || keepPair (markLeft j) (markRight j) z
    ((T r).labels.filter (fun x => keep x=true)).card = 1 →
    ((T s).labels.filter (fun x => keep x=true)).card = 1 →
    |scalarFactor Q μ (pair a b) {i,j} V| ≤ 6*(Q.scalarRate*v) := by
  intro keep hr hs
  let U := V.retimeClocks Q.levelClock
  let m := μ.map Q.levelClock
  let β := Real.sqrt Q.scalarRate
  have hβ := (Real.sqrt_pos.mpr Q.scalarRate_pos).ne'
  have hRate : β^2 = Q.scalarRate := Real.sq_sqrt Q.scalarRate_pos.le
  have hnU : U.labels = (active {i,j}).val := (CompactTree.retime_labels _ _).trans hn
  have hNodup : U.labels.Nodup := hnU.symm ▸ (active {i,j}).nodup
  have hPair {x y : Name O} (hne : x ≠ y) (hx : x ∈ U.labels) (hy : y ∈ U.labels)
      (hNo : ¬U.shareLeaf x y) (hz : (U.sharedLevel x y:ℝ) ≤ v) :
      |scalarSelected β m (keepPair x y) U| ≤ Q.scalarRate*v := by
    have hGamma := gamma_small_level β hβ m (U.sharedLevel x y)
    unfold scalarSelected
    rw [maskedScalarTree_pair_gamma β hβ m U ho hNodup hne hx hy hNo,abs_of_nonneg hGamma.1]
    exact hGamma.2.trans (by rw [hRate]; exact mul_le_mul_of_nonneg_left hz Q.scalarRate_pos.le)
  have hOldA : Sum.inl a ∈ U.labels := hnU.symm ▸ active_original _ a
  have hOldB : Sum.inl b ∈ U.labels := hnU.symm ▸ active_original _ b
  have hMember (l : ℕ) (h : l ∈ ({i,j}:Labels)) (b : Bool) : mark l b ∈ U.labels :=
    hnU.symm ▸ (active_mark {i,j} l b).mpr h
  rw [scalarFactor_two_selected Q μ a b hab i j hij V hV hn]
  refine scalarThreeConnected_from_marginal_bounds _ _ _ _ _ _
    (hPair (fun e => hab (Sum.inl.inj e)) hOldA hOldB hOld.1 hOld.2)
    (hPair (mark_distinct i) (hMember i (Finset.mem_insert_self ..) false)
      (hMember i (Finset.mem_insert_self ..) true) hI.1 hI.2)
    (hPair (mark_distinct j) (hMember j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) false)
      (hMember j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) true) hJ.1 hJ.2) ?_
  change |scalarSelected β m keep U| ≤ Q.scalarRate*v
  rw [show U = S.plug (indexedFork q T) from he]
  exact (maskedFork_two_odd_bound β hβ m S hS hCut T keep hrs
    (maskedScalarTree_single β hβ m q (T r) keep hr)
    (maskedScalarTree_single β hβ m q (T s) keep hs)).trans
    ((gamma_small_level β hβ m q).2.trans (by rw [hRate]; exact mul_le_mul_of_nonneg_left hv Q.scalarRate_pos.le))

end
end SKSharp.Heat.Sites
