module
public import WeakClock
public import SitesMovingRow
public import HeatWorldMoment
public import HeatPhysicalPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree MarkedNames Cavity Spine
open SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

def productReplicaPower (j : ℕ) (T : CompactTree (Name O)) (i : ℕ) : ℝ :=
  if T.shareLeaf (mark i false) (mark i true) then 0 else replicaMoment D (T.sharedLevel (mark i false) (mark i true)) 1 j

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fluctuationPower_read (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    {i : ℕ} (hi : i∈A) {j : ℕ} (hj : j≠0) :
    T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun z => |markedFluctuation D i T z|^j)=
      productReplicaPower D j T i := by
  let M := active (O := O) A
  let x : Name O := mark i false
  let y : Name O := mark i true
  let q := T.sharedLevel (mark i false) (mark i true)
  have hx : x∈M := (active_mark A i false).mpr hi
  have hy : y∈M := (active_mark A i true).mpr hi
  by_cases hs : T.shareLeaf x y
  · unfold productReplicaPower CompactTree.namedEval
    change T.shareLeaf (mark i false) (mark i true) at hs
    simp only [ite_eq_left hs,markedFluctuation,abs_zero,zero_pow hj,integral_zero]
  unfold productReplicaPower
  rw [ite_eq_right hs]
  have hD : T.labels.Nodup := hT ▸ M.nodup
  have hRead := namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hD (mark_distinct i) (hT ▸ hx) (hT ▸ hy)
    hs (localPower D q 1 j) M hx hy
  have e := Sites.forward 0 T (Deletion.from_strict ho)
  unfold namedTrialEndpoint endpointValue at hRead
  dsimp only at hRead
  rw [CompactShape.clip_eq _ _ _ e,mapClocks_id] at hRead
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s
    (fun z => |markedFluctuation D i T z|^j)=∫ ω,localPower D q 1 j ω.2 ∂replicaLaw D q
  refine Eq.trans ?_ hRead
  unfold CompactTree.namedEval
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx,read_mem _ hy]
  unfold markedFluctuation localPower atPair
  change ¬T.shareLeaf (mark i false) (mark i true) at hs
  dsimp only
  rw [ite_eq_right hs,div_one]

set_option maxHeartbeats 1150000 in
theorem productMoment_abs_le_replicaPowers (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (F : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0≤C) (hF : ∀ z, |F z|≤C)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    (hA : A.Nonempty) :
    |productMoment D hρ.1 F A T|≤C*∑ i ∈ A,productReplicaPower D A.card T i := by
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s t (shapeOf T).2
  let f (z : Outcome (Configuration D.N) t) := F (old (readName t z))*∏ i ∈ A,markedFluctuation D i T (readName t z)
  let g (i : ℕ) (z : Outcome (Configuration D.N) t) := |markedFluctuation D i T (readName t z)|^A.card
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  have hI : Integrable (fun z => C*∑ i ∈ A,g i z) P := Integrable.of_finite
  have h (z : Outcome (Configuration D.N) t) : |f z|≤C*∑ i ∈ A,g i z := by
    unfold f
    rw [abs_mul,Finset.abs_prod]
    exact mul_le_mul (hF _) (prod_le_sum_powers A hA (fun _ _ => abs_nonneg _))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
  change |∫ z,f z ∂P|≤_
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hI (.of_forall h)).trans_eq ?_)
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    fluctuationPower_read D hn hN hρ clock hν T ho hT hi (Finset.card_ne_zero.mpr hA)

end
end SKSharp.Heat.Sites
