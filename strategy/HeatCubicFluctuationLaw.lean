module
public import HeatCubicSitePayoff

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem fluctuationTest_read (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {A : Labels} (hT : T.labels=(active (O := O) A).val)
    {i : ℕ} (hi : i∈A) (F : ℝ → ℝ) (hF : F 0=0) :
    T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun z => F (markedFluctuation D i T z))=
    if T.shareLeaf (mark i false) (mark i true) then 0 else
      ∫ ω,F (centeredOverlap D (T.sharedLevel (mark i false) (mark i true)) ω)
        ∂replicaLaw D (T.sharedLevel (mark i false) (mark i true)) := by
  let M := active (O := O) A
  let x : Name O := mark i false
  let y : Name O := mark i true
  let q := T.sharedLevel x y
  have hx : x∈M := (active_mark A i false).mpr hi
  have hy : y∈M := (active_mark A i true).mpr hi
  by_cases hs : T.shareLeaf x y
  · unfold CompactTree.namedEval
    change T.shareLeaf (mark i false) (mark i true) at hs
    simp only [markedFluctuation,ite_eq_left hs,hF,integral_zero]
  rw [ite_eq_right hs]
  have hD : T.labels.Nodup := hT ▸ M.nodup
  let G (z : Configuration D.N × Configuration D.N) := F (overlap D.N z.1 z.2-expectedSelfOverlap D q)
  have hRead := namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hD (mark_distinct i) (hT ▸ hx) (hT ▸ hy)
    hs G M hx hy
  have e := Sites.forward 0 T (Deletion.from_strict ho)
  unfold namedTrialEndpoint endpointValue at hRead
  dsimp only at hRead
  rw [CompactShape.clip_eq _ _ _ e,mapClocks_id] at hRead
  change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun z => F (markedFluctuation D i T z))=
    ∫ ω,G ω.2 ∂replicaLaw D q
  refine Eq.trans ?_ hRead
  unfold CompactTree.namedEval
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx,read_mem _ hy]
  unfold markedFluctuation G atPair
  change ¬T.shareLeaf (mark i false) (mark i true) at hs
  dsimp only
  rw [ite_eq_right hs]

omit [Fintype O] in
theorem markedFluctuation_abs_le_two (T : CompactTree (Name O)) (i : ℕ) (z : Name O → Configuration D.N) :
    |markedFluctuation D i T z|≤2 := by
  unfold markedFluctuation
  split
  · norm_num
  · unfold atPair
    exact (abs_sub _ _).trans ((add_le_add
      (abs_vectorOverlap_le_one D.positiveSize (z (mark i false)) (z (mark i true)))
      ((abs_of_nonneg (mean01 D _).1).trans_le (mean01 D _).2)).trans_eq (by norm_num))

end
end SKSharp.Heat.Sites
