module
public import ShortMixedProjectedMoment
public import KSitesLinearTests
public import KSitesScalarMask
public import ShortMixedTrim
public import SpineWarp

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat
variable {X : Type}

theorem scalarThreeConnected_rearranged (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B C : X → Bool) {T U : CompactTree X} (e : Rearranged T U) :
    scalarThreeConnected β μ A B C T=scalarThreeConnected β μ A B C U := by
  unfold scalarThreeConnected
  have he (K : X → Bool) : scalarSelected β μ K T=scalarSelected β μ K U :=
    maskedScalarTree_rearranged β hβ μ 0 K e 0
  simp only [he]

theorem scalarThreeConnected_trim_larger (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (A B C : X → Bool) (keep : X → Prop) (hk : ∀ z,(A z=true ∨ B z=true ∨ C z=true) → keep z)
    (T U : CompactTree X) (ho : Deletion.Ordered 0 T) (hU : T.trimKeep keep=some U) :
    scalarThreeConnected β μ A B C T=scalarThreeConnected β μ A B C U := by
  have he (K : X → Bool) (hK : ∀ x,K x=true → keep x) :
      scalarSelected β μ K T=scalarSelected β μ K U :=
    maskedScalarTree_trim_larger β hβ μ K keep hK 0 T U ho hU 0
  have hAB : ∀ x,(A x || B x)=true → keep x := by
    intro z hz
    exact hk z ((Bool.or_eq_true_iff.mp hz).imp id Or.inl)
  have hAC : ∀ x,(A x || C x)=true → keep x := by
    intro z hz
    exact hk z ((Bool.or_eq_true_iff.mp hz).imp id Or.inr)
  have hBC : ∀ x,(B x || C x)=true → keep x := by
    intro z hz
    exact hk z (Or.inr (Bool.or_eq_true_iff.mp hz))
  have hABC : ∀ x,((A x || B x)||C x)=true → keep x := by
    intro z hz
    exact (Bool.or_eq_true_iff.mp hz).elim (hAB z) (fun h => hk z (Or.inr (Or.inr h)))
  unfold scalarThreeConnected
  rw [he _ hABC,he _ hAB,he _ hAC,he _ hBC,
    he A (fun z hh => hk z (Or.inl hh)),he B (fun z hh => hk z (Or.inr (Or.inl hh))),
    he C (fun z hh => hk z (Or.inr (Or.inr hh)))]

end
end SKSharp.Scalar

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity Thermal SKSharp.Scalar
variable {O : Type} {n : ℕ}
local instance : DecidableEq (Name O) := Classical.decEq _

set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

def projectedScalarFactor (D : Trial) (a b : O) (i j : ℕ) (T : CompactTree (Name O)) : ℝ :=
  scalarThreeConnected (siteScalarBeta D) (imageProfile D) (keepPair (.inl a) (.inl b))
    (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true))
    (Rearranged.restore (varianceMap D) 0 T)

theorem projectedScalarFactor_bound (D : Trial) (a b : O) (i j : ℕ) (T : CompactTree (Name O)) :
    ‖projectedScalarFactor D a b i j T‖≤6 := scalarThreeConnected_bound _ _ _ _ _ _

theorem projectedScalarFactor_cont (D : Trial) (clock : WeakClock D) (a b : O) (i j : ℕ)
    (T : CompactShape (Name O)) :
    Continuous (fun q : clocks T => projectedScalarFactor D a b i j (CompactShape.realize T q)) := by
  simp only [projectedScalarFactor,Rearranged.restore_realize]
  have hφ := (trialVarianceClock_properties D clock).1
  have hC : Continuous (fun q : clocks T => mapClocks (varianceMap D) T (CompactShape.clip 0 T q)) :=
    (continuous_mapClocks hφ T).comp ((continuous_clip T).comp (continuous_const.prodMk continuous_id))
  exact (continuous_scalarThreeConnected_shape _ _ _ _ T).comp (continuous_const.prodMk hC)

theorem projectedScalarFactor_stable (D : Trial) (clock : WeakClock D) (a b : O) (i j : ℕ) :
    Rearranged.Stable (projectedScalarFactor D a b i j) := by
  intro T U e
  exact scalarThreeConnected_rearranged (siteScalarBeta D) (Real.sqrt_pos.mpr clock.2.2.1).ne'
    (imageProfile D) _ _ _ (e.clock (varianceMap D) 0)

theorem projectedScalarFactor_actual (D : Trial) [Fintype O] (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (T : CompactTree (Name O)) (hT : T.orderedForks) (hL : T.labels=(active {i,j}).val) :
    projectedScalarFactor D a b i j T =
      scalarFactor (ofTrial D hn hρ clock) D.profile.val (pair a b) {i,j} T := by
  let Q := ofTrial D hn hρ clock
  have e := scalarFactor_two_selected Q D.profile.val a b hab i j hij T
    (forward 0 T (Deletion.from_strict hT)) hL
  have hR : Q.scalarRate=scalarSpeed D := ofTrial_scalarRate D hn hN hρ clock
  have hC : Q.levelClock=varianceMap D := ofTrial_levelClock D hn hρ clock
  rw [hR,hC] at e
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ _ T (forward 0 T (Deletion.from_strict hT))]
  exact e.symm

theorem projectedScalarFactor_trim (D : Trial) (clock : WeakClock D) (a b : O) (i j : ℕ)
    (keep : Name O → Prop) (ha : keep (.inl a)) (hb : keep (.inl b))
    (hi : ∀ e,keep (mark i e)) (hj : ∀ e,keep (mark j e))
    (T U : CompactTree (Name O)) (hTo : T.orderedForks) (hU : T.trimKeep keep=some U) :
    projectedScalarFactor D a b i j T=projectedScalarFactor D a b i j U := by
  let φ := varianceMap D
  have ho := forward 0 T (Deletion.from_strict hTo)
  have hu := T.trimKeep_forward keep 0 ho hU
  have hG : (T.retimeClocks φ).trimKeep keep=some (U.retimeClocks φ) :=
    (T.retime_trim φ keep).trans (congrArg _ hU)
  have hOrd := Deletion.from_strict ((T.ordered_retime (trialVarianceClock_properties D clock).2.1) hTo)
  have hKeep (x y z : Name O) (h₁ : keep x) (h₂ : keep y) (h : keepPair x y z=true) : keep z := by
    rcases Finset.mem_insert.mp ((keepPair_iff x y z).mp h) with rfl|he
    · exact h₁
    · exact (Finset.mem_singleton.mp he).symm ▸ h₂
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ 0 T ho,Rearranged.restore_ordered _ 0 U hu]
  apply scalarThreeConnected_trim_larger _ (Real.sqrt_pos.mpr clock.2.2.1).ne' _ _ _ _ keep _ _ _ hOrd hG
  intro z hz
  rcases hz with hz|hz|hz
  · exact hKeep _ _ _ ha hb hz
  · exact hKeep _ _ _ (hi false) (hi true) hz
  · exact hKeep _ _ _ (hj false) (hj true) hz

end
end SKSharp.Heat.Sites
