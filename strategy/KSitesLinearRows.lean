module
public import WeakClock
public import KSitesScalarMask
public import KSitesImageClock
public import KClockGateLimit
public import KScalarMovingCovariance

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames Cavity SKSharp.Scalar

variable {O : Type} [Fintype O]

local instance : DecidableEq (Name O) := Classical.decEq _

def siteScalarBeta (D : Trial) : ℝ := Real.sqrt (scalarSpeed D)

def scalarLinearFull (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) : ℝ :=
  T.run (nativeScalarWeights μ D.s) 0 (marks i) (fun U =>
    scalarClockResponse D clock ht G i U *
      scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U)

def scalarOffPhysical (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (r : ℝ) (U : CompactTree (Name O)) : ℝ :=
  if U.sharedLevel (mark i false) (mark i true) = kernelLevel r then 0 else scalarClockResponse D clock ht G i U

def scalarLinearOff (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (r : ℝ) : ℝ :=
  T.run (nativeScalarWeights μ D.s) 0 (marks i) (fun U =>
    scalarOffPhysical D clock ht G i r U *
      scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U)

def scalarLinearTie (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (q : ClockLevel) : ℝ :=
  T.run (nativeScalarWeights μ D.s) 0 (marks i)
    (retainedSplitTest q (mark i false) (mark i true) (fun U => scalarClockResponse D clock ht G i U *
      scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U))

def scalarLinearDerivative (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (q : ClockLevel) : ℝ :=
  siteScalarBeta D ^ 2 / 2 * T.run (nativeScalarWeights μ D.s) 0 (marks i ++ marks j)
    (fun U => clockGateProduct (hardClockGate q) [(mark i false,mark i true,false),(mark j false,mark j true,true)] U *
      (scalarClockResponse D clock ht G i U *
        scalarThreeConnected (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
          (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true)) U))

theorem scalarLinearOff_eq_full_sub_tie (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (q : ClockLevel) :
    scalarLinearOff D clock ht G a b i μ T q =
      scalarLinearFull D clock ht G a b i μ T-scalarLinearTie D clock ht G a b i μ T q := by
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let B := scalarClockResponse D clock ht G i
  let K₁ : Name O → Bool := keepPair (Sum.inl a) (Sum.inl b)
  let K₂ : Name O → Bool := keepPair (mark i false) (mark i true)
  let F (U : CompactTree (Name O)) := B U*scalarCovariance (siteScalarBeta D) μ K₁ K₂ U
  let H := retainedSplitTest q (mark i false) (mark i true) F
  have hF : Admissible F := by
    let sg := fun k : Name O → Bool => admissible_maskedScalarTree (siteScalarBeta D) μ 0 k 0
    have hB₀ : Admissible B := by
      refine ⟨(scalarClockResponse_ready D clock ht G i).meas.static,?_⟩
      obtain ⟨C,hC,hF⟩ := (clipped_admissible D ht G i).bdd
      refine ⟨C,hC,fun U => ?_⟩
      unfold B scalarClockResponse
      split_ifs with h
      · exact hF _
      · simpa only [norm_zero] using hC
    exact hB₀.scalar_mul ((sg (fun z => K₁ z || K₂ z)).scalar_sub ((sg K₁).scalar_mul (sg K₂)))
  have hH := hF.scalar_retained q (mark i false) (mark i true)
  obtain ⟨C,hC,hFC⟩ := hF.bdd
  obtain ⟨E,_,hHE⟩ := hH.bdd
  have hss : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  unfold scalarLinearOff scalarLinearFull scalarLinearTie
  change _ = T.run w 0 (marks i) F-T.run w 0 (marks i) H
  rw [← T.run_static_sub w (B := E) (nativeScalarWeights_bounded μ D.s hss) hC
    (nativeScalarWeights_left_measurable μ D.s) (nativeScalarWeights_right_measurable μ D.s)
    0 (marks i) F H hF.scalar_treeMeasurable hH.scalar_treeMeasurable hFC hHE]
  congr 1
  funext U
  by_cases hs : U.shareLeaf (mark i false) (mark i true) <;>
    by_cases hq : U.sharedLevel (mark i false) (mark i true)=q
  · simp [scalarOffPhysical,H,retainedSplitTest,hs,hq,F,B,scalarClockResponse]
  · simp [scalarOffPhysical,H,retainedSplitTest,hs,hq,F,B,K₁,K₂]
  · simp [scalarOffPhysical,H,retainedSplitTest,hs,hq,F,B,K₁,K₂]
  · simp [scalarOffPhysical,H,retainedSplitTest,hs,hq,F,B,K₁,K₂]

set_option maxHeartbeats 1800000 in
theorem linearResponse_eq_scalarLinearFull (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (i : ℕ)
    (T : CompactTree (Name O)) (hTo : T.orderedForks) (hTbefore : Before 0 T)
    (hTl : T.labels=(active ∅).val) :
    linearResponse D hρ.1 (CompactRow.ofTrial D hn hρ clock) G (pair a b) T i =
      scalarLinearFull D clock hρ.1 G a b i (imageProfile D) (T.retimeClocks (varianceMap D)) := by
  let Q := CompactRow.ofTrial D hn hρ clock
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let β := siteScalarBeta D
  let cov := scalarCovariance β (imageProfile D) (keepPair (Sum.inl a) (Sum.inl b))
    (keepPair (mark i false) (mark i true))
  let H := scalarClockResponse D clock hρ.1 G i
  unfold scalarLinearFull linearResponse
  change T.run w 0 (marks i) _ = (T.retimeClocks (varianceMap D)).run
    (nativeScalarWeights (imageProfile D) D.s) 0 (marks i) (fun U => H U*cov U)
  have hφ := (CompactRow.trialVarianceClock_properties D clock).2.2.1
  have he := trial_signed_run_retime D clock mass 0 (marks i) T hTo hTbefore (fun U => H U*cov U)
  rw [hφ] at he
  rw [←he]
  apply T.run_congr_support w ∅ measure_empty 0 (marks i) hTo
  intro U hU
  have hUl : U.labels=(active {i}).val := by
    rw [hU.2.2.1,hTl,← show tags (marks (O := O)) {i}=marks i by simp [tags,marks],tags_labels]
  have hUF := forward _ U (Deletion.from_strict hU.1)
  have hs := scalarFactor_one_selected Q D.profile.val a b hab i U hUF hUl
  have hRate : Q.scalarRate=scalarSpeed D := CompactRow.ofTrial_scalarRate D hn hN hρ clock
  have hClock : Q.levelClock=varianceMap D := CompactRow.ofTrial_levelClock D hn hρ clock
  have hc : scalarFactor Q D.profile.val (pair a b) {i} U = cov (U.retimeClocks (varianceMap D)) := by
    simpa only [cov,β,siteScalarBeta,hRate,hClock,imageProfile] using hs
  have hH := scalarClockResponse_on_physical D clock hρ.1 G i U hU.1 (hUl.symm ▸ (active {i}).nodup)
  rw [hc,show H (U.retimeClocks (varianceMap D)) = _ from hH]
  split_ifs <;> simp [mul_comm]

end
end SKSharp.Heat.Sites
