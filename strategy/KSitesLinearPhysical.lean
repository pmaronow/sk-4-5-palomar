module
public import WeakClock
public import KSitesLinearIntegrated

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem clockGateProduct_retime (φ : ClockLevel → ClockLevel) (hφ : StrictMono φ) (h₁ : φ 1=1)
    (q : ClockLevel) (gs : List (ClockGate X)) (T : CompactTree X) :
    clockGateProduct (hardClockGate (φ q)) gs (T.retimeClocks φ) =
      clockGateProduct (hardClockGate q) gs T := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [clockGateProduct,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [clockGateFactor,hardClockGate,CompactTree.retime_shareLeaf,
      CompactTree.retime_sharedLevel φ h₁,hφ.injective.eq_iff]

namespace Sites

open MarkedNames Cavity SKSharp.Scalar

variable {O : Type} [Fintype O] {n : ℕ}

def observedCharge (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (i : ℕ) (U : CompactTree (Name O)) : ℝ :=
  if U.shareLeaf (mark i false) (mark i true) then 0 else response D ht G i U

def linearResponseOff (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (T : CompactTree (Name O))
    (i : ℕ) (p : ClockLevel) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (marks i) (fun U =>
    clockGateProduct (hardClockGate p) [(mark i false,mark i true,false)] U*
      (observedCharge D ht G i U*scalarFactor Q D.profile.val (pair a b) {i} U))

def linearResponseSecond (D : Trial) (ht : 0<D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (T : CompactTree (Name O))
    (i j : ℕ) (p : ClockLevel) : ℝ :=
  Q.scalarRate/2 * T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
    clockGateProduct (hardClockGate p) [(mark i false,mark i true,false),(mark j false,mark j true,true)] U*
      (observedCharge D ht G i U*scalarFactor Q D.profile.val (pair a b) {i,j} U))

omit [Fintype O] in
theorem scalarLinearOff_eq_gate (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (T : CompactTree (Name O)) (q : ClockLevel) :
    scalarLinearOff D clock ht G a b i μ T q =
      T.run (nativeScalarWeights μ D.s) 0 (marks i) (fun U =>
        clockGateProduct (hardClockGate q) [(mark i false,mark i true,false)] U*
          scalarLinearTest D clock ht G a b i μ U) := by
  unfold scalarLinearOff
  congr 1
  funext U
  by_cases hs : U.shareLeaf (mark i false) (mark i true) <;>
    by_cases hq : U.sharedLevel (mark i false) (mark i true)=q <;>
    simp [scalarOffPhysical,scalarLinearTest,clockGateProduct,clockGateFactor,hardClockGate,
      scalarClockResponse,hs,hq]

set_option maxHeartbeats 1500000 in
theorem linearResponseOff_eq_scalarLinearOff (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (i : ℕ)
    (T : CompactTree (Name O)) (hO : T.orderedForks) (hPre : Before 0 T) (hL : T.labels=(active ∅).val)
    (p : ClockLevel) :
    linearResponseOff D hρ.1 (CompactRow.ofTrial D hn hρ clock) G a b T i p =
      scalarLinearOff D clock hρ.1 G a b i (imageProfile D) (T.retimeClocks (varianceMap D)) (varianceMap D p) := by
  let Q := CompactRow.ofTrial D hn hρ clock
  let φ := varianceMap D
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let gs : List (ClockGate (Name O)) := [(mark i false,mark i true,false)]
  let H := scalarClockResponse D clock hρ.1 G i
  let F := scalarLinearTest D clock hρ.1 G a b i (imageProfile D)
  let K : Name O → Bool := keepPair (.inl a) (.inl b)
  let M : Name O → Bool := keepPair (mark i false) (mark i true)
  obtain ⟨_,hφ,h₀,h₁⟩ := CompactRow.trialVarianceClock_properties D clock
  rw [scalarLinearOff_eq_gate]
  have ht := trial_signed_run_retime D clock mass 0 (marks i) T hO hPre
    (fun U => clockGateProduct (hardClockGate (φ p)) gs U*F U)
  rw [h₀] at ht
  change T.run w 0 (marks i) _ = (T.retimeClocks φ).run (nativeScalarWeights (imageProfile D) D.s) 0 (marks i) _
  rw [←ht]
  apply T.run_congr_support w ∅ measure_empty 0 (marks i) hO
  intro U hU
  have hUL := markedTree_insert_labels T U hL hU.2.2.1
  have he := scalarFactor_one_selected Q D.profile.val a b hab i U
    (forward 0 U (Deletion.from_strict hU.1)) hUL
  have hRate : Q.scalarRate=scalarSpeed D := CompactRow.ofTrial_scalarRate D hn hN hρ clock
  have hClock := CompactRow.ofTrial_levelClock D hn hρ clock
  have hc : scalarFactor Q D.profile.val (pair a b) {i} U =
      scalarCovariance (siteScalarBeta D) (imageProfile D) K M (U.retimeClocks φ) := by
    rw [hRate,hClock] at he
    exact he
  have hR : H (U.retimeClocks φ)=observedCharge D hρ.1 G i U :=
    scalarClockResponse_on_physical D clock hρ.1 G i U hU.1 (hUL.symm ▸ (active {i}).nodup)
  have hg := clockGateProduct_retime φ hφ h₁ p gs U
  change clockGateProduct (hardClockGate p) gs U * (observedCharge D hρ.1 G i U*
    scalarFactor Q D.profile.val (pair a b) {i} U) = clockGateProduct (hardClockGate (φ p)) gs
      (U.retimeClocks φ)*F (U.retimeClocks φ)
  rw [hg,hc,show F (U.retimeClocks φ) =
    H (U.retimeClocks φ)*scalarCovariance (siteScalarBeta D) (imageProfile D) K M (U.retimeClocks φ) from rfl,hR]

set_option maxHeartbeats 1800000 in
theorem linearResponseSecond_eq_scalarLinearDerivative (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (T : CompactTree (Name O)) (hO : T.orderedForks) (hPre : Before 0 T) (hL : T.labels=(active ∅).val)
    (p : ClockLevel) :
    linearResponseSecond D hρ.1 (CompactRow.ofTrial D hn hρ clock) G a b T i j p =
      scalarLinearDerivative D clock hρ.1 G a b i j (imageProfile D) (T.retimeClocks (varianceMap D)) (varianceMap D p) := by
  let Q := CompactRow.ofTrial D hn hρ clock
  let φ := varianceMap D
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let gs : List (ClockGate (Name O)) :=
    [(mark i false,mark i true,false),(mark j false,mark j true,true)]
  let xs := marks (O := O) i++marks j
  let H := scalarClockResponse D clock hρ.1 G i
  let F := scalarLinearDerivativeTest D clock hρ.1 G a b i j (imageProfile D)
  let K : Name O → Bool := keepPair (.inl a) (.inl b)
  let M : Name O → Bool := keepPair (mark i false) (mark i true)
  let L : Name O → Bool := keepPair (mark j false) (mark j true)
  obtain ⟨_,hφ,h₀,h₁⟩ := CompactRow.trialVarianceClock_properties D clock
  have hRate : Q.scalarRate=scalarSpeed D := CompactRow.ofTrial_scalarRate D hn hN hρ clock
  have hClock : Q.levelClock=varianceMap D := CompactRow.ofTrial_levelClock D hn hρ clock
  have hd : Q.scalarRate=siteScalarBeta D^2 := hRate.trans (Real.sq_sqrt clock.2.2.1.le).symm
  unfold linearResponseSecond scalarLinearDerivative
  change Q.scalarRate/2*T.run w 0 xs _ =
    siteScalarBeta D^2/2*(T.retimeClocks φ).run (nativeScalarWeights (imageProfile D) D.s) 0 xs _
  rw [hd]
  congr 1
  have ht := trial_signed_run_retime D clock mass 0 xs T hO hPre
    (fun U => clockGateProduct (hardClockGate (φ p)) gs U*F U)
  rw [h₀] at ht
  change T.run w 0 xs _ = (T.retimeClocks φ).run (nativeScalarWeights (imageProfile D) D.s) 0 xs
    (fun U => clockGateProduct (hardClockGate (φ p)) gs U*F U)
  rw [← ht]
  apply T.run_congr_support w ∅ measure_empty 0 xs hO
  intro U hU
  let V : CompactTree (Name O) := .leaf ((↑(marks (O := O) i) : Multiset (Name O))+T.labels)
  have hV := markedTree_insert_labels T V hL rfl
  have hUL := markedTree_insert_second_labels V U hij hV (by
    rw [hU.2.2.1]
    change ((Multiset.ofList (marks (O := O) i++marks (O := O) j))+T.labels) =
      (↑(marks (O := O) j) : Multiset (Name O))+((↑(marks (O := O) i) : Multiset (Name O))+T.labels)
    rw [show (Multiset.ofList (marks (O := O) i++marks (O := O) j)) =
      (↑(marks (O := O) i) : Multiset (Name O))+(↑(marks (O := O) j) : Multiset (Name O)) from rfl]
    ac_rfl)
  have he := scalarFactor_two_selected Q D.profile.val a b hab i j hij U
    (forward 0 U (Deletion.from_strict hU.1)) hUL
  have hc : scalarFactor Q D.profile.val (pair a b) {i,j} U =
      scalarThreeConnected (siteScalarBeta D) (imageProfile D) K M L (U.retimeClocks φ) := by
    rw [hRate,hClock] at he
    exact he
  have hR : H (U.retimeClocks φ)=observedCharge D hρ.1 G i U :=
    scalarClockResponse_on_physical D clock hρ.1 G i U hU.1 (hUL.symm ▸ (active {i,j}).nodup)
  have hg := clockGateProduct_retime φ hφ h₁ p gs U
  change clockGateProduct (hardClockGate p) gs U * (observedCharge D hρ.1 G i U*
    scalarFactor Q D.profile.val (pair a b) {i,j} U) = clockGateProduct (hardClockGate (φ p)) gs
      (U.retimeClocks φ)*F (U.retimeClocks φ)
  rw [hg,hc,show F (U.retimeClocks φ) =
    H (U.retimeClocks φ)*scalarThreeConnected (siteScalarBeta D) (imageProfile D) K M L (U.retimeClocks φ) from rfl,hR]

def physicalPairChart (D : Trial) (clock : WeakClock D)
    (S : Spine (Name O)) (a b : O) (q : ClockLevel) : CompactTree (Name O) :=
  (S.pairChart (.inl a) (.inl b) q).retimeClocks (trialClockEquiv D clock).symm

theorem physicalPairChart_facts (D : Trial) (clock : WeakClock D)
    {S : Spine (Name O)} {a b : O} {p₀ p₁ : ClockLevel} (geo : LinearSpineGeometry S a b p₀ p₁)
    {q : ClockLevel} (hq : p₀≤q) :
    (physicalPairChart D clock S a b q).orderedForks ∧ Before 0 (physicalPairChart D clock S a b q) ∧
      (physicalPairChart D clock S a b q).labels=(active ∅).val := by
  have h := geo.at_least hq
  have hφ := trialClockEquiv_symm_strictMono D clock
  have hh : (trialClockEquiv D clock).symm (0:ClockLevel)=0 := by
    apply (trialClockEquiv D clock).injective
    rw [Homeomorph.apply_symm_apply,trialClockEquiv_eq D clock]
    exact ((CompactRow.trialVarianceClock_properties D clock).2.2.1).symm
  exact ⟨(S.pairChart (.inl a) (.inl b) q).ordered_retime hφ h.1,
    hh ▸ h.2.1.retime hφ,(CompactTree.retime_labels _ _).trans h.2.2.2⟩

omit [Fintype O] in
theorem physicalPairChart_warp (D : Trial) (clock : WeakClock D)
    (S : Spine (Name O)) (a b : O) (q : ClockLevel) :
    (physicalPairChart D clock S a b q).retimeClocks (varianceMap D)=S.pairChart (.inl a) (.inl b) q :=
  CompactTree.retime_warp D clock _

theorem varianceMap_trialClockEquiv_symm (D : Trial) (clock : WeakClock D) (q : ClockLevel) :
    varianceMap D ((trialClockEquiv D clock).symm q)=q := by
  rw [←trialClockEquiv_eq D clock,Homeomorph.apply_symm_apply]

end Sites
end
end SKSharp.Heat
