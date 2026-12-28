module
public import ShortMixedProjectedRight
public import ShortMixedObservable
public import KSitesLinearPhysical

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow SKSharp.Heat.Placement Thermal

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X O : Type} {n : ℕ}

def RightFrame.stampedValue {xs : List X} (K : RightFrame X xs) (D : Trial) (q : ClockLevel)
    (gs : List (ClockGate X)) (F : CompactTree X → ℝ) : ℝ :=
  stampedRun (.ofFree D.s (freeMeasure D)) K.entrance K.slots K.tree
    (Function.update K.clocks K.vertex q) K.vertex gs F

theorem RightFrame.run_eq_stampedValue {xs : List X} (K : RightFrame X xs) (D : Trial)
    (hν : ∀ p,freeMeasure D {p}=0) (q : ClockLevel)
    (hUnique : ∀ k∈insert 1 K.tree.forkNodes, k≠K.vertex → K.clocks k≠q)
    (gs : List (ClockGate X)) (F : CompactTree X → ℝ) (hF : Admissible F) :
    (K.treeAt q).run (.ofFree D.s (freeMeasure D)) 0 xs (fun U =>
      clockGateProduct (hardClockGate q) gs U*F U)=K.stampedValue D q gs F := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  obtain ⟨B,hB,hFb⟩ := hF.bdd
  have hWeights := ofFree_continuous D.s hν
  have hAt := run_eq_stamped w hν (CompactWeights.ofFree_bounded D.s ν) hWeights.1.measurable hWeights.2.measurable
    K.entrance K.slots K.tree K.unused (Function.update K.clocks K.vertex q)
    ((Function.update_of_ne K.top_ne q K.clocks).trans K.atTop)
    K.vertex K.point K.top_preserved ?_ gs F hF.scalar_treeMeasurable B hB hFb
  · rw [Function.update_of_ne K.entrance_ne,K.atEntrance,K.fresh,Function.update_self] at hAt
    exact hAt
  · intro z hz hn
    rw [Function.update_of_ne hn,Function.update_self]
    exact hUnique z hz hn

theorem RightFrame.stampedValue_continuous {xs : List X} (K : RightFrame X xs) (D : Trial)
    (hν : ∀ p,freeMeasure D {p}=0) (gs : List (ClockGate X)) (F : CompactTree X → ℝ)
    (hC : ∀ S : CompactShape X,Continuous (fun c : CompactShape.clocks S => F (CompactShape.realize S c)))
    (hF : Admissible F) : Continuous (fun q => K.stampedValue D q gs F) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  obtain ⟨B,hB,hFb⟩ := hF.bdd
  exact continuous_stampedRun_update D.s (freeMeasure D) hν K.entrance K.slots K.tree K.unused
    K.clocks K.vertex K.point gs F hC B hB hFb

theorem RightFrame.rightLimit {xs : List X} (K : RightFrame X xs) (D : Trial)
    (hν : ∀ p,freeMeasure D {p}=0) (q : ClockLevel) (gs : List (ClockGate X)) (F : CompactTree X → ℝ)
    (hC : ∀ S : CompactShape X,Continuous (fun c : CompactShape.clocks S => F (CompactShape.realize S c)))
    (hF : Admissible F) :
    Tendsto (fun r => (K.treeAt r).run (.ofFree D.s (freeMeasure D)) 0 xs
      (fun U => clockGateProduct (hardClockGate r) gs U*F U)) (𝓝[>] q) (𝓝 (K.stampedValue D q gs F)) := by
  have hCont := K.stampedValue_continuous D hν gs F hC hF
  have hNo : ∀ᶠ r : ClockLevel in 𝓝[>] q,
      ∀ k∈insert 1 K.tree.forkNodes, k≠K.vertex → K.clocks k≠r := by
    apply (Filter.eventually_all_finset (insert 1 K.tree.forkNodes)).mpr
    intro z _
    exact (eventually_ne_const_atRight q (K.clocks z)).mono fun _ h _ => h
  apply hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  exact hNo.mono fun _ hr => (K.run_eq_stampedValue D hν _ hr gs F hF).symm

def mixedRowCharge (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (i j : ℕ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  projectedScalarFactor D a b i j T * clippedProductMoment D ht D.profile.val G A T

theorem mixedRowCharge_cont (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (A : Labels) (S : CompactShape (Name O)) :
    Continuous (fun c : clocks S => mixedRowCharge D ht G a b i j A (CompactShape.realize S c)) := by
  have hE : Continuous (fun c : clocks S => clippedProductMoment D ht D.profile.val G A (CompactShape.realize S c)) := by
    let _ := clockSecondCountable S
    refine continuous_iff_continuousAt.mpr fun c => ?_
    exact endpointValue_tendsto (trialCompleted D ht) D.s tendsto_const_nhds monotone_id rfl continuous_id
      (fun _ => jointPhysicalTest D G A) (jointPhysicalTest D G A) S
      ((clockTendsto_iff S id c).mpr tendsto_id)
      (fun σ => (jointPhysicalTest_continuous D G A S σ).continuousAt.tendsto)
  exact (projectedScalarFactor_cont D clock a b i j S).mul hE

theorem mixedRowCharge_admissible (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (A : Labels)
    {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C) : Admissible (mixedRowCharge D ht G a b i j A) := by
  refine ⟨fun S => ?_,⟨6*(C*2^A.card),by positivity,fun T => ?_⟩⟩
  · let _ := clockBorel S
    exact (mixedRowCharge_cont D clock ht G a b i j A S).measurable
  · rw [mixedRowCharge,norm_mul]
    exact mul_le_mul (projectedScalarFactor_bound D a b i j T)
      (clippedProductMoment_bound D ht D.profile.val G hC hG A T) (norm_nonneg _) (by norm_num)

theorem productMoment_one_eq_observedCharge (D : Trial) [Fintype O] (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    productMoment D ht G {i} T=observedCharge D ht G i T := by
  unfold productMoment observedCharge
  by_cases h : T.shareLeaf (mark i false) (mark i true)
  · simp [h,markedFluctuation,CompactTree.namedEval]
  · simp only [h,ite_false,response,Finset.prod_singleton,markedFluctuation]
    congr 1
    funext z
    ring

theorem linearResponseSecond_stampedRun (D : Trial) [Fintype O] (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (T : CompactTree (Name O)) (hT : T.orderedForks) (hL : T.labels=(active ∅).val) (q : ClockLevel) :
    linearResponseSecond D hρ.1 (ofTrial D hn hρ clock) G a b T i j q =
      scalarSpeed D/2 * T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
        clockGateProduct (hardClockGate q) (mixedSplitGates i j) U*mixedRowCharge D hρ.1 G a b i j {i} U) := by
  unfold linearResponseSecond
  rw [ofTrial_scalarRate D hn hN hρ clock]
  congr 1
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 (marks i++marks j) hT
  intro U hu
  let V : CompactTree (Name O) := .leaf ((↑(marks (O := O) i) : Multiset (Name O))+T.labels)
  have hV := markedTree_insert_labels T V hL rfl
  have hUL := markedTree_insert_second_labels V U hij hV (by
    rw [hu.2.2.1]
    change ((Multiset.ofList (marks (O := O) i++marks (O := O) j))+T.labels) =
      (↑(marks (O := O) j) : Multiset (Name O))+((↑(marks (O := O) i) : Multiset (Name O))+T.labels)
    rw [show (Multiset.ofList (marks (O := O) i++marks (O := O) j)) =
      (↑(marks (O := O) i) : Multiset (Name O))+(↑(marks (O := O) j) : Multiset (Name O)) from rfl]
    ac_rfl)
  rw [mixedRowCharge,projectedScalarFactor_actual D hn hN hρ clock a b hab i j hij U hu.1 hUL,
    clippedProductMoment_eq D hρ.1 G {i} U (forward 0 U (Deletion.from_strict hu.1)),
    productMoment_one_eq_observedCharge D hρ.1 G i U]
  simp only [mixedSplitGates,mul_comm (observedCharge D hρ.1 G i U)]

def linearResponseSecondRight (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (i j : ℕ) (K : RightFrame (Name O) (marks i++marks j)) (q : ClockLevel) : ℝ :=
  scalarSpeed D/2 * K.stampedValue D q (mixedSplitGates i j) (mixedRowCharge D ht G a b i j {i})

theorem tendsto_linearResponseSecondRight (D : Trial) [Fintype O] (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ p,freeMeasure D {p}=0)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C)
    (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (K : RightFrame (Name O) (marks i++marks j)) (q : ClockLevel)
    (hT : ∀ᶠ r : ClockLevel in 𝓝[>] q,(K.treeAt r).orderedForks)
    (hL : K.tree.labels=(active ∅).val) :
    Tendsto (fun r : ClockLevel => linearResponseSecond D hρ.1 (ofTrial D hn hρ clock) G a b (K.treeAt r) i j r)
      (𝓝[>] q) (𝓝 (linearResponseSecondRight D hρ.1 G a b i j K q)) := by
  have hf := K.rightLimit D hν q (mixedSplitGates i j) (mixedRowCharge D hρ.1 G a b i j {i})
    (mixedRowCharge_cont D clock hρ.1 G a b i j {i}) (mixedRowCharge_admissible D clock hρ.1 G a b i j {i} hC hG)
  apply (tendsto_const_nhds.mul hf).congr'
  filter_upwards [hT] with r hr
  exact (linearResponseSecond_stampedRun D hn hN hρ clock G a b hab i j hij (K.treeAt r) hr
    ((CompactTree.retime_labels _ _).trans hL) r).symm

end
end SKSharp.Heat.Sites
