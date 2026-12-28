module
public import WeakClock
public import HeatRestProduct
public import HeatNamedPairHolder

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape MarkedNames Cavity CompactRow

variable (D : Trial) {n : ℕ} {X : Type}

def namedFour (M : Finset X) (a b x y : X) (F : PairSpin D → PairSpin D → ℝ)
    (v : Assignment (Configuration D.N) M) : ℝ :=
  F (readAssignment v a,readAssignment v b) (readAssignment v x,readAssignment v y)

theorem namedTrialEndpoint_four_ignore (hρ : 0<D.ρ) {M L : Finset X} {a b x y : X}
    (hMa : a∈M) (hMb : b∈M) (hMx : x∈M) (hMy : y∈M)
    (hLa : a∈L) (hLb : b∈L) (hLx : x∈L) (hLy : y∈L)
    (T : CompactTree X) (F : PairSpin D → PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (namedFour D M a b x y F) T =
      namedTrialEndpoint D hρ L (namedFour D L a b x y F) T := by
  unfold namedTrialEndpoint endpointValue
  dsimp only
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold namedFour
  dsimp only
  rw [read_mem _ hMa,read_mem _ hMb,read_mem _ hMx,read_mem _ hMy,
    read_mem _ hLa,read_mem _ hLb,read_mem _ hLx,read_mem _ hLy]

variable {O : Type} [Fintype O]

def localOldRestPower (Q : CompactRow n) (t : Level) (w : ℝ) (m : ℕ) (a b : O)
    (v : O → Configuration n) : ℝ := |(overlap n (v a) (v b)-Q.center t)/w|^m

set_option backward.isDefEq.respectTransparency false in
theorem singleCharge_namedFour (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (T : CompactTree (Name O)) (a b : O) (i : ℕ)
    (t : Level) (w : ℝ) (m : ℕ) (hs : ¬T.shareLeaf (mark i false) (mark i true))
    (M : Finset (Name O)) (hMa : Sum.inl a∈M) (hMb : Sum.inl b∈M) (hMx : mark i false∈M) (hMy : mark i true∈M) :
    let Q := ofTrial D hn hρ clock
    let q := T.sharedLevel (mark i false) (mark i true)
    Q.powerMoment D.profile.val (localOldRestPower Q t w m a b) {i} (singlePower i 4) T =
      namedTrialEndpoint D hρ.1 M (namedFour D M (.inl a) (.inl b) (mark i false) (mark i true)
        (fun σ τ => localRestPower D hN (Q.center t) w m σ *
          |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4)) T := by
  let Q := ofTrial D hn hρ clock
  let q := T.sharedLevel (mark i false) (mark i true)
  let H := localOldRestPower Q t w m a b
  let L := active (O := O) {i}
  let K (σ τ : PairSpin D) := localRestPower D hN (Q.center t) w m σ *
     |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4
  have ha : Sum.inl a∈L := active_original {i} a
  have hb : Sum.inl b∈L := active_original {i} b
  have hx : mark i false∈L := (active_mark {i} i false).mpr (Finset.mem_singleton_self _)
  have hy : mark i true∈L := (active_mark {i} i true).mpr (Finset.mem_singleton_self _)
  change Q.powerMoment D.profile.val H {i} (singlePower i 4) T = namedTrialEndpoint D hρ.1 M (namedFour D M _ _ _ _ K) T
  rw [Q.powerMoment_single_named D.profile.val H (Finset.mem_singleton_self i),
    ofTrial_namedEndpoint D hn hN hρ clock,← namedTrialEndpoint_four_ignore D hρ.1 ha hb hx hy hMa hMb hMx hMy T K]
  congr 1
  funext z
  have hread (x : Name O) (hx : x∈L) :
      readAssignment (fun k => castConfiguration hN (z k)) x = castConfiguration hN (readAssignment z x) := by
    rw [read_mem _ hx,read_mem _ hx]
  unfold pairPowerTest compactRestPair namedFour H K
  simp only [ite_eq_right hs]
  unfold localOldRestPower localRestPower SKRow.Schedule.oldReadOn pairCharge
  rw [hread _ ha,hread _ hb,hread _ hx,hread _ hy]

set_option backward.isDefEq.respectTransparency false in
theorem singleCharge_shared_zero (Q : CompactRow n) (μ : Paper.ParisiMeasure) (H : (O → Configuration n) → ℝ)
    (T : CompactTree (Name O)) (i : ℕ) (hs : T.shareLeaf (mark i false) (mark i true)) :
    Q.powerMoment μ H {i} (singlePower i 4) T=0 := by
  rw [Q.powerMoment_single_named μ H (Finset.mem_singleton_self i)]
  unfold namedEndpoint endpointValue
  dsimp only
  simp only [pairPowerTest,compactRestPair,ite_eq_left hs,abs_zero,zero_pow (by decide : (4:ℕ)≠0),mul_zero,integral_zero]

end
end SKSharp.Heat.Spine
