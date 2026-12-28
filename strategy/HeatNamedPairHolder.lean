module
public import WeakClock
public import HeatPairTrialMarginal
public import EnergyArmIntegral

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree

variable {X : Type} (D : Trial)

theorem namedTrialEndpoint_pair_ignore (hρ : 0<D.ρ) {M L : Finset X} {x y : X}
    (hMx : x∈M) (hMy : y∈M) (hLx : x∈L) (hLy : y∈L) (T : CompactTree X) (F : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ M (fun a => F (readAssignment a x,readAssignment a y)) T =
      namedTrialEndpoint D hρ L (fun a => F (readAssignment a x,readAssignment a y)) T := by
  unfold namedTrialEndpoint endpointValue
  dsimp only
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hMx,read_mem _ hMy,read_mem _ hLx,read_mem _ hLy]

set_option backward.isDefEq.respectTransparency false in
theorem namedTrialEndpoint_pair_in {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup) {x y : X} (hxy : x≠y)
    (hx : x∈T.labels) (hy : y∈T.labels) (hS : ¬T.shareLeaf x y) (F : PairSpin D → ℝ)
    (M : Finset X) (hMx : x∈M) (hMy : y∈M) :
    namedTrialEndpoint D hρ.1 M (fun a => F (readAssignment a x,readAssignment a y)) T =
      ∫ ω, F ω.2 ∂replicaLaw D (T.sharedLevel x y) := by
  have h₁ := namedTrialEndpoint_pair_ignore D hρ.1 hMx hMy (Finset.mem_insert_self x {y})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) T F
  exact h₁.trans (trialNamedEndpoint_pair D hn hN hρ clock hν T ho hd hxy hx hy hS F)

set_option backward.isDefEq.respectTransparency false in

theorem namedTrialEndpoint_twoPair_holder {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    {a b x y : X} (hab : a≠b) (hxy : x≠y) (ha : a∈T.labels) (hb : b∈T.labels) (hx : x∈T.labels) (hy : y∈T.labels)
    (hO : ¬T.shareLeaf a b) (hC : ¬T.shareLeaf x y)
    (M : Finset X) (hMa : a∈M) (hMb : b∈M) (hMx : x∈M) (hMy : y∈M) (F G : PairSpin D → ℝ) :
    namedTrialEndpoint D hρ.1 M (fun z => F (readAssignment z a,readAssignment z b)*G (readAssignment z x,readAssignment z y)) T ≤
      Real.sqrt (∫ ω, (F ω.2)^2 ∂replicaLaw D (T.sharedLevel a b)) *
      Real.sqrt (∫ ω, (G ω.2)^2 ∂replicaLaw D (T.sharedLevel x y)) := by
  let S := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s S
    (mapClocks id S (CompactShape.clip (0:ClockLevel) S (shapeOf T).2))
  let f (z : Outcome (Configuration D.N) S) := F (readAssignment (readNames M S z) a,readAssignment (readNames M S z) b)
  let g (z : Outcome (Configuration D.N) S) := G (readAssignment (readNames M S z) x,readAssignment (readNames M S z) y)
  let _ := outcomeSingleton (S := Configuration D.N) S
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  have intF : Integrable (fun z => (f z)^2) P := Integrable.of_finite
  have intG : Integrable (fun z => (g z)^2) P := Integrable.of_finite
  have h := SKSharp.Energy.integral_abs_le_sqrt_mul (f := fun z => f z*g z) intF intG
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun z => by rw [abs_mul,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs])
  have hF : (∫ z, (f z)^2 ∂P) = ∫ ω, (F ω.2)^2 ∂replicaLaw D (T.sharedLevel a b) :=
    namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hd hab ha hb hO (fun ω => (F ω)^2) M hMa hMb
  have hG : (∫ z, (g z)^2 ∂P) = ∫ ω, (G ω.2)^2 ∂replicaLaw D (T.sharedLevel x y) :=
    namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hd hxy hx hy hC (fun ω => (G ω)^2) M hMx hMy
  rw [hF,hG] at h
  exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans h)

end
end SKSharp.Heat.Spine
