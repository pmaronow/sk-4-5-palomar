module
public import HeatFarMax
public import HeatTrimSelected
public import SitesClipped

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

def weightedPair (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a b x y : X)
    (t : Level) (T : CompactTree X) :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s
    (fun v => localPower D t w m (v a,v b) * localPower D (T.sharedLevel x y) 1 j (v x,v y))

theorem weightedPair_nonneg (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a c x y : X)
    (t : Level) (T : CompactTree X) : 0≤weightedPair D ht w m j a c x y t T :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)

theorem weightedPair_named (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) {a c x y : X}
    (t : Level) (T : CompactTree X) (ho : T.orderedForks)
    {M : Finset X} (ha : a∈M) (hc : c∈M) (hx : x∈M) (hy : y∈M) :
    weightedPair D ht w m j a c x y t T =
      namedTrialEndpoint D ht M (productPairPayoff D t (T.sharedLevel x y) w m j a c x y M) T := by
  unfold weightedPair namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [mapClocks_id,CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho))]
  apply integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [productPairPayoff]
  rw [read_mem _ ha,read_mem _ hc,read_mem _ hx,read_mem _ hy]

end
end SKSharp.Heat.Spine
