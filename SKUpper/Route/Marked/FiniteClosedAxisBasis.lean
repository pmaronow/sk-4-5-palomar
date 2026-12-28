module
public import SKUpper.Route.Marked.ClockTransportReceiver
public import SKUpper.MarkedAdapters.FiniteAddressRankTransportV5

@[expose] public section
noncomputable section
open Set Filter SKUpper.Marked SKUpper.Marked.FiveScore
open scoped BigOperators Topology Classical
namespace SKUpper.Route.MarkedHeat

theorem finiteClosedAxisHeat_of_interiorAtoms (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (ha : RealizedSourceChoices D A)
    (heat : InteriorAtomHeatOn D A) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (c : Fin 2) (P : SourceTest D k) (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (profileMoment D H ζ c P j) (finiteAxisScore D (A k H) ζ c P j x) (Icc 0 1) x := by
  let M := sourceMesh H.original
  let η := sourceAxis ζ c x
  let atom := sourceSpinAtomV4 D (k := k)
  let S := fun T => profileSlope (profileMoment D H ζ c T) j x
  let R := fun T => roundedWithinEvaluation D (A k H) η c T M j
  let Z := rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2)
  have hr : AdmissibleRow (twoProbeRow D η) := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η
  have he (σ : Fin k → SourceSpin D) : S (atom σ) = Z * R (atom σ) := by
    have eq : EqOn (profileSlope (profileMoment D H ζ c (atom σ)) j)
        (finiteAxisScore D (A k H) ζ c (atom σ) j) (Ioo 0 1) := by
      intro t ht
      exact (heat k H hk ζ c σ j t ht).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))
    have hcl : Icc (0:ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
    simpa only [S,R,Z,finiteAxisScore,M,η,mul_assoc] using eq.of_subset_closure
      (finiteProfileRegularityV5 D K tag dom k H hk ζ c (atom σ) j).2
      (continuousOn_finiteAxisScore D K tag dom A ha H hk ζ c (atom σ) j) Ioo_subset_Icc_self hcl hx
  have hs : S P = ∑ σ, P σ * S (atom σ) := profileSlope_eq_sum_atoms K tag dom H hk ζ c P j x hx
  have hR : R P = ∑ σ, P σ * R (atom σ) := roundedWithinEvaluation_eq_sum_atoms D (A k H) η c P M j hr
    (fun σ => roundedRankSectionsV4 D K tag dom A ha k H hk η c (atom σ))
  have price : profileSlope (profileMoment D H ζ c P) j x = finiteAxisScore D (A k H) ζ c P j x := by
    change S P = _ * (_ * R P)
    rw [← mul_assoc]
    change S P = Z*R P
    rw [hs,hR,Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [he]; ring
  rw [← price]
  exact ((finiteProfileRegularityV5 D K tag dom k H hk ζ c P j).1 x hx).hasDerivWithinAt

theorem retainedFivePointwise_of_supportingTransport
    (transport : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → SupportingClockContactTransportOn D) :
    NumeratorRetainedFivePointwiseV4 := by
  apply finiteFiveRemainder_iff_pointwiseV5.mp
  intro D K tag dom A ha
  apply finiteFiveRemainderOn_of_interiorAtoms D K tag dom A ha
  apply interiorAtomHeatOn_of_native D K tag dom A ha
  apply nativeInteriorAtomHeat_of_traceBalance D K tag dom
  exact traceBalance_of_clockPrice D K tag dom
    (finiteClockPrice_of_supportingTransport D K tag dom (transport D K tag dom))

end SKUpper.Route.MarkedHeat
