module
public import SKUpper.Assemblies.I.OrdinaryAttainment
public import SKUpper.Route.Marked.FiniteSourceGaussianHeat
public import SKUpper.Route.Marked.ClockSupportingRefinement
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4

@[expose] public section
noncomputable section
open Set
open SKUpper.Marked SKUpper.Marked.IncidentSpatial
namespace SKUpper.Route.MarkedHeat

theorem nonzeroOrdinaryHeatInput :
    ∃ (D : Trial) (K : Constants D.β), sourceTestDomain D K .ordinary ∧
      D.N = 4 ∧ D.β = 2 ∧ D.ρ = 1/2 ∧ D.s = 1/4 ∧ incidentVariance D = 3/2 := by
  obtain ⟨D,hN,hβ,hρ,hs,hmin⟩ := ordinaryAttainment_of_deps 4 2 (1/2) (1/4)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
  let K : Constants D.β := ⟨1/4,1,1,1,1,1,1,1,1,1,1,by rw [hβ]; norm_num,by norm_num⟩
  have hb : 1 < D.β := by rw [hβ]; norm_num
  have hn : 2 ≤ D.N := by rw [hN]; decide
  have hρ₀ : 0 < D.ρ := by rw [hρ]; norm_num
  have hρ₁ : D.ρ < 1 := by rw [hρ]; norm_num
  have hm : 1 ≤ clockMass D.N D.β D.ρ := by norm_num [clockMass,fieldSpeed,hN,hρ,hβ]
  exact ⟨D,K,⟨hb,hn,hb,hn,hmin,hρ₀,hρ₁,hm⟩,hN,hβ,hρ,hs,by norm_num [incidentVariance,oldTime,hN,hβ,hρ]⟩

theorem nonzeroSingleForkGaussianAtom :
    ∃ (D : Trial) (K : Constants D.β), sourceTestDomain D K .ordinary ∧ incidentVariance D = 3/2 ∧
      ∀ (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
        let H := (singleForkBaseV4 (sourceParameter (1/2))).val
        let G := (sourceClockRefinement H.original j).refine H.original
        let ζ : SourceParameters := fun _ => sourceParameter (1/2)
        let η := sourceAxis ζ 0 x
        let σ : Fin 2 → SourceSpin D := fun _ _ => true
        HasDerivAt (profileMoment D H ζ 0 (sourceSpinAtomV4 D σ) j)
          (finiteIncidentAtomTraceV5 D H η 0 σ j x + finiteClockAtomTrace D H G η 0 σ j x) x := by
  obtain ⟨D,K,dom,_,_,_,_,hv⟩ := nonzeroOrdinaryHeatInput
  refine ⟨D,K,dom,hv,?_⟩
  intro j x hx H G ζ η σ
  obtain ⟨_,hm,hs⟩ := sourceClockRefinement_support H.original j
  exact finiteSourceGaussianAtom_hasDerivAt D K .ordinary dom H G ζ 0 σ j hm hs hx

end SKUpper.Route.MarkedHeat
