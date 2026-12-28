module
public import SKUpper.Assemblies.III.RouteSingleForkSiteEndpoint
public import SKUpper.Assemblies.III.RoutePairedSiteEndpointPrice
public import SKUpper.Assemblies.III.ActiveRowCoefficientRestoration
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open scoped Classical

namespace SKUpper.Route
open private abs_source_prefactor from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

def ActiveQuadraticEndpointChangeStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → sourceTestDomain D K tag →
      ∀ (kind : MarkedTest) (p q : Level), activeOriginalDomain D kind p q →
        |activeQuadratic D kind p q 1 - quadraticCorner D kind p q| ≤ C / (D.N : ℝ)

theorem activeQuadraticEndpointChange
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement) :
    ActiveQuadraticEndpointChangeStatement := by
  intro β hβ
  obtain ⟨B,hB,paid⟩ := scheduledProtectedEndpointDataV5 contact slope β hβ
  let c := β^4 * ((73 * 157 : ℝ) * B)
  let C := 80000 * β^4 + c
  have bpos : 0 < β := zero_lt_one.trans hβ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq : 0 ≤ (80000 : ℝ) * β^4 := by positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D K tag eβ domain kind p q hKind
  have nonneg : 0 ≤ (D.N : ℝ) := Nat.cast_nonneg _
  cases kind with
  | oneOriginal =>
    have h := singleForkQuadraticEndpointCost contact slope domain (q := q) hKind
    rw [eβ] at h
    exact h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc) nonneg)
  | protectedPair =>
    have originals : orderedOriginals D p q := hKind
    obtain ⟨choices,g,localData⟩ := paid D K tag eβ domain
    let A := scheduledProtectedEndpointPacket g originals
    let d := localData p q originals
    have h := scheduledProtectedEndpointPriceV5_of_paid domain originals g hB.le d.restRows
      d.normalized d.difference
    have hpref : |sourcePrefactor D true| ≤ β^4 := by rw [← eβ]; exact abs_source_prefactor D
    have hexists : Nonempty (protectedAppendsChoice D p q) := ⟨A⟩
    rw [quadraticCorner,orderedQuadratic,dite_eq_left hexists,
      protectedQuadraticWith_eq_orderedRepresentative domain originals (Classical.choice hexists) A]
    exact h.trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hpref
      (by positivity : 0 ≤ (73 * 157 : ℝ) * B)).trans (le_add_of_nonneg_left hq)) nonneg)

theorem activeEndpointChange_of_cubicSite
    (quadratic : ActiveQuadraticEndpointChangeStatement)
    (cubic : ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → sourceTestDomain D K tag →
        ∀ (kind : MarkedTest) (p q : Level), activeOriginalDomain D kind p q →
          |activeCubic D kind p q 1 false - activeCubic D kind p q 1 true| ≤ C / (D.N : ℝ)) :
    ActiveCoefficientEndpointChangeStatement := by
  intro β hβ
  obtain ⟨A,hA,x⟩ := quadratic β hβ
  obtain ⟨B,hB,y⟩ := cubic β hβ
  refine ⟨A+B,by positivity,?_⟩
  intro D K tag eβ domain kind p q original
  calc
    _ ≤ A / (D.N : ℝ) + B / (D.N : ℝ) := add_le_add
      (x D K tag eβ domain kind p q original) (y D K tag eβ domain kind p q original)
    _ = _ := (add_div _ _ _).symm

end SKUpper.Route
