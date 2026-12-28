module
public import SKUpper.Route.Marked.ThirdNativeThreeInserts
public import SKUpper.Route.Marked.ThirdNativeExtraWithin

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem ThreeChildrenAt.originalLabels {k : ℕ} (G : OriginalTree k) (z : Level)
    (h : ThreeChildrenAt G.level G.tree z) : HasTripleMeet G z := by
  obtain ⟨a,b,c,_,_,_,hab,hac,hbc⟩ := h
  obtain ⟨i,rfl⟩ := G.labels.surjective a
  obtain ⟨j,rfl⟩ := G.labels.surjective b
  obtain ⟨t,rfl⟩ := G.labels.surjective c
  exact ⟨i,j,t,hab,hac,hbc⟩

theorem no_lower_triple_single {p z : Level} {G : OriginalTree 2}
    (h : IsSingleForkOriginal p G) (hz : z < p) : ¬ HasTripleMeet G z := by
  obtain ⟨_,rfl⟩ := h
  rintro ⟨i,j,_,hj,_,_⟩
  have hz₁ := hz.trans_le (show p ≤ (1:Level) from p.property.2)
  fin_cases i <;> fin_cases j <;> first | exact hz.ne' hj | exact hz₁.ne' hj

theorem no_lower_triple_protected {p q z : Level} {G : OriginalTree 4}
    (h : IsProtectedOriginal p q G) (hp : z < p) (hq : z < q) : ¬ HasTripleMeet G z := by
  obtain ⟨_,rfl⟩ := h
  rintro ⟨i,j,_,hj,_,_⟩
  have hz₁ := hp.trans_le (show p ≤ (1:Level) from p.property.2)
  fin_cases i <;> fin_cases j <;> first | exact hp.ne' hj | exact hq.ne' hj | exact hz₁.ne' hj

theorem low_strictly_before_band (D : Trial) {p z : Level} {v : ℝ}
    (low : cdf D z < v) (high : v ≤ cdf D p) : z < p := by
  by_contra! h
  exact (low.trans_le high).not_ge (Paper.parisiCDF_monotone D.profile.val (show (p:ℝ) ≤ z from h))

theorem threeInserts_price_or_paidMove {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (endpoint : PhysicalSourceEndpointStatement) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (gA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (B : AddressedSource D (u.apply A).after) (gB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity) (hv : legalMove D (u.apply A).after.skeleton v)
    (C : AddressedSource D (v.apply B).after) (gC : CanonicalAppendGeometry C)
    (w : WithinMove (v.apply B).after.vertices (v.apply B).arity) (hw : legalMove D (v.apply B).after.skeleton w)
    (seed : Option (Fin k × Fin k)) (F : SourceTest D k) (c₁ c₂ c₃ : Fin 2) {R : ℝ}
    (hR : 0 ≤ R) (hF : ∀ σ, |F σ| ≤ R) (z : Level) (hz : z < 1)
    (base : ¬ HasTripleMeet H.original z)
    (high : ∀ p ∈ seed.toList, z < pairMeet H.original p)
    (h₁ : pairMeet (u.apply A).after.original ((u.apply A).first,(u.apply A).second) = z)
    (h₂ : pairMeet (v.apply B).after.original ((v.apply B).first,(v.apply B).second) = z)
    (h₃ : pairMeet (w.apply C).after.original ((w.apply C).first,(w.apply C).second) = z) :
    |(afterThree (u.apply A) (v.apply B) (w.apply C) seed F c₁ c₂ c₃).value 1| ≤
        (cutCost D 8 * (varianceMap D z : ℝ)) * (R * momentPower D z .overlap 3) ∨
      WithinExtraChildPayment (D := D) H z u ∨
        WithinExtraChildPayment (D := D) (u.apply A).after z v ∨
          WithinExtraChildPayment (D := D) (v.apply B).after z w := by
  apply (threeInserts_low_or_threeChildren dom clock mass endpoint (u.apply A) (v.apply B)
    (w.apply C) seed F c₁ c₂ c₃ hR hF z h₁ h₂ h₃ high).imp_right
  exact fun h => tripleMeet_first_payment A gA u hu B gB v hv C gC w hw hz base (h.originalLabels _ _)

end SKUpper.Route.MarkedHeat.ThirdNative
