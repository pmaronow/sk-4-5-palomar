module
public import SKUpper.Statements.I.OrdinaryAttainment
public import QuantitativePaper.VectorMeasureMinimizer
public import QuantitativePaper.VectorInterpolationMinimumContact

@[expose] public section
noncomputable section
namespace SKUpper

theorem ordinaryAttainment_of_deps : OrdinaryAttainmentStatement := by
  intro N β ρ s hN hβ hρ hs
  have hNpos : 0 < N := by omega
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have ht : 1 - ρ ≤ 1 := by linarith [hρ.1]
  have hs1 : s ≤ 1 := by linarith [hs.2]
  obtain ⟨μ, hμ, hmin⟩ := QuantitativePaper.exists_vectorMeasure_minimizer N hNpos β
    (1 - ρ) s ht hs1
  exact ⟨⟨N, β, ρ, s, hNpos, hβpos, hρ, hs, ⟨μ, hμ⟩⟩,
    rfl, rfl, rfl, rfl, fun ν => hmin ν.val ν.property⟩

theorem ordinary_fieldMinimum_eq (D : Trial) (hmin : Ordinary D) :
    fieldMinimum D.N D.β D.ρ D.s = fieldFunctional D.N D.β D.ρ D.s D.profile.val := by
  have hs : D.s ≤ 1 := by linarith [D.floorRange.2]
  exact (QuantitativePaper.vectorInterpolationMinimum_eq_of_minimizer D.positiveSize D.profile.val
    D.β D.s (oldTime D) hs (oldTimeBound D) D.profile.property (fun ν hν => hmin ⟨ν, hν⟩)).symm

theorem fieldMinimum_le_trial (D : Trial) :
    fieldMinimum D.N D.β D.ρ D.s ≤ fieldFunctional D.N D.β D.ρ D.s D.profile.val := by
  have hs : D.s ≤ 1 := by linarith [D.floorRange.2]
  obtain ⟨μ, hμ, hmin⟩ := QuantitativePaper.exists_vectorMeasure_minimizer D.N D.positiveSize D.β
    (oldTime D) D.s (oldTimeBound D) hs
  let O := atProfile D ⟨μ, hμ⟩
  have hOrdinary : Ordinary O := fun ν => hmin ν.val ν.property
  exact (ordinary_fieldMinimum_eq O hOrdinary).trans_le (hOrdinary D.profile)

end SKUpper
