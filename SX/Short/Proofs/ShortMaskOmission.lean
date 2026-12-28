module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp UpperFlank

private theorem omission_split (g : Level → ℝ) (A : Measure Level) [IsFiniteMeasure A]
    (S : Set Level) (hS : MeasurableSet S) (θ : Measure Level) (hθ : θ ≤ A.restrict S)
    (hg : Integrable g A) :
    ∫ q, g q ∂(A - θ) = ∫ q, g q ∂(A.restrict S - θ) + ∫ q, g q ∂(A.restrict Sᶜ) := by
  have hT : A.restrict S ≤ A := Measure.restrict_le_self
  have : IsFiniteMeasure (A.restrict S) := inferInstance
  have : IsFiniteMeasure θ := isFiniteMeasure_of_le (A.restrict S) hθ
  have hθA : θ ≤ A := hθ.trans hT
  have e1 : A - θ + θ = A := Measure.sub_add_cancel_of_le hθA
  have e2 : A.restrict S - θ + θ = A.restrict S := Measure.sub_add_cancel_of_le hθ
  have e3 : A.restrict Sᶜ + A.restrict S = A := Measure.restrict_compl_add_restrict hS
  have hAθ : A - θ ≤ A := by
    calc A - θ ≤ A - θ + θ := Measure.le_add_right le_rfl
      _ = A := e1
  have hSθ : A.restrict S - θ ≤ A.restrict S := by
    calc A.restrict S - θ ≤ A.restrict S - θ + θ := Measure.le_add_right le_rfl
      _ = A.restrict S := e2
  have gθ : Integrable g θ := hg.mono_measure hθA
  have gAθ : Integrable g (A - θ) := hg.mono_measure hAθ
  have gSθ : Integrable g (A.restrict S - θ) := hg.mono_measure (hSθ.trans hT)
  have gS : Integrable g (A.restrict S) := hg.mono_measure hT
  have gC : Integrable g (A.restrict Sᶜ) := hg.mono_measure Measure.restrict_le_self
  have i1 := MeasureTheory.integral_add_measure gAθ gθ
  have i2 := MeasureTheory.integral_add_measure gSθ gθ
  have i3 := MeasureTheory.integral_add_measure gC gS
  rw [e1] at i1
  rw [e2] at i2
  rw [e3] at i3
  linarith

private theorem omission_restrict_le (η : Measure Level) (E G removed : Set Level)
    (hE : MeasurableSet E) (hG : MeasurableSet G) (hrem : MeasurableSet removed)
    (h : ∀ᵐ q ∂(η.restrict E), q ∉ G → q ∈ removed) :
    (η.restrict E).restrict Gᶜ ≤ (η.restrict removed).restrict E := by
  have hGc : MeasurableSet Gᶜ := hG.compl
  have hae : ∀ᵐ q ∂((η.restrict E).restrict Gᶜ), q ∈ removed :=
    (ae_restrict_iff' hGc).2 h
  have hEq : ((η.restrict E).restrict Gᶜ).restrict removed = η.restrict (removed ∩ Gᶜ ∩ E) := by
    rw [Measure.restrict_restrict hrem, Measure.restrict_restrict (hrem.inter hGc)]
  have hR : (η.restrict removed).restrict E = η.restrict (E ∩ removed) :=
    Measure.restrict_restrict hE
  calc (η.restrict E).restrict Gᶜ
      = ((η.restrict E).restrict Gᶜ).restrict removed :=
        (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = η.restrict (removed ∩ Gᶜ ∩ E) := hEq
    _ ≤ η.restrict (E ∩ removed) :=
        Measure.restrict_mono (s := removed ∩ Gᶜ ∩ E) (s' := E ∩ removed)
          (fun _ hq => ⟨hq.2, hq.1.1⟩) le_rfl
    _ = (η.restrict removed).restrict E := hR.symm

public theorem ShortMaskOmission : SKSharp.ShortMaskOmissionStatement := by
  intro s n x T _ hP hR j E b hTest

  have hA1 : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have hq : 0 < x.D.ρ / hardStart x.D.N := lt_of_lt_of_le one_pos hA1
  have hh0 : 0 ≤ hardStart x.D.N := by unfold hardStart; exact sq_nonneg _
  have hρ : 0 < x.D.ρ := (div_pos_iff.1 hq).elim And.left (fun h => absurd h.2 (not_lt.2 hh0))
  have hgF : Integrable (varianceIntegrand x.D) (freeMeasure x.D) :=
    (physicalTraceDecompositionV3 x.D hρ).varianceIntegrable
  have hη0F : x.η₀ ≤ freeMeasure x.D := x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have : IsFiniteMeasure x.η₀ := x.finiteBase
  have hg : ∀ μ : Measure Level, μ ≤ x.η₀ → Integrable (varianceIntegrand x.D) μ :=
    fun μ hμ => hgF.mono_measure (hμ.trans hη0F)
  have hgnn : ∀ q : Level, 0 ≤ varianceIntegrand x.D q :=
    fun q => integral_nonneg fun _ => sq_nonneg _
  have hpv : ∀ F : Set Level, 0 ≤ x.pv ((x.η₀.restrict x.removed).restrict F) := by
    intro F
    exact mul_nonneg hρ.le (integral_nonneg fun q => hgnn q)

  obtain ⟨hcap, hbad⟩ := hP.cover j E b hTest
  have hTE : MeasurableSet E := hTest.2.1
  have htest : shortMeanTestAt x.D x.i s.K.far j E := hTest.1
  have hG : MeasurableSet (x.good j) := (hP.meas j).2
  have hremM : MeasurableSet x.removed :=
    Finset.measurableSet_biUnion x.shells (fun m _ => (hP.meas m).1)
  have hTakeLe : x.take E j ≤ x.η₀ := le_trans Measure.restrict_le_self Measure.restrict_le_self

  have hRank : x.pv (x.take E j - x.θ (x.take E j) j) ≤ x.rankLoss T j :=
    hR (x.take E j) hTakeLe j hcap.index

  have hsplit : ∫ q, varianceIntegrand x.D q ∂(x.η₀.restrict E - x.θ (x.take E j) j) =
      ∫ q, varianceIntegrand x.D q ∂(x.take E j - x.θ (x.take E j) j) +
        ∫ q, varianceIntegrand x.D q ∂((x.η₀.restrict E).restrict (x.good j)ᶜ) :=
    omission_split (varianceIntegrand x.D) (x.η₀.restrict E) (x.good j) hG
      (x.θ (x.take E j) j) (shortMeanSelected_dom (x.take E j) x.r x.A x.d j)
      (hg (x.η₀.restrict E) Measure.restrict_le_self)

  have hmono : ∫ q, varianceIntegrand x.D q ∂((x.η₀.restrict E).restrict (x.good j)ᶜ) ≤
      ∫ q, varianceIntegrand x.D q ∂((x.η₀.restrict x.removed).restrict E) :=
    integral_mono_measure (omission_restrict_le x.η₀ E (x.good j) x.removed hTE hG hremM hbad)
      (ae_of_all _ hgnn)
      (hg _ (Measure.restrict_le_self.trans Measure.restrict_le_self))
  have key : x.pv (x.η₀.restrict E - x.θ (x.take E j) j) ≤
      x.rankLoss T j + x.pv ((x.η₀.restrict x.removed).restrict E) := by
    show x.D.ρ * ∫ q, varianceIntegrand x.D q ∂(x.η₀.restrict E - x.θ (x.take E j) j) ≤
      x.rankLoss T j + x.D.ρ * ∫ q, varianceIntegrand x.D q ∂((x.η₀.restrict x.removed).restrict E)
    have hRank' : x.D.ρ * ∫ q, varianceIntegrand x.D q ∂(x.take E j - x.θ (x.take E j) j) ≤
        x.rankLoss T j := hRank
    have hm := mul_le_mul_of_nonneg_left hmono hρ.le
    rw [hsplit, mul_add]
    linarith

  simp only [ShortCase.loss]
  rcases htest with hc | ⟨hj, hh⟩
  · subst hc
    split_ifs
    · linarith [hpv (varianceMap x.D ⁻¹' earlyHeightTest x.D x.i s.K.far)]
    · linarith
  · subst hj
    subst hh
    simp only [↓reduceIte]
    linarith [hpv (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far 0)]

end SKSharp.Short.Proofs
