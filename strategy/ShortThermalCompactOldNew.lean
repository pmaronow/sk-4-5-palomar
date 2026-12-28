module
public import ShortThermalCompactSpine
public import ShortThermalBranchRead
public import ShortThermalMatrix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ} {X : Type}

theorem sideRead_cons_terminal (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (x : X) (s : CompactForestShape X) (q : forestClocks s)
    (z : AnisotropicObservationState n) :
    sideRead D μ p F (.cons (.leaf (x ::ₘ 0)) s) ((),q) z =
      terminalRead D μ p (F x) z * sideRead D μ p F s q z := by
  let _ := forestOutcomeSingleton (S := Configuration n) s
  let _ : IsMarkovKernel (forestKernel D μ p s q) := forestKernel_markov D μ p s q
  change (∫ σ, (F x σ.1 * 1) * forestTensor F s σ.2 ∂
    (anisotropicObservationTerminalSpinKernel D μ p ×ₖ forestKernel D μ p s q) z) = _
  simp only [mul_one]
  rw [Kernel.prod_apply, integral_prod_mul]
  rfl

theorem sideRead_empty (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (z : AnisotropicObservationState n) :
    sideRead D μ p F .nil () z = 1 := by
  change (∫ _ : Unit, (1:ℝ) ∂Measure.dirac ()) = _
  rw [integral_dirac]

def oldNewSideQ : CompactForestShape (Fin 5) := .cons (.leaf (1 ::ₘ 0)) .nil

def oldNewSideP : CompactForestShape (Fin 5) :=
  .cons (.leaf (2 ::ₘ 0)) (.cons (.leaf (3 ::ₘ 0)) (.cons (.leaf (4 ::ₘ 0)) .nil))

def oldNewShape : CompactShape (Fin 5) := twoSpineShape (0 ::ₘ 0) oldNewSideQ oldNewSideP

def oldNewClocks (p q : ClockLevel) : clocks oldNewShape :=
  twoSpineClocks p q ((),()) ((),((),((),())))

def oldNewNativeLaw (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    (p q : ClockLevel) : Measure (Outcome (Configuration n) oldNewShape) :=
  spinLaw D μ a oldNewShape (oldNewClocks p q)

theorem oldNewNativeLaw_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) {p q : ClockLevel} (hpq : p ≤ q) (F : Fin 5 → Configuration n → ℝ) :
    (∫ σ, tensor F oldNewShape σ ∂oldNewNativeLaw D μ a p q) =
      ∫ ω, ((terminalRead D μ p (F 2) (anisotropicNativeObservation D μ p ω.1) *
        (terminalRead D μ p (F 3) (anisotropicNativeObservation D μ p ω.1) *
          terminalRead D μ p (F 4) (anisotropicNativeObservation D μ p ω.1))) *
        terminalRead D μ q (F 1) (anisotropicNativeObservation D μ q ω.1)) * F 0 ω.2
      ∂anisotropicMeasureSpinPathLaw D μ a := by
  let s : forestClocks oldNewSideQ := ((),())
  let r : forestClocks oldNewSideP := ((),((),((),())))
  change (∫ σ, tensor F (twoSpineShape (0 ::ₘ 0) oldNewSideQ oldNewSideP) σ ∂
    spinLaw D μ a (twoSpineShape (0 ::ₘ 0) oldNewSideQ oldNewSideP) (twoSpineClocks p q s r)) = _
  rw [twoSpine_tensor D μ a hpq F (0 ::ₘ 0) oldNewSideQ oldNewSideP s r]
  have hq (z : AnisotropicObservationState n) :
      sideRead D μ q F oldNewSideQ s z = terminalRead D μ q (F 1) z := by
    have h := sideRead_cons_terminal D μ q F 1 .nil () z
    change sideRead D μ q F oldNewSideQ s z = _ at h
    rw [h, sideRead_empty, mul_one]
  have hp (z : AnisotropicObservationState n) :
      sideRead D μ p F oldNewSideP r z =
        terminalRead D μ p (F 2) z*(terminalRead D μ p (F 3) z*terminalRead D μ p (F 4) z) := by
    let last : CompactForestShape (Fin 5) := .cons (.leaf (4 ::ₘ 0)) .nil
    let tail : CompactForestShape (Fin 5) := .cons (.leaf (3 ::ₘ 0)) last
    let lr : forestClocks last := ((),())
    let tr : forestClocks tail := ((),lr)
    have h₂ := sideRead_cons_terminal D μ p F 2 tail tr z
    have h₃ := sideRead_cons_terminal D μ p F 3 last lr z
    have h₄ := sideRead_cons_terminal D μ p F 4 .nil () z
    change sideRead D μ p F oldNewSideP r z = _ at h₂
    change sideRead D μ p F tail tr z = _ at h₃
    change sideRead D μ p F last lr z = _ at h₄
    rw [h₂,h₃,h₄,sideRead_empty,mul_one]
  simp only [hp, hq, mul_one, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero]

def optionalSpin (i : Option (Fin n)) (σ : Configuration n) : ℝ :=
  match i with
  | none => 1
  | some j => Paper.spinSign (σ j)

def optionalNativeMean (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (i : Option (Fin n)) (z : AnisotropicDisorderBrownianSample n) : ℝ :=
  match i with
  | none => 1
  | some j => anisotropicProcessMagnetization D μ q z j

theorem terminalRead_optional (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (q : ClockLevel) (i : Option (Fin n)) :
    ∀ᵐ z ∂anisotropicMeasureSampleLaw D μ a,
      terminalRead D μ q (optionalSpin i) (anisotropicNativeObservation D μ q z) =
        optionalNativeMean D μ q i z := by
  cases i with
  | none =>
    filter_upwards with z
    simp [terminalRead, optionalSpin, optionalNativeMean, integral_const, probReal_univ]
  | some i => exact terminalRead_coordinate_ae D μ a q i

def physicalOptionalMean (D : Trial) (q : Level) (i : Option (Fin D.N)) (z : Sample D) : ℝ :=
  match i with
  | none => 1
  | some j => meanComponent D q j z

theorem physicalOptionalMean_measurable (D : Trial) (q : Level) (i : Option (Fin D.N)) :
    Measurable (physicalOptionalMean D q i) := by
  cases i
  · exact measurable_const
  · exact meanComponent_measurable D q _

theorem optionalNativeMean_standard (D : Trial) (ht : 0 < D.ρ) (q : Level)
    (i : Option (Fin D.N)) (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    optionalNativeMean (standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne'
      (by unfold oldTime; linarith)) D.profile.val q i z.1 =
    physicalOptionalMean D q i (standardSKMarkedCompression z) := by
  cases i with
  | none => rfl
  | some i =>
    unfold optionalNativeMean physicalOptionalMean
    rw [standardSKAnisotropicProcessMagnetization]
    rfl

def oldNewTrialLaw (D : Trial) (ht : 0 < D.ρ) (p q : Level) :
    Measure (Outcome (Configuration D.N) oldNewShape) :=
  oldNewNativeLaw (standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne'
    (by unfold oldTime; linarith)) D.profile.val D.s p q

set_option maxHeartbeats 750000 in
theorem oldNewTrialLaw_tensor (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q)
    (f : Configuration D.N → ℝ) (a b c d : Option (Fin D.N)) :
    let F : Fin 5 → Configuration D.N → ℝ := ![f, optionalSpin a, optionalSpin b, optionalSpin c, optionalSpin d]
    (∫ σ, tensor F oldNewShape σ ∂oldNewTrialLaw D ht p q) =
      ∫ z, ((physicalOptionalMean D p b z *
        (physicalOptionalMean D p c z * physicalOptionalMean D p d z)) *
          physicalOptionalMean D q a z) * f z.2 ∂physicalLaw D := by
  intro F
  let S := standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne'
    (show oldTime D < 1 by unfold oldTime; linarith)
  let μ := D.profile.val
  unfold oldNewTrialLaw
  change (∫ σ, tensor F oldNewShape σ ∂oldNewNativeLaw S μ D.s p q) = _
  rw [oldNewNativeLaw_tensor S μ D.s hpq F]
  have e₀ : F 0 = f := rfl
  have e₁ : F 1 = optionalSpin a := rfl
  have e₂ : F 2 = optionalSpin b := rfl
  have e₃ : F 3 = optionalSpin c := rfl
  have e₄ : F 4 = optionalSpin d := rfl
  rw [e₀,e₁,e₂,e₃,e₄]
  have hA := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
    (terminalRead_optional S μ D.s q a))
  have hB := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
    (terminalRead_optional S μ D.s p b))
  have hC := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
    (terminalRead_optional S μ D.s p c))
  have hD := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
    (terminalRead_optional S μ D.s p d))
  let Ψ (z : Sample D) := ((physicalOptionalMean D p b z *
    (physicalOptionalMean D p c z * physicalOptionalMean D p d z)) * physicalOptionalMean D q a z) * f z.2
  have hΨ : Measurable Ψ := (((physicalOptionalMean_measurable D p b).mul
    ((physicalOptionalMean_measurable D p c).mul (physicalOptionalMean_measurable D p d))).mul
      (physicalOptionalMean_measurable D q a)).mul ((measurable_of_finite f).comp measurable_snd)
  calc
    _ = ∫ z, Ψ (standardSKMarkedCompression z) ∂anisotropicMeasureSpinPathLaw S μ D.s := by
      apply integral_congr_ae
      filter_upwards [hA,hB,hC,hD] with z ha hb hc hd
      change terminalRead S μ q (optionalSpin a) _ = _ at ha
      change terminalRead S μ p (optionalSpin b) _ = _ at hb
      change terminalRead S μ p (optionalSpin c) _ = _ at hc
      change terminalRead S μ p (optionalSpin d) _ = _ at hd
      have he (r : Level) (i : Option (Fin D.N)) : optionalNativeMean S μ r i z.1 =
          physicalOptionalMean D r i (standardSKMarkedCompression z) :=
        optionalNativeMean_standard D ht r i z
      simp only [ha,hb,hc,hd, Ψ, he, standardSKMarkedCompression]
    _ = ∫ z, Ψ z ∂(anisotropicMeasureSpinPathLaw S μ D.s).map standardSKMarkedCompression :=
      (integral_map measurable_standardSKMarkedCompression.aemeasurable hΨ.aestronglyMeasurable).symm
    _ = _ := by
      rw [standardSKAnisotropicMarkedLaw D.positiveSize μ D.β (oldTime D) D.s D.positiveBeta.ne'
        (show oldTime D < 1 by unfold oldTime; linarith)]
      rfl

abbrev OldNewOutcome (n : ℕ) := Outcome (Configuration n) oldNewShape

def oldNewOldSpin (σ : OldNewOutcome n) : Configuration n := σ.1.1
def oldNewNewSpin (σ : OldNewOutcome n) : Configuration n := σ.1.2.1
def oldNewBSpin (σ : OldNewOutcome n) : Configuration n := σ.2.1
def oldNewCSpin (σ : OldNewOutcome n) : Configuration n := σ.2.2.1
def oldNewDSpin (σ : OldNewOutcome n) : Configuration n := σ.2.2.2.1

theorem oldNewTrialLaw_monomial (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q)
    (f : Configuration D.N → ℝ) (a b c d : Option (Fin D.N)) :
    (∫ σ, f (oldNewOldSpin σ) * optionalSpin a (oldNewNewSpin σ) * (optionalSpin b (oldNewBSpin σ) *
      (optionalSpin c (oldNewCSpin σ) * optionalSpin d (oldNewDSpin σ))) ∂oldNewTrialLaw D ht p q) =
      ∫ z, ((physicalOptionalMean D p b z *
        (physicalOptionalMean D p c z * physicalOptionalMean D p d z)) *
          physicalOptionalMean D q a z) * f z.2 ∂physicalLaw D := by
  let F : Fin 5 → Configuration D.N → ℝ := ![f,optionalSpin a,optionalSpin b,optionalSpin c,optionalSpin d]
  calc
    _ = (∫ σ, tensor F oldNewShape σ ∂oldNewTrialLaw D ht p q) := by
      apply integral_congr_ae
      filter_upwards with σ
      simp only [oldNewShape, twoSpineShape, oldNewSideP, oldNewSideQ, tensor, forestTensor,
        Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one,
        oldNewOldSpin, oldNewNewSpin, oldNewBSpin, oldNewCSpin, oldNewDSpin]
      rfl
    _ = _ := oldNewTrialLaw_tensor D ht hpq f a b c d

end
end SKSharp.Thermal
