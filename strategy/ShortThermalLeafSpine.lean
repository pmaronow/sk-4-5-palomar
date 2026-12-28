module
public import ShortThermalCompactThree
public import ShortThermalCompactOldNew

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ} {X : Type}

def leafSideForest : List X → CompactForestShape X
  | [] => .nil
  | x :: l => .cons (.leaf (x ::ₘ 0)) (leafSideForest l)

def leafSideClocks : (l : List X) → forestClocks (leafSideForest l)
  | [] => ()
  | _ :: l => ((),leafSideClocks l)

theorem leafSideRead (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (l : List X) (z : AnisotropicObservationState n) :
    sideRead D μ p F (leafSideForest l) (leafSideClocks l) z =
      (l.map (fun x => terminalRead D μ p (F x) z)).prod := by
  induction l with
  | nil => exact sideRead_empty D μ p F z
  | cons x l ih =>
    change sideRead D μ p F (.cons (.leaf (x ::ₘ 0)) (leafSideForest l)) ((),leafSideClocks l) z =
      terminalRead D μ p (F x) z * (l.map (fun x => terminalRead D μ p (F x) z)).prod
    rw [sideRead_cons_terminal, ih]

def leafSpineShape (x : X) (U Q P : List X) : CompactShape X :=
  threeSpineShape (x ::ₘ 0) (leafSideForest U) (leafSideForest Q) (leafSideForest P)

def leafSpineClocks (x : X) (U Q P : List X) (p q u : Level) : clocks (leafSpineShape x U Q P) :=
  threeSpineClocks p q u (leafSideClocks U) (leafSideClocks Q) (leafSideClocks P)

def leafSpineLaw (D : Trial) (ht : 0 < D.ρ) (x : X) (U Q P : List X) (p q u : Level) :
    Measure (Outcome (Configuration D.N) (leafSpineShape x U Q P)) :=
  spinLaw (standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne'
    (by unfold oldTime; linarith)) D.profile.val D.s (leafSpineShape x U Q P)
    (leafSpineClocks x U Q P p q u)

theorem leafSpineLaw_probability (D : Trial) (ht : 0 < D.ρ) (x : X) (U Q P : List X)
    (p q u : Level) : IsProbabilityMeasure (leafSpineLaw D ht x U Q P p q u) :=
  spinLaw_probability _ _ _ _ _

def physicalSideRead (D : Trial) (q : Level) (F : X → Option (Fin D.N)) (l : List X)
    (z : Sample D) : ℝ := (l.map (fun x => physicalOptionalMean D q (F x) z)).prod

theorem measurable_physicalSideRead (D : Trial) (q : Level) (F : X → Option (Fin D.N))
    (l : List X) : Measurable (physicalSideRead D q F l) := by
  induction l with
  | nil => exact measurable_const
  | cons x l ih => exact (physicalOptionalMean_measurable D q (F x)).mul ih

set_option maxHeartbeats 850000 in
theorem leafSpineLaw_tensor (D : Trial) (ht : 0 < D.ρ) [DecidableEq X]
    (x : X) (U Q P : List X) (hxU : x ∉ U) (hxQ : x ∉ Q) (hxP : x ∉ P)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    (f : Configuration D.N → ℝ) (F : X → Option (Fin D.N)) :
    let g : X → Configuration D.N → ℝ := fun y => if y=x then f else optionalSpin (F y)
    (∫ σ, tensor g (leafSpineShape x U Q P) σ ∂leafSpineLaw D ht x U Q P p q u) =
      ∫ z, physicalSideRead D p F P z * physicalSideRead D q F Q z *
        physicalSideRead D u F U z * f z.2 ∂physicalLaw D := by
  intro g
  let S := standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne'
    (show oldTime D < 1 by unfold oldTime; linarith)
  let μ := D.profile.val
  let ν := anisotropicMeasureSpinPathLaw S μ D.s
  unfold leafSpineLaw leafSpineShape leafSpineClocks
  rw [threeSpine_tensor S μ D.s hpq hqu g (x ::ₘ 0) (leafSideForest U) (leafSideForest Q)
    (leafSideForest P) (leafSideClocks U) (leafSideClocks Q) (leafSideClocks P)]
  simp only [leafSideRead, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
    Multiset.prod_zero, mul_one]
  have read (r : Level) (l : List X) (hl : x ∉ l) :
      (fun z : AnisotropicDisorderBrownianSample D.N × Configuration D.N =>
        (l.map (fun y => terminalRead S μ r (g y) (anisotropicNativeObservation S μ r z.1))).prod)
        =ᵐ[ν] fun z => physicalSideRead D r F l (standardSKMarkedCompression z) := by
    induction l with
    | nil => exact ae_eq_refl _
    | cons y l ih =>
      have hy : y ≠ x := fun h => hl (h ▸ List.mem_cons_self)
      have hg : g y=optionalSpin (F y) := ite_eq_right hy
      have hopt := ((measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s).quasiMeasurePreserving.ae
        (terminalRead_optional S μ D.s r (F y)))
      filter_upwards [hopt, ih (fun h => hl (List.mem_cons_of_mem y h))] with z hz hrec
      change (l.map (fun y => terminalRead S μ r (g y) (anisotropicNativeObservation S μ r z.1))).prod =
        physicalSideRead D r F l (standardSKMarkedCompression z) at hrec
      change terminalRead S μ r (g y) (anisotropicNativeObservation S μ r z.1) *
        (l.map (fun y => terminalRead S μ r (g y) (anisotropicNativeObservation S μ r z.1))).prod =
          physicalOptionalMean D r (F y) (standardSKMarkedCompression z) *
            physicalSideRead D r F l (standardSKMarkedCompression z)
      change terminalRead S μ r (optionalSpin (F y)) (anisotropicNativeObservation S μ r z.1) =
        optionalNativeMean S μ r (F y) z.1 at hz
      rw [hg,hrec,hz]
      exact congrArg (· * physicalSideRead D r F l (standardSKMarkedCompression z))
        (optionalNativeMean_standard D ht r (F y) z)
  let Ψ (z : Sample D) := physicalSideRead D p F P z * physicalSideRead D q F Q z *
    physicalSideRead D u F U z * f z.2
  have hΨ : Measurable Ψ := (((measurable_physicalSideRead D p F P).mul
    (measurable_physicalSideRead D q F Q)).mul (measurable_physicalSideRead D u F U)).mul
      ((measurable_of_finite f).comp measurable_snd)
  have hg : g x = f := ite_eq_left rfl
  calc
    _ = ∫ z, Ψ (standardSKMarkedCompression z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [read p P hxP, read q Q hxQ, read u U hxU] with z hp hq hu
      change (P.map (fun y => terminalRead S μ p (g y) (anisotropicNativeObservation S μ p z.1))).prod =
        physicalSideRead D p F P (standardSKMarkedCompression z) at hp
      change (Q.map (fun y => terminalRead S μ q (g y) (anisotropicNativeObservation S μ q z.1))).prod =
        physicalSideRead D q F Q (standardSKMarkedCompression z) at hq
      change (U.map (fun y => terminalRead S μ u (g y) (anisotropicNativeObservation S μ u z.1))).prod =
        physicalSideRead D u F U (standardSKMarkedCompression z) at hu
      rw [hp,hq,hu,hg]
      rfl
    _ = ∫ z, Ψ z ∂ν.map standardSKMarkedCompression :=
      (integral_map measurable_standardSKMarkedCompression.aemeasurable hΨ.aestronglyMeasurable).symm
    _ = _ := by
      unfold ν
      rw [standardSKAnisotropicMarkedLaw D.positiveSize μ D.β (oldTime D) D.s D.positiveBeta.ne'
        (show oldTime D < 1 by unfold oldTime; linarith)]
      rfl

end
end SKSharp.Thermal
