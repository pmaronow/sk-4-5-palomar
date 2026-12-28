module
public import UQMixedFrame
public import UQExteriorClock

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat CompactShape CompactTree Spine Cubic
open scoped Classical InnerProductSpace ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X : Type}

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

private instance (D : Trial) (S : Spine X) :
    MeasurableSingletonClass (SideOutcome D.N S) := forestOutcomeSingleton S.sideShape

def exteriorSideKernel (D : Trial) (S : Spine X) : Kernel (Path.Point D) (SideOutcome D.N S) :=
  (S.trialSideKernel D).comap (fun ω : Path.Point D => (show Sample D from ω)) (Path.measurable_sample D)

instance (D : Trial) (S : Spine X) : IsMarkovKernel (exteriorSideKernel D S) := by
  let _ := S.trialSideKernel_markov D
  unfold exteriorSideKernel
  infer_instance

abbrev ExteriorSideSample (D : Trial) (S : Spine X) := Path.Point D × SideOutcome D.N S

def exteriorSideLaw (D : Trial) (S : Spine X) : Measure (ExteriorSideSample D S) :=
  Path.law D ⊗ₘ exteriorSideKernel D S

instance (D : Trial) (S : Spine X) : IsProbabilityMeasure (exteriorSideLaw D S) := by
  unfold exteriorSideLaw
  infer_instance

def exteriorRead (D : Trial) (S : Spine X) (x : X) (u : ExteriorSideSample D S) : Path.Branch D :=
  (u.1,sideSpin D S u.2 x)

theorem exteriorRead_measurable (D : Trial) (S : Spine X) (x : X) :
    Measurable (exteriorRead D S x) :=
  measurable_fst.prodMk ((measurable_of_finite (fun ζ => sideSpin D S ζ x)).comp measurable_snd)

theorem exteriorSideLaw_map (D : Trial) (hρ : 0 < D.ρ) (S : Spine X) (hS : S.sideOrdered)
    (a : Level) (x : X) (hx : S.labels.count x = 1) :
    (exteriorSideLaw D S).map (exteriorRead D S x) = Path.branchLaw D (exteriorDeparture a S x) := by
  let f := fun ζ : SideOutcome D.N S => sideSpin D S ζ x
  have hf : Measurable f := measurable_of_finite _
  have h : (exteriorSideKernel D S).map f =ᵐ[Path.law D] Path.draw D (exteriorDeparture a S x) :=
    (trialSideKernel_map_exterior D hρ S hS a x hx).mono fun ω hw => by
      rwa [Kernel.map_apply _ hf,exteriorSideKernel,Kernel.comap_apply]
  change (Path.law D ⊗ₘ exteriorSideKernel D S).map (Prod.map id f) = _
  rw [← Measure.compProd_map hf,Measure.compProd_congr h]

def exteriorBothIncrement (D : Trial) (S : Spine X) (x y : X) (q p : Level)
    (G : SideOutcome D.N S → ℝ) : ℝ :=
  ∫ u, G u.2 * (terminalIncrement D q p (exteriorRead D S x u) *
    terminalIncrement D q p (exteriorRead D S y u)) ∂exteriorSideLaw D S

theorem exteriorIncrement_memLp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) (x : X) (q p : Level) :
    MemLp (fun u => terminalIncrement D q p (exteriorRead D S x u)) ⊤ (exteriorSideLaw D S) :=
  MemLp.of_bound ((terminalIncrement_measurable D hN hρ q p).comp (exteriorRead_measurable D S x)).aestronglyMeasurable
    2 (.of_forall fun u => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D q p (exteriorRead D S x u)))

theorem exteriorBothIncrement_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) (hS : S.sideOrdered) (a : Level) (x y : X)
    (hx : S.labels.count x = 1) (hy : S.labels.count y = 1) (q p : Level)
    (G : SideOutcome D.N S → ℝ) {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ ζ, |G ζ| ≤ L) :
    |exteriorBothIncrement D S x y q p G| ≤ L *
      √(∫ u, (terminalIncrement D q p u)^2 ∂Path.branchLaw D (exteriorDeparture a S x)) *
      √(∫ u, (terminalIncrement D q p u)^2 ∂Path.branchLaw D (exteriorDeparture a S y)) := by
  let μ := exteriorSideLaw D S
  let F := fun u => terminalIncrement D q p (exteriorRead D S x u)
  let H := fun u => terminalIncrement D q p (exteriorRead D S y u)
  have hF : MemLp F ⊤ μ := exteriorIncrement_memLp D hN hρ S x q p
  have hH : MemLp H ⊤ μ := exteriorIncrement_memLp D hN hρ S y q p
  have hC := Thermal.nonnegative_Cauchy (hF.mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ from le_top)).norm
    (hH.mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ from le_top)).norm
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
  have hI : Integrable (fun u => L*(‖F u‖*‖H u‖)) μ :=
    ((Delay.bounded_mul hF.norm hH.norm).integrable le_top).const_mul _
  have hMap (w : X) (hw : S.labels.count w = 1) :
      (∫ u, (terminalIncrement D q p (exteriorRead D S w u))^2 ∂μ) =
        ∫ u, (terminalIncrement D q p u)^2 ∂Path.branchLaw D (exteriorDeparture a S w) := by
    rw [← exteriorSideLaw_map D hρ S hS a w hw]
    exact (integral_map (exteriorRead_measurable D S w).aemeasurable
      ((terminalIncrement_measurable D hN hρ q p).pow_const 2).aestronglyMeasurable).symm
  unfold exteriorBothIncrement
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ u, L*(‖F u‖*‖H u‖) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hI (.of_forall fun u => ?_)
      change |G u.2*(F u*H u)| ≤ L*(‖F u‖*‖H u‖)
      rw [abs_mul,abs_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hL u.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ L*(√(∫ u, F u^2 ∂μ)*√(∫ u, H u^2 ∂μ)) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hL₀
      simpa only [Real.norm_eq_abs,sq_abs] using hC
    _ = _ := by
      dsimp only [F,H]
      rw [hMap x hx,hMap y hy,mul_assoc]

end
end SKSharp.UpperFlank
