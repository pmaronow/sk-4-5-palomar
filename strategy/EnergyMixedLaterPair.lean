module
public import EnergyMixedLater
public import MovingPhysical

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

def readPairX (D : Trial) (q : Level) (ω : Path.Point D) : ℝ :=
  ∫ z : Configuration D.N × Configuration D.N,
    QuantitativePaper.overlap D.N z.1 z.2 - expectedSelfOverlap D q ∂(Path.draw D q ω).prod (Path.draw D q ω)

theorem readPairX_measurable (D : Trial) : Measurable (Function.uncurry (readPairX D)) := by
  let F (q : Level) (σ : Configuration D.N) (b : Path.Branch D) :=
    QuantitativePaper.overlap D.N σ b.2 - expectedSelfOverlap D q
  let G (q : Level) (b : Path.Branch D) := Path.read D q (F q b.2) b.1
  have h : Measurable (fun z : Level × Path.Point D => Path.read D z.1 (G z.1) z.2) := by
    refine Path.read_joint measurable_id (F:=G) (fun σ => ?_)
    refine Path.read_joint measurable_id (F:=fun q => F q σ) (fun τ => ?_)
    have hmean : Measurable (fun z : Level × Path.Point D => expectedSelfOverlap D z.1) :=
      (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst
    exact (measurable_const (a:=QuantitativePaper.overlap D.N σ τ)).sub hmean
  have he : (fun z : Level × Path.Point D => Path.read D z.1 (G z.1) z.2) = Function.uncurry (readPairX D) := by
    funext z
    let T (b : Configuration D.N × Configuration D.N) := QuantitativePaper.overlap D.N b.1 b.2 - expectedSelfOverlap D z.1
    change (∫ σ, ∫ τ, T (σ,τ) ∂Path.draw D z.1 z.2 ∂Path.draw D z.1 z.2) =
      ∫ b, T b ∂(Path.draw D z.1 z.2).prod (Path.draw D z.1 z.2)
    exact (integral_prod T Integrable.of_finite).symm
  rwa [he] at h

theorem readPairX_eq_fluctuation (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    readPairX D q =ᵐ[Path.law D] Moving.fluctuation D q := by
  filter_upwards [drawCentered_mean_zero D hρ q] with ω hw
  let B := Moving.fluctuation D q ω
  have h (z : Configuration D.N × Configuration D.N) : QuantitativePaper.overlap D.N z.1 z.2 - expectedSelfOverlap D q =
      (QuantitativePaper.overlap D.N z.1 z.2 - selfOverlap D q ω)+B := by
    unfold B Moving.fluctuation centeredSelf
    ring
  unfold readPairX
  simp_rw [h]
  rw [integral_add Integrable.of_finite (integrable_const _),hw,integral_const,probReal_univ,one_smul,zero_add]

theorem later_readPairX_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ν : Measure Level} [IsFiniteMeasure ν]
    (a : Level → ℝ) (l r : Level) :
    Moving.later ν (readPairX D) a l r =ᵐ[Path.law D] Moving.later ν (Moving.fluctuation D) a l r := by
  have he : MeasurableSet {z : Level × Path.Point D | readPairX D z.1 z.2 = Moving.fluctuation D z.1 z.2} :=
    measurableSet_eq_fun (readPairX_measurable D) (Moving.fluctuation_meas hN hρ)
  have h : ∀ᵐ ω ∂Path.law D, ∀ᵐ q ∂ν.restrict (Ioc l r), readPairX D q ω = Moving.fluctuation D q ω :=
    (Measure.ae_ae_comm he).mp (.of_forall fun q => readPairX_eq_fluctuation D hρ q)
  filter_upwards [h] with ω hω
  exact integral_congr_ae (hω.mono fun _ h => congrArg (_ * ·) h)

def latePairPayoff (D : Trial) (p : Level) (ν : Measure Level) (a : Level → ℝ) (l r : Level)
    (F : Path.Branch D → ℝ) : ℝ :=
  ∫ z, F z * centeredLeaf D p z * Moving.later ν (readPairX D) a l r z.1 ∂Path.branchLaw D p

theorem latePairPayoff_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ν : Measure Level} [IsFiniteMeasure ν]
    (p l r : T → Level) (a : T → Level → ℝ)
    (F : T → Path.Branch D → ℝ) (hF : ∀ᵐ z ∂χ, Measurable (F z) ∧ ∃ L : ℝ, ∀ x, ‖F z x‖ ≤ L)
    {A B : ℝ} (hA : Moving.Majorant χ (fun z => childThermalWeight D (p z) (F z)) A)
    (hB : Moving.NormCost (Path.law D) χ (fun z => Path.read D (p z) (fun x => |F z x|))
      (fun z => Moving.later ν (Moving.fluctuation D) (a z) (l z) (r z)) B) :
    Moving.Majorant χ (fun z => |latePairPayoff D (p z) ν (a z) (l z) (r z) (F z)|)
      (Real.sqrt A*Real.sqrt B) := by
  refine (sqrtProduct_majorant hA hB.cost).mono ?_
  filter_upwards [hF,hB.bounded] with z hFz hb
  obtain ⟨hFm,L,hL⟩ := hFz
  let U := Moving.later ν (Moving.fluctuation D) (a z) (l z) (r z)
  have he := (branchLaw_fst_preserving D (p z)).quasiMeasurePreserving.ae
    (later_readPairX_eq D hN hρ (ν:=ν) (a z) (l z) (r z))
  have hh : latePairPayoff D (p z) ν (a z) (l z) (r z) (F z) =
      ∫ x, F z x*centeredLeaf D (p z) x*U x.1 ∂Path.branchLaw D (p z) := by
    unfold latePairPayoff
    refine integral_congr_ae (he.mono fun x hx => ?_)
    exact congrArg (fun t : ℝ => F z x*centeredLeaf D (p z) x*t) hx
  rw [hh]
  exact childPayoff_abs_le D (p z) hFm hL hb.2.2

end
end SKSharp.Energy
