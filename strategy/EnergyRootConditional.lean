module
public import EnergyRootColumns
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem continuous_matrixOperator (n : ℕ) :
    Continuous (fun A : RealMatrix n => (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ)) A) :=
  (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

theorem rootOperator_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable[Path.past D q] (fun ω : Path.Point D => rootOperator D q ω) := by
  let σ : Configuration D.N := default
  have hRoot : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal]
      (fun ω => hessianRoot D q (ω,σ)) := hessianRoot_prefix D q σ
  have hH : Measurable[brownianPast D q] (fun z : Sample D => hessianRoot D q z) :=
    hRoot.comp (comap_measurable Prod.fst)
  have hV : Measurable[brownianPast D q] (fun z : Sample D => rootOperator D q z) :=
    (continuous_matrixOperator D.N).measurable.comp hH
  exact hV.mono (rawPast_le D hN hρ q) le_rfl

theorem rootOperator_cont (D : Trial) (ω : Path.Point D) : Continuous (fun q => rootOperator D q ω) :=
  (continuous_matrixOperator D.N).comp (hessianRoot_cont D ω)

theorem x_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable[Path.past D q] (Path.x D q) := by
  obtain ⟨F,hF,hx⟩ := Path.martingale hN hρ
  rw [← hF q]
  exact (hx.stronglyMeasurable q).measurable

theorem spin_condExp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    (Path.law D)[Path.spin D|Path.past D q] =ᵐ[Path.law D] Path.x D q := by
  let Q := Path.law D
  let r := (Real.sqrt (D.N:ℝ))⁻¹
  have hSpin : Measurable (Path.spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N => r • spinVector σ)).comp
      (measurable_snd.comp (Path.measurable_sample D))
  have hi : Integrable (Path.spin D) Q := Integrable.of_bound hSpin.aestronglyMeasurable 1
    (.of_forall fun ω => (Path.spinNorm D ω).le)
  have he (i : Fin D.N) : ∀ᵐ ω ∂Q, (Q[Path.spin D|Path.past D q] ω) i = (Path.x D q ω) i := by
    let f := fun ω : Path.Point D => Paper.spinSign (ω.2 i)
    have he₀ := (EuclideanSpace.proj i).comp_condExp_comm (m:=Path.past D q) (μ:=Q) hi
    have he₁ := condExp_smul (μ:=Q) r f (Path.past D q)
    have he₂ := ((native.spin.1 D hN hρ).2 q i i).2.2.1
    filter_upwards [he₀,he₁,he₂] with ω h₀ h₁ h₂
    change (Q[Path.spin D|Path.past D q] ω) i = r*spinMean D q ω.1 i
    have hD : (EuclideanSpace.proj i) ∘ Path.spin D = r • f := rfl
    change (Q[Path.spin D|Path.past D q] ω) i = (Q[(EuclideanSpace.proj i) ∘ Path.spin D|Path.past D q] ω) at h₀
    rw [h₀,hD,h₁]
    exact congrArg (fun x : ℝ => r*x) h₂
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact PiLp.ext hω

def rootDisplacement (D : Trial) (q u : Level) (ω : Path.Point D) : Field D.N :=
  rootOperator D q ω (Path.x D u ω - Path.x D q ω)

theorem rootImage_condExp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q u : Level) (hqu : q ≤ u) :
    (Path.law D)[(fun ω : Path.Point D => rootImage D q q ω)|Path.past D u] =ᵐ[Path.law D]
      rootDisplacement D q u := by
  let Q := Path.law D
  let A := fun ω : Path.Point D => rootOperator D q ω
  let R := Path.residual D q
  have hm : Path.past D u ≤ (inferInstance : MeasurableSpace (Path.Point D)) := Path.pastLe hN hρ u
  have ha : Measurable[Path.past D u] A := (rootOperator_past D hN hρ q).mono (Path.pastMono D hqu) le_rfl
  have hx : Measurable[Path.past D u] (Path.x D q) := (x_past D hN hρ q).mono (Path.pastMono D hqu) le_rfl
  have hs : Measurable (Path.spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
      (measurable_snd.comp (Path.measurable_sample D))
  have hi₁ : Integrable (Path.spin D) Q := Integrable.of_bound hs.aestronglyMeasurable 1
    (.of_forall fun ω => (Path.spinNorm D ω).le)
  have hi₂ : Integrable (Path.x D q) Q := Integrable.of_bound (hx.mono hm le_rfl).aestronglyMeasurable 1
    (.of_forall fun ω => Path.meanNorm D q ω)
  have hiR : Integrable R Q := hi₁.sub hi₂
  have hiX : Integrable (fun ω : Path.Point D => rootImage D q q ω) Q :=
    Integrable.of_bound (measurable_rootImage_at D q q).aestronglyMeasurable 2
      (.of_forall fun ω => rootImage_norm D q q ω)
  let B : (Field D.N →L[ℝ] Field D.N) →L[ℝ] Field D.N →L[ℝ] Field D.N :=
    (ContinuousLinearMap.apply ℝ (Field D.N) (E := Field D.N)).flip
  have hA := condExp_bilin_of_stronglyMeasurable_left (μ:=Q) (m:=Path.past D u) B ha.stronglyMeasurable hiX hiR
  have hS := condExp_sub hi₁ hi₂ (Path.past D u)
  filter_upwards [hA,hS,spin_condExp D hN hρ u] with ω hAω hSω hYω
  change (Q[(fun ω : Path.Point D => rootImage D q q ω)|Path.past D u] ω) = rootDisplacement D q u ω
  change (Q[(fun ω : Path.Point D => rootImage D q q ω)|Path.past D u] ω) = A ω (Q[R|Path.past D u] ω) at hAω
  rw [hAω]
  change (Q[R|Path.past D u] ω) = (Q[Path.spin D|Path.past D u] ω)-(Q[Path.x D q|Path.past D u] ω) at hSω
  rw [hSω,hYω,condExp_of_stronglyMeasurable hm hx.stronglyMeasurable hi₂]
  rfl

theorem rootDisplacement_condLe (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q u : Level) (hqu : q ≤ u) :
    (fun ω => ‖rootDisplacement D q u ω‖^2) ≤ᵐ[Path.law D] (Path.law D)[Path.innovation D q|Path.past D u] := by
  let X := fun ω : Path.Point D => rootImage D q q ω
  have hI : Integrable (fun ω => ‖X ω‖ ^ (2:ℝ)) (Path.law D) := by
    simp only [Real.rpow_two]
    refine Integrable.of_bound ((measurable_rootImage_at D q q).norm.pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ω => ?_)
    change ‖‖X ω‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (rootImage_norm D q q ω) 2).trans_eq (by norm_num)
  have h := _root_.Integrable.norm_condExp_rpow_le (m := Path.past D u) (by norm_num : (1:ℝ)≤2) hI
  simp only [Real.rpow_two,show (fun ω => ‖X ω‖^2) = Path.innovation D q from funext (rootImage_diag D q)] at h
  filter_upwards [h,rootImage_condExp D hN hρ q u hqu] with ω hw he
  change ‖(Path.law D)[X|Path.past D u] ω‖^2 ≤ _ at hw
  rw [he] at hw
  exact hw

end
end SKSharp.Energy
