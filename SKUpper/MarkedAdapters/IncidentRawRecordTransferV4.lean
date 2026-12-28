module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import SKUpper.Marked.SubdivisionObservedRecords
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private integral_stdGaussian_couplings incident_energy_scale
  rowPotential_eq_of_terminalEnergy continuation_eq_of_terminalEnergy from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem weightedRawRecord_integralV4 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (F : Couplings m × RowRecords m T → ℝ) (hmF : Measurable F)
    (C : ℝ) (hF : ∀ z, ‖F z‖ ≤ C) :
    (∫ g : EuclideanSpace ℝ (Edge m), rootWeight R g *
      (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation R (WithLp.ofLp g) q T 0) ∂stdGaussian _) =
      rootNormalizer R * ∫ z, F z ∂rawLaw R q T := by
  let E := rowScheduleKernel R q
  let K := rowRootRecordKernel R q E T
  let H := fun g : Couplings m => ∫ y, F (g,y) ∂treeContinuation R g q T 0
  let U := fun g : Couplings m => R.s * rowPotential R g 0 0
  let N := fun g => Real.exp (U g) * H g
  have hr := rootTilt m R hR
  let := rowRoot_probability R hr
  have he := SKUpper.Subdivision.rowScheduleKernel_markov_admissible R hR q hq
  let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR q hq T
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  have hLaw : rawLaw R q T = rowRoot R ⊗ₘ K :=
    rawLaw_eq_compProd R q E he (SKUpper.Subdivision.rowScheduleKernel_apply_admissible R hR q) T
  have hK (g : Couplings m) : K g = treeContinuation R g q T 0 := by
    rw [show K = rowRootRecordKernel R q (rowScheduleKernel R q) T from rfl, rowRootRecordKernel,
      Kernel.comap_apply,SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR q hq]
  have hInt : Integrable F (rowRoot R ⊗ₘ K) :=
    Integrable.of_bound hmF.aestronglyMeasurable C (.of_forall hF)
  have hH : StronglyMeasurable H := by
    simpa only [H,hK] using hmF.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU : Measurable U := ((Marked.measurable_rowPotential R hc).comp
    (f := fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ)))
      (measurable_id.prodMk measurable_const)).const_mul R.s
  have hN : StronglyMeasurable N := hU.exp.stronglyMeasurable.mul hH
  change (∫ g : EuclideanSpace ℝ (Edge m), N (WithLp.ofLp g) ∂stdGaussian _) = _
  rw [integral_stdGaussian_couplings N hN,hLaw,Measure.integral_compProd hInt]
  simp_rw [hK]
  change (∫ g, N g ∂couplingLaw m) = rootNormalizer R * ∫ g, H g ∂(couplingLaw m).tilted U
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div]
  change _ = rootNormalizer R * ∫ g, N g / rootNormalizer R ∂couplingLaw m
  rw [integral_div, mul_div_cancel₀ _ (rootNormalizer_pos R hr).ne']

theorem incidentSelected_record_and_weight_eqV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 1) (g : EuclideanSpace ℝ (Edge ((D.N-1)+2)))
    {d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (x : Fin ((D.N-1)+2) → ℝ) :
    let R := incidentOnlyRow D ζ color t
    let S := incidentOnlyRow D ζ color 1
    let w := gaussianSelectedScale (incidentMask D color) t g
    rootWeight S w = rootWeight R g ∧
      treeContinuation S (WithLp.ofLp w) q T x = treeContinuation R (WithLp.ofLp g) q T x := by
  intro R S w
  have hμ : R.μ = S.μ := rfl
  have hs : R.s = S.s := rfl
  have hc : R.clock = S.clock := rfl
  have hE : rowEnergy R (WithLp.ofLp g) = rowEnergy S (WithLp.ofLp w) :=
    funext fun y => funext fun σ => incident_energy_scale D ζ color ht g y σ
  refine ⟨?_, (congrFun (continuation_eq_of_terminalEnergy hμ hs hc hE q T) x).symm⟩
  have hP := rowPotential_eq_of_terminalEnergy hμ hc hE
  change Real.exp (S.s * rowPotential S (WithLp.ofLp w) 0 0) =
    Real.exp (R.s * rowPotential R (WithLp.ofLp g) 0 0)
  rw [← hs,← hP]

theorem selectedIncidentRawRecord_integralV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hR : AdmissibleRow (incidentOnlyRow D ζ color t))
    {d : ℕ} (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (F : Couplings ((D.N-1)+2) × RowRecords ((D.N-1)+2) T → ℝ)
    (hmF : Measurable F) (C : ℝ) (hF : ∀ z, ‖F z‖ ≤ C) :
    let w := gaussianSelectedScale (incidentMask D color) t
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color t
    (∫ g, rootWeight S (w g) *
      (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation S (WithLp.ofLp (w g)) q T 0) ∂stdGaussian _) =
      rootNormalizer R * ∫ z, F z ∂rawLaw R q T := by
  intro w S R
  rw [← weightedRawRecord_integralV4 R hR q hq T F hmF C hF]
  apply integral_congr_ae
  exact .of_forall fun g => by
    obtain ⟨hz,hl⟩ := incidentSelected_record_and_weight_eqV4 D ζ color ht g q T 0
    change rootWeight S (w g) * (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation S (WithLp.ofLp (w g)) q T 0) =
      rootWeight R g * (∫ y, F (WithLp.ofLp g,y) ∂treeContinuation R (WithLp.ofLp g) q T 0)
    rw [show rootWeight S (w g) = rootWeight R g from hz,
      show treeContinuation S (WithLp.ofLp (w g)) q T 0 = treeContinuation R (WithLp.ofLp g) q T 0 from hl]

end SKUpper.Marked.IncidentSpatial
