module
public import SX.Errors.Statements.Readout
public import ShortMixedDoublePath
public import EnergyThermalWeight
public import ShortThermalReassembly
public import SitesRestore
public import SitesCombPartition
public import PlacementComb

namespace SKSharp.Errors.Proofs

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

private lemma sideAverage_memLp_top (D : Trial) {j : ℕ} (x : SKSharp.JointTimes j)
    (G : SKSharp.JointTest j D.N) :
    MemLp (fun ω : SKSharp.Path.Point D => SKSharp.jointSideAverage D x G ω) ⊤
      (SKSharp.Path.law D) := by
  obtain ⟨C, _, hC⟩ := SKSharp.Heat.Sites.finite_bound G
  have hb : ∀ y, ‖G y‖ ≤ C := fun y => by
    rw [Real.norm_eq_abs]
    exact hC y
  exact SKSharp.Heat.Sites.rawPrefixRead_memLp_top D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1)) G hb

public theorem PathIntegrable : SKSharp.ErrPathIntegrableStatement := by
  unfold SKSharp.ErrPathIntegrableStatement
  intro r
  unfold SKSharp.ErrRow.pathPaid
  have hN : 2 ≤ r.D.N := by
    have h1 := r.hN
    have h2 := r.hm
    omega
  have hρ : 0 < r.D.ρ := r.ht.1
  have : IsProbabilityMeasure (physicalLaw r.D) :=
    vectorMeasureSpinPathLaw_probability r.D.profile.val r.D.β (oldTime r.D) r.D.s
      (oldTimeBound r.D)
  have : IsProbabilityMeasure (SKSharp.Path.law r.D) := by
    unfold SKSharp.Path.law
    infer_instance
  have hc : MemLp (fun ω : SKSharp.Path.Point r.D => centeredSelf r.D r.p ω) ⊤
      (SKSharp.Path.law r.D) :=
    SKSharp.Thermal.centeredSelf_memLp r.D r.p ⊤
  have hsq : MemLp (fun ω : SKSharp.Path.Point r.D => (centeredSelf r.D r.p ω) ^ 2) ⊤
      (SKSharp.Path.law r.D) := by
    have e : (fun ω : SKSharp.Path.Point r.D => (centeredSelf r.D r.p ω) ^ 2) =
        fun ω => centeredSelf r.D r.p ω * centeredSelf r.D r.p ω :=
      funext fun ω => sq _
    rw [e]
    exact hc.fun_mul hc
  have hT : MemLp (fun ω : SKSharp.Path.Point r.D =>
      SKSharp.Energy.V r.D r.p ω + 2 * SKSharp.Path.covarianceForm r.D r.p
        (SKSharp.Path.x r.D r.p ω) ω) ⊤ (SKSharp.Path.law r.D) :=
    (SKSharp.Energy.V_memLp_top r.D hN hρ r.p).add
      ((SKSharp.Energy.covarianceForm_mean_memLp_top r.D hN hρ r.p).const_mul 2)
  have hJ := sideAverage_memLp_top r.D r.x r.G
  have hJ' := sideAverage_memLp_top r.D r.x (fun z => |r.G z|)
  exact ⟨(hJ.fun_mul hsq).integrable le_top, (hJ'.fun_mul hT).integrable le_top⟩

end SKSharp.Errors.Proofs
