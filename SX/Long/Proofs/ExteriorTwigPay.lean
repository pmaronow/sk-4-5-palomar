module
public import SX.Long.Statements.ExteriorTwig

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

private theorem exteriorTwig_domain_measurable :
    MeasurableSet {z : SKSharp.LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} := by
  have hleft : MeasurableSet {z : SKSharp.LongList | (0 : Level) < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hmiddle : MeasurableSet {z : SKSharp.LongList | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hright : MeasurableSet {z : SKSharp.LongList | z.1 < (1 : Level)} :=
    measurableSet_lt measurable_fst measurable_const
  convert hleft.inter (hmiddle.inter hright) using 1
  ext z
  simp

private theorem exteriorTwig_cap_nonneg (d : SKSharp.Long.Row) (t : ℝ)
    (hd : SKSharp.Long.Exterior.Data d t) (z : SKSharp.LongList) :
    0 ≤ SKSharp.Long.Exterior.twigCap d z := by
  obtain ⟨hM, hv, hH, hu, hΔ, _⟩ := hd.scale.pos
  have hT : 0 ≤ physicalThermalSquare d.D z.2 := by
    unfold physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ 4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d) := by
    positivity
  have hJ : 0 ≤ 8*physicalThermalSquare d.D z.2 +
      2*(4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d)) := by
    positivity
  have hP : 0 ≤ 2*d.v + 80000*d.R^2*(d.v+SKSharp.Long.Exterior.uScale d+d.Δ) := by
    positivity
  unfold SKSharp.Long.Exterior.twigCap
  split_ifs <;> positivity

public theorem ExteriorTwigPay : SKSharp.Long.Exterior.TwigPayStatement := by
  intro hTrace d t hd f u hAE hCapInt hCapBound
  obtain ⟨hM, hv, hH, hu, hΔ, hpad⟩ := hd.scale.pos
  obtain ⟨hTInt, hTBound, _, _⟩ := hd.thermal.old
  have ht12 : (10 : ℝ)^12 ≤ t := hd.scale.large
  have ht1 : (1 : ℝ) ≤ t := by norm_num at ht12 ⊢; linarith
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht1
  have hρ : 0 < d.D.ρ := d.ht.1
  have htrace := hTrace d.D d.m d.hm d.size d.ht d.hc d.geo.mass d.H hH
    f.i f.j f.ne u
  let dom : Set SKSharp.LongList :=
    {z | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1}
  let Gv (z : SKSharp.LongList) : ℝ := if z ∈ dom then
    SKSharp.Long.Exterior.groupedAt d f u z else 0
  have hdom : MeasurableSet dom := exteriorTwig_domain_measurable
  have hsub : Measurable (dom.domRestrict Gv) := by
    have hc : Continuous (dom.domRestrict (SKSharp.Long.Exterior.groupedAt d f u)) := by
      exact continuousOn_iff_continuous_domRestrict.mp htrace
    have hm := hc.measurable
    convert hm using 1
    funext z
    simp [Gv, z.property]
  have hsubc : Measurable (domᶜ.domRestrict Gv) := by
    have heq : domᶜ.domRestrict Gv =
        fun _ : {z : SKSharp.LongList // z ∈ domᶜ} => (0 : ℝ) := by
      funext z
      by_cases hz : (z : SKSharp.LongList) ∈ dom
      · exact (False.elim (z.property hz))
      · simp [Gv, hz]
    rw [heq]
    exact measurable_const
  have hGv : Measurable Gv := measurable_of_restrict_of_restrict_compl hdom hsub hsubc
  have hversion : Measurable (fun z : SKSharp.LongList =>
      Gv (SKSharp.Long.diag z) - Gv z) := by
    exact (hGv.comp (measurable_snd.prodMk measurable_snd)).sub hGv
  have hversionAE : SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) =ᵐ[d.π]
      fun z => Gv (SKSharp.Long.diag z) - Gv z := by
    filter_upwards [hd.support.good] with z hz
    have hzDom : z ∈ dom := ⟨hz.1.1, hz.1.2.1.le, hz.1.2.2⟩
    have hdiagDom : SKSharp.Long.diag z ∈ dom := by
      unfold SKSharp.Long.diag
      exact ⟨hz.1.1, le_rfl, lt_trans hz.1.2.1 hz.1.2.2⟩
    simp [SKSharp.Long.diff, Gv, hzDom, hdiagDom]
  have hdiffMeas : AEStronglyMeasurable
      (SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u)) d.π :=
    hversion.aestronglyMeasurable.congr hversionAE.symm
  have hVarInt : Integrable (fun z : SKSharp.LongList => replicaVariance d.D z.2) d.π :=
    hd.support.variance.1
  have hVarBound : (∫ z, replicaVariance d.D z.2 ∂d.π) ≤ paddedDefect d.D :=
    hd.support.variance.2
  have hVarTerm : Integrable (fun z : SKSharp.LongList =>
      d.H^2 * replicaVariance d.D z.2) d.π := hVarInt.const_mul (d.H^2)
  have hThermTerm : Integrable (fun z : SKSharp.LongList =>
      (d.H*d.v) * physicalThermalSquare d.D z.2) d.π := hTInt.const_mul (d.H*d.v)
  have hMainTerm : Integrable (fun z : SKSharp.LongList => t^3 *
      (d.H^2*replicaVariance d.D z.2 + d.H*d.v*physicalThermalSquare d.D z.2)) d.π := by
    exact (hVarTerm.add hThermTerm).const_mul (t^3)
  have hCapTerm : Integrable (fun z : SKSharp.LongList => 4*SKSharp.Long.Exterior.twigCap d z) d.π :=
    hCapInt.const_mul 4
  let B (z : SKSharp.LongList) := t^3 *
      (d.H^2*replicaVariance d.D z.2 + d.H*d.v*physicalThermalSquare d.D z.2) +
        4*SKSharp.Long.Exterior.twigCap d z
  have hBInt : Integrable B d.π := by
    exact hMainTerm.add hCapTerm
  have hBNonneg : ∀ z, 0 ≤ B z := by
    intro z
    have hV : 0 ≤ replicaVariance d.D z.2 := replicaVariance_nonneg d.D z.2
    have hT : 0 ≤ physicalThermalSquare d.D z.2 := by
      unfold physicalThermalSquare
      exact integral_nonneg fun _ => sq_nonneg _
    have hC := exteriorTwig_cap_nonneg d t hd z
    dsimp [B]
    positivity
  have hbound : ∀ᵐ z ∂d.π,
      ‖SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z‖ ≤ B z := by
    filter_upwards [hAE] with z hz
    rw [Real.norm_eq_abs]
    calc
      |SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z| =
          |(SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z +
            SKSharp.Long.Exterior.movingFull d f u z) -
            SKSharp.Long.Exterior.movingFull d f u z| := by congr 1; ring
      _ = |(SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z +
            SKSharp.Long.Exterior.movingFull d f u z) +
            (-SKSharp.Long.Exterior.movingFull d f u z)| := by congr 1
      _ ≤ |SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z +
            SKSharp.Long.Exterior.movingFull d f u z| +
            |-SKSharp.Long.Exterior.movingFull d f u z| := abs_add_le _ _
      _ = |SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z +
            SKSharp.Long.Exterior.movingFull d f u z| +
            |SKSharp.Long.Exterior.movingFull d f u z| := by rw [abs_neg]
      _ ≤ B z := by
        dsimp [B]
        exact add_le_add hz.1 hz.2
  have hDiffInt : Integrable (SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u)) d.π :=
    hBInt.mono' hdiffMeas hbound
  have hMainIntegral : (∫ z, t^3 *
      (d.H^2*replicaVariance d.D z.2 + d.H*d.v*physicalThermalSquare d.D z.2) ∂d.π) =
      t^3 * (d.H^2 * (∫ z, replicaVariance d.D z.2 ∂d.π) +
        d.H*d.v * (∫ z, physicalThermalSquare d.D z.2 ∂d.π)) := by
    rw [integral_const_mul, integral_add hVarTerm hThermTerm,
      integral_const_mul, integral_const_mul]
  have hCapIntegral : (∫ z, 4*SKSharp.Long.Exterior.twigCap d z ∂d.π) =
      4 * (∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) := by
    rw [integral_const_mul]
  have hBIntegral : (∫ z, B z ∂d.π) =
      t^3 * (d.H^2 * (∫ z, replicaVariance d.D z.2 ∂d.π) +
        d.H*d.v * (∫ z, physicalThermalSquare d.D z.2 ∂d.π)) +
        4 * (∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) := by
    simp only [B]
    rw [integral_add hMainTerm hCapTerm, hMainIntegral, hCapIntegral]
  have hCost0 : 0 ≤ SKSharp.Long.Exterior.cost d := hd.scale.rate.1
  have hs : 0 < d.D.s := (Set.mem_Ioc.mp d.D.floorRange).1
  have hCostVar : d.H^2*paddedDefect d.D ≤ SKSharp.Long.Exterior.cost d := by
    unfold SKSharp.Long.Exterior.cost
    have h2 : 0 ≤ d.H^2/(d.M*d.D.s) := by positivity
    have h3 : 0 ≤ d.H/d.M := by positivity
    have h4 : 0 ≤ d.H/(d.M*d.v) *
        (d.v+d.Δ+SKSharp.Long.Exterior.uScale d+
          Real.sqrt (d.H/SKSharp.Long.Exterior.uScale d)) := by positivity
    linarith
  have hCostTherm : d.H/d.M ≤ SKSharp.Long.Exterior.cost d := by
    unfold SKSharp.Long.Exterior.cost
    have h1 : 0 ≤ d.H^2*paddedDefect d.D := by positivity
    have h2 : 0 ≤ d.H^2/(d.M*d.D.s) := by positivity
    have h4 : 0 ≤ d.H/(d.M*d.v) *
        (d.v+d.Δ+SKSharp.Long.Exterior.uScale d+
          Real.sqrt (d.H/SKSharp.Long.Exterior.uScale d)) := by positivity
    linarith
  have hThermEstimate : d.H*d.v*(∫ z, physicalThermalSquare d.D z.2 ∂d.π) ≤
      t*(d.H/d.M) := by
    have h := mul_le_mul_of_nonneg_left hTBound (mul_nonneg hH.le hv.le)
    have hMne : d.M ≠ 0 := hM.ne'
    have hvne : d.v ≠ 0 := hv.ne'
    calc
      _ ≤ d.H*d.v*(t/(d.M*d.v)) := h
      _ = t*(d.H/d.M) := by field_simp
  have hVarEstimate : d.H^2*(∫ z, replicaVariance d.D z.2 ∂d.π) ≤
      SKSharp.Long.Exterior.cost d :=
    (mul_le_mul_of_nonneg_left hVarBound (sq_nonneg d.H)).trans hCostVar
  have hThermCost : d.H*d.v*(∫ z, physicalThermalSquare d.D z.2 ∂d.π) ≤
      t*SKSharp.Long.Exterior.cost d :=
    hThermEstimate.trans (mul_le_mul_of_nonneg_left hCostTherm ht0)
  have ht3le4 : t^3 ≤ t^4 := by
    calc
      t^3 = t^3*1 := by ring
      _ ≤ t^3*t := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t^4 := by ring
  have ht4le5 : t^4 ≤ t^5 := by
    calc
      t^4 = t^4*1 := by ring
      _ ≤ t^4*t := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t^5 := by ring
  have hCapBudget : (∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) ≤ t^4*SKSharp.Long.Exterior.cost d := hCapBound
  have hBbudget : (∫ z, B z ∂d.π) ≤ t^5*SKSharp.Long.Exterior.cost d := by
    rw [hBIntegral]
    have hVarPart : t^3*(d.H^2*(∫ z, replicaVariance d.D z.2 ∂d.π)) ≤
        t^4*SKSharp.Long.Exterior.cost d := by
      calc
        _ ≤ t^3*SKSharp.Long.Exterior.cost d := mul_le_mul_of_nonneg_left hVarEstimate (by positivity)
        _ ≤ t^4*SKSharp.Long.Exterior.cost d := mul_le_mul_of_nonneg_right ht3le4 hCost0
    have hThermPart : t^3*(d.H*d.v*(∫ z, physicalThermalSquare d.D z.2 ∂d.π)) ≤
        t^4*SKSharp.Long.Exterior.cost d := by
      calc
        _ ≤ t^3*(t*SKSharp.Long.Exterior.cost d) := mul_le_mul_of_nonneg_left hThermCost (by positivity)
        _ = t^4*SKSharp.Long.Exterior.cost d := by ring
    have hCapPart : 4*(∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) ≤
        4*t^4*SKSharp.Long.Exterior.cost d := by
      have hh := mul_le_mul_of_nonneg_left hCapBudget (by norm_num : (0:ℝ) ≤ 4)
      nlinarith [hh]
    have h6 : (6:ℝ) ≤ t := by norm_num at ht12; linarith
    have hsum : t^3*(d.H^2*(∫ z, replicaVariance d.D z.2 ∂d.π)) +
        t^3*(d.H*d.v*(∫ z, physicalThermalSquare d.D z.2 ∂d.π)) +
        4*(∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) ≤
        6*t^4*SKSharp.Long.Exterior.cost d := by
      linarith
    calc
      _ = t^3*(d.H^2*(∫ z, replicaVariance d.D z.2 ∂d.π)) +
          t^3*(d.H*d.v*(∫ z, physicalThermalSquare d.D z.2 ∂d.π)) +
          4*(∫ z, SKSharp.Long.Exterior.twigCap d z ∂d.π) := by ring
      _ ≤ 6*t^4*SKSharp.Long.Exterior.cost d := hsum
      _ ≤ t^5*SKSharp.Long.Exterior.cost d := by
        apply mul_le_mul_of_nonneg_right _ hCost0
        calc
          6*t^4 = 6*t^4*1 := by ring
          _ ≤ t*t^4 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right h6 (pow_nonneg ht0 4)
          _ = t^5 := by ring
  refine ⟨hDiffInt, ?_⟩
  calc
    (∫ z, |SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d f u) z| ∂d.π) ≤
        ∫ z, B z ∂d.π := by
          apply integral_mono_ae hDiffInt.abs hBInt
          filter_upwards [hbound] with z hz
          rw [Real.norm_eq_abs] at hz
          exact hz
    _ ≤ t^5*SKSharp.Long.Exterior.cost d := hBbudget

end SKSharp.Long.Proofs
