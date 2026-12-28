module
public import SKUpper.Marked.ContinuationDensityStieltjes
public import SKUpper.Marked.ContinuationDensityEnvelope
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace SKUpper

open QuantitativePaper

theorem retainedEdgeGrid_lower_coe (a b : Level) (hab : a ≤ b) {n j : ℕ}
    (hn : 0 < n) (hj : j ≤ n) :
    (retainedEdgeGrid a b n (2*n-j) : ℝ) =
      (a : ℝ) + ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hj' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  have htail : 2*n-j-n = n-j := by omega
  have hmin₁ : min (2*n-j) n = n := min_eq_right (by omega)
  have hmin₂ : min (n-j) n = n-j := min_eq_left (Nat.sub_le _ _)
  have hcast : ((n-j : ℕ) : ℝ) = (n : ℝ)-(j : ℝ) := Nat.cast_sub hj
  have hraw :
      (b : ℝ) + (1-(b : ℝ))*(1-((min (2*n-j) n : ℕ) : ℝ)/(n : ℝ)) -
        ((b : ℝ)-(a : ℝ))*((min (2*n-j-n) n : ℕ) : ℝ)/(n : ℝ) =
        (a : ℝ) + ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n : ℝ) := by
    rw [hmin₁, htail,hmin₂,hcast]
    field_simp
    ring
  have hab' : (a : ℝ) ≤ b := hab
  have hnon : 0 ≤ ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n : ℝ) := by positivity
  have hu : ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n : ℝ) ≤ (b : ℝ)-(a : ℝ) := by
    apply (div_le_iff₀ hn').mpr
    exact mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hab')
  unfold retainedEdgeGrid
  rw [hraw, projIcc_of_mem _ (show
    (a : ℝ) + ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n : ℝ) ∈ Icc 0 1 from
      ⟨by linarith [a.property.1], by linarith [b.property.2]⟩)]

@[fun_prop] theorem continuous_edgeField_level {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Continuous (R.clock i)) (a : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (fun q => edgeField R a x w q) := by
  apply continuous_pi
  intro i
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hc i).sub continuous_const)))

def RetainedDyadicPotentialLocalUniformStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (g : Couplings m) (a b : Level), a < b → ∀ C > 0, ∀ ε > 0,
    ∀ᶠ l : ℕ in atTop, ∀ j ≤ 2*(2^l), ∀ y : Fin m → ℝ, ‖y‖ ≤ C →
      |markedGridPotential R g (retainedEdgeGrid a b (2^l)) j y -
        rowPotential R g (retainedEdgeGrid a b (2^l) j) y| ≤ ε

def RowPotentialJointContinuityStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R → ∀ g : Couplings m,
    Continuous (fun z : Level × (Fin m → ℝ) => rowPotential R g z.1 z.2)

set_option maxHeartbeats 1600000 in

theorem retainedDyadicDensityConvergence_of_potential
    (hU : RetainedDyadicPotentialLocalUniformStatement)
    (hC : RowPotentialJointContinuityStatement) :
    RetainedDyadicDensityConvergenceStatement := by
  intro m R hR g a b x hab
  apply Filter.Eventually.of_forall
  intro w
  let n := fun l : ℕ => (2 : ℕ)^l
  let k := fun l : ℕ => n l-1
  let q := fun l => retainedEdgeGrid a b (n l)
  let z := fun l j => q l (2*n l-j)
  let δ := fun l => ((b : ℝ)-(a : ℝ))/(n l : ℝ)
  let X := fun r => edgeField R a x w r
  let f := fun r => rowPotential R g r (X r)
  let V := fun l j => markedGridPotential R g (q l) (2*n l-j) (X (z l j))
  let c := fun l j => Paper.parisiCDF R.μ (z l j)
  have hn (l : ℕ) : 0 < n l := Nat.pow_pos (by norm_num)
  have hqn (l : ℕ) : Antitone (q l) := retainedEdgeGrid_antitone a b hab.le _
  have hz (l : ℕ) : Monotone (z l) :=
    fun _ _ h => hqn l (Nat.sub_le_sub_left h _)
  have hstart (l : ℕ) : z l 0 = a := by
    dsimp [z,q]
    exact retainedEdgeGrid_end a b (hn l)
  have hk (l : ℕ) : k l + 1 = n l := Nat.sub_add_cancel (hn l)
  have hend (l : ℕ) : z l (n l) = b := by
    have hh : 2*n l-n l = n l := by omega
    dsimp only [z,q]
    rw [hh, retainedEdgeGrid_middle a b (hn l)]
  have hcoe (l j : ℕ) (hj : j ≤ n l) : (z l j : ℝ) =
      (a : ℝ) + ((b : ℝ)-(a : ℝ))*(j : ℝ)/(n l : ℝ) :=
    retainedEdgeGrid_lower_coe a b hab.le (hn l) hj
  have hgap (l j : ℕ) (hj : j < n l) :
      (z l (j+1) : ℝ) - (z l j : ℝ) = δ l := by
    rw [hcoe l (j+1) (Nat.succ_le_of_lt hj),hcoe l j hj.le]
    unfold δ
    push_cast
    ring
  have hdi (l : ℕ) : 0 < δ l :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (hn l))
  have hklt (l : ℕ) : k l < n l := Nat.lt_of_succ_le (hk l).le
  have hkleft (l : ℕ) : z l (k l) < b := by
    have hd := hgap l (k l) (hklt l)
    rw [hk l, hend l] at hd
    change (z l (k l) : ℝ) < (b : ℝ)
    exact sub_pos.mp (hd ▸ hdi l)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hp : Tendsto (fun l : ℕ => (2 : ℝ)^l) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa only [δ,n,Nat.cast_pow,Nat.cast_ofNat] using tendsto_const_nhds.div_atTop hp
  have hDiam (l j : ℕ) (hj : j < n l) : dist (z l (j+1)) (z l j) = δ l := by
    change |(z l (j+1) : ℝ)-(z l j : ℝ)| = _
    rw [hgap l j hj, abs_of_pos (hdi l)]
  have hto : Tendsto (fun l => z l (k l)) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hδ.eventually (Iio_mem_nhds hε)] with l hl
    have hd := hDiam l (k l) (hklt l)
    rw [hk l, hend l, dist_comm] at hd
    exact hd ▸ hl
  have hX : Continuous X := continuous_edgeField_level R
    (fun i => (hR.2.2.2 i).2.2.choose_spec.continuous) a x w
  have hf : Continuous f := (hC m R hR g).comp (continuous_id.prodMk hX)
  obtain ⟨C,hXC⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hV (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ l in atTop, ∀ j : ℕ, |V l j-f (z l j)| ≤ ε := by
    filter_upwards [hU m R hR g a b hab (|C|+1) (by positivity) ε hε] with l hl
    intro j
    apply hl (2*n l-j) (Nat.sub_le _ _) (X (z l j))
    exact (hXC _ (mem_univ _)).trans (by linarith [le_abs_self C])
  have hVa : Tendsto (fun l => V l 0) atTop (𝓝 (f a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hV (ε/2) (by positivity)] with l hl
    have hh := hl 0
    rw [hstart] at hh
    rw [Real.dist_eq]
    linarith
  have hVb : Tendsto (fun l => V l (n l)) atTop (𝓝 (f b)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hV (ε/2) (by positivity)] with l hl
    have hh := hl (n l)
    rw [hend] at hh
    rw [Real.dist_eq]
    linarith
  have hcκ : Tendsto (fun l => c l (k l)) atTop
      (𝓝 ((R.μ : Measure Level).real (Iio b))) :=
    tendsto_measureReal_Iic_of_tendsto_left (R.μ : Measure Level) hkleft hto
  have hca : Tendsto (fun l => c l 0) atTop (𝓝 (Paper.parisiCDF R.μ a)) := by
    have he : (fun l => c l 0) = fun _ => Paper.parisiCDF R.μ a := funext fun l => by
      unfold c
      rw [hstart]
    rw [he]
    exact tendsto_const_nhds
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hMid : Tendsto (fun l => ∑ j ∈ Finset.range (k l),
      (c l (j+1)-c l j)*V l (j+1)) atTop (𝓝 (∫ r in Ioo a b, f r ∂ν)) := by
    have h := tendsto_integral_stieltjesInteriorStep ν z k δ hz hstart hto hδ
      (fun l j hj => (hDiam l j (hj.trans (hklt l))).le) V f hf
      (fun ε hε => (hV ε hε).mono fun _ hl j _ => hl j)
    exact h.congr (fun l => integral_stieltjesInteriorStep R hR a b _ (hz l) _ (hstart l) (hkleft l) _)
  have hLog := ((hcκ.mul hVb).sub (hca.mul hVa)).sub hMid
  have hEq (l : ℕ) : retainedDyadicEdgeDensity R g a b x l w =
      Real.exp (c l (k l)*V l (n l)-c l 0*V l 0 -
        ∑ j ∈ Finset.range (k l), (c l (j+1)-c l j)*V l (j+1)) := by
    unfold retainedDyadicEdgeDensity rowMeshDensity
    change Real.exp (meshClockLogDensity (rowMeshClock R (q l) (2*n l)) (c l)
      (fun j => markedGridPotential R g (q l) (2*n l-j)) (n l) x w) = _
    have hN : q l (2*n l) = a := retainedEdgeGrid_end a b (hn l)
    have hVeq (j : ℕ) : V l j = markedGridPotential R g (q l) (2*n l-j)
        (meshClockField (rowMeshClock R (q l) (2*n l)) x j w) := by
      unfold V X
      congr 1
      change edgeField R a x w (z l j) = edgeField R (q l (2*n l)) x w (z l j)
      rw [hN]
    simp_rw [meshClockLogDensity, ← hVeq]
    exact congrArg Real.exp (by
      simpa only [hk l] using meshClockLogDensity_stieltjes (c l) (V l) (k l))
  have hExp := (Real.continuous_exp.tendsto _).comp hLog
  rw [show (rowEdgeDensity R (g,a,b,x) w).toReal =
      Real.exp (((R.μ : Measure Level).real (Iio b))*f b - Paper.parisiCDF R.μ a*f a -
        ∫ r in Ioo a b, f r ∂ν) by
    simp [rowEdgeDensity, f, X, ν, hab.ne, edgeField_self]
    positivity]
  exact hExp.congr (fun l => (hEq l).symm)

theorem freshEdgeNormalization_of_retainedPotentials
    (hU : RetainedDyadicPotentialLocalUniformStatement)
    (hC : RowPotentialJointContinuityStatement) : FreshEdgeNormalizationStatement :=
  freshEdgeNormalization_of_retainedDyadicConvergence
    (retainedDyadicDensityConvergence_of_potential hU hC)

end SKUpper
