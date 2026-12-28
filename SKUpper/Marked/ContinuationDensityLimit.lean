module
public import SKUpper.Marked.ContinuationDensityMesh
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SKUpper

open QuantitativePaper

def markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level) :
    ℕ → (Fin m → ℝ) → ℝ
  | 0, x => Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ))
  | j+1, x =>
    let mass := Paper.parisiCDF R.μ (q (j+1))
    let u := fun w => markedGridPotential R g q j (edgeField R (q (j+1)) x w (q j))
    if mass = 0 then ∫ w, u w ∂vectorBrownianMeasure m else
      Real.log (∫ w, Real.exp (mass * u w) ∂vectorBrownianMeasure m) / mass

theorem measurable_markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (q : ℕ → Level) (j : ℕ) : Measurable (markedGridPotential R g q j) := by
  induction j with
  | zero =>
    simp only [markedGridPotential]
    apply Real.measurable_log.comp
    exact Finset.measurable_sum _ fun σ _ =>
      Real.measurable_exp.comp ((measurable_rowEnergy R σ).comp (measurable_const.prodMk measurable_id))
  | succ j ih =>
    let mass := Paper.parisiCDF R.μ (q (j+1))
    let u : (Fin m → ℝ) × VectorBrownianSample m → ℝ :=
      fun z => markedGridPotential R g q j (edgeField R (q (j+1)) z.1 z.2 (q j))
    have hu : Measurable u := ih.comp (measurable_edgeField_fixed R (q (j+1)) (q j))
    change Measurable (fun x => if mass = 0 then ∫ w, u (x,w) ∂vectorBrownianMeasure m
      else Real.log (∫ w, Real.exp (mass * u (x,w)) ∂vectorBrownianMeasure m) / mass)
    split
    · exact hu.stronglyMeasurable.integral_prod_right'.measurable
    · exact (Real.measurable_log.comp ((Real.measurable_exp.comp
        (measurable_const.mul hu)).stronglyMeasurable.integral_prod_right'.measurable)).div_const _

def rowMeshClock {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n : ℕ) (j : ℕ) (i : Fin m) : ℝ≥0 :=
  (R.clock i (q (n-j)) - R.clock i (q n)).toNNReal

theorem rowMeshClock_monotone {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n : ℕ)
    (hc : ∀ i, Monotone (R.clock i)) (hq : Antitone q) :
    Monotone (rowMeshClock R q n) := by
  intro j k hj i
  apply Real.toNNReal_le_toNNReal
  exact sub_le_sub_right (hc i (hq (Nat.sub_le_sub_left hj n))) _

theorem rowMeshClock_step {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (n j : ℕ)
    (hc : ∀ i, Monotone (R.clock i)) (hq : Antitone q)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    x + retimedBrownianFresh (rowMeshClock R q n j) (rowMeshClock R q n (j+1)) w =
      edgeField R (q (n-j)) x w (q (n-(j+1))) := by
  have hmono := rowMeshClock_monotone R q n hc hq
  ext i
  change x i + Paper.canonicalBrownian
    (rowMeshClock R q n (j+1) i - rowMeshClock R q n j i) (w i) =
      x i + Paper.canonicalBrownian
        (R.clock i (q (n-(j+1))) - R.clock i (q (n-j))).toNNReal (w i)
  congr 2
  apply NNReal.coe_injective
  have h₁ : 0 ≤ R.clock i (q (n-j)) - R.clock i (q n) :=
    sub_nonneg.mpr (hc i (hq (Nat.sub_le _ _)))
  have h₂ : 0 ≤ R.clock i (q (n-(j+1))) - R.clock i (q n) :=
    sub_nonneg.mpr (hc i (hq (Nat.sub_le _ _)))
  have h₃ : 0 ≤ R.clock i (q (n-(j+1))) - R.clock i (q (n-j)) :=
    sub_nonneg.mpr (hc i (hq (Nat.sub_le_sub_left (Nat.le_succ j) n)))
  rw [NNReal.coe_sub (hmono (Nat.le_succ j) i), rowMeshClock, rowMeshClock,
    Real.coe_toNNReal _ h₁, Real.coe_toNNReal _ h₂, Real.coe_toNNReal _ h₃]
  ring

def rowMeshDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (n k : ℕ) (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  Real.exp (meshClockLogDensity (rowMeshClock R q n)
    (fun j => Paper.parisiCDF R.μ (q (n-j)))
    (fun j => markedGridPotential R g q (n-j)) k x w)

theorem measurable_rowMeshDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (n k : ℕ) (x : Fin m → ℝ) :
    Measurable (rowMeshDensity R g q n k x) :=
  Real.measurable_exp.comp (measurable_meshClockLogDensity _ _ _
    (fun _ => measurable_markedGridPotential R g q _) _ _)

def MarkedGridExponentialIntegrabilityStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (g : Couplings m) (q : ℕ → Level), Antitone q → q 0 = 1 →
    ∀ (j : ℕ) (x : Fin m → ℝ), Integrable
      (fun w => Real.exp (Paper.parisiCDF R.μ (q (j+1)) *
        markedGridPotential R g q j (edgeField R (q (j+1)) x w (q j))))
      (vectorBrownianMeasure m)

theorem lintegral_rowMeshDensity_eq_one (hI : MarkedGridExponentialIntegrabilityStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (hq : Antitone q) (h0 : q 0 = 1) (n k : ℕ) (hk : k ≤ n) (x : Fin m → ℝ) :
    (∫⁻ w, ENNReal.ofReal (rowMeshDensity R g q n k x w) ∂vectorBrownianMeasure m) = 1 := by
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  unfold rowMeshDensity
  apply lintegral_meshClockDensity_eq_one _ (rowMeshClock_monotone R q n hc hq) _ _
    (fun j => measurable_markedGridPotential R g q (n-j))
  intro j hj y
  simp_rw [rowMeshClock_step R q n j hc hq]
  have hd : n-j = (n-(j+1))+1 := by omega
  simp only [hd]
  apply lintegral_normalizedHeatStep
  · exact hI m R hR g q hq h0 _ _
  · intro hmass
    rw [markedGridPotential, ite_eq_right hmass]

theorem integral_rowMeshDensity_eq_one (hI : MarkedGridExponentialIntegrabilityStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (hq : Antitone q) (h0 : q 0 = 1) (n k : ℕ) (hk : k ≤ n) (x : Fin m → ℝ) :
    (∫ w, rowMeshDensity R g q n k x w ∂vectorBrownianMeasure m) = 1 := by
  have hL := lintegral_rowMeshDensity_eq_one hI R hR g q hq h0 n k hk x
  have hm := measurable_rowMeshDensity R g q n k x
  have hn : 0 ≤ᵐ[vectorBrownianMeasure m] rowMeshDensity R g q n k x :=
    .of_forall fun _ => (Real.exp_pos _).le
  have hi : Integrable (rowMeshDensity R g q n k x) (vectorBrownianMeasure m) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp (hL ▸ ENNReal.one_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hL
  have h := congrArg ENNReal.toReal hL
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_one] using h

def FreshEdgeMeshLimitStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (g : Couplings m) (a b : Level) (x : Fin m → ℝ), a < b →
      ∃ (q : ℕ → ℕ → Level) (n k : ℕ → ℕ),
        (∀ l, Antitone (q l) ∧ q l 0 = 1 ∧ q l (n l) = a ∧
          q l (n l-k l) = b ∧ k l ≤ n l) ∧
        (∀ᵐ w ∂vectorBrownianMeasure m,
          Tendsto (fun l => rowMeshDensity R g (q l) (n l) (k l) x w) atTop
            (𝓝 (rowEdgeDensity R (g,a,b,x) w).toReal)) ∧
        ∃ B : VectorBrownianSample m → ℝ, Integrable B (vectorBrownianMeasure m) ∧
          ∀ l, ∀ᵐ w ∂vectorBrownianMeasure m, ‖rowMeshDensity R g (q l) (n l) (k l) x w‖ ≤ B w

theorem freshEdgeNormalization_of_meshLimit (hI : MarkedGridExponentialIntegrabilityStatement)
    (hlim : FreshEdgeMeshLimitStatement) : FreshEdgeNormalizationStatement := by
  intro m R hR g a b x hab
  obtain ⟨q,n,k,hq,hlim,B,hB,hbound⟩ := hlim m R hR g a b x hab
  let P := vectorBrownianMeasure m
  let f := fun w => (rowEdgeDensity R (g,a,b,x) w).toReal
  have ht : Tendsto (fun l => ∫ w, rowMeshDensity R g (q l) (n l) (k l) x w ∂P)
      atTop (𝓝 (∫ w, f w ∂P)) := tendsto_integral_of_dominated_convergence B
    (fun l => (measurable_rowMeshDensity R g (q l) (n l) (k l) x).aestronglyMeasurable)
    hB hbound hlim
  have hOne (l : ℕ) :
      (∫ w, rowMeshDensity R g (q l) (n l) (k l) x w ∂P) = 1 :=
    integral_rowMeshDensity_eq_one hI R hR g (q l) (hq l).1 (hq l).2.1
      (n l) (k l) (hq l).2.2.2.2 x
  rw [funext hOne] at ht
  have hMass : (∫ w, f w ∂P) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
  have hF : Integrable f P := by
    by_contra h
    rw [integral_undef h] at hMass
    norm_num at hMass
  have hNonneg : 0 ≤ᵐ[P] f := .of_forall fun _ => ENNReal.toReal_nonneg
  have hPoint (w : VectorBrownianSample m) :
      ENNReal.ofReal (f w) = rowEdgeDensity R (g,a,b,x) w := by
    apply ENNReal.ofReal_toReal
    exact ENNReal.ofReal_ne_top
  constructor
  change (P.withDensity (rowEdgeDensity R (g,a,b,x))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_congr hPoint, ← ofReal_integral_eq_lintegral_ofReal hF hNonneg,
    hMass, ENNReal.ofReal_one]

end SKUpper
