module
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.Marked.PotentialComparisonGaussian
public import FourPapersCommon.FiniteJointLaw
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import all SKUpper.Marked.PotentialComparisonGaussian
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Classical

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon

open private rowPotential_terminal from SKUpper.MarkedAdapters.IncidentShiftAnalysis
open private map_rowGaussianDiagonal map_rowWienerIncrement from SKUpper.Marked.PotentialComparisonGaussian

theorem roundedProfile_zero_openCellV3 {m : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (R : CascadeRow m) (n : ℕ) (a b : Level)
    (h : Disjoint (range (M.round n)) (Ioo a b)) :
    ((M.row R n).μ : Measure Level) (Ioo a b) = 0 := by
  change ((R.μ : Measure Level).map (M.round n)) (Ioo a b) = 0
  rw [Measure.map_apply (M.measurable n) measurableSet_Ioo]
  have hempty : M.round n ⁻¹' Ioo a b = ∅ := by
    ext x
    exact iff_false_intro fun hx => Set.disjoint_left.mp h (mem_range_self x) hx
  rw [hempty,measure_empty]

theorem freshEdge_eq_cdfTilt_of_openMassZeroV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b)
    (hMass : (R.μ : Measure Level) (Ioo a b) = 0) (x : Fin m → ℝ) :
    freshEdge R g a b x = (vectorBrownianMeasure m).withDensity (fun w =>
      ENNReal.ofReal (Real.exp (Paper.parisiCDF R.μ a *
        (rowPotential R g b (edgeField R a x w b) - rowPotential R g a x)))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [freshEdge, edgeField_self]
  have hFreeLe : QuantitativeFollowup.parisiFreeMeasure R.μ R.s ≤ (R.μ : Measure Level) := by
    rw [← QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s ⟨hR.1.1.le,hR.1.2.le⟩ hR.2.1]
    intro S
    rw [Measure.add_apply]
    exact le_add_self
  have hFree : (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    exact le_zero_iff.mp (hMass ▸ hFreeLe (Ioo a b))
  have hSplit : Iio b = Iic a ∪ Ioo a b := by
    ext t
    constructor
    · intro h
      by_cases ht : t ≤ a
      · exact Or.inl ht
      · exact Or.inr ⟨lt_of_not_ge ht,h⟩
    · rintro (h | h)
      · exact h.trans_lt hlt
      · exact h.2
  have hDisj : Disjoint (Iic a) (Ioo a b) := by
    apply Set.disjoint_left.mpr
    exact fun _ h₁ h₂ => h₂.1.not_ge h₁
  have hLeft : (R.μ : Measure Level).real (Iio b) = Paper.parisiCDF R.μ a := by
    change (R.μ : Measure Level).real (Iio b) = (R.μ : Measure Level).real (Iic a)
    rw [hSplit,measureReal_union hDisj measurableSet_Ioo,
      show (R.μ : Measure Level).real (Ioo a b) = 0 by rw [measureReal_def,hMass,ENNReal.toReal_zero],add_zero]
  unfold freshEdge
  simp only [hlt.ne, ite_false, hFree, integral_zero_measure, sub_zero, hLeft, mul_sub]

theorem rowPotential_cell_of_openMassZeroV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b)
    (hMass : (R.μ : Measure Level) (Ioo a b) = 0) (x : Fin m → ℝ) :
    let p := Paper.parisiCDF R.μ a
    rowPotential R g a x = Real.log (∫ w, Real.exp (p * rowPotential R g b (edgeField R a x w b))
      ∂vectorBrownianMeasure m) / p := by
  intro p
  let f := fun w => Real.exp (p * (rowPotential R g b (edgeField R a x w b) - rowPotential R g a x))
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hF : Measurable (fun w : VectorBrownianSample m => (g,b,edgeField R a x w b)) :=
    measurable_const.prodMk (measurable_const.prodMk
      ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)))
  have hMeas : Measurable f := Real.measurable_exp.comp
    (((measurable_rowPotential R hclock).comp hF).sub measurable_const |>.const_mul p)
  have hpos : 0 ≤ᵐ[vectorBrownianMeasure m] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hprob := (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 g a b x hab
  have hnorm : (∫⁻ w, ENNReal.ofReal (f w) ∂vectorBrownianMeasure m) = 1 := by
    have hu := hprob.measure_univ
    rw [freshEdge_eq_cdfTilt_of_openMassZeroV3 R hR g hab hMass x,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu
  have hint : Integrable f (vectorBrownianMeasure m) := by
    refine ⟨hMeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpos).2 ?_⟩
    rw [hnorm]
    exact ENNReal.one_lt_top
  have hIntOne : (∫ w, f w ∂vectorBrownianMeasure m) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hpos hint.aestronglyMeasurable, hnorm, ENNReal.toReal_one]
  have hFactor (w : VectorBrownianSample m) :
      Real.exp (p * rowPotential R g b (edgeField R a x w b)) = f w * Real.exp (p * rowPotential R g a x) := by
    dsimp only [f]
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hFactor]
  rw [integral_mul_const, hIntOne, one_mul, Real.log_exp]
  have hp : 0 < p := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 a.property.1)
  exact (eq_div_iff hp.ne').mpr (mul_comm _ _)

theorem rowPotential_eq_markedGrid_of_openMassZeroV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) (x : Fin m → ℝ) :
    rowPotential R g (q d) x = markedGridPotential R g q d x := by
  induction d generalizing x with
  | zero => rw [h0, rowPotential_terminal]; rfl
  | succ d ih =>
    have hp : 0 < Paper.parisiCDF R.μ (q (d+1)) :=
      hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 (q (d+1)).property.1)
    have hi (y : Fin m → ℝ) : rowPotential R g (q d) y = markedGridPotential R g q d y :=
      ih (fun j hj => hMass j (hj.trans (Nat.lt_succ_self d))) y
    rw [rowPotential_cell_of_openMassZeroV3 R hR g (hq (Nat.le_succ d)) (hMass d (Nat.lt_succ_self d)),
      markedGridPotential]
    simp only [hp.ne', ite_false, hi]

theorem rowPotential_finiteGaussian_of_openMassZeroV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) (x : Fin m → ℝ) :
    rowPotential R g (q d) x = finiteStateGaussianTerminalCascade (rowEnergy R g 0)
      (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l)) d
      (rowGaussianEnergy m (WithLp.toLp 2 x)) := by
  rw [rowPotential_eq_markedGrid_of_openMassZeroV3 R hR g q h0 hq d hMass,
    markedGridPotential_eq_finiteStateGaussianTerminalCascade]

theorem rowReferenceEndpoint_eq_diagonalGaussianV3 {m : ℕ} (R : CascadeRow m) (a b : Level)
    (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (fun w => edgeField R a x w b) =
      (stdGaussian (Field m)).map (fun z => x + WithLp.ofLp
        (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z)) := by
  let v : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let W : VectorBrownianSample m → (Fin m → ℝ) := fun w i => Paper.canonicalBrownian (v i) (w i)
  let Z : Field m → (Fin m → ℝ) := fun z => WithLp.ofLp (rowGaussianDiagonal v z)
  let shift : (Fin m → ℝ) → (Fin m → ℝ) := fun y => x + y
  have hW : Measurable W := Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian (v i)).comp
    (measurable_pi_apply i)
  have hZ : Measurable Z := (WithLp.measurable_ofLp 2 _).comp (rowGaussianDiagonal v).continuous.measurable
  have hs : Measurable shift := measurable_const.add measurable_id
  change (vectorBrownianMeasure m).map (shift ∘ W) = (stdGaussian (Field m)).map (shift ∘ Z)
  rw [← Measure.map_map hs hW, ← Measure.map_map hs hZ, map_rowWienerIncrement, map_rowGaussianDiagonal]

theorem edgeEndpoint_finiteGaussian_of_openMassZeroV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b)
    (hMass : (R.μ : Measure Level) (Ioo a b) = 0) (x : Fin m → ℝ) :
    edgeEndpoint R g a b x = ((stdGaussian (Field m)).map (fun z => x + WithLp.ofLp
      (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z))).withDensity
      (fun y => ENNReal.ofReal (Real.exp (Paper.parisiCDF R.μ a *
        (rowPotential R g b y - rowPotential R g a x)))) := by
  let read := fun w : VectorBrownianSample m => edgeField R a x w b
  let tilt := fun y => ENNReal.ofReal (Real.exp (Paper.parisiCDF R.μ a *
        (rowPotential R g b y - rowPotential R g a x)))
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hread : Measurable read := (measurable_edgeField_fixed R a b).comp
    (measurable_const.prodMk measurable_id)
  have hState : Measurable (fun y : Fin m → ℝ => (g,b,y)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have htilt : Measurable tilt := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_rowPotential R hclock).comp hState).sub measurable_const |>.const_mul _))
  rw [edgeEndpoint, freshEdge_eq_cdfTilt_of_openMassZeroV3 R hR g hab hMass x]
  change ((vectorBrownianMeasure m).withDensity (fun w => tilt (read w))).map read = _
  rw [map_withDensity_pullback _ _ hread _ htilt, rowReferenceEndpoint_eq_diagonalGaussianV3 R a b x]

end SKUpper.Marked
