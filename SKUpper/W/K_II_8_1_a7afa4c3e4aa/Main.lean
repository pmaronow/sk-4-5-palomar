module
public import SKUpper.Statements.II.FinitePinnedPosteriorParts
import QuantitativePaper.VectorPosteriorJets
import QuantitativePaper.VectorTailLogDensity
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped ENNReal NNReal BigOperators ContDiff InnerProductSpace Topology
namespace SKUpper
set_option maxHeartbeats 1000000

private def pinNodeParameterLinear {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) : VectorGaussianSpace N k →L[ℝ] VectorParameter N :=
  let c := vectorEuclideanCoordinatesLinear N k
  let p := (ContinuousLinearMap.fst ℝ (Couplings N × ℝ) (Fin (k+2) → Field N)).comp c
  let state := (ContinuousLinearMap.proj i.succ).comp
    (vectorEuclideanHistoryLinear (n := N) G.scheme G.β (1-G.ρ))
  let h := (ContinuousLinearMap.snd ℝ (Couplings N × ℝ) (Field N)).comp state
  let r := (ContinuousLinearMap.proj (0 : Fin (k+2))).comp
    ((ContinuousLinearMap.snd ℝ (Couplings N × ℝ) (Fin (k+2) → Field N)).comp c)
  p.prod (h + Real.sqrt ε • r)

private theorem pinNodeParameterLinear_apply {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    pinNodeParameterLinear G ε i z = ((vectorEuclideanCoordinates N k z).1, G.field ε i z) := by
  simp [pinNodeParameterLinear, FinitePinGrid.field, ContinuousLinearMap.comp_apply,
    vectorEuclideanHistoryLinear_apply, vectorEuclideanCoordinatesLinear_apply]

private theorem pinNodeValue_eq_comp {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) :
    (fun z => G.value ε i z 0) =
      (fun p : VectorParameter N => vectorRecursion G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) p.2) ∘
        pinNodeParameterLinear G ε i := by
  funext z
  simp [FinitePinGrid.value, pinNodeParameterLinear_apply]

private def pinTerminalLinear {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) : VectorGaussianSpace N k →L[ℝ] ℝ :=
  (vectorTerminalLinear N G.β (1-G.ρ) σ).comp
    (pinNodeParameterLinear G ε (Fin.last (k+1)))

private theorem pinTerminal_eq_linear {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) : G.terminalEnergy ε σ = pinTerminalLinear G ε σ := by
  funext z
  simp [pinTerminalLinear, ContinuousLinearMap.comp_apply, vectorTerminalLinear_apply,
    pinNodeParameterLinear_apply, FinitePinGrid.terminalEnergy]

private theorem pinFreeMass_nonneg {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) : 0 ≤ G.freeMass i := by
  by_cases hlast : i.val = k+1
  · have hzero : i ≠ 0 := by
      intro h
      subst i
      simp at hlast
    simp [FinitePinGrid.freeMass, hlast, hzero, G.scheme.m_top]
  · by_cases hzero : i = 0
    · subst i
      simpa [FinitePinGrid.freeMass] using G.floorLeRoot
    · have hle : i.val ≤ k := by omega
      simpa [FinitePinGrid.freeMass, hlast, hzero] using G.scheme.m_mono i.val hle

private def pinGaussianLogConst (N k : ℕ) : ℝ :=
  (Fintype.card (VectorGaussianIndex N k) : ℝ) * Real.log (Real.sqrt (2*Real.pi))

private def pinPotentialCorrection {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (z : VectorGaussianSpace N k) : ℝ :=
  -G.terminalEnergy ε σ z + (∑ i : Fin (k+2), G.freeMass i * G.value ε i z 0) +
    (-pinGaussianLogConst N k)

private theorem pinPotential_eq_gaussian_add_correction {N k : ℕ}
    (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N) :
    G.potential ε σ = fun z => standardGaussianPotential z + pinPotentialCorrection G ε σ z := by
  funext z
  simp only [FinitePinGrid.potential, pinPotentialCorrection, standardGaussianPotential,
    pinGaussianLogConst]
  ring

private theorem convex_pinPotentialCorrection {N k : ℕ}
    (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N) :
    ConvexOn ℝ univ (pinPotentialCorrection G ε σ) := by
  have ht : ConvexOn ℝ univ (fun z => -G.terminalEnergy ε σ z) := by
    rw [pinTerminal_eq_linear]
    exact (-(pinTerminalLinear G ε σ).toLinearMap).convexOn convex_univ
  have hv (i : Fin (k+2)) : ConvexOn ℝ univ (fun z => G.value ε i z 0) := by
    rw [pinNodeValue_eq_comp]
    exact (convexOn_vectorRecursion_joint G.scheme G.β (1-G.ρ) (k+1-i.val)).comp_linearMap
      (pinNodeParameterLinear G ε i).toLinearMap
  have hs := convexOn_finite_sum_univ Finset.univ
    (fun i z => G.freeMass i * G.value ε i z 0)
    (fun i _ => (hv i).smul (pinFreeMass_nonneg G i))
  exact (ht.add hs).add_const (-pinGaussianLogConst N k)

private theorem boundedPositiveJets_pinNodeValue {N k : ℕ} (G : FinitePinGrid N k)
    (ε : ℝ) (i : Fin (k+2)) :
    BoundedPositiveJets (fun z => G.value ε i z 0) := by
  rw [pinNodeValue_eq_comp]
  refine BoundedPositiveJets.comp_linear ⟨contDiff_vectorRecursion_joint G.scheme G.β
    (1-G.ρ) (k+1-i.val), ?_⟩ _
  intro j hj
  obtain ⟨K, hK, hJets⟩ := exists_vectorRecursion_joint_jet_bound (n := N) G.scheme G.β
    (1-G.ρ) j (k+1-i.val)
  exact ⟨K^j, pow_nonneg (zero_le_one.trans hK) _, hJets j hj le_rfl⟩

private theorem boundedPositiveJets_pinPotentialCorrection {N k : ℕ} (G : FinitePinGrid N k)
    (ε : ℝ) (σ : Configuration N) : BoundedPositiveJets (pinPotentialCorrection G ε σ) := by
  have ht : BoundedPositiveJets (G.terminalEnergy ε σ) := by
    rw [pinTerminal_eq_linear]
    exact boundedPositiveJets_linear _
  have hs := boundedPositiveJets_finite_sum Finset.univ
    (fun i z => G.freeMass i * G.value ε i z 0)
    (fun i _ => (boundedPositiveJets_pinNodeValue G ε i).const_mul (G.freeMass i))
  exact (ht.neg.add hs).add (boundedPositiveJets_const (-pinGaussianLogConst N k))

private theorem contDiff_pinPotential {N k : ℕ} (G : FinitePinGrid N k)
    (ε : ℝ) (σ : Configuration N) : ContDiff ℝ ∞ (G.potential ε σ) := by
  rw [pinPotential_eq_gaussian_add_correction]
  exact contDiff_standardGaussianPotential.add (boundedPositiveJets_pinPotentialCorrection G ε σ).1

private theorem pinPotential_hessian_lower {N k : ℕ}
    (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N) (z h : VectorGaussianSpace N k) :
    ‖h‖^2 ≤ directionalHessian (G.potential ε σ) z h := by
  have hc : ContDiff ℝ 2 (pinPotentialCorrection G ε σ) :=
    (boundedPositiveJets_pinPotentialCorrection G ε σ).1.of_le (by simp)
  rw [pinPotential_eq_gaussian_add_correction,
    directionalHessian_add _ _ (contDiff_standardGaussianPotential.of_le (by simp)) hc,
    directionalHessian_standardGaussianPotential]
  exact le_add_of_nonneg_right
    (directionalHessian_nonneg_of_convex _ hc (convex_pinPotentialCorrection G ε σ) z h)

private theorem pinPotential_jet_bound {N k : ℕ}
    (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N) (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, ∀ z : VectorGaussianSpace N k, ‖iteratedFDeriv ℝ n (G.potential ε σ) z‖ ≤ C := by
  have hc := boundedPositiveJets_pinPotentialCorrection G ε σ
  obtain ⟨C, _, hC⟩ := hc.2 n (by omega)
  refine ⟨C, fun z => ?_⟩
  rw [pinPotential_eq_gaussian_add_correction]
  change ‖iteratedFDeriv ℝ n (standardGaussianPotential + pinPotentialCorrection G ε σ) z‖ ≤ C
  rw [iteratedFDeriv_add_apply (contDiff_standardGaussianPotential.of_le (by simp)).contDiffAt
    (hc.1.of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (by
    rw [norm_iteratedFDeriv_standardGaussianPotential_eq_zero hn, zero_add]
    exact hC z)

private abbrev pinGaussian (N k : ℕ) : Measure (VectorGaussianSpace N k) :=
  SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)

private theorem pinRoot_integrable {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Integrable (fun z => Real.exp (G.s * G.value ε 0 z 0)) (pinGaussian N k) := by
  let L := pinNodeParameterLinear G ε 0
  let V := vectorJointLipschitzConstant N G.β (1-G.ρ) * ‖L‖₊
  have hl : LipschitzWith V (fun z => G.value ε 0 z 0) := by
    rw [pinNodeValue_eq_comp]
    simpa only [Fin.val_zero, Nat.sub_zero] using
      (vectorRecursion_joint_lipschitz G.scheme G.β (1-G.ρ) (k+1)).comp L.lipschitzWith
  apply SYK.integrable_exp_smul_lipschitz _ ((V : ℝ)+1) (by positivity) _ G.s
  exact hl.weaken (by simp)

private def pinGaussianSplit {N k : ℕ} (z : VectorGaussianSpace N k) :
    VectorParameter N × (Fin (k+1) → Field N) :=
  let x := vectorEuclideanCoordinates N k z
  ((x.1, x.2 0), fun j => x.2 j.succ)

private abbrev pinRootBase (N : ℕ) : Measure (VectorParameter N) :=
  (completionLaw N).prod (fieldGaussian N)

private abbrev pinNoise (N k : ℕ) : Measure (Fin (k+1) → Field N) :=
  Measure.pi (fun _ => fieldGaussian N)

private theorem pinGaussianSplit_preserving (N k : ℕ) :
    MeasurePreserving (pinGaussianSplit (N := N) (k := k)) (pinGaussian N k)
      ((pinRootBase N).prod (pinNoise N k)) := by
  have hcoords : MeasurePreserving (vectorEuclideanCoordinates N k) (pinGaussian N k)
      (vectorGaussianCoordinateLaw N k) :=
    ⟨measurable_vectorEuclideanCoordinates N k, vectorEuclideanCoordinates_map N k⟩
  have hsplit := (MeasurePreserving.id (completionLaw N)).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k+2) => fieldGaussian N) 0)
  exact ((measurePreserving_prodAssoc (completionLaw N) (fieldGaussian N)
    (pinNoise N k)).symm.comp hsplit).comp hcoords

private def pinRootWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (p : VectorParameter N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (G.s * vectorRecursion G.scheme G.β (1-G.ρ) p.1
    (k+1) (Real.sqrt ε • p.2)) / G.rootNormalizer ε)

private theorem measurable_pinRootWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Measurable (pinRootWeight G ε) := by
  have hparam : Measurable (fun p : VectorParameter N => (p.1, Real.sqrt ε • p.2)) :=
    measurable_fst.prodMk (measurable_snd.const_smul (Real.sqrt ε))
  have hv := (measurable_vectorRecursion G.scheme G.β (1-G.ρ) (k+1)).comp hparam
  exact ((Real.measurable_exp.comp (hv.const_mul G.s)).div_const _).ennreal_ofReal

private theorem pinRootValue_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (z : VectorGaussianSpace N k) :
    G.value ε 0 z 0 = vectorRecursion G.scheme G.β (1-G.ρ) (pinGaussianSplit z).1.1
      (k+1) (Real.sqrt ε • (pinGaussianSplit z).1.2) := by
  unfold FinitePinGrid.value FinitePinGrid.field pinGaussianSplit
  dsimp only
  rw [show (0 : Fin (k+2)).succ = (1 : Fin (k+3)) from rfl,
    vectorCoordinateHistory_one G.scheme G.β (1-G.ρ) G.rootAtZero]
  simp

private theorem pinRootWeight_mass {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) :
    (∫⁻ p, pinRootWeight G ε p ∂pinRootBase N) = 1 := by
  have hp := (measurePreserving_fst (μ := pinRootBase N) (ν := pinNoise N k)).comp
    (pinGaussianSplit_preserving N k)
  rw [← hp.lintegral_comp (measurable_pinRootWeight G ε)]
  simp only [Function.comp_def, pinRootWeight, ← pinRootValue_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal ((pinRoot_integrable G ε).div_const _)
    (.of_forall fun z => div_nonneg (Real.exp_pos _).le hroot.le),
    integral_div, ← FinitePinGrid.rootNormalizer, div_self hroot.ne', ENNReal.ofReal_one]

private theorem pinTailField_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (z : VectorGaussianSpace N k) (i : Fin (k+2)) :
    (vectorHistoryFrom G.scheme G.β (1-G.ρ) 1 (pinGaussianSplit z).1.1
      (Real.sqrt ε • (pinGaussianSplit z).1.2) (k+1) (pinGaussianSplit z).2 i).2 =
      G.field ε i z := by
  let x := vectorEuclideanCoordinates N k z
  let h := vectorCoordinateHistory G.scheme G.β (1-G.ρ) x
  let u := fun j => x.2 (Fin.succ j)
  let a := Real.sqrt ε • x.2 0
  let tail := vectorHistoryFrom G.scheme G.β (1-G.ρ) 1 x.1 a (k+1) u
  change (tail i).2 = (h i.succ).2 + a
  induction i using Fin.induction with
  | zero =>
    change (tail 0).2 = (h (1 : Fin (k+3))).2 + a
    rw [show tail 0 = (x.1,a) from vectorHistoryFrom_initial ..]
    change a = (vectorCoordinateHistory G.scheme G.β (1-G.ρ) x 1).2 + a
    rw [vectorCoordinateHistory_one G.scheme G.β (1-G.ρ) G.rootAtZero]
    exact (zero_add a).symm
  | succ j ih =>
    have hj : 1 + j.val ≤ k+1 := by omega
    have ht : tail j.succ =
        vectorCoordinateUpdate G.scheme G.β (1-G.ρ) (1+j.val) (tail j.castSucc) (u j) :=
      independentHistory_next _ _ _ j
    have hc : h j.succ.succ =
        vectorCoordinateUpdate G.scheme G.β (1-G.ρ) (1+j.val) (h j.castSucc.succ) (u j) := by
      have he : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa only [he, Fin.val_succ, Nat.add_comm] using
        vectorCoordinateHistory_next G.scheme G.β (1-G.ρ) x j.succ
    rw [ht, hc]
    simp only [vectorCoordinateUpdate, ite_eq_left hj, vectorStateUpdate, fieldShift]
    rw [ih]
    ac_rfl

private def pinTailWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (p : VectorParameter N × ((Fin (k+1) → Field N) × Configuration N)) : ℝ≥0∞ :=
  vectorTailJointDensity G.scheme G.β (1-G.ρ) (k+1)
    (vectorTailCoordinateJointMap G.scheme G.β (1-G.ρ) p.1.1 (Real.sqrt ε • p.1.2) (k+1) p.2)

private theorem measurable_pinTailWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Measurable (pinTailWeight G ε) := by
  have hp : Measurable
      (fun p : VectorParameter N × ((Fin (k+1) → Field N) × Configuration N) =>
        ((p.1.1, Real.sqrt ε • p.1.2), p.2.1)) :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).const_smul (Real.sqrt ε))).prodMk
        (measurable_fst.comp measurable_snd)
  have hh : Measurable
      (fun p : VectorParameter N × ((Fin (k+1) → Field N) × Configuration N) =>
        vectorHistoryFrom G.scheme G.β (1-G.ρ) (k+2-(k+1)) p.1.1
          (Real.sqrt ε • p.1.2) (k+1) p.2.1) :=
    (measurable_independentHistory _ (fun i => measurable_vectorCoordinateUpdate G.scheme
      G.β (1-G.ρ) (k+2-(k+1)+i)) _).comp hp
  exact (measurable_vectorTailJointDensity G.scheme G.β (1-G.ρ) _).comp
    (hh.prodMk (measurable_snd.comp measurable_snd))

private def pinMarkedWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (p : VectorGaussianSpace N k × Configuration N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (G.s * G.value ε 0 p.1 0) / G.rootNormalizer ε *
    (∏ j : Fin (k+1), Real.exp (G.scheme.m (j.val+1) *
      (G.value ε j.succ p.1 0 - G.value ε j.castSucc p.1 0))) *
    Real.exp (G.terminalEnergy ε p.2 p.1 - G.value ε (Fin.last (k+1)) p.1 0))

private def pinMarkedSplit {N k : ℕ} (p : VectorGaussianSpace N k × Configuration N) :
    VectorParameter N × ((Fin (k+1) → Field N) × Configuration N) :=
  ((pinGaussianSplit p.1).1, (pinGaussianSplit p.1).2, p.2)

private theorem pinMarkedSplit_preserving (N k : ℕ) :
    MeasurePreserving (pinMarkedSplit (N := N) (k := k)) ((pinGaussian N k).prod Measure.count)
      ((pinRootBase N).prod (vectorTailGaussianBase N (k+1))) :=
  (measurePreserving_prodAssoc (pinRootBase N) (pinNoise N k) Measure.count).comp
    ((pinGaussianSplit_preserving N k).prod (MeasurePreserving.id Measure.count))

private theorem pinMarkedWeight_split {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) (p : VectorGaussianSpace N k × Configuration N) :
    pinMarkedWeight G ε p =
      pinRootWeight G ε (pinMarkedSplit p).1 * pinTailWeight G ε (pinMarkedSplit p) := by
  let x := (pinGaussianSplit p.1).1
  let a := Real.sqrt ε • x.2
  let u := (pinGaussianSplit p.1).2
  have hv (i : Fin (k+2)) :
      vectorTailHistoryPotential G.scheme G.β (1-G.ρ) x.1 a (k+1) i.val u =
        G.value ε i p.1 0 := by
    unfold vectorTailHistoryPotential FinitePinGrid.value
    rw [historyExtended_fin, show k+2-(k+1) = 1 by omega,
      pinTailField_eq G ε p.1 i, add_zero]
    rfl
  have he :
      vectorTailPosteriorLogDensity G.scheme G.β (1-G.ρ) x.1 a (k+1) (u,p.2) =
        G.terminalEnergy ε p.2 p.1 - G.value ε (Fin.last (k+1)) p.1 0 +
          ∑ j : Fin (k+1), G.scheme.m (j.val+1) *
            (G.value ε j.succ p.1 0 - G.value ε j.castSucc p.1 0) := by
    unfold vectorTailPosteriorLogDensity FinitePinGrid.terminalEnergy
    rw [show k+2-(k+1) = 1 by omega, pinTailField_eq G ε p.1 (Fin.last (k+1))]
    rw [← hv (Fin.last (k+1))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← hv j.succ, ← hv j.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_comm]
  unfold pinMarkedWeight pinTailWeight pinRootWeight
  rw [vectorTailJointDensity_eq_exp_log _ _ _ _ _ _ (by omega), ← Real.exp_sum]
  change _ = ENNReal.ofReal
    (Real.exp (G.s * vectorRecursion G.scheme G.β (1-G.ρ) x.1 (k+1) a) / G.rootNormalizer ε) *
      ENNReal.ofReal (Real.exp (vectorTailPosteriorLogDensity G.scheme G.β (1-G.ρ)
        x.1 a (k+1) (u,p.2)))
  rw [he, pinRootValue_eq G ε p.1, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hroot.le),
    Real.exp_add]
  congr 1
  dsimp only [x, a]
  ac_rfl

private theorem markedLaw_probability {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) : IsProbabilityMeasure (G.markedLaw ε) := by
  let : SFinite (vectorTailGaussianBase N (k+1)) := by
    unfold vectorTailGaussianBase
    infer_instance
  let w := fun p : VectorParameter N × ((Fin (k+1) → Field N) × Configuration N) =>
    pinRootWeight G ε p.1 * pinTailWeight G ε p
  have hw : Measurable w :=
    ((measurable_pinRootWeight G ε).comp measurable_fst).mul (measurable_pinTailWeight G ε)
  constructor
  change (((pinGaussian N k).prod Measure.count).withDensity (pinMarkedWeight G ε)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [pinMarkedWeight_split G ε hroot]
  change (∫⁻ p, w (pinMarkedSplit p) ∂(pinGaussian N k).prod Measure.count) = 1
  rw [(pinMarkedSplit_preserving N k).lintegral_comp hw, lintegral_prod _ hw.aemeasurable]
  have ht (p : VectorParameter N) :
      (∫⁻ q, w (p,q) ∂vectorTailGaussianBase N (k+1)) = pinRootWeight G ε p := by
    have hm : Measurable (fun q => pinTailWeight G ε (p,q)) :=
      (measurable_pinTailWeight G ε).comp measurable_prodMk_left
    change (∫⁻ q, pinRootWeight G ε p * pinTailWeight G ε (p,q)
        ∂vectorTailGaussianBase N (k+1)) = _
    rw [lintegral_const_mul _ hm]
    unfold pinTailWeight
    have h := measure_univ (μ := vectorTailGaussianPosterior G.scheme G.β (1-G.ρ)
      p.1 (Real.sqrt ε • p.2) (k+1))
    rw [vectorTailGaussianPosterior, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    rw [h, mul_one]
  simp_rw [ht]
  exact pinRootWeight_mass G ε hroot

private theorem pinFreeMass_sum {N k : ℕ} (G : FinitePinGrid N k)
    (v : Fin (k+2) → ℝ) :
    (∑ i, G.freeMass i * v i) =
      v (Fin.last (k+1)) - G.s * v 0 -
        ∑ j : Fin (k+1), G.scheme.m (j.val+1) * (v j.succ - v j.castSucc) := by
  have ha :
      (∑ i : Fin (k+2), (if i.val = k+1 then 1 else G.scheme.m (i.val+1)) * v i) =
        (∑ j : Fin (k+1), G.scheme.m (j.val+1) * v j.castSucc) + v (Fin.last (k+1)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ite_true, one_mul, Fin.val_castSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ite_eq_right (by omega : j.val ≠ k+1)]
  have hb :
      (∑ i : Fin (k+2), (if i = 0 then G.s else G.scheme.m i.val) * v i) =
        G.s * v 0 + ∑ j : Fin (k+1), G.scheme.m (j.val+1) * v j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, Fin.val_succ]
  simp only [FinitePinGrid.freeMass, sub_mul, mul_sub, Finset.sum_sub_distrib, ha, hb]
  ring

private def pinDensityScale {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) : ℝ :=
  Real.exp (-pinGaussianLogConst N k) / G.rootNormalizer ε

private theorem measurable_pinMarkedWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) : Measurable (pinMarkedWeight G ε) := by
  rw [funext (pinMarkedWeight_split G ε hroot)]
  have h := (pinMarkedSplit_preserving N k).measurable
  exact ((measurable_pinRootWeight G ε).comp (measurable_fst.comp h)).mul
    ((measurable_pinTailWeight G ε).comp h)

private theorem measurable_pinLebesgueWeight {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Measurable (fun p : VectorGaussianSpace N k × Configuration N =>
      ENNReal.ofReal (Real.exp (-G.potential ε p.2 p.1))) := by
  apply Measurable.ennreal_ofReal
  apply measurable_from_prod_countable_left
  intro σ
  exact (Real.continuous_exp.comp (contDiff_pinPotential G ε σ).continuous.neg).measurable

private theorem markedLaw_eq_density {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) :
    G.markedLaw ε = ENNReal.ofReal (pinDensityScale G ε) •
      ((volume : Measure (VectorGaussianSpace N k)).prod Measure.count).withDensity
        (fun p => ENNReal.ofReal (Real.exp (-G.potential ε p.2 p.1))) := by
  have hg : Measurable (fun z : VectorGaussianSpace N k =>
      ENNReal.ofReal (Real.exp (-standardGaussianPotential z))) :=
    (Real.continuous_exp.comp contDiff_standardGaussianPotential.continuous.neg).measurable.ennreal_ofReal
  have hg' : Measurable (fun p : VectorGaussianSpace N k × Configuration N =>
      ENNReal.ofReal (Real.exp (-standardGaussianPotential p.1))) :=
    hg.comp measurable_fst
  change ((SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)).prod
    Measure.count).withDensity (pinMarkedWeight G ε) = _
  rw [standardGaussianEuclidean_eq_expDensity, prod_withDensity_left hg,
    ← withDensity_mul _ hg' (measurable_pinMarkedWeight G ε hroot),
    ← withDensity_smul _ (measurable_pinLebesgueWeight G ε)]
  apply withDensity_congr_ae
  refine .of_forall fun ⟨z, σ⟩ => ?_
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pinMarkedWeight, pinDensityScale]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hroot.le), ← Real.exp_sum]
  congr 1
  simp only [standardGaussianPotential, FinitePinGrid.potential, pinFreeMass_sum,
    pinGaussianLogConst]
  simp only [div_mul_eq_mul_div₀, ← mul_div_assoc]
  congr 1
  simp only [← Real.exp_add]
  congr 1
  ring

private theorem markedLaw_fibre_eq_density {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) (σ : Configuration N) :
    ((G.markedLaw ε).restrict {u | u.2 = σ}).map Prod.fst =
      ENNReal.ofReal (pinDensityScale G ε) • posteriorDensityMeasure (G.potential ε σ) := by
  rw [markedLaw_eq_density G ε hroot, Measure.restrict_smul,
    Measure.map_smul _ measurable_fst.aemeasurable]
  congr 1
  rw [show {u : VectorGaussianSpace N k × Configuration N | u.2 = σ} = univ ×ˢ {σ} by
      ext p
      simp,
    restrict_withDensity (MeasurableSet.univ.prod (measurableSet_singleton σ)),
    ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.prod_dirac,
    ← map_withDensity_pullback _ _ measurable_prodMk_right _ (measurable_pinLebesgueWeight G ε),
    Measure.map_map measurable_fst measurable_prodMk_right]
  change Measure.map id _ = _
  rw [Measure.map_id]
  rfl

private theorem markedLaw_fibre_apply_univ {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) :
    (((G.markedLaw ε).restrict {u | u.2 = σ}).map Prod.fst) univ =
      (G.markedLaw ε) {u | u.2 = σ} := by
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

private theorem pinFibre_spec {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hroot : 0 < G.rootNormalizer ε) (hlaw : IsProbabilityMeasure (G.markedLaw ε))
    (σ : Configuration N) :
    0 < G.pinNormalizer ε σ ∧ IsProbabilityMeasure (G.posterior ε σ) ∧
      ((G.markedLaw ε).restrict {u | u.2 = σ}).map Prod.fst =
        (G.markedLaw ε) {u | u.2 = σ} • G.posterior ε σ ∧
      0 < (G.markedLaw ε) {u | u.2 = σ} := by
  have hscale : 0 < ENNReal.ofReal (pinDensityScale G ε) :=
    ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hroot)
  have hraw := markedLaw_fibre_eq_density G ε hroot σ
  have hm := congrArg (fun μ : Measure (VectorGaussianSpace N k) => μ univ) hraw
  rw [markedLaw_fibre_apply_univ] at hm
  have hi : Integrable (fun z => Real.exp (-G.potential ε σ z)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (f := fun z => Real.exp (-G.potential ε σ z))
      (Real.continuous_exp.comp (contDiff_pinPotential G ε σ).continuous.neg).aestronglyMeasurable
      (.of_forall fun z => (Real.exp_pos _).le)).mp
    intro ht
    rw [Measure.smul_apply, smul_eq_mul, posteriorDensityMeasure,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ht,
      ENNReal.mul_top hscale.ne'] at hm
    exact measure_ne_top (G.markedLaw ε) _ hm
  have hp : 0 < G.pinNormalizer ε σ := posteriorNormalizer_pos_finite _ hi
  have hprob : IsProbabilityMeasure (G.posterior ε σ) :=
    normalizedPosteriorMeasure_probability_finite _ hi
  have hn : posteriorDensityMeasure (G.potential ε σ) =
      ENNReal.ofReal (G.pinNormalizer ε σ) • G.posterior ε σ := by
    unfold FinitePinGrid.posterior posteriorDensityMeasure
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    refine .of_forall fun z => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    change ENNReal.ofReal _ =
      ENNReal.ofReal (posteriorNormalizer (G.potential ε σ)) *
        ENNReal.ofReal (Real.exp (-normalizedPosteriorPotential (G.potential ε σ) z))
    have hz : 0 < posteriorNormalizer (G.potential ε σ) := hp
    rw [exp_neg_normalizedPosteriorPotential _ hz, ← ENNReal.ofReal_mul hz.le]
    congr 1
    field_simp [hz.ne']
  rw [hn, smul_smul] at hraw hm
  rw [Measure.smul_apply, measure_univ (μ := G.posterior ε σ), smul_eq_mul, mul_one] at hm
  refine ⟨hp, hprob, ?_, ?_⟩
  · rw [hm]
    exact hraw
  · rw [hm]
    exact ENNReal.mul_pos_iff.mpr ⟨hscale, ENNReal.ofReal_pos.mpr hp⟩

private theorem pinPotential_gauge {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (η σ : Configuration N) (z : VectorGaussianSpace N k) :
    G.potential ε σ (vectorGaussianGauge η z) = G.potential ε (spinGauge η σ) z := by
  have hf (i : Fin (k+2)) :
      G.field ε i (vectorGaussianGauge η z) = fieldGauge η (G.field ε i z) := by
    unfold FinitePinGrid.field
    dsimp only
    rw [vectorEuclideanHistory_gauge, vectorEuclideanCoordinates_gauge]
    simp only [stateGauge, map_add, map_smul]
  have hp := congrArg Prod.fst (vectorEuclideanCoordinates_gauge η z)
  have hv (i : Fin (k+2)) : G.value ε i (vectorGaussianGauge η z) 0 = G.value ε i z 0 := by
    simp only [FinitePinGrid.value, add_zero, hp, hf, vectorRecursion_gauge]
  have ht : G.terminalEnergy ε σ (vectorGaussianGauge η z) =
      G.terminalEnergy ε (spinGauge η σ) z := by
    simp only [FinitePinGrid.terminalEnergy, hp, hf, vectorTerminalExponent_gauge]
  simp only [FinitePinGrid.potential, ht, hv, show ‖vectorGaussianGauge η z‖ = ‖z‖
    from (vectorGaugeEquiv η).norm_map z]

private theorem pinNormalizer_gauge {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (η σ : Configuration N) :
    G.pinNormalizer ε (spinGauge η σ) = G.pinNormalizer ε σ := by
  unfold FinitePinGrid.pinNormalizer
  rw [← (vectorGaussianGauge_volume_preserving (k := k) η).integral_comp
    (vectorGaugeEquiv η).toHomeomorph.measurableEmbedding
    (fun z => Real.exp (-G.potential ε σ z))]
  simp_rw [pinPotential_gauge]

private theorem posterior_map_gauge {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (η σ : Configuration N) :
    (G.posterior ε (spinGauge η σ)).map (vectorGaussianGauge η) = G.posterior ε σ := by
  let w := fun z => ENNReal.ofReal (Real.exp (-(G.potential ε σ z +
    Real.log (G.pinNormalizer ε σ))))
  have hw : Measurable w := (Real.continuous_exp.comp
    ((contDiff_pinPotential G ε σ).continuous.add continuous_const).neg).measurable.ennreal_ofReal
  have he : (fun z => w (vectorGaussianGauge η z)) =
      fun z => ENNReal.ofReal (Real.exp (-(G.potential ε (spinGauge η σ) z +
        Real.log (G.pinNormalizer ε (spinGauge η σ))))) := by
    funext z
    simp only [w, pinPotential_gauge, pinNormalizer_gauge G ε η σ]
  have hm := map_withDensity_pullback volume (vectorGaussianGauge η)
    (vectorGaussianGauge η).measurable w hw
  rw [(vectorGaussianGauge_volume_preserving (k := k) η).map_eq, he] at hm
  exact hm

public theorem finitePinnedPosteriorLiftedFinitePosterior_of_deps :
    FinitePinnedPosteriorLiftedFinitePosteriorStatement := by
  intro N k G _ ε _
  have hr : 0 < G.rootNormalizer ε := integral_exp_pos (pinRoot_integrable G ε)
  have hm := markedLaw_probability G ε hr
  refine ⟨hr, hm, ?_, ?_⟩
  · intro σ
    obtain ⟨hp, hprob, hf, hpos⟩ := pinFibre_spec G ε hr hm σ
    exact ⟨hp, hprob, hf, hpos, contDiff_pinPotential G ε σ,
      pinPotential_hessian_lower G ε σ, pinPotential_jet_bound G ε σ⟩
  · intro F _ hF σ τ
    unfold PinGaugeInvariant at hF
    have he : MeasurableEmbedding (vectorGaussianGauge (k := k) (spinGauge σ τ)) :=
      (vectorGaugeEquiv (spinGauge σ τ)).toHomeomorph.measurableEmbedding
    rw [← posterior_map_gauge G ε (spinGauge σ τ) σ, he.integral_map]
    simp_rw [hF, spinGauge_connect]

end SKUpper
