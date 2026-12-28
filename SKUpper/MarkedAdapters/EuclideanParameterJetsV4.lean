module
public import HexagonPaper.CavityFixedRowJetMeasurable

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace SKUpper.Marked

variable {I Ω F : Type*} [Fintype I] [MeasurableSpace Ω]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

private theorem measurable_euclideanDirectionalDerivativeV4
    (f : Ω × EuclideanSpace ℝ I → F) (D : Ω × EuclideanSpace ℝ I → EuclideanSpace ℝ I →L[ℝ] F)
    (hf : Measurable f) (hD : ∀ z x, HasFDerivAt (fun y => f (z,y)) (D (z,x)) x)
    (v : EuclideanSpace ℝ I) : Measurable (fun p => D p v) := by
  let g : ℕ → Ω × EuclideanSpace ℝ I → F := fun k p =>
    (k : ℝ) • (f (p.1,p.2 + (k : ℝ)⁻¹ • v) - f p)
  apply measurable_of_tendsto_metrizable (f := g)
  · intro k
    exact measurable_const.smul
      ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf)
  · rw [tendsto_pi_nhds]
    intro p
    exact ((hD p.1 p.2).lim_real v).comp tendsto_natCast_atTop_atTop

theorem measurable_euclideanFDeriv_familyV4
    (f : Ω × EuclideanSpace ℝ I → F) (hf : Measurable f)
    (hd : ∀ z, Differentiable ℝ (fun x => f (z,x))) :
    Measurable (fun p : Ω × EuclideanSpace ℝ I => fderiv ℝ (fun x => f (p.1,x)) p.2) := by
  classical
  let D := fun p : Ω × EuclideanSpace ℝ I => fderiv ℝ (fun x => f (p.1,x)) p.2
  let e : EuclideanSpace ℝ I ≃L[ℝ] (I → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let T : (EuclideanSpace ℝ I →L[ℝ] F) ≃L[ℝ] (I → F) :=
    (e.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans
      (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := F) I)
  have hm : Measurable (fun p => T (D p)) := by
    apply Measurable.of_eval
    intro i
    exact measurable_euclideanDirectionalDerivativeV4 f D hf (fun z x => (hd z x).hasFDerivAt)
      (e.symm (Pi.single i 1))
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, D] using
    T.symm.continuous.measurable.comp hm

local instance instJetMultilinearMeasurable (r : ℕ) :
    MeasurableSpace (ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ I) F) := borel _

local instance instJetMultilinearBorel (r : ℕ) :
    BorelSpace (ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ I) F) := ⟨rfl⟩

local instance instJetMultilinearSecondCountable (r : ℕ) :
    SecondCountableTopology (ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ I) F) := by
  induction r with
  | zero => exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ I) F).toHomeomorph.secondCountableTopology
  | succ r ih =>
    let := ih
    let T := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => EuclideanSpace ℝ I) F
    exact T.toHomeomorph.secondCountableTopology

private theorem measurable_euclideanIteratedFDeriv_familyV4
    (f : Ω × EuclideanSpace ℝ I → F) (hf : Measurable f) {n : ℕ}
    (hs : ∀ z, ContDiff ℝ n (fun x => f (z,x))) (j : ℕ) (hj : j ≤ n) :
    Measurable (fun p : Ω × EuclideanSpace ℝ I => iteratedFDeriv ℝ j (fun x => f (p.1,x)) p.2) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ I) F).symm.continuous.measurable.comp hf
  | succ j ih =>
    have hm := measurable_euclideanFDeriv_familyV4
      (fun p => iteratedFDeriv ℝ j (fun x => f (p.1,x)) p.2) (ih (Nat.le_of_succ_le hj))
      (fun z => ContDiff.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hj) (hs z))
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
    let T := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => EuclideanSpace ℝ I) F
    exact T.symm.continuous.measurable.comp hm

theorem stronglyMeasurable_euclideanIteratedFDeriv_familyV4
    (f : Ω × EuclideanSpace ℝ I → F) (hf : Measurable f) {n : ℕ}
    (hs : ∀ z, ContDiff ℝ n (fun x => f (z,x))) (j : ℕ) (hj : j ≤ n) :
    StronglyMeasurable (fun p : Ω × EuclideanSpace ℝ I => iteratedFDeriv ℝ j (fun x => f (p.1,x)) p.2) :=
  (measurable_euclideanIteratedFDeriv_familyV4 f hf hs j hj).stronglyMeasurable

end SKUpper.Marked
