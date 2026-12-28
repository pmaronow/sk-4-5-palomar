module
public import UShortPinTransport
public import UShortPinEnergy
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private dyadicPinMesh dyadicPinGrid dyadicPinGrid_profileMatches dyadicPinGrid_mean_hessian
  liftedPinState liftedPinState_apply physicalPinState physicalPinState_past physicalPinEnergy
  from SKUpper.W.K_II_10_2_ceb111db07fc.Main

set_option maxHeartbeats 1800000 in
theorem physical_dyadic_functional_variance
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ)
    (c : Fin (vectorDyadicIndex j+3) → ℝ)
    {Φ : (Fin (vectorDyadicIndex j+3) → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {H : (Fin (vectorDyadicIndex j+3) → ℝ) → Fin (vectorDyadicIndex j+3) → ℝ}
    (hH : ∀ i, Continuous (fun x => H x i)) (hH₀ : ∀ x i, 0 ≤ H x i)
    (hHZ : ∀ x i, (shortDyadicGrid D ht j).freeMass i = 0 → H x i = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ x i, (fderiv ℝ Φ x (Pi.single i 1))^2 ≤ C*(shortDyadicGrid D ht j).freeMass i*H x i) :
    let R := pinRoundedTrial D shortDyadicMesh j
    let G := shortDyadicGrid D ht j
    let X (z : Sample R) (i : Fin (vectorDyadicIndex j+3)) :=
      2 * spinScore R (G.level i) z - c i
    variance (fun z => Φ (X z)) (physicalLaw R) ≤
      ∫ z, (4*C) * ∑ i, H (X z) i * rawInnovation R (G.level i) z ∂physicalLaw R := by
  let R := pinRoundedTrial D dyadicPinMesh j
  let G := dyadicPinGrid D ht j
  let k := vectorDyadicIndex j+1
  let T := (Couplings D.N × ℝ) × ((Fin (k+2) → Field D.N) × Configuration D.N)
  let X (p : VectorGaussianSpace D.N k × Configuration D.N) : T :=
    ((vectorEuclideanCoordinates D.N k p.1).1, (fun i : Fin (k+2) => G.field 0 i p.1), p.2)
  let Y (z : Sample R) : T :=
    (z.1.1, (fun i : Fin (k+2) => (physicalPinState R (G.level i) z).2), z.2)
  have hX : Measurable X := by
    have hf (i : Fin (k+2)) : Measurable (fun p : VectorGaussianSpace D.N k => G.field 0 i p) := by
      simp_rw [← show ∀ p, (liftedPinState G 0 i p).2 = G.field 0 i p from
        fun p => congrArg Prod.snd (liftedPinState_apply G 0 i p)]
      exact (liftedPinState G 0 i).continuous.measurable.snd
    exact (((measurable_vectorEuclideanCoordinates D.N k).fst.comp measurable_fst)).prodMk
      (((Measurable.of_eval hf).comp measurable_fst).prodMk measurable_snd)
  have hY : Measurable Y := by
    have hf (i : Fin (k+2)) : Measurable (fun z : Sample R => (physicalPinState R (G.level i) z).2) :=
      ((physicalPinState_past R (G.level i)).mono (vectorSpinPast_le R.N _) le_rfl).snd
    exact measurable_fst.fst.prodMk ((Measurable.of_eval hf).prodMk measurable_snd)
  have hmap : (G.markedLaw 0).map X = (physicalLaw R).map Y :=
    ((hMark.2.1.1.2 R k G hN ht) (dyadicPinGrid_profileMatches ht j)).1
  let S (i : Fin (k+2)) (p : T) : ℝ :=
    2 * normalizedSpinScore (vectorMagnetization G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) (p.2.1 i)) p.2.2 - c i
  let E (i : Fin (k+2)) (p : T) : ℝ :=
    vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) p.2.2 (p.1, p.2.1 i)
  have hpair (i : Fin (k+2)) : Measurable (fun p : T => (p.1, p.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hS (i : Fin (k+2)) : Measurable (S i) := by
    have hm : Measurable (fun p : T => vectorMagnetization G.scheme G.β (1-G.ρ)
        p.1 (k+1-i.val) (p.2.1 i)) :=
      (contDiff_vectorMagnetization_joint _ _ _ _).continuous.measurable.comp (hpair i)
    have hf : Measurable (fun (r : Field D.N × Configuration D.N) => normalizedSpinScore r.1 r.2) :=
      measurable_from_prod_countable_left fun σ => (continuous_normalizedSpinScore σ).measurable
    exact (measurable_const.mul (hf.comp (hm.prodMk measurable_snd.snd))).sub_const _
  have hE (i : Fin (k+2)) : Measurable (E i) := by
    let F (r : VectorParameter D.N × Configuration D.N) :=
      vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) r.2 r.1
    let K (p : T) : VectorParameter D.N × Configuration D.N :=
      ((p.1, p.2.1 i), p.2.2)
    have hf : Measurable F :=
      measurable_from_prod_countable_left fun σ => (continuous_vectorSpinHessianEnergy _ _ _ _ σ).measurable
    have hk : Measurable K := (hpair i).prodMk measurable_snd.snd
    change Measurable (F ∘ K)
    exact hf.comp hk
  have hSX (p : VectorGaussianSpace D.N k × Configuration D.N) (i : Fin (k+2)) :
      S i (X p) = finiteArgument G 0 p.2 i (c i) p.1 := by
    rfl
  have hEX (p : VectorGaussianSpace D.N k × Configuration D.N) (i : Fin (k+2)) :
      E i (X p) = finiteResidual G 0 i p.2 p.1 := by
    rfl
  have hSY (z : Sample R) (i : Fin (k+2)) : S i (Y z) = 2 * spinScore R (G.level i) z - c i := by
    have hh := dyadicPinGrid_mean_hessian ht j i z.1.1 ((physicalPinState R (G.level i) z).2)
    exact congrArg (fun v => 2 * normalizedSpinScore v z.2 - c i) hh.1.symm
  have hEY (z : Sample R) (i : Fin (k+2)) :
      E i (Y z) = physicalPinEnergy R (G.level i) z z.2 := by
    have hh := dyadicPinGrid_mean_hessian ht j i z.1.1 ((physicalPinState R (G.level i) z).2)
    exact congrArg₂ (fun v (H : Field D.N →L[ℝ] Field D.N) =>
      inner ℝ (spinVector z.2 - v) (H (spinVector z.2 - v))) hh.1.symm hh.2.symm
  let VF (p : T) := Φ (fun i => S i p)
  let EF (p : T) := (4*C/(D.N:ℝ)^2) *
    ∑ i, H (fun k => S k p) i * E i p
  have hVF : Measurable VF :=
    hΦ.continuous.measurable.comp (Measurable.of_eval hS)
  have hEF : Measurable EF := by
    unfold EF
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (((hH i).measurable).comp (Measurable.of_eval hS)).mul (hE i))
  have hvar : variance (fun p => VF (X p)) (G.markedLaw 0) =
      variance (fun z => VF (Y z)) (physicalLaw R) := by
    calc
      _ = variance VF ((G.markedLaw 0).map X) :=
        (variance_map hVF.aemeasurable hX.aemeasurable).symm
      _ = variance VF ((physicalLaw R).map Y) := congrArg (variance VF) hmap
      _ = _ := variance_map hVF.aemeasurable hY.aemeasurable
  have hi : (∫ p, EF (X p) ∂G.markedLaw 0) = ∫ z, EF (Y z) ∂physicalLaw R := by
    calc
      _ = ∫ p, EF p ∂(G.markedLaw 0).map X :=
        (integral_map hX.aemeasurable hEF.aestronglyMeasurable).symm
      _ = ∫ p, EF p ∂(physicalLaw R).map Y := congrArg (fun P => ∫ p, EF p ∂P) hmap
      _ = _ := integral_map hY.aemeasurable hEF.aestronglyMeasurable
  have hV := finitePin_variance_energy hFin (by omega : 0 < D.N) G c hΦ hH hH₀ hHZ hC hD
  dsimp only at hV ⊢
  unfold VF at hvar
  unfold EF at hi
  simp_rw [hSX,hSY] at hvar
  simp only [hSX,hEX,hSY,hEY] at hi
  rw [hvar,hi] at hV
  change variance _ (physicalLaw R) ≤ _
  refine hV.trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  have hEN (i : Fin (k+2)) :
      physicalPinEnergy R (G.level i) z z.2/(D.N:ℝ)^2 = rawInnovation R (G.level i) z :=
    rfl
  let U (i : Fin (k+2)) := H (fun k => 2 * spinScore R (G.level k) z - c k) i
  change (4*C/(D.N:ℝ)^2)*(∑ i, U i*physicalPinEnergy R (G.level i) z z.2) =
    (4*C)*(∑ i, U i*rawInnovation R (G.level i) z)
  rw [div_mul_eq_mul_div,← mul_div_assoc',Finset.sum_div]
  simp_rw [← mul_div_assoc',hEN]

end
end SKSharp.UpperFlank
