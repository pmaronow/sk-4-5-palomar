module
public import UShortVariablePin
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper SKUpper
open scoped ContDiff NNReal

namespace SKSharp.UpperFlank
noncomputable section

open private finitePinGrid_freeMass_nonneg from SKUpper.W.K_II_10_2_ceb111db07fc.Main

set_option maxHeartbeats 1300000 in
theorem finitePin_variance_energy {N k : ℕ}
    (h : FinitePinnedPosteriorStatement) (hN : 0 < N) (G : FinitePinGrid N k)
    (c : Fin (k+2) → ℝ) {Φ : (Fin (k+2)→ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {S : (Fin (k+2)→ℝ) → Fin (k+2) → ℝ} (hS : ∀ i, Continuous (fun x => S x i))
    (hS₀ : ∀ x i, 0 ≤ S x i) (hSZero : ∀ x i, G.freeMass i = 0 → S x i = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ x i, (fderiv ℝ Φ x (Pi.single i 1))^2 ≤ C*G.freeMass i*S x i) :
    let X (p : VectorGaussianSpace N k × Configuration N) (i : Fin (k+2)) :=
      finiteArgument G 0 p.2 i (c i) p.1
    variance (fun p => Φ (X p)) (G.markedLaw 0) ≤
      ∫ p, (4*C/(N:ℝ)^2) *
        ∑ i, S (X p) i * finiteResidual G 0 i p.2 p.1 ∂G.markedLaw 0 := by
  let ρ (x : Fin (k+2) → ℝ) (i : Fin (k+2)) := Real.sqrt (C*S x i/G.freeMass i)
  have hm := finitePinGrid_freeMass_nonneg G
  have hρ x i : 0 ≤ ρ x i := Real.sqrt_nonneg _
  have hρc i : Continuous (fun x => ρ x i) := ((continuous_const.mul (hS i)).div_const _).sqrt
  have hR x i : G.freeMass i*(ρ x i)^2 = C*S x i := by
    unfold ρ
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hC (hS₀ _ _)) (hm i))]
    by_cases hi : G.freeMass i = 0
    · simp [hi,hSZero x i hi]
    · field_simp
  have hPart x i : |fderiv ℝ Φ x (Pi.single i 1)| ≤ G.freeMass i * ((1:ℝ≥0):ℝ)*ρ x i := by
    rw [NNReal.coe_one,mul_one]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hm i) (hρ x i))).mp
    rw [sq_abs,mul_pow,show G.freeMass i^2*(ρ x i)^2 =
      G.freeMass i*(G.freeMass i*(ρ x i)^2) by ring,hR]
    exact (hD x i).trans_eq (by ring)
  have hV := finitePin_variance_variable h hN G c ρ 1 hρ hρc Φ hΦ hPart
  dsimp only
  refine hV.trans_eq (integral_congr_ae (.of_forall fun p => ?_))
  simp only [NNReal.coe_one,one_pow,mul_one]
  simp_rw [hR,mul_assoc,← Finset.mul_sum]
  ring

end
end SKSharp.UpperFlank
