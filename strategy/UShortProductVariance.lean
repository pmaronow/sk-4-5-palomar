module
public import UShortGridProduct
public import UShortPairVariance
import SKUpper.Assemblies.II.FinitePinnedPosterior
import SKUpper.W.K_II_8_1_a7afa4c3e4aa.Main
import SKUpper.W.K_II_8_2_bfa8dbbce1f9.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper SKUpper
open scoped ContDiff Topology BigOperators

namespace SKSharp.UpperFlank
noncomputable section

private theorem finitePin_for_product : FinitePinnedPosteriorStatement :=
  let h := finitePinnedPosteriorLiftedFinitePosterior_of_deps
  finitePinnedPosterior_of_deps h (finitePinnedPosteriorBlockHessianCutoff_of_deps h)

def markedProductTest {T J : Type*} [Fintype J]
    (D : Trial) (q : J → T → Level) (w : T → ℝ) (φ : J → ℝ → ℝ)
    (x : Level → Sample D → ℝ) (p : T×Sample D) : ℝ :=
  w p.1*(∏ j,φ j (x (q j p.1) p.2))

def markedProductEnergy {T J : Type*} [Fintype J] [DecidableEq J]
    (D : Trial) (q : J → T → Level) (φ : J → ℝ → ℝ) (b : J → ℝ)
    (x e : Level → Sample D → ℝ) (p : T×Sample D) : ℝ :=
  ∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k (x (q k p.1) p.2)))^2*e (q j p.1) p.2

private theorem markedSlot_joint {T : Type*} [MeasurableSpace T] (D : Trial)
    {q : T → Level} (hq : Measurable q) {x : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x)) :
    Measurable (fun p : T×Sample D => x (q p.1) p.2) := by
  let L (p : T×Sample D) : Level×Sample D := (q p.1,p.2)
  exact hx.comp (show Measurable L from (hq.comp measurable_fst).prodMk measurable_snd)

theorem markedProductTest_joint {T J : Type*} [MeasurableSpace T] [Fintype J] (D : Trial)
    {q : J → T → Level} (hq : ∀ j, Measurable (q j)) {w : T → ℝ} (hw : Measurable w)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, Measurable (φ j))
    {x : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x)) :
    Measurable (markedProductTest D q w φ x) := by
  unfold markedProductTest
  exact (hw.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ =>
    (hφ j).comp (markedSlot_joint D (hq j) hx))

theorem markedProductEnergy_joint {T J : Type*} [MeasurableSpace T] [Fintype J] [DecidableEq J] (D : Trial)
    {q : J → T → Level} (hq : ∀ j, Measurable (q j))
    {φ : J → ℝ → ℝ} (hφ : ∀ j, Measurable (φ j)) (b : J → ℝ)
    {x e : Level → Sample D → ℝ}
    (hx : Measurable (Function.uncurry x)) (he : Measurable (Function.uncurry e)) :
    Measurable (markedProductEnergy D q φ b x e) := by
  unfold markedProductEnergy
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_const.mul (Finset.measurable_prod _ fun k _ =>
    (hφ k).comp (markedSlot_joint D (hq k) hx))).pow_const 2).mul (markedSlot_joint D (hq j) he)

theorem markedProductTest_bound {T J : Type*} [Fintype J] (D : Trial)
    (q : J → T → Level) {w : T → ℝ} (hW : ∀ z, |w z| ≤ 1)
    {φ : J → ℝ → ℝ} {B : J → ℝ} (hB : ∀ j x, |x| ≤ 4 → |φ j x| ≤ B j)
    {x : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4) (p : T×Sample D) :
    ‖markedProductTest D q w φ x p‖ ≤ ∏ j,B j := by
  unfold markedProductTest
  simp only [Real.norm_eq_abs,abs_mul,Finset.abs_prod]
  have hb := Finset.prod_le_prod₀ (fun j (_ : j ∈ (Finset.univ : Finset J)) => abs_nonneg (φ j (x (q j p.1) p.2)))
    (fun j _ => hB j _ (hx _ _))
  exact (mul_le_mul (hW _) hb (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)

def markedEnergyBound {J : Type*} [Fintype J] [DecidableEq J] (b B : J → ℝ) :=
  ∑ j,(|b j| * (∏ k ∈ Finset.univ.erase j,B k))^2*4

theorem markedProductEnergy_bound {T J : Type*} [Fintype J] [DecidableEq J] (D : Trial)
    (q : J → T → Level) {φ : J → ℝ → ℝ} {B : J → ℝ} (hB : ∀ j x, |x| ≤ 4 → |φ j x| ≤ B j)
    (b : J → ℝ) {x e : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4)
    (he : ∀ q z, |e q z| ≤ 4) (p : T×Sample D) :
    ‖markedProductEnergy D q φ b x e p‖ ≤ markedEnergyBound b B := by
  unfold markedProductEnergy markedEnergyBound
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [abs_mul,abs_pow,Finset.abs_prod]
  have hp := Finset.prod_le_prod₀ (fun k (_ : k ∈ Finset.univ.erase j) =>
    abs_nonneg (φ k (x (q k p.1) p.2))) (fun k _ => hB k _ (hx _ _))
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) 2) (he _ _) (abs_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 2200000 in
theorem physical_product_variance_smooth {T J : Type*} [MeasurableSpace T] [Fintype J] [DecidableEq J]
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (χ : Measure T) [IsFiniteMeasure χ] (q : J → T → Level)
    (hq : ∀ j, Measurable (q j)) (hDom : ∀ j, χ.map (q j) ≤ freeMeasure D)
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    {b B : J → ℝ} (hb : ∀ j z, |deriv (φ j) z| ≤ b j)
    (hB : ∀ j x, |x| ≤ 4 → |φ j x| ≤ B j) :
    variance (fun p => ∫ z,markedProductTest D q w φ (rawPlanted D) (z,p) ∂χ) (physicalLaw D) ≤
      ∫ p, (4*(Fintype.card J:ℝ))*(∫ z,
        markedProductEnergy D q φ b (rawPlanted D) (rawInnovation D) (z,p) ∂χ) ∂physicalLaw D := by
  let F (x : Level → Sample D → ℝ) (p : Sample D) := ∫ z,markedProductTest D q w φ x (z,p) ∂χ
  let G (x e : Level → Sample D → ℝ) (p : Sample D) :=
    (4*(Fintype.card J:ℝ))*(∫ z,markedProductEnergy D q φ b x e (z,p) ∂χ)
  let Fj (n : ℕ) := F (roundedPlanted D n)
  let Gj (n : ℕ) := G (roundedPlanted D n) (roundedInnovation D n)
  let F₀ := F (rawPlanted D)
  let G₀ := G (rawPlanted D) (rawInnovation D)
  let CF := ∏ j,B j
  let CG := markedEnergyBound b B
  let d : ℝ := 4*(Fintype.card J:ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hMeasφ j := (hφ j).continuous.measurable
  have hCF : 0 ≤ CF := Finset.prod_nonneg fun j _ => (abs_nonneg _).trans (hB j 0 (by norm_num))
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun j _ => by positivity
  have hFm {x : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x)) : Measurable (F x) :=
    (markedProductTest_joint D hq hw hMeasφ hx).stronglyMeasurable.integral_prod_left'.measurable
  have hGm {x e : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x))
      (he : Measurable (Function.uncurry e)) : Measurable (G x e) :=
    ((markedProductEnergy_joint D hq hMeasφ b hx he).stronglyMeasurable.integral_prod_left'.measurable).const_mul _
  have hFb {x : Level → Sample D → ℝ} (hx : ∀ u z, |x u z| ≤ 4) (p : Sample D) :
      ‖F x p‖ ≤ CF*χ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun z => markedProductTest_bound D q hW hB hx (z,p))
  have hGb {x e : Level → Sample D → ℝ} (hx : ∀ u z, |x u z| ≤ 4) (he : ∀ u z, |e u z| ≤ 4)
      (p : Sample D) : ‖G x e p‖ ≤ d*(CG*χ.real univ) := by
    unfold G
    rw [norm_mul,Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
      (.of_forall fun z => markedProductEnergy_bound D q hB b hx he (z,p))) hd
  have hSlot (j : J) (z : T) (p : Sample D) :
      Tendsto (fun n => φ j (roundedPlanted D n (q j z) p)) atTop
        (𝓝 (φ j (rawPlanted D (q j z) p))) :=
    ((hφ j).continuous.tendsto _).comp (roundedPlanted_limit D (q j z) p)
  have hFlim (p : Sample D) : Tendsto (fun n => Fj n p) atTop (𝓝 (F₀ p)) := by
    unfold Fj F₀ F
    apply tendsto_integral_of_dominated_convergence (fun _ => CF)
    · intro n
      exact ((markedProductTest_joint D hq hw hMeasφ (roundedPlanted_joint D n)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun z => markedProductTest_bound D q hW hB (roundedPlanted_bound D n) (z,p)
    · refine .of_forall fun z => ?_
      unfold markedProductTest
      exact (tendsto_finsetProd _ fun j _ => hSlot j z p).const_mul _
  have hGlim (p : Sample D) : Tendsto (fun n => Gj n p) atTop (𝓝 (G₀ p)) := by
    unfold Gj G₀ G
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun _ => CG)
    · intro n
      exact ((markedProductEnergy_joint D hq hMeasφ b (roundedPlanted_joint D n) (roundedInnovation_joint D n)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun z =>
        markedProductEnergy_bound D q hB b (roundedPlanted_bound D n) (roundedInnovation_bound D n) (z,p)
    · refine .of_forall fun z => ?_
      unfold markedProductEnergy
      exact tendsto_finsetSum _ fun j _ => (((tendsto_finsetProd _ fun k _ => hSlot k z p).const_mul _).pow 2).mul
        (roundedInnovation_limit D (q j z) p)
  have hv := tendsto_variance_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) Fj F₀ (CF*χ.real univ) (by positivity)
    (fun n => hFm (roundedPlanted_joint D n)) (hFm (rawPlanted_joint D))
    (fun n => hFb (roundedPlanted_bound D n)) (hFb (rawPlanted_bound D))
    (fun sample σ => hFlim (sample,σ))
  have hi := tendsto_integral_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) Gj G₀ (d*(CG*χ.real univ)) (by positivity)
    (fun n => hGm (roundedPlanted_joint D n) (roundedInnovation_joint D n))
    (hGm (rawPlanted_joint D) (rawInnovation_joint D))
    (fun n => hGb (roundedPlanted_bound D n) (roundedInnovation_bound D n))
    (hGb (rawPlanted_bound D) (rawInnovation_bound D))
    (fun sample σ => hGlim (sample,σ))
  refine le_of_tendsto_of_tendsto hv hi (.of_forall fun n => ?_)
  have h := physical_dyadic_product_variance finitePin_for_product markedLimitNative D hN ht n χ q hq hDom hw hW hφ hb
  dsimp only at h
  rwa [shortDyadic_law D n] at h

end
end SKSharp.UpperFlank
