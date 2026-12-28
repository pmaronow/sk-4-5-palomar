module
public import UShortPinMatrix
public import ScorePath
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private dyadicPinMesh dyadicPinGrid dyadicPinGrid_profileMatches dyadicPinGrid_mean_hessian
  dyadicPinGrid_level_index dyadicPinIndex dyadicPinIndex_measurable dyadicPinGrid_freeMass_cell
  liftedPinState liftedPinState_apply physicalPinState physicalPinState_past physicalPinEnergy
  from SKUpper.W.K_II_10_2_ceb111db07fc.Main

def shortDyadicMesh : RetainedMesh (∅ : Set Level) where
  round j := Paper.parisiGridRound (vectorDyadicIndex j)
  measurable j := Paper.measurable_parisiGridRound (vectorDyadicIndex j)
  monotone j := by
    intro x y hxy
    let n := vectorDyadicIndex j
    change (Nat.ceil ((n+1 : ℕ)*(x : ℝ)) : ℝ)/(n+1 : ℕ) ≤
      (Nat.ceil ((n+1 : ℕ)*(y : ℝ)) : ℝ)/(n+1 : ℕ)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy (by positivity))))
      (by positivity)
  finite j := Paper.finite_range_parisiGridRound (vectorDyadicIndex j)
  zero j := parisiGridRound_zero (vectorDyadicIndex j)
  one j := by
    apply Subtype.ext
    let n := vectorDyadicIndex j
    change (Nat.ceil ((n+1 : ℕ)*(1 : ℝ)) : ℝ)/(n+1 : ℕ) = 1
    rw [mul_one, Nat.ceil_natCast, div_self (by positivity)]
  retain _ _ h := False.elim h
  uniform ε hε := by
    have hlim : Tendsto (fun j => (1 : ℝ) / ((vectorDyadicIndex j : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_vectorDyadicIndex
    filter_upwards [hlim.eventually_lt_const hε] with j hj q
    rw [abs_of_nonneg (sub_nonneg.mpr (Paper.le_parisiGridRound _ _))]
    exact (Paper.parisiGridRound_sub_lt_mesh _ _).le.trans (by simpa using hj.le)

theorem shortDyadicMesh_nested : NestedRightRounding shortDyadicMesh := by
  refine ⟨fun n q => Paper.le_parisiGridRound _ _, ?_, ?_⟩
  · intro n q
    exact FourPapersCommon.parisiGridRound_refines _ _ 1 (by norm_num) (one_mul _).symm q
  · intro n q
    apply FourPapersCommon.parisiGridRound_refines _ _ 2 (by norm_num)
    simp [vectorDyadicIndex_add_one, pow_succ, mul_comm]

def shortDyadicGrid (D : Trial) (ht : 0 < D.ρ) (j : ℕ) :
    FinitePinGrid D.N (vectorDyadicIndex j+1) where
  scheme := Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)
  β := D.β
  ρ := D.ρ
  s := D.s
  rootAtZero := Paper.parisiGridSchemeOverlap_one (vectorDyadicIndex j)
  betaPositive := D.positiveBeta
  fieldTime := ⟨ht, D.timeRange.2⟩
  floor := ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩
  floorLeRoot := parisiGridRSBScheme_floor D.profile.val D.s D.profile.property (vectorDyadicIndex j)

def shortDyadicIndex (j : ℕ) (q : Level) : Fin (vectorDyadicIndex j+3) :=
  (Paper.parisiGridIndex (vectorDyadicIndex j) q).castSucc

theorem shortDyadicIndex_measurable (j : ℕ) :
    @Measurable Level _ _ ⊤ (shortDyadicIndex j) := by
  exact dyadicPinIndex_measurable j

theorem shortDyadicGrid_round {D : Trial} (ht : 0 < D.ρ) (j : ℕ) (q : Level) :
    (shortDyadicGrid D ht j).level (shortDyadicIndex j q) = shortDyadicMesh.round j q :=
  dyadicPinGrid_level_index ht j q

theorem shortDyadicGrid_mass (hMark : MarkedLimitStatement) {D : Trial}
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ) (i : Fin (vectorDyadicIndex j+3)) :
    (shortDyadicGrid D ht j).freeMass i =
      (freeMeasure D).real {q | shortDyadicIndex j q = i} :=
  dyadicPinGrid_freeMass_cell hMark hN ht j i

def rawInnovation (D : Trial) (q : Level) (z : Sample D) : ℝ :=
  Energy.measureMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) q z/(D.N:ℝ)^2

theorem rawInnovation_eq (D : Trial) (q : Level) (z : Sample D) :
    rawInnovation D q z = Path.innovation D q z := rfl

theorem rawInnovation_joint (D : Trial) : Measurable (Function.uncurry (rawInnovation D)) :=
  (Energy.measurable_uncurry_measureMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D)).div_const _

set_option maxHeartbeats 2000000 in
theorem physical_dyadic_matrix_variance
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ)
    (c : Fin (vectorDyadicIndex j+3) → ℝ)
    {m w : Fin (vectorDyadicIndex j+3) → Fin (vectorDyadicIndex j+3) → ℝ}
    (hwm : ∀ i k, |w i k| ≤ m i k)
    (hR : ∀ i, ∑ k, m i k ≤ (shortDyadicGrid D ht j).freeMass i)
    (hC : ∀ i, ∑ k, m k i ≤ (shortDyadicGrid D ht j).freeMass i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ x, |deriv φ x| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) :
    let R := pinRoundedTrial D shortDyadicMesh j
    let G := shortDyadicGrid D ht j
    let X (z : Sample R) (i : Fin (vectorDyadicIndex j+3)) :=
      2 * spinScore R (G.level i) z - c i
    variance (fun z => pinMatrixTest w φ (X z)) (physicalLaw R) ≤
      ∫ z, 8 * ∑ i, pinMatrixEnergy m H (X z) i * rawInnovation R (G.level i) z ∂physicalLaw R := by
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
  let VF (p : T) := pinMatrixTest w φ (fun i => S i p)
  let EF (p : T) := (8/(D.N:ℝ)^2) *
    ∑ i, pinMatrixEnergy m H (fun k => S k p) i * E i p
  have hVF : Measurable VF :=
    (pinMatrixTest_smooth hφ).continuous.measurable.comp (Measurable.of_eval hS)
  have hEF : Measurable EF := by
    unfold EF pinMatrixEnergy
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ((Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((hS k).pow_const 2)).add measurable_const).mul (hE i))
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
  have hV := finitePin_matrix_variance hFin (by omega : 0 < D.N) G c hwm hR hC hφ hφ' hH hB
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
  let U (i : Fin (k+2)) := pinMatrixEnergy m H (fun k => 2 * spinScore R (G.level k) z - c k) i
  change (8/(D.N:ℝ)^2)*(∑ i, U i*physicalPinEnergy R (G.level i) z z.2) =
    8*(∑ i, U i*rawInnovation R (G.level i) z)
  rw [div_mul_eq_mul_div,← mul_div_assoc',Finset.sum_div]
  simp_rw [← mul_div_assoc',hEN]

end
end SKSharp.UpperFlank
