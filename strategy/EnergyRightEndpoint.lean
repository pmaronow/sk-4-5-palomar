module
public import EnergyEndpointShift

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

theorem integrable_weighted_nodeScoreSource (s : RSBScheme k) (β t a : ℝ)
    (ht : t ≤ 1) (f d : Configuration n → ℝ) (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (y : ℝ) (hy : ‖y‖ ≤ 1) (H : VectorDisorderBrownianSample n → ℝ)
    (hH : Measurable H) {B : ℝ} (hb : ∀ ω, ‖H ω‖ ≤ B) :
    Integrable (fun ω => H ω*nodeScoreSource s β t ht f d i u y ω)
      (vectorFiniteDisorderTilt s β t a) := by
  let : IsProbabilityMeasure (vectorFiniteDisorderTilt (n:=n) s β t a) :=
    vectorFiniteDisorderTilt_probability s β t a
  have hm := (nodeScoreSource_past s β t ht f d hf hd i u y).mono
    ((vectorBrownianFiltration n).le _) le_rfl
  apply Integrable.of_bound (hH.mul hm).aestronglyMeasurable
    (B*(5*(n:ℝ)*(nodeInnovationAmplitude n β t)^2))
  exact .of_forall fun ω => by
    change ‖H ω*nodeScoreSource s β t ht f d i u y ω‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hb ω) (nodeScoreSource_bound s β t ht f d hf hd i u y hy ω)
      (norm_nonneg _) ((norm_nonneg _).trans (hb ω))

theorem dyadic_markedSquare_right_approx (μ : Paper.ParisiMeasure) (j : ℕ) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (f d : Configuration n → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (hi : i ≤ u) (hu : u ≤ vectorDyadicIndex j+3)
    (H : VectorDisorderBrownianSample n → ℝ)
    (hH : Measurable[vectorBrownianFiltration n
      ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i).toNNReal] H)
    (hHb : ∀ ω, ‖H ω‖ ≤ 1) (y : ℝ) (hy : ‖y‖ ≤ 1) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let P := vectorFiniteDisorderTilt s β t a
    let X := fun z => nodeObservable s β t ht.le f z
    let W := fun z => nodeObservable s β t ht.le d z
    let r := (s.q i).toNNReal
    let v := (s.q u).toNNReal
    let h := (v:ℝ)-r
    |(∫ ω, H ω*(W u ω*(2*X u ω*y-X u ω^2)-W i ω*(2*X i ω*y-X i ω^2)) ∂P) -
      h*(∫ ω, H ω*nodeScoreSource s β t ht.le f d u u y ω ∂P)| ≤
      (nodeSquareStepError n β t+nodeSourceMotionBound n β t)*h*Real.sqrt h := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let X := fun z => nodeObservable s β t ht.le f z
  let W := fun z => nodeObservable s β t ht.le d z
  let h := ((s.q u).toNNReal:ℝ)-(s.q i).toNNReal
  let T := ∫ ω, H ω*(W u ω*(2*X u ω*y-X u ω^2)-W i ω*(2*X i ω*y-X i ω^2)) ∂P
  let L := ∫ ω, H ω*nodeScoreSource s β t ht.le f d i u y ω ∂P
  let R := ∫ ω, H ω*nodeScoreSource s β t ht.le f d u u y ω ∂P
  have h0 : 0 ≤ h := sub_nonneg.mpr (show ((s.q i).toNNReal:ℝ) ≤ (s.q u).toNNReal from
    Real.toNNReal_mono (s.q_mono' u hu i hi))
  have hm : Measurable H := hH.mono ((vectorBrownianFiltration n).le _) le_rfl
  have hI (z : ℕ) : Integrable (fun ω => H ω*nodeScoreSource s β t ht.le f d z u y ω) P :=
    integrable_weighted_nodeScoreSource s β t a ht.le f d hf hd z u y hy H hm hHb
  have hShift : |L-R| ≤ nodeSourceMotionBound n β t*Real.sqrt h := by
    unfold L R
    rw [← integral_sub (hI i) (hI u)]
    simpa only [mul_sub] using dyadic_nodeScoreSource_shift μ j β t a hβ ht f d hf hd i u hi hu H hHb y hy
  have hLeft : |T-h*L| ≤ nodeSquareStepError n β t*h*Real.sqrt h :=
    dyadic_markedSquare_approx μ j β t a hβ ht f d hf hd i u hi hu H hH hHb y hy
  change |T-h*R| ≤ _
  rw [show T-h*R = (T-h*L)+h*(L-R) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg h0]
  exact (add_le_add hLeft (mul_le_mul_of_nonneg_left hShift h0)).trans_eq (by ring)

end
end SKSharp.Energy
