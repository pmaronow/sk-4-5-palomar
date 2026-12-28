module
public import HeatGridLayout
public import HeatGridEvaluation
public import QuantitativeFollowup.AnisotropicObservationSemigroup

@[expose] public section

open Set MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace CompactShape

variable {X : Type} {n : ℕ}

mutual

  def tensor {S : Type} (f : X → S → ℝ) : (t : CompactShape X) → Outcome S t → ℝ
    | .leaf A, σ => (A.map (fun x => f x σ)).prod
    | .fork ts, σ => forestTensor f ts σ
  def forestTensor {S : Type} (f : X → S → ℝ) :
      (ts : CompactForestShape X) → ForestOutcome S ts → ℝ
    | .nil, _ => 1
    | .cons t ts, σ => tensor f t σ.1 * forestTensor f ts σ.2
end

theorem kernel_lower (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) {p r : ClockLevel} (hpr : p ≤ r)
    (t : CompactShape X) (q : clocks t) (hr : clockOrdered r t q) :
    kernel D μ p t q = (kernel D μ r t q) ∘ₖ anisotropicObservationTransition D μ p r := by
  cases t with
  | leaf =>
    simp only [kernel,Kernel.comp_assoc,anisotropicObservationTransition_semigroup D μ p r 1 hpr r.property.2]
  | fork ts =>
    have h : r ≤ q.1 := hr.1
    simp only [kernel,Kernel.comp_assoc,anisotropicObservationTransition_semigroup D μ p r q.1 hpr h]

theorem tensor_kernel_lower (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) {p r : ClockLevel} (hpr : p ≤ r)
    (f : X → Configuration n → ℝ) (t : CompactShape X) (q : clocks t) (hr : clockOrdered r t q)
    (z : AnisotropicObservationState n) :
    (∫ σ, tensor f t σ ∂kernel D μ p t q z) =
      ∫ y, (∫ σ, tensor f t σ ∂kernel D μ r t q y) ∂anisotropicObservationTransition D μ p r z := by
  let _ := outcomeSingleton (S := Configuration n) t
  let _ := kernel_markov D μ r t q
  rw [kernel_lower D μ hpr t q hr,Kernel.integral_comp Integrable.of_finite]

end CompactShape

namespace GridTree

open CompactShape

variable {X I : Type} {n : ℕ} [Fintype I]

structure NativeComparison (d : Cascade (Configuration n) I X) (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (q : ℕ → ClockLevel) (N : ℕ) where
  state : AnisotropicObservationState n → FiniteStateField (Configuration n)
  state_measurable : Measurable state
  top : q 0 = 1
  antitone : Antitone q
  terminal : CompactShape.terminal D = (finiteStateGibbsKernel d.energy).comap state state_measurable
  step : ∀ j, j < N →
    (anisotropicObservationTransition D μ (q (j+1)) (q j)).map state =
      (d.step j).comap state state_measurable

variable {d : Cascade (Configuration n) I X} {D : AnisotropicSpinModel n}
variable {μ : Paper.ParisiMeasure} {q : ℕ → ClockLevel} {N : ℕ}
variable (C : NativeComparison d D μ q N)

def nativeMoment {h : ℕ} (t : GridTree X h) (p : ClockLevel) (z : AnisotropicObservationState n) : ℝ :=
  ∫ σ, tensor d.observation (shape t) σ ∂CompactShape.kernel D μ p (shape t) (clockTuple q t) z

def nativeForestMoment {h : ℕ} (ts : GridForest X h) (p : ClockLevel) (z : AnisotropicObservationState n) : ℝ :=
  ∫ σ, forestTensor d.observation (forestShape ts) σ ∂CompactShape.forestKernel D μ p (forestShape ts) (forestClockTuple q ts) z

include C in
theorem compare_step {j : ℕ} (hj : j < N) (u : Signed.Tree X j) (z : AnisotropicObservationState n) :
    (∫ y, d.normalized j u (C.state y) ∂anisotropicObservationTransition D μ (q (j+1)) (q j) z) =
      ∫ H, d.normalized j u H ∂d.step j (C.state z) := by
  rw [← integral_map C.state_measurable.aemeasurable (d.normalized_continuous j u).measurable.aestronglyMeasurable,
    ← Kernel.map_apply _ C.state_measurable,C.step j hj,Kernel.comap_apply]

theorem compare_earlier {j : ℕ} (hj : j < N) (t : GridTree X j)
    (hbase : ∀ z, nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q j) z = d.normalized j (expand t) (C.state z))
    (z : AnisotropicObservationState n) :
    nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q (j+1)) z =
      ∫ H, d.normalized j (expand t) H ∂d.step j (C.state z) := by
  have hq := C.antitone (Nat.le_succ j)
  have h := tensor_kernel_lower D μ hq d.observation _ _ (ordered_clockTuple C.antitone t _ le_rfl) z
  change nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q (j+1)) z =
    ∫ y, nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q j) y ∂anisotropicObservationTransition D μ (q (j+1)) (q j) z at h
  rw [h]
  simp_rw [hbase]
  exact compare_step C hj (expand t) z

theorem moment_delay {h : ℕ} (t : GridTree X h)
    (hbase : ∀ z, nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q h) z = d.normalized h (expand t) (C.state z))
    (k : ℕ) (hk : h+k ≤ N) (z : AnisotropicObservationState n) :
    nativeMoment (d := d) (D := D) (μ := μ) (q := q) (.delay t k) (q (h+k)) z =
      d.normalized (h+k) (expand (.delay t k)) (C.state z) := by
  induction k generalizing z with
  | zero => exact hbase z
  | succ k ih =>
    have hk' : h+k < N := by omega
    have hr := compare_earlier C hk' (.delay t k) (ih (by omega)) z
    change nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q (h+k+1)) z = _ at hr
    change nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q (h+k+1)) z =
      d.normalized (h+k+1) (expand (.delay t k) ::ₘ 0) (C.state z)
    rw [d.normalized_pad_one]
    exact hr

set_option maxHeartbeats 1100000 in
mutual

  theorem nativeMoment_eq : {h : ℕ} → (t : GridTree X h) → h ≤ N → (z : AnisotropicObservationState n) →
      nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q h) z = d.normalized h (expand t) (C.state z)
    | _, .leaf A, _, z => by
      unfold nativeMoment
      rw [d.normalized_leaf]
      change (∫ σ, (A.map (fun x => d.observation x σ)).prod ∂
          (CompactShape.terminal D ∘ₖ anisotropicObservationTransition D μ (q 0) 1) z) = _
      rw [C.top,anisotropicObservationTransition_same_time,Kernel.comp_id,C.terminal,Kernel.comap_apply]
      rfl
    | _, @GridTree.fork _ j ts, hj, z => by
      have h := nativeForestMoment_eq ts (show j < N from by omega) z
      unfold nativeMoment
      change (∫ σ, forestTensor d.observation (forestShape ts) σ ∂
          (CompactShape.forestKernel D μ (q (j+1)) (forestShape ts) (forestClockTuple q ts) ∘ₖ
            anisotropicObservationTransition D μ (q (j+1)) (q (j+1))) z) = _
      rw [anisotropicObservationTransition_same_time,Kernel.comp_id,d.normalized_succ]
      exact h
    | _, @GridTree.delay _ j t k, hj, z => moment_delay C t (nativeMoment_eq t (by omega)) k hj z

  theorem nativeForestMoment_eq : {j : ℕ} → (ts : GridForest X j) → j < N → (z : AnisotropicObservationState n) →
      nativeForestMoment (d := d) (D := D) (μ := μ) (q := q) ts (q (j+1)) z =
        ((expandForest ts : Multiset _).map (fun A => ∫ H, d.normalized j A H ∂d.step j (C.state z))).prod
    | _, .nil, _, _ => by
      change (∫ _ : Unit, (1:ℝ) ∂Measure.dirac ()) = 1
      rw [integral_dirac]
    | _, @GridForest.cons _ j t ts, hj, z => by
      have h₁ := compare_earlier C hj t (nativeMoment_eq t hj.le) z
      have h₂ := nativeForestMoment_eq ts hj z
      let _ := CompactShape.kernel_markov D μ (q (j+1)) (shape t) (clockTuple q t)
      let _ := CompactShape.forestKernel_markov D μ (q (j+1)) (forestShape ts) (forestClockTuple q ts)
      change (∫ σ, tensor d.observation (shape t) σ.1 * forestTensor d.observation (forestShape ts) σ.2 ∂
          (CompactShape.kernel D μ (q (j+1)) (shape t) (clockTuple q t) ×ₖ
            CompactShape.forestKernel D μ (q (j+1)) (forestShape ts) (forestClockTuple q ts)) z) = _
      rw [Kernel.prod_apply,integral_prod_mul]
      change nativeMoment (d := d) (D := D) (μ := μ) (q := q) t (q (j+1)) z *
        nativeForestMoment (d := d) (D := D) (μ := μ) (q := q) ts (q (j+1)) z = _
      rw [h₁,h₂]
      rfl
end

end GridTree
end
end SKSharp.Heat
