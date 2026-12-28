module
public import SKUpper.Marked.SubdivisionObserved
public import SKUpper.Marked.SubdivisionSchedule
public import SKUpper.Marked.GenealogyObservations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace SKUpper.Subdivision

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def observePaths {m d : ℕ} {I : Type} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (label : I → SpinAddress T) (x : Fin m → ℝ)
    (z : Records (VectorBrownianSample m) (Configuration m) T) (i : I) :
    Configuration m × (Level → Fin m → ℝ) :=
  (spinAt (label i) z, fieldAlong R q T (label i) x z)

theorem measurable_observePaths {m d : ℕ} {I : Type} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (label : I → SpinAddress T) :
    Measurable (fun z : (Fin m → ℝ) × Records (VectorBrownianSample m) (Configuration m) T =>
      observePaths R q T label z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_observationLeafSpin T (label i)).comp measurable_snd).prodMk
    (Measurable.of_eval fun r => measurable_fieldAlong R q T (label i) r)

theorem treeContinuation_congr_levels {m d : ℕ} (R : CascadeRow m) (g : Couplings m)
    (p q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (h : ∀ j ≤ d, p j = q j) (x : Fin m → ℝ) :
    treeContinuation R g p T x = treeContinuation R g q T x := by
  induction T generalizing x with
  | leaf => rfl
  | fork U V ihU ihV =>
    simp only [treeContinuation, ihU h x, ihV h x]
  | @advance d U ih =>
    rw [treeContinuation, treeContinuation, h (d + 1) le_rfl, h d (Nat.le_succ _)]
    congr 1
    funext w
    rw [ih (fun j hj => h j (hj.trans (Nat.le_succ _)))]

private theorem fieldAlong_congr_levels {m d : ℕ} (R : CascadeRow m) (p q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (h : ∀ j ≤ d, p j = q j) (label : SpinAddress T)
    (x : Fin m → ℝ) (w : Records (VectorBrownianSample m) (Configuration m) T) (r : Level) :
    fieldAlong R p T label x w r = fieldAlong R q T label x w r := by
  induction T generalizing x with
  | leaf => rfl
  | fork U V ihU ihV =>
    cases label with
    | inl label => exact ihU h label x w.1
    | inr label => exact ihV h label x w.2
  | @advance d U ih =>
    rw [fieldAlong, fieldAlong, h (d + 1) le_rfl, h d (Nat.le_succ _)]
    by_cases hr : r ≤ q d
    · simp only [ite_eq_left hr]
    · simp only [ite_eq_right hr]
      exact ih (fun j hj => h j (hj.trans (Nat.le_succ _))) label _ w.2

theorem observePaths_congr_levels {m d : ℕ} {I : Type} (R : CascadeRow m) (p q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (h : ∀ j ≤ d, p j = q j)
    (label : I → SpinAddress T) (x : Fin m → ℝ)
    (w : Records (VectorBrownianSample m) (Configuration m) T) :
    observePaths R p T label x w = observePaths R q T label x w := by
  funext i
  unfold observePaths
  refine Prod.ext rfl ?_
  funext r
  exact fieldAlong_congr_levels R p q T h (label i) x w r

private theorem edgeProbability {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (hab : a ≤ b) :
    IsProbabilityMeasure (freshEdge R g a b x) :=
  freshEdge_normalization_closed
    (freshEdgeNormalization_of_retainedPotentials Marked.retainedDyadicPotentialLocalUniform
      Marked.rowPotentialJointContinuity) hR g a b x hab

theorem rowScheduleKernel_markov_admissible {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (d : ℕ) :
    IsMarkovKernel (rowScheduleKernel R q d) := by
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  exact rowScheduleKernel_markov R q hc (Marked.measurable_rowPotential R hc)
    (edgeProbability R hR) hq d

theorem rowScheduleKernel_apply_admissible {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (d : ℕ) (z : RowEntrance m) :
    rowScheduleKernel R q d z = freshEdge R z.1 (q (d + 1)) (q d) z.2 := by
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  exact rowScheduleKernel_apply R q hc (Marked.measurable_rowPotential R hc) d z

theorem rowRecordKernel_markov_admissible {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) :
    IsMarkovKernel (rowRecordKernel R q (rowScheduleKernel R q) T) :=
  rowRecordKernel_markov R q _ (rowScheduleKernel_markov_admissible R hR q hq) T

theorem rowRecordKernel_apply_admissible {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (z : RowEntrance m) :
    rowRecordKernel R q (rowScheduleKernel R q) T z = treeContinuation R z.1 q T z.2 :=
  rowRecordKernel_eq_treeContinuation R q _ (rowScheduleKernel_markov_admissible R hR q hq)
    (rowScheduleKernel_apply_admissible R hR q) T z

theorem treeContinuation_advance_compProd {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (g : Couplings m) (x : Fin m → ℝ)
    (henter : Measurable (fun w : VectorBrownianSample m =>
      (g, edgeField R (q (d + 1)) x w (q d)))) :
    treeContinuation R g q (.advance T) x =
      (freshEdge R g (q (d + 1)) (q d) x) ⊗ₘ
        (rowRecordKernel R q (rowScheduleKernel R q) T).comap
          (fun w => (g, edgeField R (q (d + 1)) x w (q d))) henter := by
  have : IsProbabilityMeasure (freshEdge R g (q (d + 1)) (q d) x) :=
    edgeProbability R hR g _ _ x (hq (Nat.le_succ d))
  have := rowRecordKernel_markov_admissible R hR q hq T
  rw [treeContinuation, measure_compProd_eq_bind_record]
  congr 1
  funext w
  rw [Kernel.comap_apply, rowRecordKernel_apply_admissible R hR q hq]

end SKUpper.Subdivision
