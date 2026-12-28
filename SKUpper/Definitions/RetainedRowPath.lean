module
public import SKUpper.Definitions.Restarts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

abbrev RetainedRowPath (m : ℕ) := C(Level, Fin m → ℝ)

theorem continuous_observedSegment {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (observedSegment R a b x w) := by
  apply continuous_pi
  intro i
  obtain ⟨L, hClock⟩ := (hR.2.2.2 i).2.2
  have hClamp : Continuous (fun r : Level => max a (min b r)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hClock.continuous.comp hClamp).sub continuous_const)))

def observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : RetainedRowPath m :=
  ⟨observedSegment R a b x w, continuous_observedSegment R hR a b x w⟩

def gluedSegment {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) (r : Level) : Fin m → ℝ :=
  if r ≤ b then observedSegment R a b x u r
  else observedSegment R b c (edgeField R a x u b) v r

theorem continuous_gluedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) : Continuous (gluedSegment R a b c x u v) := by
  have h₁ := continuous_observedSegment R hR a b x u
  have h₂ := continuous_observedSegment R hR b c (edgeField R a x u b) v
  unfold gluedSegment
  refine h₁.if_le h₂ continuous_id continuous_const ?_
  intro r hr
  have hr' : r = b := hr
  subst r
  simp only [observedSegment, min_self, min_eq_right hbc, max_self, max_eq_right hab]
  funext i
  simp [edgeField]

def gluedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) : RetainedRowPath m :=
  ⟨gluedSegment R a b c x uv.1 uv.2,
    continuous_gluedSegment R hR a b c hab hbc x uv.1 uv.2⟩

theorem gluedRowPath_eqOn_left {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) :
    EqOn (gluedRowPath R hR a b c hab hbc x uv) (observedSegment R a b x uv.1) (Icc a b) := by
  intro r hr
  exact ite_eq_left hr.2

theorem gluedRowPath_eqOn_right {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) :
    EqOn (gluedRowPath R hR a b c hab hbc x uv)
      (observedSegment R b c (edgeField R a x uv.1 b) uv.2) (Icc b c) := by
  intro r hr
  change gluedSegment R a b c x uv.1 uv.2 r = _
  by_cases h : r ≤ b
  · have hEq : r = b := le_antisymm h hr.1
    subst r
    simp only [gluedSegment, ite_eq_left le_rfl, observedSegment, min_self, min_eq_right hbc,
      max_self, max_eq_right hab]
    funext i
    simp [edgeField]
  · exact ite_eq_right h

theorem measurable_retainedRowPathMarks {m k : ℕ} (mark : Fin k → Level) :
    Measurable (fun p : RetainedRowPath m => fun i => p (mark i)) :=
  Measurable.of_eval fun i => (continuous_eval_const (mark i)).measurable

private theorem measurable_edgeAt {m : ℕ} (R : CascadeRow m) (a r : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m => edgeField R a z.1 z.2 r) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) : Measurable (observedRowPath R hR a b x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact (measurable_edgeAt R a (max a (min b r))).comp (measurable_const.prodMk measurable_id)

theorem measurable_observedRowPath_param {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m =>
      observedRowPath R hR a b z.1 z.2) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact measurable_edgeAt R a (max a (min b r))

theorem measurable_gluedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ) :
    Measurable (gluedRowPath R hR a b c hab hbc x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  change Measurable (fun uv : VectorBrownianSample m × VectorBrownianSample m =>
    gluedSegment R a b c x uv.1 uv.2 r)
  by_cases hr : r ≤ b
  · simp only [gluedSegment, ite_eq_left hr, observedSegment]
    exact (measurable_edgeAt R a _).comp (measurable_const.prodMk measurable_fst)
  · simp only [gluedSegment, ite_eq_right hr, observedSegment]
    exact (measurable_edgeAt R b _).comp
      (((measurable_edgeAt R a b).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

end SKUpper
