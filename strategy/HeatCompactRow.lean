module
public import HeatCompactEndpoints
public import HeatEndpointCumulants
public import HeatGridRetained
public import HeatFiniteRemainder

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Topology BigOperators Classical

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule SpinGlass.Targets

structure CompactRow (n : ℕ) where
  n_pos : 0 < n
  beta : ℝ
  beta_pos : 0 < beta
  time : ℝ
  time_range : time ∈ Ioo (0:ℝ) 1
  floor : ℝ
  floor_range : floor ∈ Ioc (0:ℝ) 1
  clock : ℝ → ℝ
  clock_mono : Monotone clock
  clock_continuous : Continuous clock
  clock_zero : clock 0 = 0
  clock_one : clock 1 = 1

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n)

abbrev fieldRate : ℝ := (1-Q.time)*Q.beta^2

abbrev alpha : ℝ := (n:ℝ)*(Q.time*(Q.beta^2/(n+1:ℝ)))

abbrev scalarRate : ℝ := Q.fieldRate+Q.alpha

theorem fieldRate_pos : 0 < Q.fieldRate := mul_pos (sub_pos.mpr Q.time_range.2) (sq_pos_of_pos Q.beta_pos)

theorem alpha_pos : 0 < Q.alpha :=
  mul_pos (by exact_mod_cast Q.n_pos) (mul_pos Q.time_range.1 (div_pos (sq_pos_of_pos Q.beta_pos) (by positivity)))

theorem scalarRate_pos : 0 < Q.scalarRate := add_pos Q.fieldRate_pos Q.alpha_pos

def center (q : ℝ) : ℝ := (Q.scalarRate*Q.clock q-Q.fieldRate*q)/Q.alpha

theorem center_continuous : Continuous Q.center :=
  ((Q.clock_continuous.const_mul _).sub (continuous_id.const_mul _)).div_const _

def levelClock (q : ClockLevel) : ClockLevel :=
  ⟨Q.clock q,⟨Q.clock_zero ▸ Q.clock_mono q.property.1,Q.clock_one ▸ Q.clock_mono q.property.2⟩⟩

theorem levelClock_mono : Monotone Q.levelClock := fun _ _ h => Q.clock_mono h

theorem levelClock_zero : Q.levelClock 0 = 0 := Subtype.ext Q.clock_zero

theorem levelClock_continuous : Continuous Q.levelClock :=
  (Q.clock_continuous.comp continuous_subtype_val).subtype_mk _

abbrev physicalModel : AnisotropicSpinModel (n+1) :=
  standardSKAnisotropicModel (n+1) Q.beta Q.time Q.beta_pos.ne' Q.time_range.2

def scalarModel : AnisotropicSpinModel 1 where
  variance _ := Q.scalarRate
  variance_pos _ := Q.scalarRate_pos
  coupling _ := 0

abbrev schedule (G : GridLaw) : SKRow.Schedule n G.steps :=
  G.rowSchedule n Q.beta Q.time Q.beta_pos.le ⟨Q.time_range.1.le,Q.time_range.2.le⟩
    Q.clock Q.clock_mono Q.clock_zero Q.clock_one

variable {O : Type}

theorem abs_compactPair (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration n) :
    |compactRestPair Q.alpha Q.center i T z| ≤ Q.scalarRate := by
  unfold compactRestPair
  split_ifs
  · simpa using Q.scalarRate_pos.le
  · let q := T.sharedLevel (mark i false) (mark i true)
    let r := overlap n (z (mark i false)) (z (mark i true))
    have hr : -1 ≤ r ∧ r ≤ 1 := abs_le.mp (abs_overlap_le_one Q.n_pos _ _)
    have hq₁ : 0 ≤ Q.fieldRate*(q:ℝ) := mul_nonneg Q.fieldRate_pos.le q.property.1
    have hq₂ : Q.fieldRate*(q:ℝ) ≤ Q.fieldRate := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left q.property.2 Q.fieldRate_pos.le)
    have hφ₁ : 0 ≤ Q.scalarRate * Q.clock q := mul_nonneg Q.scalarRate_pos.le (Q.levelClock q).property.1
    have hφ₂ : Q.scalarRate * Q.clock q ≤ Q.scalarRate := by
      have hp : Q.clock (q:ℝ) ≤ 1 := (Q.levelClock q).property.2
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hp Q.scalarRate_pos.le)
    have hr₁ : -Q.alpha ≤ Q.alpha*r := by
      simpa only [mul_neg,mul_one] using (mul_le_mul_of_nonneg_left hr.1 Q.alpha_pos.le)
    have hr₂ : Q.alpha*r ≤ Q.alpha := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hr.2 Q.alpha_pos.le)
    change |Q.alpha/2*(r-Q.center q)| ≤ Q.scalarRate
    have he : Q.alpha/2*(r-Q.center q) =
      (Q.alpha*r+Q.fieldRate*(q:ℝ)-Q.scalarRate*Q.clock q)/2 := by
      have hCenter : Q.alpha * Q.center q = Q.scalarRate*Q.clock q - Q.fieldRate*q := by
        unfold center
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ Q.alpha_pos.ne'
      calc
        _ = (Q.alpha*r-Q.alpha*Q.center q)/2 := by ring
        _ = _ := by rw [hCenter]; ring
    rw [he,abs_le]
    constructor <;> linarith [Q.fieldRate_pos.le,Q.alpha_pos.le]

variable [Fintype O]

omit [Fintype O] in
theorem abs_fullObservable (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (b : Bool) (A U : Cavity.Labels) (t : CompactShape (Name O)) (q : clocks t) (z : Outcome (Configuration (n+1)) t) :
    |fullObservable Q.alpha Q.center F L b A U t q z| ≤ C*G*Q.scalarRate^A.card := by
  unfold fullObservable compactRestPart
  rw [abs_mul,abs_mul,Finset.abs_prod]
  have hP : (∏ i ∈ A, |compactRestPair Q.alpha Q.center i (realize t q)
    (fun x => SKRow.restConfiguration (readName t z x))|) ≤ Q.scalarRate^A.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => Q.abs_compactPair i _ _)
  calc
    _ ≤ (C*Q.scalarRate^A.card)*G := by
      refine mul_le_mul ?_ (abs_lastPart L b U _ hG hL) (abs_nonneg _) (mul_nonneg hC (pow_nonneg Q.scalarRate_pos.le _))
      exact mul_le_mul (hF _) hP (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
    _ = _ := by ring

abbrev W (μ : Paper.ParisiMeasure) (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (b : Bool) (A U : Cavity.Labels) : CompactTree (Name O) → ℝ :=
  endpointValue Q.physicalModel μ Q.floor id (fullObservable Q.alpha Q.center F L b A U)

abbrev m (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels) : CompactTree (Name O) → ℝ :=
  endpointValue Q.scalarModel (μ.map Q.levelClock) Q.floor Q.levelClock (scalarObservable L b U)

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated] {profiles : K → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure}
variable (hμ : Tendsto profiles l (𝓝 μ))

def fullTests (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (b : Bool) (A U : Cavity.Labels) : TreeTests l (Name O) :=
  endpointTests Q.physicalModel Q.floor hμ monotone_id rfl continuous_id
    (fun _ => fullObservable Q.alpha Q.center F L b A U) (fullObservable Q.alpha Q.center F L b A U)
    (fun _ t σ => continuous_fullObservable Q.alpha Q.center_continuous F L b A U t σ)
    (fun _ => ⟨C*G*Q.scalarRate^A.card,by positivity [Q.scalarRate_pos,zero_le_one.trans hG],
      fun _ t _ q σ => by
        rw [Real.norm_eq_abs]
        exact Q.abs_fullObservable F L hC hG hF hL b A U t q σ⟩)
    (fun t _ _ hq σ => (continuous_fullObservable Q.alpha Q.center_continuous F L b A U t σ).continuousAt.tendsto.comp
      ((clockTendsto_iff t _ _).mp hq))

def scalarTests (L : (O → Bool) → ℝ) {G : ℝ} (hG : 1 ≤ G) (hL : ∀ w, |L w| ≤ G)
    (b : Bool) (U : Cavity.Labels) : TreeTests l (Name O) :=
  endpointTests Q.scalarModel Q.floor
    ((ProbabilityMeasure.continuous_map Q.levelClock_continuous).continuousAt.tendsto.comp hμ)
    Q.levelClock_mono Q.levelClock_zero Q.levelClock_continuous
    (fun _ => scalarObservable L b U) (scalarObservable L b U)
    (fun _ t σ => continuous_scalarObservable L b U t σ)
    (fun _ => ⟨G,zero_le_one.trans hG,fun _ t _ _ σ => by
      rw [Real.norm_eq_abs]
      exact abs_lastPart L b U (fun x => readName t σ x 0) hG hL⟩)
    (fun _ _ _ _ _ => tendsto_const_nhds)

omit [Fintype O] in
theorem abs_m (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ) {G : ℝ} (hG : 1 ≤ G)
    (hL : ∀ w, |L w| ≤ G) (b : Bool) (U : Cavity.Labels) (T : CompactTree (Name O)) :
    |Q.m μ L b U T| ≤ G := by
  unfold m endpointValue
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let μ' := spinLaw Q.scalarModel (μ.map Q.levelClock) Q.floor t (mapClocks Q.levelClock t (clip 0 t q))
  let _ : IsProbabilityMeasure μ' := spinLaw_probability _ _ _ _ _
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ') (f := fun z => scalarObservable L b U t q z)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact abs_lastPart L b U (fun x => readName t z x 0) hG hL)

def coefficientTests (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (A : Cavity.Labels) : TreeTests l (Name O) :=
  (TreeTests.scalarCumulant (Q.scalarTests hμ L hG hL) A (zero_le_one.trans hG)
    (fun k t U _ => Q.abs_m (profiles k) L hG hL true U t)
    (fun k t U _ => Q.abs_m (profiles k) (fun _ => 1) le_rfl (fun _ => by simp) false U t)).mul
      (Q.fullTests hμ F L hC hG hF hL false A ∅)

end CompactRow
end
end SKSharp.Heat
