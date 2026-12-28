module
public import WeakClock
public import KSitesLinearFlatten

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

noncomputable section

namespace SKSharp.Scalar

open SKSharp.Heat CompactShape

variable {X : Type}

theorem continuous_scalarSelected_shape (β : ℝ) (keep : X → Bool) (S : CompactShape X) :
    Continuous (fun p : Paper.ParisiMeasure×clocks S => scalarSelected β p.1 keep (CompactShape.realize S p.2)) := by
  let R := selectShapeMarks keep S
  have h : Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      ((p.1,0,0),selectClockMarks keep S p.2) : _ → ScalarTreeParameters×clocks R) :=
    (continuous_fst.prodMk continuous_const).prodMk ((continuous_selectClockMarks keep S).comp continuous_snd)
  simpa only [R,Function.comp_def,scalarSelected,maskedScalarTree,realize_selectClockMarks] using
    (continuous_scalarTreeValue_of_shape β R).comp h

theorem continuous_scalarCovariance_shape (β : ℝ) (k₁ k₂ : X → Bool) (S : CompactShape X) :
    Continuous (fun p : Paper.ParisiMeasure×clocks S => scalarCovariance β p.1 k₁ k₂ (CompactShape.realize S p.2)) :=
  (continuous_scalarSelected_shape β (fun z => k₁ z || k₂ z) S).sub
    ((continuous_scalarSelected_shape β k₁ S).mul (continuous_scalarSelected_shape β k₂ S))

theorem continuous_scalarThreeConnected_shape (β : ℝ) (k₁ k₂ k₃ : X → Bool) (S : CompactShape X) :
    Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      scalarThreeConnected β p.1 k₁ k₂ k₃ (CompactShape.realize S p.2)) := by
  let c := fun k => continuous_scalarSelected_shape β k S
  exact ((((c (fun z => (k₁ z || k₂ z) || k₃ z)).sub
    ((c k₁).mul (c (fun z => k₂ z || k₃ z)))).sub
    ((c k₂).mul (c (fun z => k₁ z || k₃ z)))).sub
    ((c (fun z => k₁ z || k₂ z)).mul (c k₃))).add
    (continuous_const.mul (((c k₁).mul (c k₂)).mul (c k₃)))

theorem scalarCovariance_bound (β : ℝ) (μ : Paper.ParisiMeasure) (k₁ k₂ : X → Bool)
    (T : CompactTree X) : ‖scalarCovariance β μ k₁ k₂ T‖≤2 := by
  let m := scalarSelected (X := X) β μ
  have hb (g : X → Bool) : ‖m g T‖≤1 := scalarSelected_bound β μ g T
  have hm : ‖m k₁ T*m k₂ T‖≤1 := by
    rw [norm_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) zero_le_one
  exact (norm_sub_le _ _).trans ((add_le_add (hb _) hm).trans_eq (by norm_num))

theorem scalarThreeConnected_bound (β : ℝ) (μ : Paper.ParisiMeasure) (k₁ k₂ k₃ : X → Bool)
    (T : CompactTree X) : ‖scalarThreeConnected β μ k₁ k₂ k₃ T‖≤6 := by
  let m : (X → Bool) → ℝ := fun g => scalarSelected β μ g T
  have hb (g : X → Bool) : ‖m g‖≤1 := scalarSelected_bound β μ g T
  have hm (a b : ℝ) (ha : ‖a‖≤1) (hb : ‖b‖≤1) : ‖a*b‖≤1 := by
    rw [norm_mul,←one_mul (1:ℝ)]
    exact mul_le_mul ha hb (norm_nonneg _) zero_le_one
  have hlast : ‖(2:ℝ)*(m k₁*m k₂*m k₃)‖≤2 := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      2*‖m k₁*m k₂*m k₃‖ ≤ 2*1 := mul_le_mul_of_nonneg_left (hm _ _ (hm _ _ (hb _) (hb _)) (hb _)) (by norm_num)
      _ = 2 := by ring
  unfold scalarThreeConnected
  change ‖m (fun z => (k₁ z || k₂ z) || k₃ z)-m k₁*m (fun z => k₂ z || k₃ z)-
    m k₂*m (fun z => k₁ z || k₃ z)-m (fun z => k₁ z || k₂ z)*m k₃+
      2*(m k₁*m k₂*m k₃)‖≤6
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hb _) (hm _ _ (hb _) (hb _))))
        (hm _ _ (hb _) (hb _))))
      (hm _ _ (hb _) (hb _)))) hlast) |>.trans_eq (by norm_num)

end SKSharp.Scalar

namespace SKSharp.Heat.Sites

open CompactShape MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O]

def scalarLinearTest (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (U : CompactTree (Name O)) : ℝ :=
  scalarClockResponse D clock ht G i U *
    scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U

def scalarLinearDerivativeTest (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (μ : Paper.ParisiMeasure)
    (U : CompactTree (Name O)) : ℝ :=
  scalarClockResponse D clock ht G i U *
    scalarThreeConnected (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
      (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true)) U

omit [Fintype O] in
theorem continuous_scalarLinearTest_shape (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (S : CompactShape (Name O)) :
    Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      scalarLinearTest D clock ht G a b i p.1 (CompactShape.realize S p.2)) :=
  ((scalarClockResponse_continuous_shape D clock ht G i S).comp continuous_snd).mul
    (continuous_scalarCovariance_shape _ _ _ _)

omit [Fintype O] in
theorem continuous_scalarLinearDerivativeTest_shape (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (S : CompactShape (Name O)) :
    Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      scalarLinearDerivativeTest D clock ht G a b i j p.1 (CompactShape.realize S p.2)) :=
  ((scalarClockResponse_continuous_shape D clock ht G i S).comp continuous_snd).mul
    (continuous_scalarThreeConnected_shape _ _ _ _ _)

theorem scalarClockResponse_uniform (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    ∃ C≥0, ∀ U, ‖scalarClockResponse D clock ht G i U‖≤C := by
  obtain ⟨C,hC,hB⟩ := (clipped_admissible D ht G i).bdd
  refine ⟨C,hC,fun T => ?_⟩
  unfold scalarClockResponse
  split_ifs with h
  · exact hB _
  · simpa only [norm_zero] using hC

theorem scalarLinearTest_uniform (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) :
    ∃ C≥0, ∀ μ U, ‖scalarLinearTest D clock ht G a b i μ U‖≤C := by
  obtain ⟨C,hC,hB⟩ := scalarClockResponse_uniform D clock ht G i
  refine ⟨C*2,by positivity,fun μ U => ?_⟩
  rw [scalarLinearTest,norm_mul]
  exact mul_le_mul (hB _) (scalarCovariance_bound _ _ _ _ _) (norm_nonneg _) hC

theorem scalarLinearDerivativeTest_uniform (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) :
    ∃ C≥0, ∀ μ U, ‖scalarLinearDerivativeTest D clock ht G a b i j μ U‖≤C := by
  obtain ⟨C,hC,hB⟩ := scalarClockResponse_uniform D clock ht G i
  refine ⟨C*6,by positivity,fun μ U => ?_⟩
  rw [scalarLinearDerivativeTest,norm_mul]
  exact mul_le_mul (hB _) (scalarThreeConnected_bound _ _ _ _ _ _) (norm_nonneg _) hC

end SKSharp.Heat.Sites
