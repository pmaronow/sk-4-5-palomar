module
public import SKUpper.Marked.SubdivisionObserved
public import SKUpper.MarkedAdapters.RowLawsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper
namespace SKUpper.Marked

private theorem field_meas {m : ℕ} (R : CascadeRow m) (a b : Level) (x : Fin m → ℝ) :
    Measurable (fun w => edgeField R a x w b) :=
  (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)

def edgeTailKernel {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) : Kernel (VectorBrownianSample m) (VectorBrownianSample m) where
  toFun := fun w => freshEdge R g b c (edgeField R a x w b)
  measurable' := by
    apply (measurable_freshEdge R (fun i => (hr.2.2.2 i).2.1.measurable)).comp
      (f := fun w => (g,b,c,edgeField R a x w b))
    exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (field_meas R a b x)))

theorem edgeProb {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (h : a ≤ b) : IsProbabilityMeasure (freshEdge R g a b x) :=
  (normalizedRowLawsV3.1 m R hr).2.2.2.2.1 g a b x h

theorem edgeTailKernel_markov {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (h : b ≤ c) : IsMarkovKernel (edgeTailKernel R hr g a b c x) :=
  ⟨fun w => edgeProb R hr g b c (edgeField R a x w b) h⟩

theorem nativeEdge_pair {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (ab : a ≤ b) (bc : b ≤ c) :
    (freshEdge R g a c x).map (fun w => (edgeField R a x w b, edgeField R a x w c)) =
      ((freshEdge R g a b x) ⊗ₘ edgeTailKernel R hr g a b c x).map (fun w =>
        (edgeField R a x w.1 b,edgeField R b (edgeField R a x w.1 b) w.2 c)) := by
  letI := edgeTailKernel_markov R hr g a b c x bc
  let ob := observedSegment R a c x
  let sp := Subdivision.splitObservedSegment R a b c x
  let read := fun p : Level → Fin m → ℝ => (p b,p c)
  have hread : Measurable read := (measurable_pi_apply b).prodMk (measurable_pi_apply c)
  have hw : Measurable ob := Measurable.of_eval fun r => field_meas R _ _ _
  have hs : Measurable sp := Subdivision.measurable_splitObservedSegment R a b c x
  have he := congrArg (Measure.map read) (Subdivision.rowPathComposition_full_compProd rowPathCompositionV3
    R hr g a b c x ab bc (edgeTailKernel R hr g a b c x) (fun _ => rfl))
  rw [Measure.map_map hread hw,Measure.map_map hread hs] at he
  have h1 (w : VectorBrownianSample m) : (read ∘ ob) w = (edgeField R a x w b,edgeField R a x w c) := by
    simp [read,ob,observedSegment,min_eq_right bc,max_eq_right ab,max_eq_right (ab.trans bc)]
  have h2 (w : VectorBrownianSample m × VectorBrownianSample m) : (read ∘ sp) w =
      (edgeField R a x w.1 b,edgeField R b (edgeField R a x w.1 b) w.2 c) := by
    refine Prod.ext ?_ (Subdivision.splitObservedSegment_final R ab bc x w)
    simp [read,sp,Subdivision.splitObservedSegment,observedSegment,max_eq_right ab]
  rwa [funext h1,funext h2] at he

theorem nativeEdge_prefix {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (ab : a ≤ b) (bc : b ≤ c) :
    (freshEdge R g a c x).map (fun w => edgeField R a x w b) =
      (freshEdge R g a b x).map (fun w => edgeField R a x w b) := by
  letI := edgeTailKernel_markov R hr g a b c x bc
  letI := edgeProb R hr g a b x ab
  have h1 := field_meas R a b x
  have h2 := field_meas R a c x
  have h3 : Measurable (fun w : VectorBrownianSample m × VectorBrownianSample m =>
      edgeField R b (edgeField R a x w.1 b) w.2 c) :=
    (measurable_edgeField_fixed R b c).comp ((h1.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable (fun w : VectorBrownianSample m × VectorBrownianSample m =>
      (edgeField R a x w.1 b,edgeField R b (edgeField R a x w.1 b) w.2 c)) :=
    (h1.comp measurable_fst).prodMk h3
  have he := congrArg (Measure.map Prod.fst) (nativeEdge_pair R hr g a b c x ab bc)
  rw [Measure.map_map measurable_fst (h1.prodMk h2),Measure.map_map measurable_fst hG] at he
  let μ := freshEdge R g a b x
  let K := edgeTailKernel R hr g a b c x
  calc
    _ = (μ ⊗ₘ K).map ((fun w => edgeField R a x w b) ∘ Prod.fst) := he
    _ = _ := by rw [← Measure.map_map h1 measurable_fst,show (μ ⊗ₘ K).map Prod.fst = μ from Measure.fst_compProd _ _]

theorem nativeEdge_tower {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (ab : a ≤ b) (bc : b ≤ c)
    (φ ψ : (Fin m → ℝ) → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (bp : ∀ y, |φ y| ≤ 1) (bs : ∀ y, |ψ y| ≤ 1) :
    (∫ w, φ (edgeField R a x w b) * ψ (edgeField R a x w c) ∂freshEdge R g a c x) =
      ∫ w, φ (edgeField R a x w b) *
        ∫ v, ψ (edgeField R b (edgeField R a x w b) v c) ∂freshEdge R g b c (edgeField R a x w b)
        ∂freshEdge R g a b x := by
  letI := edgeTailKernel_markov R hr g a b c x bc
  letI := edgeProb R hr g a b x ab
  let μ := freshEdge R g a b x
  let K := edgeTailKernel R hr g a b c x
  let F := fun w : VectorBrownianSample m => (edgeField R a x w b,edgeField R a x w c)
  let G := fun w : VectorBrownianSample m × VectorBrownianSample m =>
    (edgeField R a x w.1 b,edgeField R b (edgeField R a x w.1 b) w.2 c)
  let Z := fun p : (Fin m → ℝ) × (Fin m → ℝ) => φ p.1 * ψ p.2
  have he := nativeEdge_pair R hr g a b c x ab bc
  have h := field_meas R a b x
  have hF : Measurable F := h.prodMk (field_meas R a c x)
  have hG : Measurable G := (h.comp measurable_fst).prodMk
    ((measurable_edgeField_fixed R b c).comp ((h.comp measurable_fst).prodMk measurable_snd))
  have hZ : Measurable Z := (hφ.comp measurable_fst).mul (hψ.comp measurable_snd)
  have hI : Integrable (fun w => Z (G w)) (μ ⊗ₘ K) :=
    Integrable.of_bound (hZ.comp hG).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        change ‖φ (G w).1 * ψ (G w).2‖ ≤ 1
        rw [Real.norm_eq_abs,abs_mul]
        simpa using mul_le_mul (bp _) (bs _) (abs_nonneg _) zero_le_one)
  calc
    _ = ∫ w, Z w ∂(freshEdge R g a c x).map F := (integral_map hF.aemeasurable hZ.aestronglyMeasurable).symm
    _ = ∫ w, Z w ∂(μ ⊗ₘ K).map G := congrArg (fun M => ∫ w, Z w ∂M) he
    _ = ∫ w, Z (G w) ∂(μ ⊗ₘ K) := integral_map hG.aemeasurable hZ.aestronglyMeasurable
    _ = _ := by
      rw [Measure.integral_compProd hI]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro w
      exact integral_const_mul (μ:=freshEdge R g b c (edgeField R a x w b)) (φ (edgeField R a x w b))
        (fun v => ψ (edgeField R b (edgeField R a x w b) v c))

end SKUpper.Marked
