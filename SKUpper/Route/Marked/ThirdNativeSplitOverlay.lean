module
public import SKUpper.Route.Marked.ThirdNativeMoveOverlay
public import SKUpper.Route.Marked.CubicSplitRankRelabel
public import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem bounded_integrable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (gm : Measurable g) (gn : ∀ w, 0 ≤ g w) {M : ℝ} (bound : ∀ w, g w ≤ M) :
    Integrable g μ := Integrable.of_bound gm.aestronglyMeasurable M
      (.of_forall fun x => by rw [Real.norm_of_nonneg (gn _)]; exact bound _)

theorem independent_integral_overlay (D : Trial) (F : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (gm : Measurable g) (gn : ∀ w, 0 ≤ g w) {M : ℝ} (bound : ∀ w, g w ≤ M)
    (bd : ∀ w ∈ Ioo 0 (1-D.s), |F w| ≤ g (w,0)) :
    |∫ w, F w ∂freeRanks D.s| ≤ ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let μ := overlayRanks D
  let ν := freeRanks D.s
  let _ := Marked.freeRanks_finite D
  have hi := bounded_integrable (μ.prod μ) gm gn bound
  rw [integral_prod _ hi]
  have sectionI (r : ℝ) : Integrable (fun s => g (r,s)) ν := bounded_integrable ν (gm.comp measurable_prodMk_left)
    (fun s => gn (r,s)) (fun s => bound (r,s))
  have h0 (r : ℝ) : g (r,0) ≤ ∫ s, g (r,s) ∂μ := by
    rw [show μ = overlayRanks D from rfl,integral_overlayRanks (sectionI r)]
    exact le_add_of_nonneg_right (integral_nonneg fun s => gn _)
  have hi0 (m : Measure ℝ) [IsFiniteMeasure m] : Integrable (fun r => g (r,0)) m := bounded_integrable m
    (gm.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))) (fun r => gn (r,0)) (fun r => bound (r,0))
  calc
    _ ≤ ∫ r, g (r,0) ∂ν := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hi0 ν) (by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
        exact (Real.norm_eq_abs _).le.trans (bd w hw))
    _ ≤ ∫ r, g (r,0) ∂μ := by
      rw [show μ = overlayRanks D from rfl,integral_overlayRanks (hi0 ν)]
      exact le_add_of_nonneg_left (gn _)
    _ ≤ _ := integral_mono (hi0 μ) hi.integral_prod_left h0

theorem splitEvaluation_overlay {D : Trial} (X : SplitRawTreeTest D) (A : AddressedSource D X.history)
    (c : Fin 2) (full : Bool) (receive : List (SplitRawTreeTest D) → ℝ) (W : ℝ)
    (hk : X.arity ≤ 16) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (gn : ∀ w, 0 ≤ g w)
    {M : ℝ} (bound : ∀ w, g w ≤ M)
    (within : ∀ u, occupiedMove D X.history.skeleton u →
      |(W * moveCDF D X.history.skeleton u) * receive [X.insert (u.apply A) c full]| ≤ g (moveRankPair u))
    (separate : ∀ w ∈ Ioo 0 (1-D.s), |W * receive [X,splitIndependentRawTest D (A.independent w) c full]| ≤ g (w,0)) :
    |W * splitEvaluationFor X A c full receive| ≤ 2049 * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let J := ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D)
  have hw := within_integral_overlay X.history hk (fun u => W * receive [X.insert (u.apply A) c full]) g
    gm gn bound (fun u hu => by simpa only [mul_left_comm,mul_assoc] using within u hu)
  have hs := independent_integral_overlay D _ g gm gn bound separate
  rw [splitEvaluationFor_eq_connected_add_independent,mul_add,mul_left_comm W D.s,
    ← withinMoveIntegral_const_mulV4,← integral_const_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg D.floorRange.1.le]
  have hd : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hh := (mul_le_of_le_one_left (abs_nonneg _) hd).trans hs
  change _ ≤ 2048*J at hw
  change _ ≤ J at hh
  change _ ≤ 2049*J
  linarith only [hw,hh]

theorem splitProduct_overlay {D : Trial} (A : SourceChoices D) (c : Fin 2) (full : Bool)
    (pre xs : List (SplitRawTreeTest D)) (receive : List (SplitRawTreeTest D) → ℝ) (W : ℝ)
    (hk : ∀ X ∈ xs, X.arity ≤ 16) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (gn : ∀ w, 0 ≤ g w)
    {M : ℝ} (bound : ∀ w, g w ≤ M)
    (within : ∀ ps X qs, xs = ps ++ X::qs → ∀ u, occupiedMove D X.history.skeleton u →
      |(W * moveCDF D X.history.skeleton u) * receive ((pre++ps) ++ X.insert (u.apply (A X.arity X.history)) c full ::qs)| ≤ g (moveRankPair u))
    (separate : ∀ ps X qs, xs = ps ++ X::qs → ∀ w ∈ Ioo 0 (1-D.s),
      |W * receive ((pre++ps) ++ X::splitIndependentRawTest D ((A X.arity X.history).independent w) c full ::qs)| ≤ g (w,0)) :
    |W * splitSourceProduct A c full (fun ys => receive (pre++ys)) xs| ≤
      xs.length * (2049 * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D)) := by
  induction xs generalizing pre with
  | nil => simp [splitSourceProduct]
  | cons X xs ih =>
    rw [splitSourceProduct,mul_add]
    apply (abs_add_le _ _).trans
    have h := splitEvaluation_overlay X (A X.arity X.history) c full (fun ys => receive (pre ++ (ys++xs)))
      W (hk X List.mem_cons_self) g gm gn bound
      (by simpa only [List.nil_append,List.append_nil,List.cons_append] using within [] X xs rfl)
      (by simpa only [List.nil_append,List.append_nil,List.cons_append] using separate [] X xs rfl)
    have tail := ih (pre++[X]) (fun Y hy => hk Y (List.mem_cons_of_mem X hy))
      (fun ps Y qs e => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using within (X::ps) Y qs (congrArg (X::·) e))
      (fun ps Y qs e => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using separate (X::ps) Y qs (congrArg (X::·) e))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at tail
    exact (add_le_add h tail).trans_eq (by simp [add_mul,add_comm])

end SKUpper.Route.MarkedHeat.ThirdNative
