module
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Statements.III.RetainedStemLawV2
import SKUpper.Marked.GenealogyObservations
import SKUpper.Marked.Potential
import Mathlib.MeasureTheory.Constructions.Projective

noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open Set
open scoped Classical ENNReal

set_option maxHeartbeats 260000

namespace SKUpper

private theorem physicalAdmissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  have hclock : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩,
    D.profile.property, fun _ => ?_, fun _ => ⟨by simp [physicalRow], ?_, ?_⟩⟩
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (by positivity)
  · intro a b hab
    exact mul_le_mul_of_nonneg_left hab hclock
  · refine ⟨⟨fieldSpeed D.β D.ρ, hclock⟩, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    dsimp [physicalRow]
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hclock]
    exact le_rfl

private abbrev Field (m : ℕ) := Fin m → ℝ
private abbrev Record (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  Records (VectorBrownianSample m) (Configuration m) T
private abbrev PrefixPath (m : ℕ) (cut : Level) := {r : Level // r ≤ cut} → Field m

private theorem measurableEdgeAt {m : ℕ} (R : CascadeRow m) (a b : Level) (x : Field m) :
    Measurable (fun w => edgeField R a x w b) :=
  (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)

private theorem measurableFreshAt {m : ℕ} {R : CascadeRow m}
    (hR : AdmissibleRow R) (a b : Level) :
    Measurable (fun z : RowEntrance m => freshEdge R z.1 a b z.2) := by
  apply (Marked.measurable_freshEdge R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
    (f := fun z : RowEntrance m => (z.1, a, b, z.2))
  fun_prop

private theorem measurableGibbsAt {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    Measurable (rowGibbs R g) := by
  have h : Measurable (fun x : Field m => rowGibbsKernel R (g, x)) :=
    (rowGibbsKernel R).measurable.comp (f := fun x : Field m => (g, x))
      (measurable_const.prodMk measurable_id)
  simpa only [rowGibbsKernel_apply] using h

private def stemRestart {m : ℕ} (R : CascadeRow m) (q : Level) (g : Couplings m)
    (x : Field m) : Measure (Configuration m) :=
  (freshEdge R g q 1 x).bind (fun w => rowGibbs R g (edgeField R q x w 1))

private theorem stemRestart_apply {m : ℕ} (R : CascadeRow m) (q : Level) (g : Couplings m)
    (x : Field m) {A : Set (Configuration m)} (hA : MeasurableSet A) :
    stemRestart R q g x A =
      ∫⁻ w, rowGibbs R g (edgeField R q x w 1) A ∂freshEdge R g q 1 x := by
  apply Measure.bind_apply hA
  exact ((measurableGibbsAt R g).comp (measurableEdgeAt R q 1 x)).aemeasurable

private theorem measurableRestart {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (hR : AdmissibleRow R) (q : Level) {A : Set (Configuration m)} (hA : MeasurableSet A) :
    Measurable (fun z : RowEntrance m => stemRestart R q z.1 z.2 A) := by
  simp_rw [stemRestart_apply R q _ _ hA]
  let K := rowFreshKernel R q 1 (measurableFreshAt (R := R) hR q 1)
  have : IsMarkovKernel K := ⟨fun z => (row m R hR).2.2.2.2.1 z.1 q 1 z.2 q.property.2⟩
  have hg : Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
      rowGibbs R (advanceRowEntrance R q 1 z).1 (advanceRowEntrance R q 1 z).2 A) :=
    ((Measure.measurable_coe hA).comp (row m R hR).2.1).comp
      (measurable_advanceRowEntrance R q 1)
  exact hg.lintegral_kernel_prod_right' (κ := K)

private theorem stemRestart_prob {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (hR : AdmissibleRow R) (q : Level) (g : Couplings m) (x : Field m) :
    IsProbabilityMeasure (stemRestart R q g x) := by
  let := (row m R hR).2.2.2.2.1 g q 1 x (by exact q.property.2)
  constructor
  rw [stemRestart_apply R q g x MeasurableSet.univ]
  simp

private theorem stemRestart_one {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (hR : AdmissibleRow R) (g : Couplings m) (x : Field m) :
    stemRestart R 1 g x = rowGibbs R g x := by
  let := (row m R hR).2.2.2.2.1 g 1 1 x le_rfl
  simp [stemRestart, edgeField_self, Measure.bind_const]

private def splitSegment {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Field m)
    (z : VectorBrownianSample m × VectorBrownianSample m) (r : Level) : Field m :=
  if r ≤ b then observedSegment R a b x z.1 r
  else observedSegment R b c (edgeField R a x z.1 b) z.2 r

private theorem measurableSplit {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Field m) :
    Measurable (splitSegment R a b c x) := by
  apply Measurable.of_eval
  intro r
  by_cases hr : r ≤ b
  · simp only [splitSegment, ite_eq_left hr]
    exact (measurableEdgeAt R _ _ x).comp measurable_fst
  · simp only [splitSegment, ite_eq_right hr, observedSegment]
    exact (measurable_edgeField_fixed R _ _).comp
      (((measurableEdgeAt R a b x).comp measurable_fst).prodMk measurable_snd)

private theorem splitSegment_final {m : ℕ} (R : CascadeRow m)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Field m)
    (z : VectorBrownianSample m × VectorBrownianSample m) :
    splitSegment R a b c x z c = edgeField R b (edgeField R a x z.1 b) z.2 c := by
  by_cases h : c ≤ b
  · obtain rfl := h.antisymm hbc
    simp [splitSegment, observedSegment, max_eq_right hab, edgeField_self]
  · simp [splitSegment, h, observedSegment, max_eq_right hbc]

private theorem measure_ext_path {I X : Type} [MeasurableSpace X]
    (μ ν : Measure (I → X)) [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (mark : Fin n → I),
      μ.map (fun p i => p (mark i)) = ν.map (fun p i => p (mark i))) :
    μ = ν := by
  let project (J : Finset I) := μ.map (J.restrict (π := fun _ => X))
  have (J : Finset I) : IsFiniteMeasure (project J) := inferInstanceAs (IsFiniteMeasure (μ.map _))
  apply IsProjectiveLimit.unique (P := project) (fun _ => rfl)
  intro J
  let e := Fintype.equivFin J
  let obs (p : I → X) (i : Fin (Fintype.card J)) := p (e.symm i).val
  let back (p : Fin (Fintype.card J) → X) (i : J) := p (e i)
  have ho : Measurable obs := Measurable.of_eval fun _ => measurable_pi_apply _
  have hb : Measurable back := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : J.restrict = back ∘ obs := by
    funext p i
    simp [back, obs]
  change ν.map J.restrict = μ.map J.restrict
  rw [he, ← Measure.map_map hb ho, ← Measure.map_map hb ho, h]

private theorem splitLaw {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (glue : RowPathCompositionStatement) (hR : AdmissibleRow R) (g : Couplings m)
    {a b c : Level} (x : Field m) (hab : a ≤ b) (hbc : b ≤ c)
    (K : Kernel (VectorBrownianSample m) (VectorBrownianSample m)) [IsMarkovKernel K]
    (hK : ∀ u, K u = freshEdge R g b c (edgeField R a x u b)) :
    (freshEdge R g a c x).map (observedSegment R a c x) =
      ((freshEdge R g a b x) ⊗ₘ K).map (splitSegment R a b c x) := by
  let := (row m R hR).2.2.2.2.1 g a c x (hab.trans hbc)
  let := (row m R hR).2.2.2.2.1 g a b x hab
  apply measure_ext_path
  intro n mark
  let obs (p : Level → Field m) (i : Fin n) := p (mark i)
  have ho : Measurable obs := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : Measurable (observedSegment R a c x) :=
    Measurable.of_eval fun _ => measurableEdgeAt R _ _ x
  have hs := measurableSplit R a b c x
  change ((freshEdge R g a c x).map (observedSegment R a c x)).map obs = _
  rw [Measure.map_map ho hp, Measure.map_map ho hs]
  have h := (glue m R hR g a b c x hab hbc).2 n mark
  simp_rw [← hK] at h
  change (freshEdge R g a c x).map (obs ∘ observedSegment R a c x) =
    (freshEdge R g a b x).bind (fun u => (K u).map
      (fun v => obs (splitSegment R a b c x (u, v)))) at h
  rw [h]
  let η := (Kernel.id ×ₖ K).map (obs ∘ splitSegment R a b c x)
  have he (u : VectorBrownianSample m) :
      η u = (K u).map (fun v => obs (splitSegment R a b c x (u, v))) := by
    dsimp only [η]
    rw [Kernel.map_apply _ (ho.comp hs), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map (ho.comp hs) measurable_prodMk_left]
    rfl
  simp_rw [← he]
  ext B hB
  rw [Measure.bind_apply hB η.aemeasurable, Measure.map_apply (ho.comp hs) hB,
    Measure.compProd_apply (ho.comp hs hB)]
  apply lintegral_congr
  intro u
  rw [he]
  exact Measure.map_apply ((ho.comp hs).comp (measurable_prodMk_left (x := u))) hB

private theorem edgeSplit {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (glue : RowPathCompositionStatement) (hR : AdmissibleRow R) (g : Couplings m)
    {a b c cut : Level} (x : Field m) (hab : a ≤ b) (hbc : b ≤ c) (hcut : cut ≤ b)
    (F : PrefixPath m cut → ℝ≥0∞) (hF : Measurable F)
    (G : Field m → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ w, F (fun r => observedSegment R a c x w r.val) * G (edgeField R a x w c)
      ∂freshEdge R g a c x) =
    ∫⁻ u, F (fun r => observedSegment R a b x u r.val) *
      (∫⁻ v, G (edgeField R b (edgeField R a x u b) v c)
        ∂freshEdge R g b c (edgeField R a x u b)) ∂freshEdge R g a b x := by
  let W := VectorBrownianSample m
  let entry : W → RowEntrance m := fun w => (g, edgeField R a x w b)
  have hentry : Measurable entry := measurable_const.prodMk (measurableEdgeAt R a b x)
  let K := (rowFreshKernel R b c (measurableFreshAt (R := R) hR b c)).comap entry hentry
  have hK (w : W) : K w = freshEdge R g b c (edgeField R a x w b) := rfl
  have : IsMarkovKernel K := ⟨fun w => (row m R hR).2.2.2.2.1 g b c _ hbc⟩
  let := (row m R hR).2.2.2.2.1 g a b x hab
  let test (p : Level → Field m) := F (fun r => p r.val) * G (p c)
  have hprefix : Measurable (fun (p : Level → Field m) (r : {r : Level // r ≤ cut}) => p r.val) :=
    Measurable.of_eval fun r => measurable_pi_apply r.val
  have ht : Measurable test :=
    (hF.comp hprefix).mul (hG.comp (measurable_pi_apply c))
  have hobs : Measurable (observedSegment R a c x) :=
    Measurable.of_eval fun _ => measurableEdgeAt R _ _ x
  have hsplit := measurableSplit R a b c x
  have law := splitLaw row glue hR g x hab hbc K hK
  have hi := congrArg (fun μ : Measure (Level → Field m) => ∫⁻ p, test p ∂μ) law
  have htSplit : Measurable (fun p : W × W => test (splitSegment R a b c x p)) :=
    ht.comp hsplit
  rw [lintegral_map ht hobs, lintegral_map ht hsplit,
    Measure.lintegral_compProd htSplit] at hi
  refine Eq.trans ?_ (hi.trans ?_)
  · apply lintegral_congr
    intro w
    simp [test, observedSegment, max_eq_right (hab.trans hbc)]
  · apply lintegral_congr
    intro u
    have hv : Measurable (fun v => G (edgeField R b (edgeField R a x u b) v c)) :=
      hG.comp (measurableEdgeAt R b c (edgeField R a x u b))
    rw [← lintegral_const_mul _ hv]
    apply lintegral_congr
    intro v
    simp only [test, splitSegment_final R hab hbc,
      show (fun r : {r : Level // r ≤ cut} =>
          splitSegment R a b c x (u, v) r.val) =
        (fun r => observedSegment R a b x u r.val) by
          funext r
          exact ite_eq_left (r.property.trans hcut)]

private theorem stemRestart_tower {m : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (glue : RowPathCompositionStatement) (hR : AdmissibleRow R) (g : Couplings m)
    {a b : Level} (hab : a ≤ b) (x : Field m) {A : Set (Configuration m)} (hA : MeasurableSet A) :
    stemRestart R a g x A =
      ∫⁻ w, stemRestart R b g (edgeField R a x w b) A ∂freshEdge R g a b x := by
  have hg : Measurable (fun y => rowGibbs R g y A) :=
    (Measure.measurable_coe hA).comp (measurableGibbsAt R g)
  rw [stemRestart_apply R a g x hA]
  simp_rw [stemRestart_apply R b g _ hA]
  simpa only [one_mul] using edgeSplit row glue hR g x hab
    (show b ≤ (1 : Level) from b.property.2) (cut := b) le_rfl
    (fun _ => 1) measurable_const (fun y => rowGibbs R g y A) hg

private theorem field_before {m j : ℕ} (R : CascadeRow m) (t : ℕ → Level)
    (ht : Antitone t) (T : FiniteTerminalGenealogy j) (a : SpinAddress T) (x : Field m)
    (z : Record m T) {r : Level} (hr : r ≤ t j) :
    fieldAlong R t T a x z r = x := by
  induction T with
  | leaf => rfl
  | fork S U ihS ihU =>
    cases a with
    | inl a => exact ihS a z.1 hr
    | inr a => exact ihU a z.2 hr
  | @advance d U ih =>
    have hd : r ≤ t d := hr.trans (ht (Nat.le_succ d))
    simp only [fieldAlong, ite_eq_left hd, observedSegment, min_eq_right hd, max_eq_left hr,
      edgeField_self]

private theorem meet_ge_entrance {j : ℕ} (t : ℕ → Level) (ht : Antitone t)
    (T : FiniteTerminalGenealogy j) (a b : SpinAddress T) : t j ≤ meetLevel t a b := by
  induction T with
  | leaf => exact le_rfl
  | fork S U ihS ihU =>
    cases a <;> cases b
    · exact ihS _ _
    · exact le_rfl
    · exact le_rfl
    · exact ihU _ _
  | @advance d U ih => exact (ht (Nat.le_succ d)).trans (ih a b)

private abbrev RevealedSide {j : ℕ} (t : ℕ → Level) (cut : Level)
    {T : FiniteTerminalGenealogy j} (a : SpinAddress T) :=
  {b : SpinAddress T // b ≠ a ∧ meetLevel t a b ≤ cut}

private abbrev StemPrefix (m : ℕ) {j : ℕ} (t : ℕ → Level) (cut : Level)
    {T : FiniteTerminalGenealogy j} (a : SpinAddress T) :=
  PrefixPath m cut × (RevealedSide t cut a → Configuration m)

private def readPrefix {m j : ℕ} (R : CascadeRow m) (t : ℕ → Level) (cut : Level)
    {T : FiniteTerminalGenealogy j} (a : SpinAddress T) (x : Field m)
    (z : Record m T) : StemPrefix m t cut a :=
  (fun r => fieldAlong R t T a x z r.val, fun b => spinAt b.val z)

private theorem measurableReadPrefix {m j : ℕ} (R : CascadeRow m) (t : ℕ → Level)
    (cut : Level) {T : FiniteTerminalGenealogy j} (a : SpinAddress T) (x : Field m) :
    Measurable (readPrefix R t cut a x) :=
  (Measurable.of_eval fun r : {r : Level // r ≤ cut} =>
    (measurable_fieldAlong R t T a r.val).comp
      (measurable_const.prodMk measurable_id)).prodMk
    (Measurable.of_eval fun b : RevealedSide t cut a => measurable_observationLeafSpin T b.val)

private theorem lintegralAdvance {m j : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (hR : AdmissibleRow R) (t : ℕ → Level) (ht : Antitone t) (ht0 : t 0 = 1)
    (T : FiniteTerminalGenealogy j) (g : Couplings m) (x : Field m)
    (f : Record m (.advance T) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂treeContinuation R g t (.advance T) x) =
      ∫⁻ w, ∫⁻ z, f (w, z) ∂treeContinuation R g t T (edgeField R (t (j+1)) x w (t j))
        ∂freshEdge R g (t (j+1)) (t j) x := by
  let K : Kernel (VectorBrownianSample m) (Record m T) :=
    ⟨fun w => treeContinuation R g t T (edgeField R (t (j+1)) x w (t j)),
      ((row m R hR).2.2.2.1 j t T).1.comp
        ((measurable_const (a := g)).prodMk (measurableEdgeAt R (t (j+1)) (t j) x))⟩
  have : IsMarkovKernel K := ⟨fun w => ((row m R hR).2.2.2.1 j t T).2 ht0 ht g _⟩
  let := (row m R hR).2.2.2.2.1 g (t (j+1)) (t j) x (ht (Nat.le_succ j))
  rw [treeContinuation]
  change (∫⁻ z, f z ∂(freshEdge R g (t (j+1)) (t j) x).bind
    (fun w => (K w).map (Prod.mk w))) = _
  rw [← measure_compProd_eq_bind_record _ K]
  exact Measure.lintegral_compProd hf

private def prefixFromLeft {m j : ℕ} (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress S) (v : Record m U)
    (p : StemPrefix m t cut a) : StemPrefix m t cut (T := .fork S U) (.inl a) := by
  refine (p.1, fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b with
  | inl b => exact p.2 ⟨b, ⟨fun e => hb.1 (congrArg Sum.inl e), hb.2⟩⟩
  | inr b => exact spinAt b v

private def prefixFromRight {m j : ℕ} (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress U) (u : Record m S)
    (p : StemPrefix m t cut a) : StemPrefix m t cut (T := .fork S U) (.inr a) := by
  refine (p.1, fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b with
  | inl b => exact spinAt b u
  | inr b => exact p.2 ⟨b, ⟨fun e => hb.1 (congrArg Sum.inr e), hb.2⟩⟩

private theorem measurablePrefixFromLeft {m j : ℕ} (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress S) (v : Record m U) :
    Measurable (prefixFromLeft t cut a v) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b with
  | inl b => exact (measurable_pi_apply _).comp measurable_snd
  | inr b => exact measurable_const

private theorem measurablePrefixFromRight {m j : ℕ} (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress U) (u : Record m S) :
    Measurable (prefixFromRight t cut a u) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b with
  | inl b => exact measurable_const
  | inr b => exact (measurable_pi_apply _).comp measurable_snd

private theorem prefixFromLeft_read {m j : ℕ} (R : CascadeRow m) (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress S) (x : Field m)
    (u : Record m S) (v : Record m U) :
    prefixFromLeft t cut a v (readPrefix R t cut a x u) =
      readPrefix R t cut (T := .fork S U) (.inl a) x (u, v) := by
  refine Prod.ext rfl (funext fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b <;> rfl

private theorem prefixFromRight_read {m j : ℕ} (R : CascadeRow m) (t : ℕ → Level) (cut : Level)
    {S U : FiniteTerminalGenealogy j} (a : SpinAddress U) (x : Field m)
    (u : Record m S) (v : Record m U) :
    prefixFromRight t cut a u (readPrefix R t cut a x v) =
      readPrefix R t cut (T := .fork S U) (.inr a) x (u, v) := by
  refine Prod.ext rfl (funext fun b => ?_)
  rcases b with ⟨b, hb⟩
  cases b <;> rfl

private theorem measurableWeightedRestart {m j : ℕ} {R : CascadeRow m}
    (row : RowKernelStatement) (hR : AdmissibleRow R) (t : ℕ → Level) (cut : Level)
    (g : Couplings m) (x : Field m) {T : FiniteTerminalGenealogy j} (a : SpinAddress T)
    {A : Set (Configuration m)} (hA : MeasurableSet A)
    (F : StemPrefix m t cut a → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun z => F (readPrefix R t cut a x z) *
      stemRestart R (max cut (t j)) g (fieldAlong R t T a x z cut) A) := by
  have hx : Measurable (fun z : Record m T => fieldAlong R t T a x z cut) :=
    (measurable_fieldAlong R t T a cut).comp (measurable_const.prodMk measurable_id)
  have hk : Measurable (fun z : Record m T =>
      stemRestart R (max cut (t j)) g (fieldAlong R t T a x z cut) A) :=
    (measurableRestart (R := R) row hR (max cut (t j)) hA).comp
      (f := fun z : Record m T => (g, fieldAlong R t T a x z cut))
      (measurable_const.prodMk hx)
  exact (hF.comp (measurableReadPrefix R t cut a x)).mul hk

private theorem measurableWeightedSpin {m j : ℕ} (R : CascadeRow m)
    (t : ℕ → Level) (cut : Level) (x : Field m) {T : FiniteTerminalGenealogy j}
    (a : SpinAddress T) {A : Set (Configuration m)} (hA : MeasurableSet A)
    (F : StemPrefix m t cut a → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun z => F (readPrefix R t cut a x z) * A.indicator 1 (spinAt a z)) :=
  (hF.comp (measurableReadPrefix R t cut a x)).mul
    ((measurable_const.indicator hA).comp (measurable_observationLeafSpin T a))

private theorem stemTreeIntegral {m j : ℕ} {R : CascadeRow m} (row : RowKernelStatement)
    (glue : RowPathCompositionStatement) (hR : AdmissibleRow R)
    (t : ℕ → Level) (ht : Antitone t) (ht0 : t 0 = 1) (T : FiniteTerminalGenealogy j)
    (g : Couplings m) (x : Field m) (cut : Level) (a : SpinAddress T)
    {A : Set (Configuration m)} (hA : MeasurableSet A)
    (F : StemPrefix m t cut a → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (readPrefix R t cut a x z) *
      stemRestart R (max cut (t j)) g (fieldAlong R t T a x z cut) A
        ∂treeContinuation R g t T x) =
    ∫⁻ z, F (readPrefix R t cut a x z) * A.indicator 1 (spinAt a z)
        ∂treeContinuation R g t T x := by
  induction T generalizing x with
  | leaf =>
    have hp (z : Record m (.leaf)) : readPrefix R t cut a x z = (fun _ => x, fun _ => default) := by
      refine Prod.ext rfl (funext fun b => ?_)
      exact (b.property.1 (Subsingleton.elim _ _)).elim
    have hcut1 : cut ≤ (1 : Level) := cut.property.2
    have hI : Measurable (A.indicator (1 : Configuration m → ℝ≥0∞)) :=
      measurable_const.indicator hA
    simp only [treeContinuation, hp, ht0, max_eq_right hcut1, fieldAlong,
      stemRestart_one row hR, spinAt, observationLeafSpin, id_eq]
    rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hI, lintegral_indicator_one hA]
  | @fork j S U ihS ihU =>
    let := ((row m R hR).2.2.2.1 j t S).2 ht0 ht g x
    let := ((row m R hR).2.2.2.1 j t U).2 ht0 ht g x
    rw [treeContinuation]
    cases a with
    | inl a =>
      rw [lintegral_prod_symm' _ (measurableWeightedRestart row hR t cut g x _ hA F hF),
        lintegral_prod_symm' _ (measurableWeightedSpin R t cut x _ hA F hF)]
      apply lintegral_congr
      intro v
      simpa only [Function.comp_apply, prefixFromLeft_read, fieldAlong,
        spinAt, observationLeafSpin, Sum.elim_inl] using
        ihS x a (F ∘ prefixFromLeft t cut a v) (hF.comp (measurablePrefixFromLeft t cut a v))
    | inr a =>
      rw [lintegral_prod _ (measurableWeightedRestart row hR t cut g x _ hA F hF).aemeasurable,
        lintegral_prod _ (measurableWeightedSpin R t cut x _ hA F hF).aemeasurable]
      apply lintegral_congr
      intro u
      simpa only [Function.comp_apply, prefixFromRight_read, fieldAlong,
        spinAt, observationLeafSpin, Sum.elim_inr] using
        ihU x a (F ∘ prefixFromRight t cut a u) (hF.comp (measurablePrefixFromRight t cut a u))
  | @advance d U ih =>
    rw [lintegralAdvance row hR t ht ht0 U g x _
        (measurableWeightedRestart row hR t cut g x _ hA F hF),
      lintegralAdvance row hR t ht ht0 U g x _
        (measurableWeightedSpin R t cut x _ hA F hF)]
    let W := VectorBrownianSample m
    let l := t (d+1)
    let c := t d
    have hlc : l ≤ c := ht (Nat.le_succ d)
    let y (w : W) := edgeField R l x w c
    have hspin (w : W) (z : Record m U) :
        spinAt (T := .advance U) a (w, z) = spinAt (T := U) a z := rfl
    by_cases hc : c ≤ cut
    · apply lintegral_congr
      intro w
      let prepend (p : StemPrefix m t cut (T := U) a) : StemPrefix m t cut (T := .advance U) a :=
        ((fun r => if r.val ≤ c then observedSegment R l c x w r.val else p.1 r), p.2)
      have hp : Measurable prepend := by
        refine (Measurable.of_eval fun r => ?_).prodMk measurable_snd
        by_cases hr : r.val ≤ c
        · exact show Measurable (fun p => (prepend p).1 r) by
            simp only [prepend, ite_eq_left hr]
            exact measurable_const
        · exact show Measurable (fun p => (prepend p).1 r) by
            simp only [prepend, ite_eq_right hr]
            exact (measurable_pi_apply r).comp measurable_fst
      have hfield (z : Record m U) :
          fieldAlong R t (.advance U) a x (w, z) cut = fieldAlong R t U a (y w) z cut := by
        rcases hc.eq_or_lt with h | h
        · subst cut
          rw [field_before R t ht U a (y w) z (show c ≤ t d from le_rfl)]
          simp [fieldAlong, c, l, y, observedSegment, max_eq_right hlc]
        · exact ite_eq_right h.not_ge
      have hread (z : Record m U) :
          prepend (readPrefix R t cut (T := U) a (y w) z) =
            readPrefix R t cut (T := .advance U) a x (w, z) := rfl
      have hlcut : t (d+1) ≤ cut := hlc.trans hc
      have hccut : t d ≤ cut := hc
      simp only [hfield, ← hread, hspin, max_eq_left hlcut]
      simpa only [max_eq_left hccut, Function.comp_apply] using
        ih (y w) a (F ∘ prepend) (hF.comp hp)
    · have hc' : cut < c := lt_of_not_ge hc
      let b := max cut l
      have hlb : l ≤ b := le_max_right _ _
      have hcb : cut ≤ b := le_max_left _ _
      have hbc : b ≤ c := max_le hc'.le hlc
      let inactive : RevealedSide t cut (T := .advance U) a → Configuration m := fun _ => default
      let F₀ (p : PrefixPath m cut) := F (p, inactive)
      have hF₀ : Measurable F₀ := hF.comp (measurable_id.prodMk (measurable_const (a := inactive)))
      let atCut : {r : Level // r ≤ cut} := ⟨cut, le_rfl⟩
      let F₁ (p : PrefixPath m cut) := F₀ p * stemRestart R b g (p atCut) A
      have hStep : Measurable (fun p : PrefixPath m cut => stemRestart R b g (p atCut) A) :=
        (measurableRestart (R := R) row hR b hA).comp
          (f := fun p : PrefixPath m cut => (g, p atCut))
          (measurable_const.prodMk (measurable_pi_apply atCut))
      have hF₁ : Measurable F₁ := hF₀.mul hStep
      have hread (w : W) (z : Record m U) :
          F (readPrefix R t cut (T := .advance U) a x (w, z)) =
            F₀ (fun r => observedSegment R l c x w r.val) := by
        apply congrArg F
        refine Prod.ext (funext fun r => ?_) (funext fun s => ?_)
        · exact ite_eq_left (r.property.trans hc'.le)
        · exact (hc (le_trans (meet_ge_entrance t ht U a s.val) s.property.2)).elim
      have hfield (w : W) (z : Record m U) :
          fieldAlong R t (.advance U) a x (w, z) cut = observedSegment R l c x w cut :=
        ite_eq_left hc'.le
      have hleaf (w : W) :
          (∫⁻ z, A.indicator 1 (spinAt (T := U) a z) ∂treeContinuation R g t U (y w)) =
            stemRestart R c g (y w) A := by
        let := ((row m R hR).2.2.2.1 d t U).2 ht0 ht g (y w)
        have hcd : cut ≤ t d := hc'.le
        simpa only [one_mul, max_eq_right hcd, field_before R t ht U a (y w) _ hcd,
          lintegral_const, measure_univ, mul_one] using
          (ih (y w) a (fun _ => 1) measurable_const).symm
      have hnorm (w : VectorBrownianSample m) :
          (∫⁻ _v : VectorBrownianSample m, (1 : ℝ≥0∞)
            ∂freshEdge R g b c (edgeField R l x w b)) = 1 := by
        let := (row m R hR).2.2.2.2.1 g b c (edgeField R l x w b) hbc
        rw [lintegral_const, measure_univ, one_mul]
      have hshort (w : W) : observedSegment R l b x w cut = edgeField R l x w b := by
        simp only [observedSegment, min_eq_right hcb, max_comm l cut, b]
      simp_rw [hread, hfield, hspin]
      calc
        _ = ∫⁻ w, F₁ (fun r => observedSegment R l c x w r.val) ∂freshEdge R g l c x := by
          apply lintegral_congr
          intro w
          let := ((row m R hR).2.2.2.1 d t U).2 ht0 ht g (y w)
          simp only [lintegral_const, measure_univ, mul_one, F₁, atCut, b, l]
        _ = ∫⁻ w, F₀ (fun r => observedSegment R l b x w r.val) *
            stemRestart R b g (edgeField R l x w b) A ∂freshEdge R g l b x := by
          simpa only [mul_one, hnorm, F₁, atCut, hshort] using
            edgeSplit row glue hR g x hlb hbc hcb F₁ hF₁ (fun _ => 1) measurable_const
        _ = ∫⁻ w, F₀ (fun r => observedSegment R l c x w r.val) *
            stemRestart R c g (y w) A ∂freshEdge R g l c x := by
          have hG : Measurable (fun z => stemRestart R c g z A) :=
            (measurableRestart (R := R) row hR c hA).comp (f := fun z : Field m => (g, z))
              (measurable_const.prodMk measurable_id)
          rw [edgeSplit row glue hR g x hlb hbc hcb F₀ hF₀ _ hG]
          exact lintegral_congr (fun w =>
            congrArg (fun p => F₀ _ * p) (stemRestart_tower row glue hR g hbc _ hA))
        _ = _ := by
          apply lintegral_congr
          intro w
          have hI : Measurable (fun z : Record m U =>
              A.indicator (1 : Configuration m → ℝ≥0∞) (spinAt (T := U) a z)) :=
            (measurable_const.indicator hA).comp (measurable_observationLeafSpin U a)
          rw [lintegral_const_mul _ hI, hleaf w]

private theorem lintegralObservedRestriction {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Ω)
    {sample : Ω → X} (hsample : Measurable sample)
    {observe : X → Y} (hobserve : Measurable observe)
    {B : Set Y} (hB : MeasurableSet B) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in (observe ∘ sample) ⁻¹' B, f (sample ω) ∂μ) =
      ∫⁻ z, B.indicator 1 (observe z) * f z ∂μ.map sample := by
  have htest : Measurable (fun z => B.indicator (1 : Y → ℝ≥0∞) (observe z) * f z) :=
    ((measurable_const.indicator hB).comp hobserve).mul hf
  rw [lintegral_map htest hsample, ← lintegral_indicator ((hobserve.comp hsample) hB)]
  apply lintegral_congr
  intro ω
  by_cases h : observe (sample ω) ∈ B <;>
    simp [h, Set.indicator, Set.mem_preimage]

private theorem retainedStemRawIntegration (row : RowKernelStatement)
    (glue : RowPathCompositionStatement) : RetainedStemRawIntegrationV2Statement := by
  intro D _ Γ E mΓ mE Q H cut A hA S hS
  let R := physicalRow D
  have hR : AdmissibleRow R := physicalAdmissible D
  let T := H.tree.tree
  let t := H.tree.level
  let a := H.tree.labels H.stem
  obtain ⟨ht, ht0, htj⟩ := H.tree.schedule
  let observe : H.Sample → Couplings D.N × StemPrefix D.N t cut a × E :=
    fun z => (z.1.1, readPrefix R t cut a 0 z.1.2, z.2)
  have hObserve : Measurable observe :=
    measurable_fst.fst.prodMk
      (((measurableReadPrefix R t cut a 0).comp measurable_fst.snd).prodMk measurable_snd)
  let obs := observe ∘ H.sample
  have hObs : Measurable[MeasurableSpace.comap obs inferInstance] obs :=
    measurable_iff_comap_le.mpr le_rfl
  have hRaw : H.rawPrefix cut ≤ MeasurableSpace.comap obs inferInstance := by
    unfold RepresentativeHistory.rawPrefix revealedRawPrefix
    refine sup_le (sup_le (sup_le (measurable_iff_comap_le.mp hObs.fst) ?_) ?_) ?_
    · exact iSup_le fun r => measurable_iff_comap_le.mp
        ((measurable_pi_apply r).comp hObs.snd.fst.fst)
    · apply iSup_le
      intro i
      let b : RevealedSide t cut a :=
        ⟨H.tree.labels (H.side i.val),
          ⟨fun e => H.sideLeavesStem i.val (H.tree.labels.injective e), i.property⟩⟩
      exact measurable_iff_comap_le.mp ((measurable_pi_apply b).comp hObs.snd.fst.snd)
    · exact iSup_le fun i => measurable_iff_comap_le.mp
        ((H.auxiliaryRevealMeasurable i.val).comp hObs.snd.snd)
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hRaw S hS)
  let L (z : H.Sample) := stemRestart R cut z.1.1 (fieldAlong R t T a 0 z.1.2 cut) A
  let Dₐ (z : H.Sample) := A.indicator (1 : Configuration D.N → ℝ≥0∞) (spinAt a z.1.2)
  let atCut : {r : Level // r ≤ cut} := ⟨cut, le_rfl⟩
  have hL : Measurable L :=
    (measurableRestart (R := R) row hR cut hA).comp
      (f := fun z : H.Sample => ((observe z).1, (observe z).2.1.1 atCut))
      (hObserve.fst.prodMk ((measurable_pi_apply atCut).comp hObserve.snd.fst.fst))
  have hDₐ : Measurable Dₐ :=
    ((measurable_const.indicator hA).comp (measurable_observationLeafSpin T a)).comp measurable_fst.snd
  let F := fun z : Couplings D.N × StemPrefix D.N t cut a × E => B.indicator (fun _ => (1 : ℝ≥0∞)) z
  have hF : Measurable F := measurable_const.indicator hB
  have hG : Measurable (fun z : H.Sample => F (observe z) * L z) := (hF.comp hObserve).mul hL
  have hJ : Measurable (fun z : H.Sample => F (observe z) * Dₐ z) := (hF.comp hObserve).mul hDₐ
  have hLaw : (Q : Measure Γ).map H.sample = (rawLaw R t T).prod (H.auxiliaryLaw : Measure E) :=
    H.genuineLaw
  let := (row D.N R hR).1
  let := (row D.N R hR).2.2.2.2.2.2.2 _ t T ht0 ht htj
  let K : Kernel (Couplings D.N) (Record D.N T) :=
    ⟨fun g => treeContinuation R g t T 0,
      ((row D.N R hR).2.2.2.1 _ t T).1.comp (measurable_id.prodMk measurable_const)⟩
  have : IsMarkovKernel K := ⟨fun g => ((row D.N R hR).2.2.2.1 _ t T).2 ht0 ht g 0⟩
  have hRoot : rawLaw R t T = rowRoot R ⊗ₘ K := by
    rw [measure_compProd_eq_bind_record]
    rfl
  have hTree :
      (∫⁻ z, F (observe z) * L z ∂(rawLaw R t T).prod (H.auxiliaryLaw : Measure E)) =
        ∫⁻ z, F (observe z) * Dₐ z ∂(rawLaw R t T).prod (H.auxiliaryLaw : Measure E) := by
    rw [lintegral_prod_symm' _ hG, lintegral_prod_symm' _ hJ]
    apply lintegral_congr
    intro e
    have hGe : Measurable (fun z : Couplings D.N × Record D.N T =>
        F (observe (z, e)) * L (z, e)) := hG.comp measurable_prodMk_right
    have hJe : Measurable (fun z : Couplings D.N × Record D.N T =>
        F (observe (z, e)) * Dₐ (z, e)) := hJ.comp measurable_prodMk_right
    rw [hRoot, Measure.lintegral_compProd hGe, Measure.lintegral_compProd hJe]
    apply lintegral_congr
    intro g
    let f := fun p : StemPrefix D.N t cut a => F (g, p, e)
    have hf : Measurable f :=
      hF.comp (f := fun p : StemPrefix D.N t cut a => (g, p, e))
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hzero : t H.tree.depth ≤ cut := by
      change H.tree.level H.tree.depth ≤ cut
      rw [htj]
      exact cut.property.1
    change (∫⁻ z, f (readPrefix R t cut a 0 z) * stemRestart R cut g
        (fieldAlong R t T a 0 z cut) A ∂treeContinuation R g t T 0) =
      ∫⁻ z, f (readPrefix R t cut a 0 z) * A.indicator 1 (spinAt (T := T) a z)
        ∂treeContinuation R g t T 0
    simpa only [max_eq_left hzero] using
      stemTreeIntegral row glue hR t ht ht0 T g 0 cut a hA f hf
  have hInt :
      (∫⁻ ω in obs ⁻¹' B, L (H.sample ω) ∂(Q : Measure Γ)) =
        ∫⁻ ω in obs ⁻¹' B, Dₐ (H.sample ω) ∂(Q : Measure Γ) := by
    calc
      _ = ∫⁻ z, F (observe z) * L z ∂(Q : Measure Γ).map H.sample :=
        lintegralObservedRestriction _ (sample := H.sample) H.sampleMeasurable hObserve hB hL
      _ = ∫⁻ z, F (observe z) * Dₐ z ∂(Q : Measure Γ).map H.sample := by
        rw [hLaw]
        exact hTree
      _ = _ :=
        (lintegralObservedRestriction _ (sample := H.sample) H.sampleMeasurable hObserve hB hDₐ).symm
  have hLf (ω : Γ) : L (H.sample ω) < ∞ := by
    dsimp only [L]
    let := stemRestart_prob row hR cut (H.sample ω).1.1 (fieldAlong R t T a 0 (H.sample ω).1.2 cut)
    exact measure_lt_top _ _
  have hDf (ω : Γ) : Dₐ (H.sample ω) < ∞ := by
    change A.indicator (1 : Configuration D.N → ℝ≥0∞) (H.retainedStemTerminal ω) < ∞
    by_cases h : H.retainedStemTerminal ω ∈ A <;> simp [h]
  have hLInt := integral_toReal (μ := (Q : Measure Γ).restrict (obs ⁻¹' B))
    (hL.comp H.sampleMeasurable).aemeasurable (Filter.Eventually.of_forall hLf)
  have hDInt := integral_toReal (μ := (Q : Measure Γ).restrict (obs ⁻¹' B))
    (hDₐ.comp H.sampleMeasurable).aemeasurable (Filter.Eventually.of_forall hDf)
  calc
    _ = (∫⁻ ω in obs ⁻¹' B, L (H.sample ω) ∂(Q : Measure Γ)).toReal := hLInt
    _ = (∫⁻ ω in obs ⁻¹' B, Dₐ (H.sample ω) ∂(Q : Measure Γ)).toReal :=
      congrArg ENNReal.toReal hInt
    _ = ∫ ω in obs ⁻¹' B, (Dₐ (H.sample ω)).toReal ∂(Q : Measure Γ) := hDInt.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      change (A.indicator (1 : Configuration D.N → ℝ≥0∞) (H.retainedStemTerminal ω)).toReal = _
      by_cases h : H.retainedStemTerminal ω ∈ A <;> simp [h]

end SKUpper

public theorem SKUpper.W.K_III_4_stem_raw_integration_V2_eff8a90b45fe.main :
    SKUpper.RowKernelStatement → SKUpper.RowPathCompositionStatement → SKUpper.PruningStatement →
      SKUpper.OldObservationLawStatement → SKUpper.RetainedStemRawIntegrationV2Statement := by
  intro row glue _ _
  exact SKUpper.retainedStemRawIntegration row glue
