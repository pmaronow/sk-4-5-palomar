module
public import SKUpper.Statements.III.PruneToLabelSpan
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import FourPapersCommon.GenericFiniteStateCascadeC1
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.ParisiCDFRight
import FourPapersCommon.BrownianClockRescaling
import QuantitativePaper.VectorBrownianFiltration
import QuantitativePaper.VectorBrownianPathEnvelope
import QuantitativeFollowup.GaussianShiftFiniteMesh

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace SKUpper
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy FiniteObservationPruning

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

@[reducible] private def retainedAddress : {j : ℕ} → {T U : FiniteTerminalGenealogy j} →
    FiniteObservationPruning T U → SpinAddress U → SpinAddress T
  | _, _, _, .refl _ => id
  | _, _, _, @FiniteObservationPruning.advance j T U P => @retainedAddress j T U P
  | _, _, _, @FiniteObservationPruning.fork j T₁ T₂ U₁ U₂ P Q =>
      Sum.map (@retainedAddress j T₁ U₁ P) (@retainedAddress j T₂ U₂ Q)
  | _, _, _, @FiniteObservationPruning.left j T U _ P => Sum.inl ∘ @retainedAddress j T U P
  | _, _, _, @FiniteObservationPruning.right j T U _ P => Sum.inr ∘ @retainedAddress j T U P

private theorem retainedAddress_injective {j : ℕ} {T U : FiniteTerminalGenealogy j}
    (P : FiniteObservationPruning T U) : Function.Injective (retainedAddress P) := by
  induction P with
  | refl => exact Function.injective_id
  | advance P ih => exact ih
  | fork P Q ihP ihQ => exact Sum.map_injective.mpr ⟨ihP, ihQ⟩
  | left W P ih => exact Sum.inl_injective.comp ih
  | right W P ih => exact Sum.inr_injective.comp ih

private theorem retainedAddress_level {j : ℕ} {T U : FiniteTerminalGenealogy j}
    (P : FiniteObservationPruning T U) (a b : SpinAddress U) :
    observationCommonLevel T (retainedAddress P a) (retainedAddress P b) =
      observationCommonLevel U a b := by
  induction P with
  | refl => rfl
  | advance P ih => exact ih a b
  | fork P Q ihP ihQ =>
      rcases a with a | a <;> rcases b with b | b
      · exact ihP a b
      · rfl
      · rfl
      · exact ihQ a b
  | left W P ih => exact ih a b
  | right W P ih => exact ih a b

private theorem retainedAddress_spin {E S : Type} {j : ℕ} {T U : FiniteTerminalGenealogy j}
    (P : FiniteObservationPruning T U) (a : SpinAddress U) (z : Records E S T) :
    spinAt a (project P z) = spinAt (retainedAddress P a) z := by
  induction P with
  | refl => rfl
  | advance P ih => exact ih a z.2
  | fork P Q ihP ihQ =>
      rcases a with a | a
      · exact ihP a z.1
      · exact ihQ a z.2
  | left W P ih => exact ih a z.1
  | right W P ih => exact ih a z.2

private theorem pruneAddresses {j : ℕ} (T : FiniteTerminalGenealogy j)
    (p : SpinAddress T → Prop) (hp : ∃ a, p a) :
    ∃ (U : FiniteTerminalGenealogy j) (P : FiniteObservationPruning T U),
      ∀ a, p a ↔ ∃ b, retainedAddress P b = a := by
  induction T with
  | leaf =>
      refine ⟨.leaf, .refl .leaf, fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => ?_⟩⟩
      obtain ⟨b, hb⟩ := hp
      exact Subsingleton.elim b a ▸ hb
  | advance T ih =>
      obtain ⟨U, P, hP⟩ := ih p hp
      exact ⟨.advance U, .advance P, hP⟩
  | fork T V ihT ihV =>
      by_cases hT : ∃ a, p (Sum.inl a)
      · obtain ⟨U, P, hP⟩ := ihT _ hT
        by_cases hV : ∃ a, p (Sum.inr a)
        · obtain ⟨W, Q, hQ⟩ := ihV _ hV
          refine ⟨.fork U W, .fork P Q, ?_⟩
          rintro (a | a)
          · refine (hP a).trans ⟨?_, ?_⟩
            · rintro ⟨b, rfl⟩
              exact ⟨Sum.inl b, rfl⟩
            · rintro ⟨b | b, hb⟩
              · exact ⟨b, Sum.inl.inj hb⟩
              · cases hb
          · refine (hQ a).trans ⟨?_, ?_⟩
            · rintro ⟨b, rfl⟩
              exact ⟨Sum.inr b, rfl⟩
            · rintro ⟨b | b, hb⟩
              · cases hb
              · exact ⟨b, Sum.inr.inj hb⟩
        · refine ⟨U, .left V P, ?_⟩
          rintro (a | a)
          · simpa only [retainedAddress, Function.comp_apply, Sum.inl.injEq] using hP a
          · exact ⟨fun ha => (hV ⟨a, ha⟩).elim, by rintro ⟨b, hb⟩; cases hb⟩
      · have hV : ∃ a, p (Sum.inr a) := by
          obtain ⟨a | a, ha⟩ := hp
          · exact (hT ⟨a, ha⟩).elim
          · exact ⟨a, ha⟩
        obtain ⟨W, Q, hQ⟩ := ihV _ hV
        refine ⟨W, .right T Q, ?_⟩
        rintro (a | a)
        · exact ⟨fun ha => (hT ⟨a, ha⟩).elim, by rintro ⟨b, hb⟩; cases hb⟩
        · simpa only [retainedAddress, Function.comp_apply, Sum.inr.injEq] using hQ a

private theorem bind_map_pushforward {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {K : α → Measure β} (hK : Measurable K)
    {f : β → γ} (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun x => (K x).map f) := by
  simp only [Measure.bind, ← Measure.join_map_map hf,
    Measure.map_map (Measure.measurable_map f hf) hK, Function.comp_def]

private theorem measurable_record_prefix {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (K : Kernel α γ) [IsMarkovKernel K]
    {f : β → α} (hf : Measurable f) :
    Measurable (fun w : β => (K (f w)).map (Prod.mk w)) := by
  have h := (Kernel.id ×ₖ K.comap f hf).measurable
  convert h using 1
  funext w
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod]

private abbrev RowState (m : ℕ) := Couplings m × (Fin m → ℝ)

private theorem measurable_edgeField {m : ℕ} (R : CascadeRow m)
    (hC : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : Level × (Fin m → ℝ) × VectorBrownianSample m × Level =>
      edgeField R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply Measurable.of_eval
  intro i
  have hW : Measurable (Function.uncurry Paper.canonicalBrownian) :=
    measurable_uncurry_of_continuous_of_measurable Paper.continuous_canonicalBrownian
      Paper.measurable_canonicalBrownian
  exact ((measurable_pi_apply i).comp measurable_snd.fst).add
    (hW.comp ((((hC i).comp measurable_snd.snd.snd).sub ((hC i).comp measurable_fst)).real_toNNReal.prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd.fst)))

private theorem measurable_rowEnergy {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Measurable (fun z : RowState m => rowEnergy R z.1 z.2 σ) := by
  unfold rowEnergy
  fun_prop

private theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m)
    (hC : ∀ i, Measurable (R.clock i)) (n j : ℕ) :
    Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
      gridPotential R z.1 z.2.1 n j z.2.2) := by
  induction j with
  | zero =>
      exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
        (measurable_rowEnergy R σ).exp.comp (measurable_fst.prodMk measurable_snd.snd))
  | succ j ih =>
      let grid (i : ℕ) (a : Level) := projIcc 0 1 (by norm_num) (1-(1-(a:ℝ))*(i:ℝ)/(n:ℝ))
      have hgrid (i : ℕ) : Measurable (grid i) := by
        apply continuous_projIcc.measurable.comp
        fun_prop
      let mass (z : Couplings m × Level × (Fin m → ℝ)) := Paper.parisiCDF R.μ (grid (j+1) z.2.1)
      have hm : Measurable mass :=
        (Paper.parisiCDF_monotone R.μ).measurable.comp
          (measurable_subtype_coe.comp ((hgrid (j+1)).comp measurable_snd.fst))
      let u (z : Couplings m × Level × (Fin m → ℝ)) (w : VectorBrownianSample m) :=
        gridPotential R z.1 z.2.1 n j (edgeField R (grid (j+1) z.2.1) z.2.2 w (grid j z.2.1))
      have hu : Measurable (Function.uncurry u) :=
        ih.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
          ((measurable_edgeField R hC).comp (((hgrid (j+1)).comp measurable_fst.snd.fst).prodMk
            (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk ((hgrid j).comp measurable_fst.snd.fst)))))))
      change Measurable (fun z => if mass z = 0 then
        ∫ w, u z w ∂vectorBrownianMeasure m else
        Real.log (∫ w, Real.exp (mass z * u z w) ∂vectorBrownianMeasure m) / mass z)
      exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
        hu.stronglyMeasurable.integral_prod_right'.measurable
        (Real.measurable_log.comp (((hm.comp measurable_fst).mul hu).exp.stronglyMeasurable.integral_prod_right'.measurable) |>.div hm)

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m)
    (hC : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => rowPotential R z.1 z.2.1 z.2.2) :=
  (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ =>
    (measurable_gridPotential R hC (2^k) (2^k)).stronglyMeasurable).measurable

private def edgeExponent {m : ℕ} (R : CascadeRow m) (a b : Level) (z : RowState m)
    (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R z.1 b (edgeField R a z.2 w b) -
    Paper.parisiCDF R.μ a * rowPotential R z.1 a z.2 -
    ∫ q in Ioo a b, rowPotential R z.1 q (edgeField R a z.2 w q)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

set_option backward.isDefEq.respectTransparency true in
private theorem measurable_edgeExponent {m : ℕ} (R : CascadeRow m)
    (hC : ∀ i, Measurable (R.clock i)) (a b : Level) :
    Measurable (Function.uncurry (edgeExponent R a b)) := by
  by_cases hab : a = b
  · have he : Function.uncurry (edgeExponent R a b) =
        (fun _ : RowState m × VectorBrownianSample m => 0) := by
      funext y
      exact ite_eq_left hab
    rw [he]
    exact measurable_const
  let F (y : (RowState m × VectorBrownianSample m) × Level) := edgeField R a y.1.1.2 y.1.2 y.2
  have hArgs : Measurable (fun y : (RowState m × VectorBrownianSample m) × Level => (a, y.1.1.2, y.1.2, y.2)) := by fun_prop
  have hF : Measurable F := (measurable_edgeField R hC).comp hArgs
  let U (y : (RowState m × VectorBrownianSample m) × Level) := rowPotential R y.1.1.1 y.2 (F y)
  have hU : Measurable U :=
    (measurable_rowPotential R hC).comp (measurable_fst.fst.fst.prodMk (measurable_snd.prodMk hF))
  have hb : Measurable (fun y : RowState m × VectorBrownianSample m => U (y,b)) := hU.comp measurable_prodMk_right
  have ha : Measurable (fun y : RowState m × VectorBrownianSample m => rowPotential R y.1.1 a y.1.2) :=
    (measurable_rowPotential R hC).comp
      (measurable_fst.fst.prodMk ((measurable_const (a := a)).prodMk measurable_fst.snd))
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  have hI : Measurable (fun y : RowState m × VectorBrownianSample m => ∫ q, U (y,q) ∂ν) :=
    (hU.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  change Measurable (fun y : RowState m × VectorBrownianSample m => edgeExponent R a b y.1 y.2)
  unfold edgeExponent
  simp only [ite_eq_right hab]
  exact ((hb.const_mul ((R.μ : Measure Level).real (Iio b))).sub
    (ha.const_mul (Paper.parisiCDF R.μ a))).sub hI

private theorem measurable_freshEdge {m : ℕ} (R : CascadeRow m)
    (hC : ∀ i, Measurable (R.clock i)) (a b : Level) :
    Measurable (fun z : RowState m => freshEdge R z.1 a b z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [freshEdge, withDensity_apply _ hs]
  exact (measurable_edgeExponent R hC a b).exp.ennreal_ofReal.lintegral_prod_right'

private theorem rowGibbs_probability {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) : IsProbabilityMeasure (rowGibbs R g x) := by
  constructor
  have hZ : 0 < ∑ τ : Configuration m, Real.exp (rowEnergy R g x τ) :=
    Finset.sum_pos (fun τ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold rowGibbs
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype]
  simp only [Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => (div_nonneg (Real.exp_pos _).le hZ.le)),
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

private theorem measurable_rowGibbs {m : ℕ} (R : CascadeRow m) :
    Measurable (fun z : RowState m => rowGibbs R z.1 z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [rowGibbs, withDensity_apply _ hs]
  have hE : Measurable (fun z : RowState m × Configuration m => rowEnergy R z.1.1 z.1.2 z.2) :=
    measurable_from_prod_countable_left (fun σ => measurable_rowEnergy R σ)
  exact (hE.exp.div (Finset.measurable_sum _ fun σ _ =>
    (measurable_rowEnergy R σ).exp.comp measurable_fst)).ennreal_ofReal.lintegral_prod_right'

private theorem continuation_properties {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hC : ∀ i, Measurable (R.clock i))
    (hProb : ∀ d g x, IsProbabilityMeasure (freshEdge R g (q (d+1)) (q d) x))
    (T : FiniteTerminalGenealogy j) :
    (Measurable (fun z : RowState m => treeContinuation R z.1 q T z.2)) ∧
    (∀ g x, IsProbabilityMeasure (treeContinuation R g q T x)) := by
  induction T with
  | leaf => simpa only [treeContinuation] using ⟨measurable_rowGibbs R, rowGibbs_probability R⟩
  | fork T U ihT ihU =>
      let K : Kernel (RowState m) (Records (VectorBrownianSample m) (Configuration m) T) := ⟨_, ihT.1⟩
      let L : Kernel (RowState m) (Records (VectorBrownianSample m) (Configuration m) U) := ⟨_, ihU.1⟩
      letI : IsMarkovKernel K := ⟨fun z => ihT.2 z.1 z.2⟩
      letI : IsMarkovKernel L := ⟨fun z => ihU.2 z.1 z.2⟩
      have h (z : RowState m) : (K ×ₖ L) z = treeContinuation R z.1 q (.fork T U) z.2 := by
        rw [Kernel.prod_apply, treeContinuation]
        rfl
      exact ⟨by rw [← funext h]; exact (K ×ₖ L).measurable,
        fun g x => h (g,x) ▸ inferInstanceAs (IsProbabilityMeasure ((K ×ₖ L) (g,x)))⟩
  | @advance d T ih =>
      let K : Kernel (RowState m) (Records (VectorBrownianSample m) (Configuration m) T) := ⟨_, ih.1⟩
      letI : IsMarkovKernel K := ⟨fun z => ih.2 z.1 z.2⟩
      let E : Kernel (RowState m) (VectorBrownianSample m) :=
        ⟨_, measurable_freshEdge R hC (q (d+1)) (q d)⟩
      letI : IsMarkovKernel E := ⟨fun z => hProb d z.1 z.2⟩
      let f (z : RowState m × VectorBrownianSample m) : RowState m :=
        (z.1.1, edgeField R (q (d+1)) z.1.2 z.2 (q d))
      have hf : Measurable f :=
        measurable_fst.fst.prodMk ((measurable_edgeField R hC).comp
          (measurable_const.prodMk (measurable_fst.snd.prodMk
            (measurable_snd.prodMk measurable_const))))
      let L := Kernel.deterministic Prod.snd measurable_snd ×ₖ K.comap f hf
      have h (z : RowState m) :
          (L ∘ₖ (Kernel.id ×ₖ E)) z = treeContinuation R z.1 q (.advance T) z.2 := by
        rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, treeContinuation,
          Measure.bind, Measure.map_map L.measurable measurable_prodMk_left, ← Measure.bind]
        apply congrArg (Measure.bind _)
        funext w
        rw [Function.comp_apply]
        change (Kernel.deterministic _ _ ×ₖ K.comap f hf) (z,w) = _
        rw [Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod]
        rfl
      exact ⟨by rw [← funext h]; exact (L ∘ₖ (Kernel.id ×ₖ E)).measurable,
        fun g x => h (g,x) ▸ inferInstanceAs (IsProbabilityMeasure ((L ∘ₖ (Kernel.id ×ₖ E)) (g,x)))⟩

private theorem continuation_pruning {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hM : ∀ {d : ℕ} (T : FiniteTerminalGenealogy d),
      Measurable (fun z : Couplings m × (Fin m → ℝ) => treeContinuation R z.1 q T z.2))
    (hProb : ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) g x,
      IsProbabilityMeasure (treeContinuation R g q T x))
    {T U : FiniteTerminalGenealogy j} (P : FiniteObservationPruning T U) (g : Couplings m)
    (x : Fin m → ℝ) :
    (treeContinuation R g q T x).map (project P) = treeContinuation R g q U x := by
  induction P generalizing x with
  | refl T => exact Measure.map_id
  | @advance d T U P ih =>
      rw [treeContinuation, treeContinuation]
      let K : Kernel (Couplings m × (Fin m → ℝ)) (Records (VectorBrownianSample m) (Configuration m) T) :=
        ⟨_, hM T⟩
      letI : IsMarkovKernel K := ⟨fun z => hProb T z.1 z.2⟩
      have hf : Measurable (fun w : VectorBrownianSample m =>
          (g, edgeField R (q (d+1)) x w (q d))) :=
        measurable_const.prodMk (Measurable.of_eval fun i =>
          measurable_const.add ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)))
      have hPrefix : Measurable (fun w : VectorBrownianSample m =>
          (treeContinuation R g q T (edgeField R (q (d+1)) x w (q d))).map
            (fun y => (w, y))) := measurable_record_prefix K hf
      rw [bind_map_pushforward _ hPrefix (measurable_project (.advance P))]
      apply congrArg (Measure.bind _)
      funext w
      rw [Measure.map_map (measurable_project (.advance P)) measurable_prodMk_left]
      change (treeContinuation R g q T _).map (Prod.mk w ∘ project P) = _
      rw [← Measure.map_map measurable_prodMk_left (measurable_project P), ih]
  | @fork d T₁ T₂ U₁ U₂ P Q ihP ihQ =>
      letI := hProb T₁ g x
      letI := hProb T₂ g x
      rw [treeContinuation, treeContinuation]
      change ((treeContinuation R g q T₁ x).prod (treeContinuation R g q T₂ x)).map
        (Prod.map (project P) (project Q)) = _
      rw [← Measure.map_prod_map _ _ (measurable_project P) (measurable_project Q), ihP, ihQ]
  | @left d T U W P ih =>
      letI := hProb T g x
      letI := hProb W g x
      rw [treeContinuation]
      change ((treeContinuation R g q T x).prod (treeContinuation R g q W x)).map
        (project P ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_project P) measurable_fst, Measure.map_fst_prod]
      simpa using ih x
  | @right d T U W P ih =>
      letI := hProb T g x
      letI := hProb W g x
      rw [treeContinuation]
      change ((treeContinuation R g q W x).prod (treeContinuation R g q T x)).map
        (project P ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_project P) measurable_snd, Measure.map_snd_prod]
      simpa using ih x

private theorem rawLaw_pruning {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hM : ∀ {d : ℕ} (T : FiniteTerminalGenealogy d),
      Measurable (fun z : Couplings m × (Fin m → ℝ) => treeContinuation R z.1 q T z.2))
    (hProb : ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) g x,
      IsProbabilityMeasure (treeContinuation R g q T x))
    {T U : FiniteTerminalGenealogy j} (P : FiniteObservationPruning T U) :
    (rawLaw R q T).map (Prod.map id (project P)) = rawLaw R q U := by
  let K : Kernel (Couplings m × (Fin m → ℝ)) (Records (VectorBrownianSample m) (Configuration m) T) :=
    ⟨_, hM T⟩
  letI : IsMarkovKernel K := ⟨fun z => hProb T z.1 z.2⟩
  unfold rawLaw
  have hPrefix : Measurable (fun g : Couplings m =>
      (treeContinuation R g q T 0).map (fun y => (g, y))) :=
    measurable_record_prefix K (measurable_id.prodMk (measurable_const (a := 0)))
  rw [bind_map_pushforward _ hPrefix (measurable_id.prodMap (measurable_project P))]
  apply congrArg (Measure.bind _)
  funext g
  rw [Measure.map_map (measurable_id.prodMap (measurable_project P)) measurable_prodMk_left]
  change (treeContinuation R g q T 0).map (Prod.mk g ∘ project P) = _
  rw [← Measure.map_map measurable_prodMk_left (measurable_project P),
    continuation_pruning R q hM hProb P]

private theorem pruneToLabelSpan_of_continuations
    (hK : ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
      ∀ (q : ℕ → Level), Antitone q → q 0 = 1 →
        ∀ {j : ℕ} (T : FiniteTerminalGenealogy j),
          (Measurable (fun z : RowState m => treeContinuation R z.1 q T z.2)) ∧
          (∀ g x, IsProbabilityMeasure (treeContinuation R g q T x))) :
    PruneToLabelSpanStatement := by
  classical
  intro k A hk
  obtain ⟨U, P, hP⟩ := pruneAddresses A.tree (fun a => ∃ i, A.original i = a)
    ⟨A.original ⟨0, hk⟩, ⟨⟨0, hk⟩, rfl⟩⟩
  have hex (i : Fin k) : ∃ b, retainedAddress P b = A.original i := (hP _).mp ⟨i, rfl⟩
  choose labels hlabels using hex
  let e : Fin k ≃ SpinAddress U := Equiv.ofBijective labels ⟨by
      intro i j hij
      apply A.injective
      rw [← hlabels i, ← hlabels j, hij], by
      intro b
      obtain ⟨i, hi⟩ := (hP (retainedAddress P b)).mpr ⟨b, rfl⟩
      exact ⟨i, retainedAddress_injective P ((hlabels i).trans hi)⟩⟩
  refine ⟨⟨A.depth, U, A.level, A.schedule, e⟩, ?_, ?_⟩
  · intro i j
    change meetLevel A.level (labels i) (labels j) = meetLevel A.level (A.original i) (A.original j)
    rw [← hlabels i, ← hlabels j, meetLevel, meetLevel, retainedAddress_level]
  · intro m R hR
    have hRow {d : ℕ} (T : FiniteTerminalGenealogy d) :=
      hK m R hR A.level A.schedule.1 A.schedule.2.1 T
    have hRaw := rawLaw_pruning R A.level (fun T => (hRow T).1) (fun T => (hRow T).2) P
    change (rawLaw R A.level U).map (fun z i => spinAt (labels i) z.2) = _
    have hSpin : Measurable (fun (z : Couplings m ×
        Records (VectorBrownianSample m) (Configuration m) U) i => spinAt (labels i) z.2) :=
      Measurable.of_eval fun i => (measurable_observationLeafSpin U (labels i)).comp measurable_snd
    rw [← hRaw, Measure.map_map hSpin (measurable_id.prodMap (measurable_project P))]
    congr 1
    funext z i
    exact (retainedAddress_spin P (labels i) z.2).trans (by rw [hlabels])

private theorem pruneToLabelSpan_of_edgeProbability
    (hK : ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
      ∀ g (a b : Level) x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x)) :
    PruneToLabelSpanStatement := by
  apply pruneToLabelSpan_of_continuations
  intro m R hR q hq _ j T
  exact continuation_properties R q (fun i => (hR.2.2.2 i).2.1.measurable)
    (fun d g x => hK m R hR g _ _ x (hq (Nat.le_succ d))) T

section EdgeNormalization
open OverlapPaper (sourceLogAverage)
open QuantitativeFollowup

private def diagonalInput {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] Field m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => Real.sqrt (v i) * z i)
      map_add' := by
        intro x y
        ext i
        simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        simp [mul_left_comm] }

@[simp] private theorem diagonalInput_apply {m : ℕ} (v : Fin m → ℝ≥0)
    (z : Field m) (i : Fin m) : diagonalInput v z i = Real.sqrt (v i) * z i := rfl

private theorem map_diagonalInput {m : ℕ} (v : Fin m → ℝ≥0) :
    (stdGaussian (Field m)).map (diagonalInput v) =
      (Measure.pi (fun i => gaussianReal 0 (v i))).map (WithLp.toLp 2) := by
  have hLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → Field m) := by fun_prop
  let f (i : Fin m) (r : ℝ) := Real.sqrt (v i) * r
  have hf (i : Fin m) : Measurable (f i) := by unfold f; fun_prop
  have hmap (i : Fin m) : (gaussianReal 0 1).map (f i) = gaussianReal 0 (v i) := by
    change (gaussianReal 0 1).map (Real.sqrt (v i) * ·) = _
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt (v i).coe_nonneg)
  have hp (i : Fin m) : IsProbabilityMeasure ((gaussianReal 0 1).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  letI : ∀ i : Fin m, SigmaFinite ((gaussianReal 0 1).map (f i)) := fun i => by
    letI := hp i
    infer_instance
  have hπ : Measurable (fun x : Fin m → ℝ => fun i => f i (x i)) :=
    Measurable.of_eval (fun i => (hf i).comp (measurable_pi_apply i))
  rw [← map_pi_eq_stdGaussian, Measure.map_map (diagonalInput v).measurable hLp, ← funext hmap,
    ← Measure.pi_map_pi (fun i => (hf i).aemeasurable), Measure.map_map hLp hπ]
  rfl

private theorem coordinate_gaussian_law {m : ℕ} {f : Fin m → Paper.BrownianSample → ℝ}
    (hf : ∀ i, Measurable (f i)) {v : Fin m → ℝ≥0}
    (hv : ∀ i, HasLaw (f i) (gaussianReal 0 (v i)) Paper.canonicalBrownianMeasure) :
    HasLaw (fun w : VectorBrownianSample m => WithLp.toLp 2 (fun i => f i (w i)))
      ((stdGaussian (Field m)).map (diagonalInput v)) (vectorBrownianMeasure m) := by
  have hLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → Field m) := by fun_prop
  have hm : Measurable (fun w : VectorBrownianSample m => fun i => f i (w i)) :=
    Measurable.of_eval (fun i => (hf i).comp (measurable_pi_apply i))
  refine ⟨(hLp.comp hm).aemeasurable, ?_⟩
  change (vectorBrownianMeasure m).map (WithLp.toLp 2 ∘ _) = _
  letI : ∀ i : Fin m, SigmaFinite (Paper.canonicalBrownianMeasure.map (f i)) := fun i => by
    rw [(hv i).map_eq]
    infer_instance
  rw [← Measure.map_map hLp hm, vectorBrownianMeasure,
    Measure.pi_map_pi (fun i => (hf i).aemeasurable), map_diagonalInput]
  rw [show (fun i => Paper.canonicalBrownianMeasure.map (f i)) =
    (fun i => gaussianReal 0 (v i)) from funext (fun i => (hv i).map_eq)]

private def edgeVariance {m : ℕ} (R : CascadeRow m) (a b : Level) (i : Fin m) : ℝ≥0 :=
  (R.clock i b - R.clock i a).toNNReal

private def stepPotential {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    (F : Field m → ℝ) : Field m → ℝ :=
  finiteStateGaussianStep r (diagonalInput (edgeVariance R a b)) F

private theorem edgeField_law {m : ℕ} (R : CascadeRow m) (a b : Level) :
    HasLaw (fun w : VectorBrownianSample m =>
      WithLp.toLp 2 (fun i => Paper.canonicalBrownian (edgeVariance R a b i) (w i)))
      ((stdGaussian (Field m)).map (diagonalInput (edgeVariance R a b))) (vectorBrownianMeasure m) :=
  coordinate_gaussian_law (fun _ => Paper.measurable_canonicalBrownian _)
    (fun _ => Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _)

private theorem stepPotential_wiener {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    (F : Field m → ℝ) (hF : Measurable F) (x : Field m) :
    stepPotential R a b r F x =
      sourceLogAverage (vectorBrownianMeasure m) r
        (fun w => F (WithLp.toLp 2 (edgeField R a (WithLp.ofLp x) w b))) := by
  let G (z : Field m) := F (x + z)
  have hG : Measurable G := hF.comp (continuous_const.add continuous_id).measurable
  have h₁ := (edgeField_law R a b).integral_comp (f := G) hG.aestronglyMeasurable
  have h₂ := (edgeField_law R a b).integral_comp (f := fun z => Real.exp (r * G z))
    (hG.const_mul r).exp.aestronglyMeasurable
  rw [integral_map (diagonalInput _).measurable.aemeasurable hG.aestronglyMeasurable] at h₁
  rw [integral_map (diagonalInput _).measurable.aemeasurable (hG.const_mul r).exp.aestronglyMeasurable] at h₂
  unfold stepPotential finiteStateGaussianStep sourceLogAverage
  exact if_congr Iff.rfl h₁.symm (congrArg (fun t => Real.log t / r) h₂.symm)

private theorem stepPotential_lipschitz {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    (hr : 0 ≤ r) {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) :
    LipschitzWith C (stepPotential R a b r F) :=
  finiteStateGaussianStep_lipschitz _ hF r hr _

private theorem stepPotential_smooth {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) (hD : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (stepPotential R a b r F) :=
  contDiff_one_finiteStateGaussianStep r _ _ hD C (fun _ => norm_fderiv_le_of_lipschitz ℝ hF)

private theorem stepPotential_stable {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    (hr : 0 ≤ r) {F G : Field m → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hG : LipschitzWith C G) {e : ℝ} (h : ∀ x, |F x-G x| ≤ e)
    (x : Field m) : |stepPotential R a b r F x - stepPotential R a b r G x| ≤ e := by
  simp only [stepPotential, ← gaussianShiftColeHopf_eq_finiteStateGaussianStep]
  exact gaussianShiftColeHopf_input_abs_sub_le _ _ C hF hG _ r hr e h x

private theorem diagonal_covariance {m : ℕ} (v : Fin m → ℝ≥0) (i j : Fin m) :
    finiteStateSpectralCovariance (diagonalInput v) i j = if i = j then (v i : ℝ) else 0 := by
  classical
  unfold finiteStateSpectralCovariance
  simp only [diagonalInput_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [← sq, Real.sq_sqrt]
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem stepPotential_semigroup {m : ℕ} (R : CascadeRow m)
    (hClock : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (r : ℝ) {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) :
    stepPotential R a b r (stepPotential R b c r F) = stepPotential R a c r F := by
  funext x
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ _ hF
  intro i j
  simp only [diagonal_covariance]
  split_ifs
  · simp only [edgeVariance, Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i hab)),
      Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i hbc)),
      Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i (hab.trans hbc)))]
    ring
  · simp

private theorem stepPotential_self {m : ℕ} (R : CascadeRow m) (a : Level) (r : ℝ)
    {F : Field m → ℝ} (hF : Measurable F) : stepPotential R a a r F = F := by
  funext x
  rw [stepPotential_wiener _ _ _ _ _ hF, sourceLogAverage]
  have h (w : VectorBrownianSample m) : WithLp.toLp 2 (edgeField R a (WithLp.ofLp x) w a) = x := by
    ext i
    simp [edgeField]
  simp_rw [h]
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr]

private theorem norm_diagonalInput_sq_le {m : ℕ} (v : Fin m → ℝ≥0) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, (v i : ℝ) ≤ B) : ‖diagonalInput v‖ ^ 2 ≤ B := by
  have hb : ‖diagonalInput v‖ ≤ Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hB, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [diagonalInput_apply, mul_pow, Real.sq_sqrt (v i).coe_nonneg]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  simpa only [Real.sq_sqrt hB] using (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hb

private theorem edgeVariance_le {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hC : ∀ i, LipschitzWith K (R.clock i)) {a b : Level} (hab : a ≤ b)
    (i : Fin m) : (edgeVariance R a b i : ℝ) ≤ K * ((b : ℝ)-a) := by
  have h := (hC i).dist_le_mul b a
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))] at h
  exact (Real.coe_toNNReal_le _).trans h

private theorem stepPotential_mass_stable {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hC : ∀ i, LipschitzWith K (R.clock i)) {a b : Level} (hab : a ≤ b) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) (hD : ContDiff ℝ 1 F) (x : Field m) :
    |stepPotential R a b r F x - stepPotential R a b s F x| ≤
      ((C : ℝ)^2 * K) * ((b : ℝ)-a) * |r-s| := by
  simp only [stepPotential, ← gaussianShiftColeHopf_eq_finiteStateGaussianStep]
  refine (gaussianShiftColeHopf_mass_abs_sub_le _ C hF hD _ x r s hr hs).trans ?_
  rw [mul_pow, mul_assoc ((C : ℝ) ^ 2) (K : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_diagonalInput_sq_le _ (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hab))
      (edgeVariance_le R K hC hab)) (sq_nonneg _)) (abs_nonneg _)

private def fieldEnergyMap (m : ℕ) : Field m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
      map_add' := by
        intro x y
        ext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext σ
        simp [Finset.mul_sum, mul_assoc] }

private def terminalPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Field m) : ℝ :=
  SpinGlass.AT.gtStateLogPartition (fun σ => rowEnergy R g 0 σ) (fieldEnergyMap m x)

private theorem terminalPotential_eq {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Field m) :
    terminalPotential R g x = gridPotential R g 0 0 0 (WithLp.ofLp x) := by
  rw [gridPotential]
  unfold terminalPotential SpinGlass.AT.gtStateLogPartition SpinGlass.AT.gtStatePartition
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp only [rowEnergy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

private theorem terminalPotential_lipschitz {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    LipschitzWith ‖fieldEnergyMap m‖₊ (terminalPotential R g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hL := (finiteStateGaussianTerminal_lipschitz (fun σ => rowEnergy R g 0 σ)).norm_sub_le
    (fieldEnergyMap m x) (fieldEnergyMap m y)
  rw [← map_sub, NNReal.coe_one, one_mul, Real.norm_eq_abs] at hL
  rw [Real.dist_eq, dist_eq_norm]
  exact hL.trans ((fieldEnergyMap m).le_opNorm (x-y))

private theorem terminalPotential_smooth {m : ℕ} (R : CascadeRow m) (g : Couplings m) :
    ContDiff ℝ 1 (terminalPotential R g) :=
  ((SpinGlass.AT.contDiff_gtStateLogPartition _).of_le (by norm_num)).comp (fieldEnergyMap m).contDiff

private def gridLevel (a : Level) (n j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1-(a:ℝ)) * j / n)

private theorem gridLevel_antitone (a : Level) (n : ℕ) : Antitone (gridLevel a n) := by
  intro i j hij
  apply monotone_projIcc (by norm_num : (0:ℝ) ≤ 1)
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg n)) _

private theorem gridLevel_coe (a : Level) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (gridLevel a n j : ℝ) = 1 - (1-(a:ℝ)) * j / n := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (1-(a:ℝ)) * (j:ℝ) / n :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr a.property.2) (Nat.cast_nonneg _)) hN.le
  have h1 : (1-(a:ℝ)) * (j:ℝ) / n ≤ 1-(a:ℝ) :=
    (div_le_iff₀ hN).2 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (sub_nonneg.mpr a.property.2))
  have hmem : 1 - (1-(a:ℝ)) * (j:ℝ) / n ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [a.property.1]
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) hmem)

private theorem gridLevel_zero (a : Level) (n : ℕ) : gridLevel a n 0 = 1 := by
  apply Subtype.ext
  simp [gridLevel, projIcc]

private theorem gridLevel_last (a : Level) {n : ℕ} (hn : 0 < n) : gridLevel a n n = a := by
  apply Subtype.ext
  rw [gridLevel_coe a hn le_rfl, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  ring

private theorem gridLevel_mul (a : Level) {n p j : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hj : j ≤ n) : gridLevel a (p*n) (p*j) = gridLevel a n j := by
  apply Subtype.ext
  rw [gridLevel_coe a (Nat.mul_pos hp hn) (Nat.mul_le_mul_left _ hj), gridLevel_coe a hn hj]
  push_cast
  field_simp

private theorem gridLevel_tail (a : Level) {n j i : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (hi : i ≤ j) : gridLevel (gridLevel a n j) j i = gridLevel a n i := by
  apply Subtype.ext
  rw [gridLevel_coe _ hj hi, gridLevel_coe a hn hjn, gridLevel_coe a hn (hi.trans hjn)]
  field_simp; ring

private theorem gridLevel_width (a : Level) {n j : ℕ} (hj : j < n) :
    (gridLevel a n j : ℝ) - (gridLevel a n (j+1) : ℝ) = (1-(a:ℝ))/n := by
  rw [gridLevel_coe a (by omega) hj.le, gridLevel_coe a (by omega) (by omega)]
  push_cast
  ring

private abbrev fieldCascade {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (u : ℕ → ℝ)
    (F : Field m → ℝ) : ℕ → Field m → ℝ :=
  finiteStateGaussianCascade u (fun j => diagonalInput (edgeVariance R (q (j+1)) (q j))) F

private theorem fieldCascade_add {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (u : ℕ → ℝ)
    (F : Field m → ℝ) (j l : ℕ) :
    fieldCascade R q u F (j+l) =
      fieldCascade R (fun i => q (j+i)) (fun i => u (j+i)) (fieldCascade R q u F j) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
      simp only [Nat.add_succ, finiteStateGaussianCascade, ih]
      rfl

private theorem fieldCascade_lip {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) (j : ℕ) :
    LipschitzWith C (fieldCascade R q u F j) :=
  finiteStateGaussianCascade_lipschitz _ hF u hu _ j

private theorem fieldCascade_smooth {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F)
    (hD : ContDiff ℝ 1 F) (j : ℕ) : ContDiff ℝ 1 (fieldCascade R q u F j) :=
  contDiff_one_finiteStateGaussianCascade u hu _ _ hD hF j

private theorem fieldCascade_compare_constant {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (q : ℕ → Level) (hq : Antitone q) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (r : ℝ) (hr : 0 ≤ r) (D : ℝ) {F : Field m → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hDiff : ContDiff ℝ 1 F) (l : ℕ)
    (hD : ∀ i < l, |u i-r| ≤ D) (x : Field m) :
    |fieldCascade R q u F l x - stepPotential R (q l) (q 0) r F x| ≤
      ((C:ℝ)^2 * K) * ((q 0 : ℝ)-(q l:ℝ)) * D := by
  induction l generalizing x with
  | zero =>
      simp [finiteStateGaussianCascade, stepPotential_self _ _ _ hF.continuous.measurable]
  | succ l ih =>
      let A := stepPotential R (q l) (q 0) r F
      let B := fieldCascade R q u F l
      have hA := stepPotential_lipschitz R (q l) (q 0) r hr hF
      have hB := fieldCascade_lip R q u hu hF l
      have hs : stepPotential R (q (l+1)) (q l) r A = stepPotential R (q (l+1)) (q 0) r F :=
        stepPotential_semigroup R hClock (hq (Nat.le_succ l)) (hq (Nat.zero_le l)) r hF
      have h₁ := stepPotential_stable R (q (l+1)) (q l) (u l) (hu l) hB hA
        (fun x => ih (fun i hi => hD i (by omega)) x) x
      have h₂ := (stepPotential_mass_stable R K hC (hq (Nat.le_succ l)) (u l) r
        (hu l) hr hA (stepPotential_smooth R (q l) (q 0) r hF hDiff) x)
      change |stepPotential R (q (l+1)) (q l) (u l) B x -
        stepPotential R (q (l+1)) (q 0) r F x| ≤ _
      rw [← hs]
      calc
        _ ≤ |stepPotential R (q (l+1)) (q l) (u l) B x -
                stepPotential R (q (l+1)) (q l) (u l) A x| +
            |stepPotential R (q (l+1)) (q l) (u l) A x -
                stepPotential R (q (l+1)) (q l) r A x| := abs_sub_le _ _ _
        _ ≤ ((C:ℝ)^2 * K) * ((q 0 : ℝ)-(q l:ℝ)) * D +
            ((C:ℝ)^2 * K) * ((q l : ℝ)-(q (l+1):ℝ)) * D :=
          add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left (hD l l.lt_succ_self)
            (mul_nonneg (by positivity) (sub_nonneg.mpr (hq (Nat.le_succ l))))))
        _ = _ := by ring

private abbrev gridMass {m : ℕ} (R : CascadeRow m) (a : Level) (n : ℕ) (j : ℕ) :=
  Paper.parisiCDF R.μ (gridLevel a n (j+1))

private abbrev gaussianGrid {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n : ℕ) :=
  fieldCascade R (gridLevel a n) (gridMass R a n) (terminalPotential R g)

private theorem gaussianGrid_lip {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) :
    LipschitzWith ‖fieldEnergyMap m‖₊ (gaussianGrid R g a n j) :=
  fieldCascade_lip R _ _ (fun _ => Paper.parisiCDF_nonneg _ _) (terminalPotential_lipschitz R g) j

private theorem gaussianGrid_smooth {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) : ContDiff ℝ 1 (gaussianGrid R g a n j) :=
  fieldCascade_smooth R _ _ (fun _ => Paper.parisiCDF_nonneg _ _) (terminalPotential_lipschitz R g)
    (terminalPotential_smooth R g) j

private theorem gaussianGrid_eq {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Field m) :
    gaussianGrid R g a n j x = gridPotential R g a n j (WithLp.ofLp x) := by
  induction j generalizing x with
  | zero => exact terminalPotential_eq R g x
  | succ j ih =>
      change stepPotential R (gridLevel a n (j+1)) (gridLevel a n j) (gridMass R a n j)
        (gaussianGrid R g a n j) x = _
      rw [stepPotential_wiener _ _ _ _ _ (gaussianGrid_lip R g a n j).continuous.measurable]
      simp_rw [ih]
      rfl

private theorem gaussianGrid_tail {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) {n j i : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n) (hi : i ≤ j) :
    gaussianGrid R g (gridLevel a n j) j i = gaussianGrid R g a n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change stepPotential R (gridLevel (gridLevel a n j) j (i+1)) (gridLevel (gridLevel a n j) j i)
        (Paper.parisiCDF R.μ (gridLevel (gridLevel a n j) j (i+1)))
        (gaussianGrid R g (gridLevel a n j) j i) =
        stepPotential R (gridLevel a n (i+1)) (gridLevel a n i) (Paper.parisiCDF R.μ (gridLevel a n (i+1)))
          (gaussianGrid R g a n i)
      rw [gridLevel_tail a hn hj hjn hi, gridLevel_tail a hn hj hjn (by omega), ih (by omega)]

private theorem gaussianGrid_refinement {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) {n p j : ℕ} (hn : 0 < n) (hp : 0 < p) (hj : j ≤ n) (x : Field m) :
    |gaussianGrid R g a (p*n) (p*j) x - gaussianGrid R g a n j x| ≤
      (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) *
        (Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ (gridLevel a n j)) := by
  induction j generalizing x with
  | zero => simp [finiteStateGaussianCascade, gridLevel_zero]
  | succ j ih =>
      let q := gridLevel a n
      let t : ℕ → Level := fun i => gridLevel a (p*n) (p*j+i)
      let u : ℕ → ℝ := fun i => Paper.parisiCDF R.μ (t (i+1))
      let r := Paper.parisiCDF R.μ (q (j+1))
      let D := Paper.parisiCDF R.μ (q j) - r
      let F := gaussianGrid R g a (p*n) (p*j)
      let G := gaussianGrid R g a n j
      have ht : Antitone t := fun i j hij => gridLevel_antitone a (p*n) (Nat.add_le_add_left hij _)
      have ht₀ : t 0 = q j := by simpa only [t, Nat.add_zero] using gridLevel_mul a hn hp (j := j) (by omega)
      have htp : t p = q (j+1) := by simpa only [t, Nat.mul_succ, q] using gridLevel_mul a hn hp hj
      have hD (i : ℕ) (hi : i < p) : |u i-r| ≤ D := by
        have h₁ := ht (show i+1 ≤ p by omega)
        have h₂ := ht (Nat.zero_le (i+1))
        rw [htp] at h₁
        rw [ht₀] at h₂
        have h₃ : r ≤ u i := Paper.parisiCDF_monotone R.μ h₁
        have h₄ : u i ≤ Paper.parisiCDF R.μ (q j) := Paper.parisiCDF_monotone R.μ h₂
        rw [abs_of_nonneg (sub_nonneg.mpr h₃)]
        exact sub_le_sub_right h₄ _
      have h₁ := fieldCascade_compare_constant R K hClock hC t ht u (fun _ => Paper.parisiCDF_nonneg _ _)
        r (Paper.parisiCDF_nonneg _ _) D (gaussianGrid_lip R g a (p*n) (p*j))
        (gaussianGrid_smooth R g a (p*n) (p*j)) p hD x
      rw [ht₀, htp, gridLevel_width a (show j < n by omega)] at h₁
      have h₂ := stepPotential_stable R (q (j+1)) (q j) r (Paper.parisiCDF_nonneg _ _)
        (gaussianGrid_lip R g a (p*n) (p*j)) (gaussianGrid_lip R g a n j)
        (ih (by omega)) x
      have hsplit : gaussianGrid R g a (p*n) (p*j+p) x = fieldCascade R t u F p x :=
        congrFun (fieldCascade_add R (gridLevel a (p*n)) (gridMass R a (p*n))
          (terminalPotential R g) (p*j) p) x
      rw [Nat.mul_succ, hsplit]
      change |fieldCascade R t u F p x - stepPotential R (q (j+1)) (q j) r G x| ≤ _
      calc
        _ ≤ |fieldCascade R t u F p x - stepPotential R (q (j+1)) (q j) r F x| +
            |stepPotential R (q (j+1)) (q j) r F x - stepPotential R (q (j+1)) (q j) r G x| :=
          abs_sub_le _ _ _
        _ ≤ (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) * D +
            (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) *
              (Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ (q j)) := add_le_add h₁ h₂
        _ = _ := by unfold D r q; ring

private theorem gaussianGrid_refinement_last {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : Field m) :
    |gaussianGrid R g a (p*n) (p*n) x - gaussianGrid R g a n n x| ≤
      (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) := by
  refine (gaussianGrid_refinement R K hClock hC g a hn hp le_rfl x).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sub_le_self _ (Paper.parisiCDF_nonneg R.μ _) |>.trans (Paper.parisiCDF_le_one R.μ 1))
    (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr a.property.2) (Nat.cast_nonneg n)))

private theorem inv_two_pow_nat_cast (k : ℕ) :
    ((2^k : ℕ) : ℝ)⁻¹ = (1/2 : ℝ)^k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]

private theorem tendsto_gaussianGrid {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) (x : Field m) :
    Tendsto (fun k : ℕ => gaussianGrid R g a (2^k) (2^k) x) atTop
      (𝓝 (rowPotential R g a (WithLp.ofLp x))) := by
  have hc : CauchySeq (fun k : ℕ => gaussianGrid R g a (2^k) (2^k) x) := by
    apply cauchySeq_of_le_geometric (1/2) ((‖fieldEnergyMap m‖^2 * K) * (1-(a:ℝ))) (by norm_num)
    intro k
    rw [Real.dist_eq, abs_sub_comm, pow_succ, mul_comm (2^k : ℕ) 2]
    refine (gaussianGrid_refinement_last R K hClock hC g a (by positivity) (p := 2) (by decide) x).trans_eq ?_
    rw [div_eq_mul_inv, inv_two_pow_nat_cast]
    ring
  simpa only [rowPotential, ← gaussianGrid_eq] using hc.tendsto_limUnder

private theorem gaussianGrid_error {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) {n : ℕ} (hn : 0 < n) (x : Field m) :
    |gaussianGrid R g a n n x - rowPotential R g a (WithLp.ofLp x)| ≤
      (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) := by
  let c := (‖fieldEnergyMap m‖^2 * K) * (1-(a:ℝ))
  have h₀ : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₁ : Tendsto (fun k : ℕ => c / (n:ℝ) + c * (1/2 : ℝ)^k) atTop (𝓝 (c / n)) := by
    simpa only [mul_zero, add_zero] using (h₀.const_mul c).const_add (c / n)
  rw [← mul_div_assoc]
  apply le_of_tendsto_of_tendsto ((tendsto_gaussianGrid R K hClock hC g a x).const_sub _).abs h₁
  exact Eventually.of_forall fun k => by
    have hM : 0 < (2^k : ℕ) := by positivity
    have hleft := gaussianGrid_refinement_last R K hClock hC g a hn hM x
    have hright := gaussianGrid_refinement_last R K hClock hC g a hM hn x
    rw [mul_comm n (2^k)] at hright
    have hleft' : |gaussianGrid R g a n n x - gaussianGrid R g a ((2^k)*n) ((2^k)*n) x| ≤ c/n := by
      rw [abs_sub_comm]
      simpa only [c, mul_div_assoc] using hleft
    have hright' : |gaussianGrid R g a ((2^k)*n) ((2^k)*n) x - gaussianGrid R g a (2^k) (2^k) x| ≤
        c*(1/2 : ℝ)^k := by
      rw [div_eq_mul_inv, inv_two_pow_nat_cast] at hright
      simpa only [c, mul_assoc] using hright
    exact (abs_sub_le _ _ _).trans (add_le_add hleft' hright')

private theorem diagonal_clock_norm {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hC : ∀ i, LipschitzWith K (R.clock i)) {a b : Level} (hab : a ≤ b) :
    ‖diagonalInput (edgeVariance R a b)‖ ≤ Real.sqrt K := by
  have h₁ : (b : ℝ) - a ≤ 1 := by linarith [b.property.2, a.property.1]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt K.coe_nonneg]
  apply norm_diagonalInput_sq_le _ K.coe_nonneg
  intro i
  exact (edgeVariance_le R K hC hab i).trans (by simpa using mul_le_mul_of_nonneg_left h₁ K.coe_nonneg)

private def gaussianGridBound {m : ℕ} (R : CascadeRow m) (g : Couplings m) (K : ℝ≥0) :=
  |terminalPotential R g 0| +
    ‖fieldEnergyMap m‖ * Real.sqrt K * (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) +
    ‖fieldEnergyMap m‖^2 * K

private theorem gaussianGrid_abs_le {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) (n j : ℕ) (x : Field m) :
    |gaussianGrid R g a n j x| ≤ gaussianGridBound R g K + ‖fieldEnergyMap m‖*‖x‖ := by
  let F := terminalPotential R g
  let q := gridLevel a n
  let A := diagonalInput (edgeVariance R (q j) (q 0))
  let c := ‖fieldEnergyMap m‖
  have hF := terminalPotential_lipschitz R g
  have hu (i : ℕ) : 0 ≤ gridMass R a n i := Paper.parisiCDF_nonneg _ _
  have hCasc := fieldCascade_compare_constant R K hClock hC q (gridLevel_antitone a n) _
    hu 0 le_rfl 1 hF (terminalPotential_smooth R g) j
    (fun i _ => by simpa [abs_of_nonneg (hu i)] using Paper.parisiCDF_le_one R.μ (q (i+1))) x
  have hq : q j ≤ q 0 := gridLevel_antitone a n (Nat.zero_le j)
  have hq' : (q 0 : ℝ) - (q j : ℝ) ≤ 1 := by linarith [(q 0).property.2, (q j).property.1]
  have hbd : |gaussianGrid R g a n j x - stepPotential R (q j) (q 0) 0 F x| ≤ c^2 * K := by
    refine hCasc.trans ?_
    simpa [c] using mul_le_mul_of_nonneg_left hq' (show 0 ≤ c^2*(K:ℝ) by positivity)
  have hzInt : Integrable (fun z : Field m => ‖z‖) (stdGaussian (Field m)) :=
    IsGaussian.integrable_id.norm
  have hNorm (z : Field m) : |F (x + A z)| ≤ |F 0| + c * ‖x‖ + (c * Real.sqrt K) * ‖z‖ := by
    have hL := hF.norm_sub_le (x + A z) 0
    simp only [sub_zero, Real.norm_eq_abs, coe_nnnorm] at hL
    have hA := (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right (diagonal_clock_norm R K hC hq) (norm_nonneg z))
    have hB := mul_le_mul_of_nonneg_left ((norm_add_le x (A z)).trans (add_le_add (le_refl _) hA)) (norm_nonneg (fieldEnergyMap m))
    calc
      _ ≤ |F (x+A z)-F 0| + |F 0| := by simpa only [sub_add_cancel] using abs_add_le (F (x+A z)-F 0) (F 0)
      _ ≤ _ := by dsimp [F, c] at *; linarith
  have hi : Integrable (fun z => F (x + A z)) (stdGaussian (Field m)) :=
    integrable_finiteStateGaussian_lipschitz F hF A x
  have hMean : |stepPotential R (q j) (q 0) 0 F x| ≤
      |F 0| + c * ‖x‖ + c * Real.sqrt K * (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
    unfold stepPotential finiteStateGaussianStep sourceLogAverage
    simp only [ite_true]
    refine abs_integral_le_integral_abs.trans ?_
    have hEnv := (integrable_const (μ := stdGaussian (Field m)) (|F 0| + c*‖x‖)).add
      (hzInt.const_mul (c * Real.sqrt K))
    have hh := integral_mono hi.abs hEnv hNorm
    simpa [Pi.add_apply, integral_add (integrable_const (μ := stdGaussian (Field m)) (|F 0| + c*‖x‖))
      (hzInt.const_mul (c * Real.sqrt K)), integral_const_mul] using hh
  calc
    _ ≤ |gaussianGrid R g a n j x - stepPotential R (q j) (q 0) 0 F x| +
        |stepPotential R (q j) (q 0) 0 F x| := by
          simpa only [sub_add_cancel] using abs_add_le
            (gaussianGrid R g a n j x - stepPotential R (q j) (q 0) 0 F x)
            (stepPotential R (q j) (q 0) 0 F x)
    _ ≤ _ := by unfold gaussianGridBound; linarith

private theorem rowPotential_abs_le {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) (x : Field m) :
    |rowPotential R g a (WithLp.ofLp x)| ≤ gaussianGridBound R g K + ‖fieldEnergyMap m‖*‖x‖ := by
  exact le_of_tendsto (tendsto_gaussianGrid R K hClock hC g a x).abs
    (.of_forall fun _ => gaussianGrid_abs_le R K hClock hC g a _ _ x)

private theorem continuous_gridLevel (n j : ℕ) : Continuous (fun a : Level => gridLevel a n j) := by
  unfold gridLevel
  apply continuous_projIcc.comp
  fun_prop

private theorem monotone_gridLevel (n j : ℕ) : Monotone (fun a : Level => gridLevel a n j) := by
  intro a b hab
  apply monotone_projIcc (by norm_num : (0:ℝ) ≤ 1)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (show (a:ℝ) ≤ (b:ℝ) from hab) (1:ℝ)) (Nat.cast_nonneg j)) (Nat.cast_nonneg n)) _

private theorem cdf_positive {m : ℕ} {R : CascadeRow m}
    (hR : AdmissibleRow R) (a : Level) : 0 < Paper.parisiCDF R.μ a :=
  hR.1.1.trans_le (QuantitativePaper.scalarFloor_cdf_lower hR.2.1 a.property.1)

private theorem tendsto_gaussianGrid_moving {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hR : AdmissibleRow R) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (n j : ℕ) {a : ℕ → Level} {x : ℕ → Field m}
    {b : Level} {y : Field m}
    (ha : Tendsto a atTop (𝓝 b)) (hab : ∀ᶠ k in atTop, b ≤ a k)
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => gaussianGrid R g (a k) n j (x k)) atTop (𝓝 (gaussianGrid R g b n j y)) := by
  have hClock : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  induction j generalizing x y with
  | zero => exact (terminalPotential_smooth R g).continuous.continuousAt.tendsto.comp hx
  | succ j ih =>
      let A (q : Level) := diagonalInput (edgeVariance R (gridLevel q n (j+1)) (gridLevel q n j))
      let r (q : Level) := gridMass R q n j
      let G (q : Level) := gaussianGrid R g q n j
      have hA (z : Field m) : Continuous (fun q => A q z) := by
        apply (PiLp.continuous_toLp 2 _).comp
        apply continuous_pi
        intro i
        change Continuous (fun q => Real.sqrt (↑(edgeVariance R (gridLevel q n (j+1)) (gridLevel q n j) i)) * z i)
        apply Continuous.mul_const
        apply Real.continuous_sqrt.comp
        unfold edgeVariance
        exact NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
          (((hC i).continuous.comp (continuous_gridLevel n j)).sub
            ((hC i).continuous.comp (continuous_gridLevel n (j+1)))))
      have hm : Tendsto (fun k => r (a k)) atTop (𝓝 (r b)) := by
        apply (parisiCDF_right_continuous R.μ ((gridLevel b n (j+1) : Level):ℝ)).tendsto.comp
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (continuous_subtype_val.comp (continuous_gridLevel n (j+1))).continuousAt.tendsto.comp ha
        · exact hab.mono fun k hk => monotone_gridLevel n (j+1) hk
      let f (q : Level) (z₀ z : Field m) := Real.exp (r q * G q (z₀ + A q z))
      have hF (q : Level) (z₀ : Field m) : Continuous (f q z₀) := by
        unfold f
        exact Real.continuous_exp.comp ((gaussianGrid_lip R g q n j).continuous.comp
          (continuous_const.add (A q).continuous) |>.const_mul _)
      have hpos (q : Level) : 0 < r q := cdf_positive hR _
      let c := ‖fieldEnergyMap m‖
      let M := gaussianGridBound R g K + c * (‖y‖+1)
      let W (z : Field m) := Real.exp (M + c*Real.sqrt K*‖z‖)
      have hWi : Integrable W (stdGaussian (Field m)) := by
        simpa only [W, Real.exp_add] using (integrable_exp_mul_norm_gaussian (stdGaussian (Field m))
          (c*Real.sqrt K)).const_mul (Real.exp M)
      have hI : Tendsto (fun k => ∫ z, f (a k) (x k) z ∂stdGaussian (Field m)) atTop
          (𝓝 (∫ z, f b y z ∂stdGaussian (Field m))) := by
        refine tendsto_integral_filter_of_dominated_convergence W
          (.of_forall fun k => (hF _ _).aestronglyMeasurable) ?_ hWi ?_
        · filter_upwards [hx.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))] with k hk
          apply Eventually.of_forall
          intro z
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          have hbound := gaussianGrid_abs_le R K hClock hC g (a k) n j (x k + A (a k) z)
          have hA' := (A (a k)).le_opNorm z |>.trans (mul_le_mul_of_nonneg_right
            (diagonal_clock_norm R K hC (gridLevel_antitone _ _ (Nat.le_succ j))) (norm_nonneg z))
          have hZ := mul_le_mul_of_nonneg_left ((norm_add_le (x k) _).trans (add_le_add hk.le hA')) (norm_nonneg (fieldEnergyMap m))
          calc
            _ ≤ |G (a k) (x k + A (a k) z)| :=
              (mul_le_mul_of_nonneg_left (le_abs_self _) (hpos _).le).trans
                (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _))
            _ ≤ M + c*Real.sqrt K*‖z‖ := by unfold M c; linarith
        · apply Eventually.of_forall
          intro z
          exact Real.continuous_exp.continuousAt.tendsto.comp
            (hm.mul (ih (hx.add ((hA z).continuousAt.tendsto.comp ha))))
      have hDen := integral_exp_pos (integrable_exp_finiteStateGaussian_lipschitz (G b)
        (gaussianGrid_lip R g b n j) (A b) y (r b))
      have hEq (q : Level) (z₀ : Field m) : gaussianGrid R g q n (j+1) z₀ =
          Real.log (∫ z, f q z₀ z ∂stdGaussian (Field m)) / r q := by
        change stepPotential R _ _ (r q) (G q) z₀ = _
        simp [stepPotential, finiteStateGaussianStep, sourceLogAverage, (hpos q).ne', f, A]
      simp_rw [hEq]
      exact ((Real.continuousAt_log hDen.ne').tendsto.comp hI).div hm (hpos b).ne'

private theorem tendsto_rowPotential_moving {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hR : AdmissibleRow R) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) {a : ℕ → Level} {x : ℕ → Field m} {b : Level} {y : Field m}
    (ha : Tendsto a atTop (𝓝 b)) (hab : ∀ᶠ k in atTop, b ≤ a k)
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => rowPotential R g (a k) (WithLp.ofLp (x k))) atTop
      (𝓝 (rowPotential R g b (WithLp.ofLp y))) := by
  have hClock : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ‖fieldEnergyMap m‖^2*(K:ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C/(ε/3)))
  have hn' : 0 < n := Nat.cast_pos.mp ((zero_lt_one.trans_le (le_max_left ..)).trans hn)
  have hsmall : C/(n:ℝ) < ε/3 := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mpr
    have h := (div_lt_iff₀ (show 0 < ε/3 by positivity)).mp ((le_max_right ..).trans_lt hn)
    simpa only [mul_comm] using h
  have he (q : Level) (z : Field m) :
      |gaussianGrid R g q n n z - rowPotential R g q (WithLp.ofLp z)| < ε/3 := by
    refine (gaussianGrid_error R K hClock hC g q hn' z).trans_lt ?_
    refine lt_of_le_of_lt ?_ hsmall
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ q.property.1)) (Nat.cast_nonneg n)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_gaussianGrid_moving R K hR hC g n n ha hab hx)
    (ε/3) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h₁ := abs_sub_le (rowPotential R g (a k) (WithLp.ofLp (x k)))
    (gaussianGrid R g (a k) n n (x k)) (rowPotential R g b (WithLp.ofLp y))
  have h₂ := abs_sub_le (gaussianGrid R g (a k) n n (x k))
    (gaussianGrid R g b n n y) (rowPotential R g b (WithLp.ofLp y))
  have h₃ := he (a k) (x k)
  have h₄ := he b y
  rw [abs_sub_comm] at h₃
  linarith

private def wienerField {m : ℕ} (R : CascadeRow m) (a : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) (b : Level) : Field m :=
  WithLp.toLp 2 (edgeField R a x w b)

private theorem measurable_wienerField {m : ℕ} (R : CascadeRow m) (a b : Level)
    (x : Fin m → ℝ) : Measurable (fun w => wienerField R a x w b) := by
  have hF : Measurable (fun w : VectorBrownianSample m => edgeField R a x w b) :=
    Measurable.of_eval fun i =>
      measurable_const.add ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i))
  exact (show Measurable (WithLp.toLp 2 : (Fin m → ℝ) → Field m) by fun_prop).comp hF

private theorem continuous_wienerField {m : ℕ} (R : CascadeRow m) (a : Level)
    (hC : ∀ i, Continuous (R.clock i)) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (wienerField R a x w) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_const.add
    ((Paper.continuous_canonicalBrownian (w i)).comp (continuous_real_toNNReal.comp
      ((hC i).sub continuous_const))))

private theorem gaussian_weight_integral {m : ℕ} (R : CascadeRow m) (a b : Level) (r : ℝ)
    {F : Field m → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) (x : Field m) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (r * (F (x+z) - stepPotential R a b r F x))) ∂
      (stdGaussian (Field m)).map (diagonalInput (edgeVariance R a b))) = 1 := by
  let A := diagonalInput (edgeVariance R a b)
  have hFm := hF.continuous.measurable
  have hm : Measurable (fun z : Field m => ENNReal.ofReal (Real.exp (r * (F (x+z) -
    stepPotential R a b r F x)))) := by fun_prop
  rw [lintegral_map hm A.measurable]
  simp only [mul_sub, Real.exp_sub]
  have hi := (integrable_exp_finiteStateGaussian_lipschitz F hF A x r).div_const
    (Real.exp (r*stepPotential R a b r F x))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity),
    integral_div, ← exp_mul_finiteStateGaussianStep r A F hF x]
  change ENNReal.ofReal (Real.exp (r * finiteStateGaussianStep r A F x) /
    Real.exp (r * finiteStateGaussianStep r A F x)) = 1
  rw [div_self (Real.exp_ne_zero _), ENNReal.ofReal_one]

private def finiteAction {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (f : ℕ → Field m) : ℝ :=
  ∑ i ∈ Finset.Ico j n, gridMass R a n i *
    (gaussianGrid R g a n i (f i) - gaussianGrid R g a n (i+1) (f (i+1)))

private theorem measurable_finiteAction {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) {Z : Type*} [MeasurableSpace Z] (f : ℕ → Z → Field m)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun z => finiteAction R g a n j (fun i => f i z)) :=
  Finset.measurable_sum _ fun i _ => (((gaussianGrid_lip R g a n i).continuous.measurable.comp (hf i)).sub
    ((gaussianGrid_lip R g a n (i+1)).continuous.measurable.comp (hf (i+1)))).const_mul _

private theorem finiteAction_succ {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) {n j : ℕ} (hj : j < n) (f : ℕ → Field m) :
    finiteAction R g a n j f = finiteAction R g a n (j+1) f +
      gridMass R a n j * (gaussianGrid R g a n j (f j) - gaussianGrid R g a n (j+1) (f (j+1))) := by
  unfold finiteAction
  rw [Finset.sum_eq_sum_Ico_succ_bot hj, add_comm]

private theorem finiteAction_mass_one {m : ℕ} (R : CascadeRow m)
    (hClock : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (a : Level) (n : ℕ) (x : Fin m → ℝ) :
    ∀ j ≤ n, (∫⁻ w, ENNReal.ofReal (Real.exp
      (finiteAction R g a n j (fun i => wienerField R a x w (gridLevel a n i))))
      ∂vectorBrownianMeasure m) = 1 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [finiteAction]
  | of_succ j hj ih =>
      let q := gridLevel a n
      let lo (i : Fin m) := edgeVariance R a (q (j+1)) i
      let hi (i : Fin m) := edgeVariance R a (q j) i
      let future (i : Fin m) (w : Paper.BrownianSample) :=
        Paper.canonicalBrownian (hi i) w - Paper.canonicalBrownian (lo i) w
      let record (i : Fin m) (w : Paper.BrownianSample) (l : ℕ) :=
        Paper.canonicalBrownian (min (edgeVariance R a (q l) i) (lo i)) w
      let P (w : VectorBrownianSample m) := fun i => record i (w i)
      let Z (w : VectorBrownianSample m) : Field m := WithLp.toLp 2 (fun i => future i (w i))
      let X (l : ℕ) (p : Fin m → ℕ → ℝ) : Field m := WithLp.toLp 2 (fun i => x i + p i l)
      have hlo (i : Fin m) : lo i ≤ hi i :=
        Real.toNNReal_le_toNNReal (sub_le_sub_right (hClock i (gridLevel_antitone a n (Nat.le_succ j))) _)
      have hm (i : Fin m) : Measurable (future i) :=
        (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)
      have hr (i : Fin m) : Measurable (record i) :=
        Measurable.of_eval (fun _ => Paper.measurable_canonicalBrownian _)
      have hP : Measurable P := Measurable.of_eval (fun i => (hr i).comp (measurable_pi_apply i))
      have hLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → Field m) := by fun_prop
      have hZ : Measurable Z := hLp.comp (Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i))
      have hX (l : ℕ) : Measurable (X l) := hLp.comp (Measurable.of_eval fun i =>
        measurable_const.add ((measurable_pi_apply l).comp (measurable_pi_apply i)))
      have hiPair (i : Fin m) : IndepFun (future i) (record i) Paper.canonicalBrownianMeasure := by
        let project (p : Iic (lo i) → ℝ) (l : ℕ) :=
          p ⟨min (edgeVariance R a (q l) i) (lo i), min_le_right _ _⟩
        have hproject : Measurable project :=
          Measurable.of_eval (fun l => measurable_pi_apply _)
        exact (indep_scalarBrownian_increment_past _ _ (hlo i)).comp measurable_id hproject
      have hInd : IndepFun Z P (vectorBrownianMeasure m) :=
        (indepFun_finiteProduct (fun _ : Fin m => Paper.canonicalBrownianMeasure)
          future record hm hr hiPair).comp hLp measurable_id
      have hVar (i : Fin m) : hi i - lo i = edgeVariance R (q (j+1)) (q j) i := by
        have ha' : a ≤ q (j+1) := by
          have h := gridLevel_antitone a n (by omega : j+1 ≤ n)
          rw [gridLevel_last a (by omega)] at h
          exact h
        have hq' : q (j+1) ≤ q j := gridLevel_antitone a n (Nat.le_succ j)
        apply NNReal.eq
        rw [NNReal.coe_sub (hlo i)]
        simp only [hi, lo, edgeVariance, Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i ha')),
          Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i (ha'.trans hq'))),
          Real.coe_toNNReal _ (sub_nonneg.mpr (hClock i hq'))]
        ring
      let ρ := (stdGaussian (Field m)).map (diagonalInput (edgeVariance R (q (j+1)) (q j)))
      have hLaw : HasLaw Z ρ (vectorBrownianMeasure m) := by
        apply coordinate_gaussian_law hm
        intro i
        have hdist : nndist (hi i : ℝ) (lo i : ℝ) = hi i - lo i := by
          apply NNReal.eq
          rw [coe_nndist, Real.dist_eq, NNReal.coe_sub (hlo i),
            abs_of_nonneg (sub_nonneg.mpr (show (lo i : ℝ) ≤ (hi i : ℝ) from hlo i))]
        have h := Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_sub (hi i) (lo i)
        convert! h using 1
        congr 1
        exact (hdist.trans (hVar i)).symm
      have hOld (w : VectorBrownianSample m) {l : ℕ} (hl : j+1 ≤ l) :
          X l (P w) = wienerField R a x w (q l) := by
        ext i
        change x i + Paper.canonicalBrownian (min (edgeVariance R a (q l) i) (lo i)) (w i) =
          x i + Paper.canonicalBrownian (edgeVariance R a (q l) i) (w i)
        have hle : edgeVariance R a (q l) i ≤ lo i :=
          Real.toNNReal_le_toNNReal (sub_le_sub_right (hClock i (gridLevel_antitone a n hl)) _)
        rw [min_eq_left hle]
      have hNew (w : VectorBrownianSample m) :
          X (j+1) (P w) + Z w = wienerField R a x w (q j) := by
        rw [hOld w le_rfl]
        ext i
        change (x i + Paper.canonicalBrownian (lo i) (w i)) +
          (Paper.canonicalBrownian (hi i) (w i) - Paper.canonicalBrownian (lo i) (w i)) =
          x i + Paper.canonicalBrownian (hi i) (w i)
        ring
      let prev (p : Fin m → ℕ → ℝ) := finiteAction R g a n (j+1) (fun i => X i p)
      let F := gaussianGrid R g a n j
      let G := gaussianGrid R g a n (j+1)
      let r := gridMass R a n j
      let weight (p : (Fin m → ℕ → ℝ) × Field m) : ℝ≥0∞ :=
        ENNReal.ofReal (Real.exp (prev p.1)) * ENNReal.ofReal
          (Real.exp (r * (F (X (j+1) p.1 + p.2) - G (X (j+1) p.1))))
      have hPrev : Measurable prev := measurable_finiteAction R g a n (j+1) X hX
      have hF : Measurable F := (gaussianGrid_lip R g a n j).continuous.measurable
      have hG : Measurable G := (gaussianGrid_lip R g a n (j+1)).continuous.measurable
      have hWeight : Measurable weight := by unfold weight; fun_prop
      have hPrevEq (w : VectorBrownianSample m) :
          prev (P w) = finiteAction R g a n (j+1) (fun i => wienerField R a x w (q i)) := by
        unfold prev finiteAction
        apply Finset.sum_congr rfl
        intro i hi'
        have hh := (Finset.mem_Ico.mp hi').1
        dsimp only
        rw [hOld w hh, hOld w (by omega)]
      calc
        _ = ∫⁻ w, weight (P w,Z w) ∂vectorBrownianMeasure m := by
          apply lintegral_congr
          intro w
          rw [finiteAction_succ R g a hj, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
          simp only [weight, hPrevEq, hOld w le_rfl]
          rw [← hOld w le_rfl, hNew]
        _ = ∫⁻ p, weight p ∂((vectorBrownianMeasure m).map P).prod ρ := by
          rw [← hLaw.map_eq, ← hInd.symm.map_prod_eq_prod_map_map hP.aemeasurable hZ.aemeasurable,
            lintegral_map hWeight (hP.prodMk hZ)]
        _ = ∫⁻ p, ENNReal.ofReal (Real.exp (prev p)) ∂(vectorBrownianMeasure m).map P := by
          rw [lintegral_prod _ hWeight.aemeasurable]
          apply lintegral_congr
          intro p
          dsimp only [weight]
          have hs : (∫⁻ z, ENNReal.ofReal (Real.exp (r *
              (F (X (j+1) p + z) - G (X (j+1) p)))) ∂ρ) = 1 :=
            gaussian_weight_integral R (q (j+1)) (q j) r
              (gaussianGrid_lip R g a n j) (X (j+1) p)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hs, mul_one]
        _ = 1 := by
          rw [lintegral_map hPrev.exp.ennreal_ofReal hP]
          simp only [hPrevEq]
          exact ih

private def gridIndex (a : Level) (n : ℕ) (q : Level) : ℕ := by
  classical
  exact (Finset.range (n+1)).sup (fun j => if q ≤ gridLevel a n j then j else 0)

private theorem measurable_gridIndex (a : Level) (n : ℕ) : Measurable (gridIndex a n) := by
  classical
  letI : MeasurableSup₂ ℕ := ⟨measurable_of_countable _⟩
  let f (j : ℕ) (q : Level) := if q ≤ gridLevel a n j then j else 0
  have h (j : ℕ) : Measurable (f j) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  have he : gridIndex a n = (Finset.range (n+1)).sup' Finset.nonempty_range_add_one f := by
    funext q
    rw [Finset.sup'_apply, Finset.sup'_eq_sup]
    rfl
  rw [he]
  exact Finset.measurable_range_sup' (fun j _ => h j)

private theorem gridIndex_le (a : Level) (n : ℕ) (q : Level) : gridIndex a n q ≤ n := by
  apply Finset.sup_le
  intro j hj
  split_ifs
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · exact Nat.zero_le _

private theorem le_gridIndex {a q : Level} {n i : ℕ} (hn : i ≤ n) (h : q ≤ gridLevel a n i) :
    i ≤ gridIndex a n q := by
  unfold gridIndex
  classical
  have hh := Finset.le_sup (f := fun j => if q ≤ gridLevel a n j then j else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn))
  simpa only [ite_eq_left h] using hh

private theorem gridIndex_upper (a : Level) (n : ℕ) (q : Level) :
    q ≤ gridLevel a n (gridIndex a n q) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1)) (by simp)
    (fun j => if q ≤ gridLevel a n j then j else 0)
  change gridIndex a n q = _ at hi
  by_cases h : q ≤ gridLevel a n i
  · simpa only [hi, ite_eq_left h] using h
  · rw [hi, ite_eq_right h, gridLevel_zero]
    exact q.property.2

private theorem gridIndex_lt {a q : Level} {n : ℕ} (hn : 0 < n) (h : a < q) :
    gridIndex a n q < n := by
  refine lt_of_le_of_ne (gridIndex_le a n q) ?_
  intro he
  have hh := gridIndex_upper a n q
  rw [he, gridLevel_last a hn] at hh
  exact h.not_ge hh

private theorem gridIndex_lower {a q : Level} {n : ℕ} (hn : 0 < n) (h : a < q) :
    gridLevel a n (gridIndex a n q+1) < q := by
  by_contra! he
  have hh := le_gridIndex (n := n) (gridIndex_lt hn h) he
  omega

private theorem gridIndex_cell {a q : Level} {n i : ℕ} (hi : i < n)
    (hq : q ∈ Ioc (gridLevel a n (i+1)) (gridLevel a n i)) :
    gridIndex a n q = i := by
  apply le_antisymm _ (le_gridIndex hi.le hq.2)
  by_contra! h
  have hh := gridLevel_antitone a n (show i+1 ≤ gridIndex a n q by omega)
  exact hq.1.not_ge ((gridIndex_upper a n q).trans hh)

private theorem gridWidth_tendsto (a : Level) :
    Tendsto (fun n : ℕ => (1-(a:ℝ))/((n:ℝ)+1)) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-(a:ℝ))

private theorem upperGrid_tendsto {a q : Level} (h : a < q) :
    Tendsto (fun n : ℕ => gridLevel a (n+1) (gridIndex a (n+1) q)) atTop (𝓝 q) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(gridWidth_tendsto a).eventually (gt_mem_nhds hε)] with n hn
  rw [Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (q:ℝ) ≤ _ from gridIndex_upper a (n+1) q))]
  have hb := gridIndex_lower (Nat.succ_pos n) h
  have hw := gridLevel_width a (gridIndex_lt (Nat.succ_pos n) h)
  push_cast at hw
  linarith only [hn, hw, show (gridLevel a (n+1) (gridIndex a (n+1) q+1):ℝ) < q from hb]

private theorem lowerGrid_tendsto {a q : Level} (h : a < q) :
    Tendsto (fun n : ℕ => gridLevel a (n+1) (gridIndex a (n+1) q+1)) atTop (𝓝 q) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(gridWidth_tendsto a).eventually (gt_mem_nhds hε)] with n hn
  rw [Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (show (_:ℝ) ≤ (q:ℝ) from (gridIndex_lower (Nat.succ_pos n) h).le))]
  have hb := gridIndex_upper a (n+1) q
  have hw := gridLevel_width a (gridIndex_lt (Nat.succ_pos n) h)
  push_cast at hw
  linarith only [hn, hw, show (q:ℝ) ≤ gridLevel a (n+1) (gridIndex a (n+1) q) from hb]

private theorem potentialAtOne {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (x : Field m) :
    rowPotential R g 1 (WithLp.ofLp x) = terminalPotential R g x := by
  have he := gaussianGrid_error R K hClock hC g (1 : Level) (n := 1) (by decide) x
  have hz : (1 : Level).1 = 1 := rfl
  rw [hz, sub_self, zero_div, mul_zero, abs_nonpos_iff, sub_eq_zero] at he
  rw [← he]
  change stepPotential R (gridLevel 1 1 1) (gridLevel 1 1 0) (gridMass R 1 1 0) (terminalPotential R g) x = _
  rw [gridLevel_zero, gridLevel_last _ (by decide),
    stepPotential_self _ _ _ (terminalPotential_lipschitz R g).continuous.measurable]

private theorem grid_node_error {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) (a : Level) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) (x : Field m) :
    |gaussianGrid R g a n i x - rowPotential R g (gridLevel a n i) (WithLp.ofLp x)| ≤
      (‖fieldEnergyMap m‖^2 * K) * ((1-(a:ℝ))/n) := by
  rcases i with _ | i
  · rw [gridLevel_zero, potentialAtOne R K hClock hC g x]
    simp only [finiteStateGaussianCascade, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr a.property.2) (Nat.cast_nonneg n))
  · have hh := gaussianGrid_error R K hClock hC g (gridLevel a n (i+1)) (Nat.succ_pos i) x
    rw [gaussianGrid_tail R g a hn (Nat.succ_pos i) hi le_rfl, gridLevel_coe a hn hi] at hh
    have he : (1-(1-(1-(a:ℝ))*((i+1:ℕ):ℝ)/n))/((i+1:ℕ):ℝ) = (1-(a:ℝ))/n := by
      field_simp
      ring
    rwa [he] at hh

private theorem grid_sample_tendsto {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hR : AdmissibleRow R) (hC : ∀ i, LipschitzWith K (R.clock i)) (g : Couplings m)
    {a q : Level} (haq : a < q) {f : Level → Field m} (hf : Continuous f) :
    Tendsto (fun n : ℕ => gaussianGrid R g a (n+1) (gridIndex a (n+1) q)
      (f (gridLevel a (n+1) (gridIndex a (n+1) q)))) atTop
        (𝓝 (rowPotential R g q (WithLp.ofLp (f q)))) := by
  have hClock : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  let b (n : ℕ) := gridLevel a (n+1) (gridIndex a (n+1) q)
  have hP : Tendsto (fun n => rowPotential R g (b n) (WithLp.ofLp (f (b n)))) atTop
      (𝓝 (rowPotential R g q (WithLp.ofLp (f q)))) :=
    tendsto_rowPotential_moving R K hR hC g (upperGrid_tendsto haq)
      (.of_forall fun n => gridIndex_upper a (n+1) q) (hf.continuousAt.tendsto.comp (upperGrid_tendsto haq))
  have hErr : Tendsto (fun n : ℕ => gaussianGrid R g a (n+1) (gridIndex a (n+1) q) (f (b n)) -
      rowPotential R g (b n) (WithLp.ofLp (f (b n)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => (‖fieldEnergyMap m‖^2 * K)*((1-(a:ℝ))/((n:ℝ)+1)))
    · exact Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs]
        simpa only [Nat.cast_succ] using grid_node_error R K hClock hC g a (Nat.succ_pos n)
          (gridIndex_le a (n+1) q) (f (b n))
    · simpa only [mul_zero] using (gridWidth_tendsto a).const_mul (‖fieldEnergyMap m‖^2 * (K:ℝ))
  simpa only [sub_add_cancel, zero_add] using hErr.add hP

private theorem parisiCDF_Ioc (μ : Paper.ParisiMeasure) {a b : Level} (hab : a ≤ b) :
    (μ : Measure Level).real (Ioc a b) = Paper.parisiCDF μ b - Paper.parisiCDF μ a := by
  have hDisj : Disjoint (Iic a) (Ioc a b) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  have he := measureReal_union (μ := (μ : Measure Level)) hDisj measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hab] at he
  change _ = ((μ : Measure Level).real (Iic b)) - ((μ : Measure Level).real (Iic a))
  linarith

private theorem integral_gridSample_integrable (μ : Measure Level) [IsFiniteMeasure μ]
    (a : Level) (n : ℕ) (f : ℕ → ℝ) :
    Integrable (fun q => f (gridIndex a n q)) μ := by
  refine (integrable_const (μ := μ) (∑ i ∈ Finset.range (n+1), |f i|)).mono' ?_ ?_
  · exact ((measurable_of_countable (f := f)).comp (measurable_gridIndex a n)).aestronglyMeasurable
  · exact .of_forall fun q => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun i _ => abs_nonneg (f i))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (gridIndex_le a n q)))

private theorem finiteAction_stieltjes {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n : ℕ) (f : ℕ → Field m) :
    ∀ j ≤ n,
      finiteAction R g a (n+1) j f =
        Paper.parisiCDF R.μ a * (gaussianGrid R g a (n+1) j (f j) -
          gaussianGrid R g a (n+1) (n+1) (f (n+1))) +
        ∫ q in Ioc a (gridLevel a (n+1) (j+1)), gaussianGrid R g a (n+1) j (f j) -
          gaussianGrid R g a (n+1) (gridIndex a (n+1) q) (f (gridIndex a (n+1) q))
            ∂(R.μ : Measure Level) := by
  let t := gridLevel a (n+1)
  let v (i : ℕ) := gaussianGrid R g a (n+1) i (f i)
  let s (q : Level) := v (gridIndex a (n+1) q)
  let μ : Measure Level := R.μ
  let p (q : Level) := Paper.parisiCDF R.μ q
  have ht : Antitone t := gridLevel_antitone a (n+1)
  have hLast : t (n+1) = a := gridLevel_last a (Nat.succ_pos n)
  have hInt : Integrable s μ := integral_gridSample_integrable μ a (n+1) v
  have aux : ∀ j ≤ n, finiteAction R g a (n+1) j f =
      p (t (j+1))*v j - p a * v (n+1) - ∫ q in Ioc a (t (j+1)), s q ∂μ := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
        rw [finiteAction_succ R g a (Nat.lt_succ_self n)]
        change (finiteAction R g a (n+1) (n+1) f + p (t (n+1))*(v n-v (n+1))) = _
        simp only [hLast, finiteAction, Finset.Ico_self, Finset.sum_empty, zero_add, Ioc_self,
          setIntegral_empty, sub_zero]
        ring
    | of_succ j hj ih =>
        have h₁ : a ≤ t (j+2) := hLast ▸ ht (by omega : j+2 ≤ n+1)
        have h₂ : t (j+2) ≤ t (j+1) := ht (by omega)
        have he : (∫ q in Ioc a (t (j+1)), s q ∂μ) =
            (∫ q in Ioc a (t (j+2)), s q ∂μ) +
              (p (t (j+1)) - p (t (j+2))) * v (j+1) := by
          rw [← Ioc_union_Ioc_eq_Ioc h₁ h₂, setIntegral_union
            (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc
            hInt.integrableOn hInt.integrableOn]
          congr 1
          rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => v (j+1)) (fun q hq => by
            unfold s
            rw [gridIndex_cell (i := j+1) (by omega : j+1 < n+1) hq]),
            setIntegral_const, smul_eq_mul, parisiCDF_Ioc R.μ h₂]
        rw [finiteAction_succ R g a (by omega : j < n+1), ih, he]
        change _ + p (t (j+1)) * (v j-v (j+1)) = _
        ring
  intro j hj
  have h₁ : a ≤ t (j+1) := hLast ▸ ht (by omega : j+1 ≤ n+1)
  change finiteAction R g a (n+1) j f = p a * (v j-v (n+1)) + ∫ q in Ioc a (t (j+1)), v j-s q ∂μ
  rw [aux j hj, integral_sub (integrable_const _) hInt.integrableOn,
    setIntegral_const, smul_eq_mul, parisiCDF_Ioc R.μ h₁]
  ring

private theorem restrict_freeMeasure_Ioo {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) :
    (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b) =
      (R.μ : Measure Level).restrict (Ioo a b) := by
  classical
  rw [← QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s ⟨hR.1.1.le, hR.1.2.le⟩ hR.2.1,
    Measure.restrict_add, Measure.restrict_smul, restrict_dirac' measurableSet_Ioo]
  have hz : QuantitativePaper.zeroOverlap ∉ Ioo a b := by
    intro h
    exact (not_lt_of_ge a.property.1) (show (a:ℝ) < 0 from h.1)
  simp [hz]

private theorem finiteAction_limit {m : ℕ} (R : CascadeRow m) (K : ℝ≥0)
    (hR : AdmissibleRow R) (hC : ∀ i, LipschitzWith K (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a < b) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (B : ℝ)
    (hB : ∀ n j q, |gaussianGrid R g a n j (wienerField R a x w q)| ≤ B)
    (hU : ∀ q, |rowPotential R g q (edgeField R a x w q)| ≤ B) :
    Tendsto (fun n : ℕ => finiteAction R g a (n+1) (gridIndex a (n+1) b)
      (fun i => wienerField R a x w (gridLevel a (n+1) i))) atTop
      (𝓝 (edgeExponent R a b (g,x) w)) := by
  have hClock : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  let X := wienerField R a x w
  let T (n : ℕ) := gridLevel a (n+1)
  let j (n : ℕ) := gridIndex a (n+1) b
  let L (n : ℕ) := T n (j n+1)
  let V (n : ℕ) (q : Level) :=
    gaussianGrid R g a (n+1) (gridIndex a (n+1) q) (X (T n (gridIndex a (n+1) q)))
  let U (q : Level) := rowPotential R g q (edgeField R a x w q)
  let μ : Measure Level := R.μ
  have hX : Continuous X := continuous_wienerField R a (fun i => (hC i).continuous) x w
  have hUm : Measurable U := (measurable_rowPotential R (fun i => (hC i).continuous.measurable)).comp
    (measurable_const.prodMk (measurable_id.prodMk
      ((show Measurable (WithLp.ofLp : Field m → (Fin m → ℝ)) by fun_prop).comp hX.measurable)))
  have hV (n : ℕ) : Measurable (V n) :=
    (measurable_of_countable (fun i : ℕ => gaussianGrid R g a (n+1) i (X (T n i)))).comp
      (measurable_gridIndex a (n+1))
  have hVt (q : Level) (hq : a < q) : Tendsto (fun n => V n q) atTop (𝓝 (U q)) :=
    grid_sample_tendsto R K hR hC g hq hX
  have hx : X a = WithLp.toLp 2 x := by
    ext i
    simp [X, wienerField, edgeField]
  have hA : Tendsto (fun n : ℕ => gaussianGrid R g a (n+1) (n+1) (X (T n (n+1))))
      atTop (𝓝 (rowPotential R g a x)) := by
    have he (n : ℕ) : X (T n (n+1)) = WithLp.toLp 2 x := by
      rw [show T n (n+1) = a from gridLevel_last a (Nat.succ_pos n), hx]
    simp_rw [he]
    have hn (n : ℕ) := grid_node_error R K hClock hC g a (Nat.succ_pos n)
      le_rfl (WithLp.toLp 2 x)
    simp_rw [gridLevel_last a (Nat.succ_pos _)] at hn
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm'
      (a := fun n : ℕ => (‖fieldEnergyMap m‖^2 * K)*((1-(a:ℝ))/((n:ℝ)+1)))
    · exact .of_forall fun n => by simpa only [Real.norm_eq_abs, Nat.cast_succ] using hn n
    · simpa only [mul_zero] using (gridWidth_tendsto a).const_mul (‖fieldEnergyMap m‖^2 * (K:ℝ))
  have hI : Tendsto (fun n => ∫ q in Ioc a (L n), V n b - V n q ∂μ) atTop
      (𝓝 (∫ q in Ioo a b, U b - U q ∂μ)) := by
    simp_rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*B)
      (fun n => ((measurable_const.sub (hV n)).indicator measurableSet_Ioc).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      exact .of_forall fun q => by
        have hBn : 0 ≤ B := (abs_nonneg _).trans (hB 1 1 a)
        by_cases hq : q ∈ Ioc a (L n)
        · rw [indicator_of_mem hq, Real.norm_eq_abs]
          have h₁ : |V n b| ≤ B := hB (n+1) (j n) (T n (j n))
          have h₂ : |V n q| ≤ B := hB (n+1) (gridIndex a (n+1) q) (T n (gridIndex a (n+1) q))
          exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
        · rw [indicator_of_notMem hq, norm_zero]
          linarith only [hBn]
    · apply Eventually.of_forall
      intro q
      by_cases hq : q ∈ Ioo a b
      · rw [indicator_of_mem hq]
        apply ((hVt b hab).sub (hVt q hq.1)).congr'
        filter_upwards [(lowerGrid_tendsto hab).eventually (Ioi_mem_nhds hq.2)] with n hn
        have hmem : q ∈ Ioc a (L n) := ⟨hq.1, (show q < L n from hn).le⟩
        exact (indicator_of_mem hmem (fun q => V n b - V n q)).symm
      · rw [indicator_of_notMem hq]
        apply tendsto_const_nhds.congr'
        exact .of_forall fun n => (indicator_of_notMem (fun hh : q ∈ Ioc a (L n) =>
          hq ⟨hh.1, hh.2.trans_lt (gridIndex_lower (Nat.succ_pos n) hab)⟩) _).symm
  have hF (n : ℕ) := finiteAction_stieltjes R g a n (fun i => X (T n i)) (j n)
    (Nat.lt_succ_iff.mp (gridIndex_lt (Nat.succ_pos n) hab))
  have he : Paper.parisiCDF R.μ a * (U b - rowPotential R g a x) +
      (∫ q in Ioo a b, U b - U q ∂μ) = edgeExponent R a b (g,x) w := by
    have hInt : IntegrableOn U (Ioo a b) μ :=
      (integrable_const B).mono' hUm.aestronglyMeasurable
        (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hU q)
    rw [integral_sub (integrable_const _) hInt, setIntegral_const, smul_eq_mul]
    have hMass : μ.real (Iic a) + μ.real (Ioo a b) = μ.real (Iio b) := by
      have hDisj : Disjoint (Iic a) (Ioo a b) :=
        disjoint_left.mpr fun _ hx' hy' => hy'.1.not_ge hx'
      rw [← measureReal_union (μ := μ) hDisj measurableSet_Ioo
        (measure_ne_top μ _) (measure_ne_top μ _)]
      congr 1
      ext q
      constructor
      · rintro (ha' | hb')
        · exact ha'.trans_lt hab
        · exact hb'.2
      · intro h
        by_cases hq : q ≤ a
        · exact Or.inl hq
        · exact Or.inr ⟨lt_of_not_ge hq, h⟩
    change Paper.parisiCDF R.μ a + μ.real (Ioo a b) = μ.real (Iio b) at hMass
    unfold edgeExponent
    rw [ite_eq_right hab.ne, restrict_freeMeasure_Ioo R hR a b]
    change _ = μ.real (Iio b) * U b - Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, U q ∂μ
    rw [← hMass]
    ring
  rw [← he]
  exact (((hVt b hab).sub hA).const_mul (Paper.parisiCDF R.μ a)).add hI |>.congr'
    (.of_forall fun n => (hF n).symm)

private def wienerClock {m : ℕ} (R : CascadeRow m) (hC : ∀ i, Continuous (R.clock i))
    (a : Level) (i : Fin m) : C(Level, ℝ≥0) :=
  ⟨fun q => edgeVariance R a q i, continuous_real_toNNReal.comp ((hC i).sub continuous_const)⟩

private def wienerEnvelope {m : ℕ} (R : CascadeRow m) (hC : ∀ i, Continuous (R.clock i))
    (a : Level) (w : VectorBrownianSample m) : ℝ :=
  ∑ i, ‖clockBrownianPath (wienerClock R hC a i) (w i)‖

private theorem wienerField_bound {m : ℕ} (R : CascadeRow m) (hC : ∀ i, Continuous (R.clock i))
    (a q : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    ‖wienerField R a x w q‖ ≤ ‖(WithLp.toLp 2 x : Field m)‖ + wienerEnvelope R hC a w := by
  let v (i : Fin m) := Paper.canonicalBrownian (edgeVariance R a q i) (w i)
  have he : wienerField R a x w q =
      (WithLp.toLp 2 x : Field m) + ∑ i : Fin m, v i • EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [wienerField, edgeField, edgeVariance, v]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add (le_refl _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := (clockBrownianPath (wienerClock R hC a i) (w i)).norm_coe_le_norm q
  change ‖v i‖ ≤ ‖clockBrownianPath (wienerClock R hC a i) (w i)‖ at h
  simpa only [norm_smul, PiLp.norm_single, norm_one, mul_one] using h

private theorem exp_wienerEnvelope_integrable {m : ℕ} (R : CascadeRow m) (K : ℝ≥0) (hK : 0 < K)
    (hClock : ∀ i, Monotone (R.clock i)) (hC : ∀ i, LipschitzWith K (R.clock i))
    (a : Level) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun w => Real.exp (c * wienerEnvelope R (fun i => (hC i).continuous) a w))
      (vectorBrownianMeasure m) := by
  let A (i : Fin m) := wienerClock R (fun i => (hC i).continuous) a i
  let β := Real.sqrt (K:ℝ)
  have hβ : 0 < β := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hK)
  have hβ' : (β^2).toNNReal = K := by simp [β, Real.sq_sqrt K.coe_nonneg]
  have hA (i : Fin m) (q : Level) : A i q ≤ K := by
    by_cases h : a ≤ q
    · apply NNReal.coe_le_coe.mp
      exact (edgeVariance_le R K hC h i).trans (by
        have hdiff : (q:ℝ)-a ≤ 1 := by linarith [q.property.2, a.property.1]
        simpa using mul_le_mul_of_nonneg_left hdiff K.coe_nonneg)
    · change (R.clock i q-R.clock i a).toNNReal ≤ K
      rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr (hClock i (le_of_not_ge h)))]
      exact zero_le
  have hi (i : Fin m) : Integrable (fun w => Real.exp (c * ‖clockBrownianPath (A i) w‖))
      Paper.canonicalBrownianMeasure := by
    let H (f : C(Level,ℝ)) := Real.exp (c * ‖f‖)
    have hH : Measurable H := by unfold H; fun_prop
    apply (integrable_map_measure hH.aestronglyMeasurable (measurable_clockBrownianPath _).aemeasurable).mp
    rw [clockBrownianPath_rescaling_law β hβ.ne' (A i)]
    apply (integrable_map_measure hH.aestronglyMeasurable
      (measurable_rescaledClockBrownianPath β (A i)).aemeasurable).mpr
    apply (integrable_exp_norm_canonicalBrownianPath (c*β)).mono'
      (hH.comp (measurable_rescaledClockBrownianPath β (A i))).aestronglyMeasurable
    exact .of_forall fun w => by
      change ‖Real.exp (c * ‖rescaledClockBrownianPath β (A i) w‖)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc
      apply (ContinuousMap.norm_le _ (mul_nonneg hβ.le (norm_nonneg _))).mpr
      intro q
      let t := A i q / K
      have ht : t ≤ 1 := (div_le_one₀ hK).mpr (hA i q)
      let s : Level := ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩
      have hnorm := (Paper.canonicalBrownianPath w).norm_coe_le_norm s
      have hs : Paper.canonicalBrownianPath w s = Paper.canonicalBrownian t w := by
        change Paper.canonicalBrownian (↑t : ℝ).toNNReal w = _
        rw [Real.toNNReal_coe]
      rw [hs] at hnorm
      change ‖β * Paper.canonicalBrownian (A i q / (β^2).toNNReal) w‖ ≤ _
      rw [hβ', norm_mul, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left hnorm hβ.le
  have hp := Integrable.fintype_prod hi
  simpa only [wienerEnvelope, vectorBrownianMeasure, A, Finset.mul_sum, Real.exp_sum] using hp

private theorem finiteAction_bound {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n : ℕ) (f : ℕ → Field m) (B : ℝ) (hB : ∀ i, |gaussianGrid R g a (n+1) i (f i)| ≤ B)
    {j : ℕ} (hj : j ≤ n) : |finiteAction R g a (n+1) j f| ≤ 4*B := by
  let S := Ioc a (gridLevel a (n+1) (j+1))
  let v (i : ℕ) := gaussianGrid R g a (n+1) i (f i)
  let μ : Measure Level := R.μ
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [finiteAction_stieltjes R g a n f j hj]
  change |Paper.parisiCDF R.μ a*(v j-v (n+1)) + ∫ q in S, v j-v (gridIndex a (n+1) q) ∂μ| ≤ _
  have hM : (μ.restrict S).real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_le_one
  have hI : |∫ q in S, v j-v (gridIndex a (n+1) q) ∂μ| ≤ 2*B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 2*B) (.of_forall fun q => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      have h₁ : |v j| ≤ B := hB j
      have h₂ : |v (gridIndex a (n+1) q)| ≤ B := hB _
      exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
    · simpa using mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) h₀)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg R.μ a)]
  have hA : |v j-v (n+1)| ≤ 2*B := by
    have h₁ : |v j| ≤ B := hB j
    have h₂ : |v (n+1)| ≤ B := hB (n+1)
    exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
  have hP := (mul_le_of_le_one_left (abs_nonneg (v j-v (n+1))) (Paper.parisiCDF_le_one R.μ a)).trans hA
  linarith

private theorem freshEdge_probability {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b) (x : Fin m → ℝ) :
    IsProbabilityMeasure (freshEdge R g a b x) := by
  constructor
  rw [freshEdge, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ w, ENNReal.ofReal (Real.exp (edgeExponent R a b (g,x) w)) ∂vectorBrownianMeasure m) = 1
  rcases hab.eq_or_lt with he | hab
  · subst b
    simp [edgeExponent, lintegral_const]
  have hClock : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  choose constants hconstants using (fun i => (hR.2.2.2 i).2.2)
  let K : ℝ≥0 := 1 + ∑ i, constants i
  have hK : 0 < K := by unfold K; positivity
  have hC (i : Fin m) : LipschitzWith K (R.clock i) := (hconstants i).weaken
    ((Finset.single_le_sum (fun j _ => show 0 ≤ constants j from zero_le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  let c := ‖fieldEnergyMap m‖
  let B₀ := gaussianGridBound R g K + c * ‖(WithLp.toLp 2 x : Field m)‖
  let V := wienerEnvelope R (fun i => (hC i).continuous) a
  let B (w : VectorBrownianSample m) := B₀ + c * V w
  have hG (w : VectorBrownianSample m) (n j : ℕ) (q : Level) :
      |gaussianGrid R g a n j (wienerField R a x w q)| ≤ B w := by
    refine (gaussianGrid_abs_le R K hClock hC g a n j _).trans ?_
    have h := mul_le_mul_of_nonneg_left (wienerField_bound R (fun i => (hC i).continuous) a q x w)
      (norm_nonneg (fieldEnergyMap m))
    unfold B B₀ c V
    linarith only [h]
  have hU (w : VectorBrownianSample m) (q : Level) :
      |rowPotential R g q (edgeField R a x w q)| ≤ B w := by
    refine (rowPotential_abs_le R K hClock hC g q (wienerField R a x w q)).trans ?_
    have h := mul_le_mul_of_nonneg_left (wienerField_bound R (fun i => (hC i).continuous) a q x w)
      (norm_nonneg (fieldEnergyMap m))
    unfold B B₀ c V
    linarith only [h]
  let A (n : ℕ) (w : VectorBrownianSample m) := finiteAction R g a (n+1) (gridIndex a (n+1) b)
    (fun i => wienerField R a x w (gridLevel a (n+1) i))
  have hA (n : ℕ) : Measurable (A n) :=
    measurable_finiteAction _ _ _ _ _ _ (fun i => measurable_wienerField _ _ _ _)
  have hmass (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (Real.exp (A n w)) ∂vectorBrownianMeasure m) = 1 :=
    finiteAction_mass_one R hClock g a (n+1) x _ (gridIndex_le a (n+1) b)
  have hExp : Integrable (fun w => Real.exp (4 * B w)) (vectorBrownianMeasure m) := by
    have hi := (exp_wienerEnvelope_integrable R K hK hClock hC a (4*c) (by unfold c; positivity)).const_mul
      (Real.exp (4*B₀))
    convert hi using 1
    funext w
    rw [← Real.exp_add]
    unfold B V
    ring
  have hLim : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (Real.exp (A n w)) ∂vectorBrownianMeasure m)
    atTop (𝓝 (∫⁻ w, ENNReal.ofReal (Real.exp (edgeExponent R a b (g,x) w)) ∂vectorBrownianMeasure m)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun w => ENNReal.ofReal (Real.exp (4*B w)))
      (fun n => (hA n).exp.ennreal_ofReal) ?_ ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro w
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (finiteAction_bound R g a n _ (B w)
        (fun i => hG w (n+1) i _) (Nat.lt_succ_iff.mp (gridIndex_lt (Nat.succ_pos n) hab)))
    · rw [← ofReal_integral_eq_lintegral_ofReal hExp (.of_forall fun _ => Real.exp_nonneg _)]
      exact ENNReal.ofReal_ne_top
    · exact .of_forall fun w => (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
        (finiteAction_limit R K hR hC g hab x w (B w) (hG w) (hU w))
  simp_rw [hmass] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

end EdgeNormalization

public theorem pruneToLabelSpan_of_deps : PruneToLabelSpanStatement := by
  apply pruneToLabelSpan_of_edgeProbability
  exact fun _ R hR g _ _ x hab => freshEdge_probability R hR g hab x

end SKUpper
