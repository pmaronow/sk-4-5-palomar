module
public import SX.Short.Statements.Weights
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatFarFubini
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open UpperFlank Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine
open Heat.CompactShape Heat.CompactTree Cavity History Thermal

noncomputable section

private theorem regular_rpow {F : Times → ℝ} (hF : Regular F)
    (hF₀ : ∀ σ, 0 ≤ F σ) {p : ℝ} (hp : 0 ≤ p) :
    Regular (fun σ => F σ ^ p) := by
  obtain ⟨C, hC, hbound⟩ := hF.bound
  refine ⟨(Real.continuous_rpow_const hp).measurable.comp hF.meas,
    C ^ p, Real.rpow_nonneg hC p, fun σ => ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF₀ σ) p)]
  have hFC : F σ ≤ C := by simpa [Real.norm_of_nonneg (hF₀ σ)] using hbound σ
  exact Real.rpow_le_rpow (hF₀ σ) hFC hp

private theorem integral_rpow_product_le {α : Type} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F G : α → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hF₀ : ∀ x, 0 ≤ F x) (hG₀ : ∀ x, 0 ≤ G x)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∫ x, F x ^ (1 / p) * G x ^ (1 / q) ∂μ) ≤
      (∫ x, F x ∂μ) ^ (1 / p) * (∫ x, G x ∂μ) ^ (1 / q) := by
  let f := fun x => F x ^ (1 / p)
  let g := fun x => G x ^ (1 / q)
  have hf₀ (x) : 0 ≤ f x := Real.rpow_nonneg (hF₀ x) _
  have hg₀ (x) : 0 ≤ g x := Real.rpow_nonneg (hG₀ x) _
  have hfp (x) : f x ^ p = F x := by
    dsimp [f]
    rw [← Real.rpow_mul (hF₀ x), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hgp (x) : g x ^ q = G x := by
    dsimp [g]
    rw [← Real.rpow_mul (hG₀ x), one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hfM : AEStronglyMeasurable f μ := (hF.aemeasurable.pow_const _).aestronglyMeasurable
  have hgM : AEStronglyMeasurable g μ := (hG.aemeasurable.pow_const _).aestronglyMeasurable
  have hfLp : MemLp f (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hfM (by simp [hpq.pos]) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, Real.norm_of_nonneg (hf₀ _), hfp] using hF
  have hgLp : MemLp g (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff hgM (by simp [hpq.symm.pos]) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg, Real.norm_of_nonneg (hg₀ _), hgp] using hG
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun x => hf₀ x) (.of_forall fun x => hg₀ x) hfLp hgLp
  simpa only [f, g, Real.norm_of_nonneg (hf₀ _), Real.norm_of_nonneg (hg₀ _), hfp, hgp] using hh

private theorem integrateSlots_rpow_product_le
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    {F G : Times → ℝ} (hF : Regular F)
    (hG : Regular G) (hF₀ : ∀ σ, 0 ≤ F σ) (hG₀ : ∀ σ, 0 ≤ G σ)
    {p q : ℝ} (hpq : p.HolderConjugate q) (σ : Times) :
    integrateSlots ν (fun τ => F τ ^ (1 / p) * G τ ^ (1 / q)) l σ ≤
      (integrateSlots ν F l σ) ^ (1 / p) * (integrateSlots ν G l σ) ^ (1 / q) := by
  induction l generalizing σ with
  | nil => exact le_rfl
  | cons u l ih =>
    have hpInv : 0 ≤ 1 / p := div_nonneg (by norm_num) hpq.pos.le
    have hqInv : 0 ≤ 1 / q := div_nonneg (by norm_num) hpq.symm.pos.le
    let A (τ : Times) := integrateSlots ν F l τ
    let B (τ : Times) := integrateSlots ν G l τ
    let H (τ : Times) := integrateSlots ν
      (fun ρ => F ρ ^ (1 / p) * G ρ ^ (1 / q)) l τ
    have hAreg : Regular A := by
      simpa only [A] using hF.integrateSlots ν l
    have hBreg : Regular B := by
      simpa only [B] using hG.integrateSlots ν l
    have hABreg : Regular (fun r => A r ^ (1 / p) * B r ^ (1 / q)) := by
      exact regular_mul
        (regular_rpow hAreg (fun τ => integrateSlots_nonneg ν l F hF₀ τ) hpInv)
        (regular_rpow hBreg (fun τ => integrateSlots_nonneg ν l G hG₀ τ) hqInv)
    have hpoint (r : ClockLevel) :
        H (Function.update σ u r) ≤
          A (Function.update σ u r) ^ (1 / p) * B (Function.update σ u r) ^ (1 / q) := by
      exact ih (Function.update σ u r)
    have hstep := integral_mono_of_nonneg
      (.of_forall fun r => integrateSlots_nonneg ν l
        (fun τ => F τ ^ (1 / p) * G τ ^ (1 / q))
        (fun τ => mul_nonneg (Real.rpow_nonneg (hF₀ τ) _) (Real.rpow_nonneg (hG₀ τ) _))
        (Function.update σ u r))
      (hABreg.integrable (ν := ν) σ u) (.of_forall hpoint)
    have hhold := integral_rpow_product_le
      (hAreg.integrable (ν := ν) σ u) (hBreg.integrable (ν := ν) σ u)
      (fun r => integrateSlots_nonneg ν l F hF₀ (Function.update σ u r))
      (fun r => integrateSlots_nonneg ν l G hG₀ (Function.update σ u r)) hpq
    rw [integrateSlots, integrateSlots, integrateSlots]
    exact hstep.trans hhold

private theorem slot_holder (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    {wt ft fp fr : Times → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hw : Regular wt) (hft : Regular ft) (hfp : Regular fp)
    (hw0 : ∀ σ, 0 ≤ wt σ) (hft0 : ∀ σ, 0 ≤ ft σ) (hfp0 : ∀ σ, 0 ≤ fp σ)
    (hfr0 : ∀ σ, 0 ≤ fr σ) (hle : ∀ σ, fr σ ≤ ft σ ^ (1 / p) * fp σ ^ (1 / q)) :
    integrateSlots ν (fun σ => wt σ * fr σ) L id ≤
      (integrateSlots ν (fun σ => wt σ * ft σ) L id) ^ (1 / p) *
        (integrateSlots ν (fun σ => wt σ * fp σ) L id) ^ (1 / q) := by
  have hF := regular_mul hw hft
  have hG := regular_mul hw hfp
  have hF0 (σ : Times) : 0 ≤ wt σ * ft σ := mul_nonneg (hw0 σ) (hft0 σ)
  have hG0 (σ : Times) : 0 ≤ wt σ * fp σ := mul_nonneg (hw0 σ) (hfp0 σ)
  have hpInv : 0 ≤ 1 / p := div_nonneg (by norm_num) hpq.pos.le
  have hqInv : 0 ≤ 1 / q := div_nonneg (by norm_num) hpq.symm.pos.le
  have hsum : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  have hpt (σ : Times) : wt σ * fr σ ≤
      (wt σ * ft σ) ^ (1 / p) * (wt σ * fp σ) ^ (1 / q) := by
    rw [Real.mul_rpow (hw0 σ) (hft0 σ), Real.mul_rpow (hw0 σ) (hfp0 σ)]
    have hsplit : wt σ = wt σ ^ (1 / p) * wt σ ^ (1 / q) := by
      rw [← Real.rpow_add' (hw0 σ) (by rw [hsum]; norm_num), hsum, Real.rpow_one]
    calc wt σ * fr σ ≤ wt σ * (ft σ ^ (1 / p) * fp σ ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left (hle σ) (hw0 σ)
      _ = (wt σ ^ (1 / p) * wt σ ^ (1 / q)) * (ft σ ^ (1 / p) * fp σ ^ (1 / q)) := by
          rw [← hsplit]
      _ = _ := by ring
  have hreg : Regular (fun σ => (wt σ * ft σ) ^ (1 / p) * (wt σ * fp σ) ^ (1 / q)) :=
    regular_mul (regular_rpow hF hF0 hpInv) (regular_rpow hG hG0 hqInv)
  exact (integrateSlots_mono ν L _ _ (fun σ => mul_nonneg (hw0 σ) (hfr0 σ)) hreg hpt id).trans
    (integrateSlots_rpow_product_le ν L hF hG hF0 hG0 hpq id)

private theorem outer_holder {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    {It Ip Ir : Z → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hIt : Integrable It χ) (hIp : Integrable Ip χ) (hIr : AEStronglyMeasurable Ir χ)
    (hpt : ∀ᵐ z ∂χ, 0 ≤ Ir z ∧ Ir z ≤ |It z| ^ (1 / p) * |Ip z| ^ (1 / q)) :
    Integrable Ir χ ∧ listAbs χ Ir ≤ (listAbs χ It) ^ (1 / p) * (listAbs χ Ip) ^ (1 / q) := by
  have hpInv : 0 ≤ 1 / p := div_nonneg (by norm_num) hpq.pos.le
  have hqInv : 0 ≤ 1 / q := div_nonneg (by norm_num) hpq.symm.pos.le
  have hsum : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  let g := fun z => |It z| ^ (1 / p) * |Ip z| ^ (1 / q)
  have hgM : AEStronglyMeasurable g χ :=
    ((hIt.aemeasurable.abs.pow_const _).mul (hIp.aemeasurable.abs.pow_const _)).aestronglyMeasurable
  have hgle (z : Z) : ‖g z‖ ≤ |It z| + |Ip z| := by
    have h0 : 0 ≤ g z := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg h0]
    have hy := Real.geom_mean_le_arith_mean2_weighted hpInv hqInv (abs_nonneg (It z))
      (abs_nonneg (Ip z)) hsum
    have h1 : 1 / p * |It z| ≤ |It z| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h2 : 1 / q * |Ip z| ≤ |Ip z| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    exact hy.trans (by linarith)
  have hgI : Integrable g χ :=
    Integrable.mono' (hIt.abs.add hIp.abs) hgM (.of_forall hgle)
  have hrI : Integrable Ir χ := by
    refine Integrable.mono' hgI hIr ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  refine ⟨hrI, ?_⟩
  unfold listAbs
  calc (∫ z, |Ir z| ∂χ) ≤ ∫ z, g z ∂χ := by
        apply integral_mono_ae hrI.abs hgI
        filter_upwards [hpt] with z hz
        rw [abs_of_nonneg hz.1]
        exact hz.2
    _ ≤ _ := integral_rpow_product_le hIt.abs hIp.abs (fun z => abs_nonneg _)
        (fun z => abs_nonneg _) hpq

private theorem namedEval_nonneg {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (F : (Name O → Configuration D.N) → ℝ) (hF : ∀ ω, 0 ≤ F ω) :
    0 ≤ T.namedEval (trialCompleted D ht) D.profile.val D.s F := by
  unfold CompactTree.namedEval
  exact integral_nonneg fun _ => hF _

private theorem namedEval_abs_le {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (F : (Name O → Configuration D.N) → ℝ) {C : ℝ}
    (hF : ∀ ω, |F ω| ≤ C) :
    |T.namedEval (trialCompleted D ht) D.profile.val D.s F| ≤ C := by
  let U := (shapeOf T).1
  let P := spinLaw (trialCompleted D ht) D.profile.val D.s U (shapeOf T).2
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  unfold CompactTree.namedEval
  change |∫ z, F (readName U z) ∂P| ≤ C
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (.of_forall fun z => (show ‖F (readName U z)‖ ≤ C from hF _))
  rw [probReal_univ, mul_one] at h
  exact h

private theorem namedEval_pair_holder {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O))
    (F G : (Name O → Configuration D.N) → ℝ)
    {p P : ℝ} (hpq : p.HolderConjugate (P / 2)) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => |F y| * (G y) ^ 2) ≤
      (T.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => |F y| ^ p)) ^ (1 / p) *
      (T.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => |G y| ^ P)) ^
        (1 / (P / 2)) := by
  let U := (shapeOf T).1
  let Q := spinLaw (trialCompleted D ht) D.profile.val D.s U (shapeOf T).2
  let f (z : Outcome (Configuration D.N) U) := |F (readName U z)| ^ p
  let g (z : Outcome (Configuration D.N) U) := |G (readName U z)| ^ P
  let h (z : Outcome (Configuration D.N) U) :=
    |F (readName U z)| * (G (readName U z)) ^ 2
  let _ : IsProbabilityMeasure Q := spinLaw_probability _ _ _ _ _
  let _ := outcomeFintype (S := Configuration D.N) U
  let _ := outcomeSingleton (S := Configuration D.N) U
  have hf : Integrable f Q := Integrable.of_finite
  have hg : Integrable g Q := Integrable.of_finite
  have hh := integral_rpow_product_le hf hg (fun _ => by positivity) (fun _ => by positivity) hpq
  unfold CompactTree.namedEval
  change (∫ z, h z ∂Q) ≤ (∫ z, f z ∂Q) ^ (1 / p) * (∫ z, g z ∂Q) ^ (1 / (P / 2))
  have hP : P ≠ 0 := by
    have := hpq.symm.pos
    intro h0; rw [h0] at this; norm_num at this
  have hFroot (z : Outcome (Configuration D.N) U) :
      (|F (readName U z)| ^ p) ^ (1 / p) = |F (readName U z)| := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    have e : p * (1 / p) = 1 := by field_simp [ne_of_gt hpq.pos]
    rw [e, Real.rpow_one]
  have hGroot (z : Outcome (Configuration D.N) U) :
      (|G (readName U z)| ^ P) ^ (1 / (P / 2)) = (G (readName U z)) ^ 2 := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    have e : P * (1 / (P / 2)) = 2 := by field_simp
    rw [e, Real.rpow_two, sq_abs]
  simpa only [h, f, g, hFroot, hGroot] using hh

private abbrev prescribed {h : ℕ} (t : JointTimes h) := List.ofFn t.1 ++ [t.2]

private theorem mem_prescribed {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ prescribed t ↔ ∃ i, q = ShortPanel.localMark t i := by
  simp only [prescribed, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩

private theorem fold_clock_at {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (hi : Function.Injective c.v) (i : Fin h) (l : List (Fin h)) (σ : Times)
    (hm : i ∈ l ∨ σ (c.v i) = t.1 i) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t.1 j)) σ) (c.v i) = t.1 i := by
  induction l generalizing σ with
  | nil => simpa using hm
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases h : i = j
    · subst j
      exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne (fun he => h (hi he))]
      simpa only [List.mem_cons, h, false_or] using hm

private theorem clock_stamp {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (i : Option (Fin h)) :
    c.clock t σ (ShortPanel.localMark (c.v, c.p) i) = ShortPanel.localMark t i := by
  have hmem (i : Option (Fin h)) : ShortPanel.localMark (c.v, c.p) i ∈ prescribed (c.v, c.p) :=
    (mem_prescribed _ _).2 ⟨i, rfl⟩
  have hi (i : Option (Fin h)) := c.interior _ (hmem i)
  have hvp (j : Fin h) : c.v j < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (by simp)
  have hinj : Function.Injective c.v := by
    have hv := List.pairwise_ofFn.mp (List.pairwise_append.mp c.ordered).1
    intro j k he
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact ((hv hjk).ne he).elim
    · exact hjk
    · exact ((hv hjk).ne he.symm).elim
  have h0 : ShortPanel.localMark (c.v, c.p) i ≠ 0 := (hi i).1.ne'
  have h1 : ShortPanel.localMark (c.v, c.p) i ≠ 1 := (hi i).2.ne
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0]
  cases i with
  | none => exact Function.update_self _ _ _
  | some j =>
    change Function.update ((List.finRange h).foldl
      (fun τ i => Function.update τ (c.v i) (t.1 i)) σ : Times) c.p t.2 (c.v j) = t.1 j
    rw [Function.update_of_ne (hvp j).ne]
    exact fold_clock_at c t hinj j _ σ (Or.inl (List.mem_finRange j))

private theorem clock_top {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := Function.update_self _ _ _

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (by norm_num : (0 : ClockLevel) ≠ 1), Function.update_self]

private theorem comb_weak {X : Type} (x y : X) (p : Level) (γ : Times)
    (l : List (Level × X × X)) (a : Level)
    (h : List.Pairwise (· ≤ ·) (a :: (l.map (γ ∘ Prod.fst) ++ [γ p]))) :
    Deletion.Ordered a ((combTree x y p l).retimeClocks γ) := by
  induction l generalizing a with
  | nil =>
    have hp : a ≤ γ p := by simpa using h
    simp [comb_empty, Scalar.scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
      twig, Deletion.Ordered, Deletion.OrderedForest, hp]
  | cons z l ih =>
    obtain ⟨q, c, d⟩ := z
    have hq : a ≤ γ q := (List.pairwise_cons.mp h).1 _ (by simp)
    have hl := (List.pairwise_cons.mp h).2
    rw [comb_cons]
    exact ⟨hq, trivial, trivial, ih (γ q) hl, trivial⟩

mutual
  private theorem step_weak {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {S : Step (CompactTree X)} (hS : S ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.Ordered (σ a) (S.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · trivial
      · have ha : σ a < σ u := (show σ u ∈ Ioc (σ a) 1 from h).1
        exact ⟨ha.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hS
      rcases hS with ⟨S, hS, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_weak σ x u p cs hS hT.2 h⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have ha : σ u ∈ Ioo (σ a) (σ p) := h
        exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_weak {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {S : Step (CompactForest X)} (hS : S ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (S.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hS
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · exact ⟨step_weak σ x u a T hS hT.1 h, hT.2⟩
      · exact ⟨hT.1, forest_step_weak σ x u a cs hS hT.2 h⟩
  termination_by structural cs
end

private theorem route_weak {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[], T⟩ := by simpa [routes] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hRS
    exact ih (R := R') hR' (step_weak σ x u a T hS hT (h _ List.mem_cons_self))
      (fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ prescribed t := by
  unfold jointTree
  rw [comb_forks]
  simp [prescribed, jointPast, List.map_ofFn, Function.comp_def]

private theorem panel_ordered {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (hl : c.legal R t σ) :
    Deletion.Ordered 0 (c.tree R t σ) := by
  let γ := c.clock t σ
  have hp : γ c.p = t.2 := clock_stamp c t σ none
  have hv (i : Fin h) : γ (c.v i) = t.1 i := clock_stamp c t σ (some i)
  have he : (jointPast c.v).map (γ ∘ Prod.fst) = List.ofFn t.1 := by
    simp only [jointPast, List.map_ofFn, Function.comp_def, hv]
  have hOld : Deletion.Ordered 0 ((jointTree (c.v, c.p)).retimeClocks γ) :=
    comb_weak _ _ c.p γ _ 0 (by
      rw [he, hp]
      exact List.pairwise_cons.mpr ⟨fun q _ => q.property.1, ht⟩)
  have hz : γ 0 = 0 := clock_zero c t σ
  exact hz ▸ route_weak γ hR (hz.symm ▸ hOld) hl

private theorem measurable_clock {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    Measurable (fun p : Z × Times => c.clock (t p.1) p.2) := by
  have upd {q : ClockLevel} {v : Z × Times → ClockLevel} {g : Z × Times → Times}
      (hg : Measurable g) (hv : Measurable v) :
      Measurable (fun p => Function.update (g p) q (v p)) :=
    (measurable_update' (a := q)).comp (hg.prodMk hv)
  have fold (l : List (Fin h)) (g : Z × Times → Times) (hg : Measurable g) :
      Measurable (fun p : Z × Times =>
        l.foldl (fun τ i => Function.update τ (c.v i) ((t p.1).1 i)) (g p)) := by
    induction l generalizing g with
    | nil => exact hg
    | cons i l ih => exact ih _ (upd hg ((ht (some i)).comp measurable_fst))
  exact upd (upd (upd (fold _ _ measurable_snd) ((ht none).comp measurable_fst))
    measurable_const) measurable_const

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay | join => simp [Draw.Allows]
    | birth q a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply q))
  unfold Route.allowed
  induction R.draws with
  | nil => simp
  | cons d l ih =>
    simp only [List.forall_mem_cons, Set.ofPred_and]
    exact (hd d).inter ih

private theorem centered_bound (D : Trial) (q : Level) (v w : Configuration D.N) :
    |overlap D.N v w - expectedSelfOverlap D q| ≤ 2 := by
  have h := abs_vectorOverlap_le_one D.positiveSize v w
  have hm := Path.mean01 D q
  exact (abs_sub _ _).trans ((add_le_add h ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))

private theorem marked_bound {O : Type} (D : Trial) (T : CompactTree (Name O)) (i : ℕ)
    (ω : Name O → Configuration D.N) : |markedFluctuation D i T ω| ≤ 2 := by
  unfold markedFluctuation
  split
  · norm_num
  · exact centered_bound D _ _ _

private theorem measurable_center (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem measurable_marked {Y O : Type} [MeasurableSpace Y] (D : Trial)
    (T : CompactTree (Name O)) (γ : Y → Times) (hγ : Measurable γ)
    (h₁ : ∀ y, γ y 1 = 1) (i : ℕ) (ω : Name O → Configuration D.N) :
    Measurable (fun y => markedFluctuation D i (T.retimeClocks (γ y)) ω) := by
  have he (y : Y) : markedFluctuation D i (T.retimeClocks (γ y)) ω =
      if T.shareLeaf (mark i false) (mark i true) then 0 else
        atPair i ω - expectedSelfOverlap D (γ y (T.sharedLevel (mark i false) (mark i true))) := by
    unfold markedFluctuation
    rw [propext (retime_shareLeaf _ _ _ _), retime_sharedLevel _ (h₁ y)]
  simp_rw [he]
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub ((measurable_center D).comp ((measurable_pi_apply _).comp hγ))

private abbrev PanelSpins {s : ShortScope} {n : ℕ} (x : ShortCase s n) (h : ℕ) :=
  Name (JointName h) → Configuration x.D.N

private def masked {s : ShortScope} {n h a : ℕ} {x : ShortCase s n} {Z : Type}
    (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h) (t : Z → JointTimes h)
    (Φ : Z × Times → PanelSpins x h → ℝ) (p : Z × Times) : ℝ :=
  if c.legal R (t p.1) p.2 then
    (c.tree R (t p.1) p.2).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s (Φ p)
  else 0

private theorem representative {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (f : ShortFrame x) (c : ShortPanel h a)
    (R : ShortRoute h) (hR : R ∈ c.rs) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i))
    (Φ : Z × Times → PanelSpins x h → ℝ) (hm : ∀ ω, Measurable (fun p => Φ p ω)) :
    ∃ P : Z × Times → ℝ, Measurable P ∧
      ∀ z, (prescribed (t z)).Pairwise (· ≤ ·) →
        ∀ σ, P (z, σ) = masked f c R t Φ (z, σ) := by
  let γ (p : Z × Times) := c.clock (t p.1) p.2
  let H (p : Z × Times) : EndpointObservable x.D.N (Name (JointName h)) :=
    fun T _ ω => Φ p (readName T ω)
  let E (p : Z × Times) :=
    endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id (H p)
      (R.tree.retimeClocks (γ p))
  have hγ : Measurable γ := measurable_clock c t ht
  have hH : ∀ T ω, Measurable (fun p : (Z × Times) × clocks T => H p.1 T p.2 ω) :=
    fun T ω => (hm (readName T ω)).comp measurable_fst
  have hE : Measurable E :=
    (times_family_eval _ (endpointValue_family_measurable _ _ _ H hH) R.tree).comp
      (measurable_id.prodMk hγ)
  have hLegal : MeasurableSet {p : Z × Times | c.legal R (t p.1) p.2} :=
    (measurable_allowed R).preimage hγ
  refine ⟨fun p => if c.legal R (t p.1) p.2 then E p else 0,
    Measurable.ite hLegal hE measurable_const, ?_⟩
  intro z hz σ
  simp only [masked]
  split_ifs with h
  · have ho := panel_ordered c R hR (t z) σ hz h
    let T := c.tree R (t z) σ
    let S := (shapeOf T).1
    let q := (shapeOf T).2
    let D := trialCompleted x.D f.ht.1
    change (∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S
        (mapClocks id S (CompactShape.clip 0 S q))) =
      ∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S q
    have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
    rw [he, mapClocks_id]
  · rfl

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private theorem holder_exp (u : ShortRun x Z) (w : Word) :
    (u.testExp w).HolderConjugate (u.pairExp w / 2) := by
  unfold ShortRun.testExp ShortRun.pairExp
  split_ifs
  · rw [Real.holderConjugate_iff]; norm_num
  · rw [Real.holderConjugate_iff]; norm_num

private theorem pointwise (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (b : Bool) (j : ℕ)
    (z : Z) (σ : Times) :
    0 ≤ u.testOnly f w c R b z σ ∧ 0 ≤ u.powerOnly f w c R b j z σ ∧
      0 ≤ u.readPair f w c R b j z σ ∧
      u.readPair f w c R b j z σ ≤ (u.testOnly f w c R b z σ) ^ (1 / u.testExp w) *
        (u.powerOnly f w c R b j z σ) ^ (1 / (u.pairExp w / 2)) := by
  unfold ShortRun.testOnly ShortRun.powerOnly ShortRun.readPair
  dsimp only
  split_ifs with hl
  · refine ⟨namedEval_nonneg _ _ _ _ (fun _ => by positivity),
      namedEval_nonneg _ _ _ _ (fun _ => by positivity),
      namedEval_nonneg _ _ _ _ (fun _ => by positivity), ?_⟩
    exact namedEval_pair_holder x.D f.ht.1 _ _ _ (holder_exp u w)
  · exact ⟨le_rfl, le_rfl, le_rfl, by positivity⟩

private theorem delta_measurable (u : ShortRun x Z) (w : Word) (hS : u.Stage w) :
    Measurable (fun z => u.δ w.length z) := by
  have hv : Measurable (fun q : Level => (varianceMap x.D q : ℝ)) := by
    obtain ⟨e, he⟩ := x.geometry.2.1.2.2.2.1
    have : (fun q : Level => (varianceMap x.D q : ℝ)) = fun q => ((e q : Level) : ℝ) :=
      funext fun q => by rw [he]
    rw [this]
    exact measurable_subtype_coe.comp e.continuous.measurable
  have heq : (fun z => u.δ w.length z) = fun z =>
      (varianceMap x.D (u.p w.length true z) : ℝ) - varianceMap x.D (u.p w.length false z) := by
    funext z
    simp [shortClockGap, upperChoiceShift]
  rw [heq]
  exact (hv.comp (hS.1 true).1).sub (hv.comp (hS.1 false).1)

private theorem weight_measurable (u : ShortRun x Z) (w : Word) (hS : u.Stage w)
    (o : Option Level) :
    Measurable (fun p : Z × Times => u.Weight w o p.1 p.2) := by
  have hδ := delta_measurable u w hS
  cases o with
  | none => exact measurable_const
  | some t =>
    have h1 : Measurable (fun p : Z × Times => u.p w.length false p.1) :=
      (hS.1 false).1.comp measurable_fst
    have h2 : Measurable (fun p : Z × Times => u.p w.length true p.1) :=
      (hS.1 true).1.comp measurable_fst
    have hσ : Measurable (fun p : Z × Times => p.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have m1 : MeasurableSet {p : Z × Times | u.p w.length false p.1 ≤ p.2 t} :=
      measurableSet_le h1 hσ
    have m2 : MeasurableSet {p : Z × Times | p.2 t ≤ u.p w.length true p.1} :=
      measurableSet_le hσ h2
    have hset : MeasurableSet {p : Z × Times | p.2 t ∈ u.window w p.1} := m1.inter m2
    simp only [ShortRun.Weight, Option.elim, ShortRun.splitMass]
    exact Measurable.ite hset (hδ.inv.comp measurable_fst) measurable_const

private theorem weight_facts (u : ShortRun x Z) (w : Word) (o : Option Level) (z : Z)
    (hδ : 0 < u.δ w.length z) (hd : 0 ≤ x.density) (σ : Times) :
    0 ≤ u.Weight w o z σ ∧ ‖u.Weight w o z σ‖ ≤ x.density + (u.δ w.length z)⁻¹ := by
  have hi : 0 ≤ (u.δ w.length z)⁻¹ := inv_nonneg.mpr hδ.le
  cases o with
  | none =>
    simp only [ShortRun.Weight, Option.elim]
    exact ⟨hd, by rw [Real.norm_of_nonneg hd]; linarith⟩
  | some t =>
    simp only [ShortRun.Weight, Option.elim, ShortRun.splitMass]
    split_ifs
    · exact ⟨hi, by rw [Real.norm_of_nonneg hi]; linarith⟩
    · exact ⟨le_rfl, by rw [norm_zero]; linarith⟩

private theorem density_nonneg (x : ShortCase s n) : 0 ≤ x.density := by
  have hA : 0 ≤ x.A := zero_le_one.trans x.one
  unfold ShortCase.density upperSlope
  exact mul_nonneg (Real.rpow_nonneg hA _) (Real.sqrt_nonneg _)

private theorem section_meas {F : Z × Times → ℝ} (hF : Measurable F) (z : Z) :
    Measurable (fun σ => F (z, σ)) :=
  hF.comp (measurable_const.prodMk measurable_id)

private theorem representatives (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    {a : ℕ} (hL : u.Local f w a)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs)
    (j : ℕ) (b : Bool) :
    ∃ Pt Pp Pr : Z × Times → ℝ, Measurable Pt ∧ Measurable Pp ∧ Measurable Pr ∧
      ∀ᵐ z ∂u.χ, 0 < u.δ w.length z ∧ ∀ σ,
        u.testOnly f w c R b z σ = Pt (z, σ) ∧ u.powerOnly f w c R b j z σ = Pp (z, σ) ∧
        u.readPair f w c R b j z σ = Pr (z, σ) := by
  obtain ⟨hM, hS, _, hGm, _, _⟩ := hL
  let S := u.testExp w
  let P := u.pairExp w
  let t := u.upper w b
  have ht (i : Option (Fin (u.len w))) : Measurable (fun z => ShortPanel.localMark (t z) i) := by
    cases i with
    | none => exact (hS.1 b).1
    | some i => exact hM.2.2.1 i

  let G (z : Z) : JointTest (u.len w) x.D.N := fun y => (hGm y).mk _ z
  have hGmeas (y : JointName (u.len w) → Configuration x.D.N) : Measurable (fun z => G z y) :=
    (hGm y).stronglyMeasurable_mk.measurable
  have hGae : ∀ᵐ z ∂u.χ, u.centered f w z = G z := by
    have hall : ∀ᵐ z ∂u.χ, ∀ y, u.centered f w z y = G z y :=
      ae_all_iff.mpr (fun y => (hGm y).ae_eq_mk)
    filter_upwards [hall] with z hz
    funext y
    exact hz y

  let γ (p : Z × Times) := c.clock (t p.1) p.2
  have hγ : Measurable γ := measurable_clock c t ht
  let Mk (p : Z × Times) (ω : PanelSpins x (u.len w)) :=
    markedFluctuation x.D j (c.tree R (t p.1) p.2) ω
  have hMk (ω : PanelSpins x (u.len w)) : Measurable (fun p => Mk p ω) :=
    measurable_marked x.D R.tree γ hγ (fun p => clock_top c (t p.1) p.2) j ω
  let Φt (p : Z × Times) (ω : PanelSpins x (u.len w)) := |G p.1 (old ω)| ^ S
  let Φp (p : Z × Times) (ω : PanelSpins x (u.len w)) := |Mk p ω| ^ P
  let Φr (p : Z × Times) (ω : PanelSpins x (u.len w)) := |G p.1 (old ω)| * (Mk p ω) ^ 2
  obtain ⟨Pt, hPt, hPte⟩ := representative f c R hR t ht Φt
    (fun ω => ((hGmeas (old ω)).comp measurable_fst).abs.pow_const S)
  obtain ⟨Pp, hPp, hPpe⟩ := representative f c R hR t ht Φp
    (fun ω => (hMk ω).abs.pow_const P)
  obtain ⟨Pr, hPr, hPre⟩ := representative f c R hR t ht Φr
    (fun ω => ((hGmeas (old ω)).comp measurable_fst).abs.mul ((hMk ω).pow_const 2))
  refine ⟨Pt, Pp, Pr, hPt, hPp, hPr, ?_⟩
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hsh : 0 < upperShift x.r x.A w.length := by
    unfold upperShift; positivity
  filter_upwards [hS.2.2, hGae] with z hz hc
  have hord : (prescribed (t z)).Pairwise (· ≤ ·) := (hz.2.2.2.2.2.2.2 b).1
  refine ⟨hsh.trans_le hz.1, fun σ => ⟨?_, ?_, ?_⟩⟩
  · rw [hPte z hord σ]
    unfold ShortRun.testOnly masked
    rw [hc]
  · rw [hPpe z hord σ]
    rfl
  · rw [hPre z hord σ]
    unfold ShortRun.readPair masked
    dsimp only
    rw [hc]

private theorem testOnly_bound (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (b : Bool) (z : Z) (σ : Times) :
    ‖u.testOnly f w c R b z σ‖ ≤
      ∑ y : JointName (u.len w) → Configuration x.D.N, |u.centered f w z y| ^ u.testExp w := by
  rw [Real.norm_eq_abs]
  unfold ShortRun.testOnly
  split_ifs
  · apply namedEval_abs_le
    intro ω
    rw [abs_of_nonneg (by positivity)]
    exact Finset.single_le_sum (f := fun y => |u.centered f w z y| ^ u.testExp w)
      (fun y _ => by positivity) (Finset.mem_univ _)
  · rw [abs_zero]
    exact Finset.sum_nonneg (fun y _ => by positivity)

private theorem powerOnly_bound (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (b : Bool) (j : ℕ) (z : Z)
    (σ : Times) :
    ‖u.powerOnly f w c R b j z σ‖ ≤ (2 : ℝ) ^ u.pairExp w := by
  have hP0 : 0 ≤ u.pairExp w := by
    have := (holder_exp u w).symm.pos
    linarith
  rw [Real.norm_eq_abs]
  unfold ShortRun.powerOnly
  dsimp only
  split_ifs
  · apply namedEval_abs_le
    intro ω
    rw [abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (marked_bound _ _ _ _) hP0
  · rw [abs_zero]; positivity

private theorem slot_step (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (o : Option Level) (j : ℕ)
    (b : Bool) (z : Z) (hδ : 0 < u.δ w.length z) (Pt Pp : Z × Times → ℝ)
    (hPt : Measurable Pt) (hPp : Measurable Pp)
    (hW : Measurable (fun p : Z × Times => u.Weight w o p.1 p.2))
    (he : ∀ σ, u.testOnly f w c R b z σ = Pt (z, σ) ∧ u.powerOnly f w c R b j z σ = Pp (z, σ)) :
    0 ≤ integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w c R b j z σ) R.freeSlots id ∧
    integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.readPair f w c R b j z σ) R.freeSlots id ≤
      |integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.testOnly f w c R b z σ) R.freeSlots id| ^
          (1 / u.testExp w) *
      |integrateSlots (freeMeasure x.D)
        (fun σ => u.Weight w o z σ * u.powerOnly f w c R b j z σ) R.freeSlots id| ^
          (1 / (u.pairExp w / 2)) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  have hd := density_nonneg x
  have hwf := weight_facts u w o z hδ hd
  have hwreg : Regular (fun σ => u.Weight w o z σ) :=
    ⟨section_meas hW z, _, add_nonneg hd (inv_nonneg.mpr hδ.le), fun σ => (hwf σ).2⟩
  have hpw := pointwise u f w c R b j z
  have htreg : Regular (fun σ => u.testOnly f w c R b z σ) := by
    have heq : (fun σ => u.testOnly f w c R b z σ) = fun σ => Pt (z, σ) :=
      funext fun σ => (he σ).1
    refine ⟨?_, _, (norm_nonneg _).trans (testOnly_bound u f w c R b z id),
      testOnly_bound u f w c R b z⟩
    rw [heq]
    exact section_meas hPt z
  have hpreg : Regular (fun σ => u.powerOnly f w c R b j z σ) := by
    have heq : (fun σ => u.powerOnly f w c R b j z σ) = fun σ => Pp (z, σ) :=
      funext fun σ => (he σ).2
    refine ⟨?_, _, (norm_nonneg _).trans (powerOnly_bound u f w c R b j z id),
      powerOnly_bound u f w c R b j z⟩
    rw [heq]
    exact section_meas hPp z
  have hI := slot_holder ν R.freeSlots (holder_exp u w) hwreg htreg hpreg (fun σ => (hwf σ).1)
    (fun σ => (hpw σ).1) (fun σ => (hpw σ).2.1) (fun σ => (hpw σ).2.2.1)
    (fun σ => (hpw σ).2.2.2)
  have hIt0 := integrateSlots_nonneg ν R.freeSlots _
    (fun σ => mul_nonneg (hwf σ).1 (hpw σ).1) id
  have hIp0 := integrateSlots_nonneg ν R.freeSlots _
    (fun σ => mul_nonneg (hwf σ).1 (hpw σ).2.1) id
  refine ⟨integrateSlots_nonneg ν R.freeSlots _
    (fun σ => mul_nonneg (hwf σ).1 (hpw σ).2.2.1) id, ?_⟩
  rw [abs_of_nonneg hIt0, abs_of_nonneg hIp0]
  exact hI

private theorem ae_slot_meas (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    (χ : Measure Z) {W F : Z → Times → ℝ} (P : Z × Times → ℝ)
    (hW : Measurable (fun p : Z × Times => W p.1 p.2)) (hP : Measurable P)
    (he : ∀ᵐ z ∂χ, ∀ σ, F z σ = P (z, σ)) :
    AEStronglyMeasurable (fun z => integrateSlots ν (fun σ => W z σ * F z σ) L id) χ := by
  have hfam := measurable_integrateSlots_family ν L
    (fun p : Z × Times => W p.1 p.2 * P p) (hW.mul hP)
  have hm : Measurable (fun z => integrateSlots ν (fun σ => W z σ * P (z, σ)) L id) :=
    hfam.comp (measurable_id.prodMk measurable_const)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [he] with z hz
  have : (fun σ => W z σ * P (z, σ)) = fun σ => W z σ * F z σ :=
    funext fun σ => by rw [hz σ]
  rw [this]

private theorem near_pay (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    {a : ℕ} (hL : u.Local f w a)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs)
    (o : Option Level) (j : ℕ) (b : Bool) {B₁ B₂ : ℝ}
    (h1 : u.payAt w R o (u.testOnly f w c R b) B₁)
    (h2 : u.payAt w R o (u.powerOnly f w c R b j) B₂) :
    u.payAt w R o (u.readPair f w c R b j)
      (B₁ ^ (1 / u.testExp w) * B₂ ^ (1 / (u.pairExp w / 2))) := by
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  have hpq := holder_exp u w
  have hpInv : 0 ≤ 1 / u.testExp w := div_nonneg (by norm_num) hpq.pos.le
  have hqInv : 0 ≤ 1 / (u.pairExp w / 2) := div_nonneg (by norm_num) hpq.symm.pos.le
  have hW := weight_measurable u w hL.2.1 o
  obtain ⟨Pt, Pp, Pr, hPt, hPp, hPr, hident⟩ := representatives u f w hL c R hR j b
  have hslot := hident.mono fun z hz =>
    slot_step u f w c R o j b z hz.1 Pt Pp hPt hPp hW
      (fun σ => ⟨(hz.2 σ).1, (hz.2 σ).2.1⟩)
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hmeas := ae_slot_meas (freeMeasure x.D) R.freeSlots u.χ
    (W := u.Weight w o) (F := u.readPair f w c R b j) Pr hW hPr
    (hident.mono fun z hz σ => (hz.2 σ).2.2)
  obtain ⟨hInt, hBound⟩ := outer_holder u.χ hpq h1.1 h2.1 hmeas hslot
  refine ⟨hInt, hBound.trans ?_⟩
  exact mul_le_mul
    (Real.rpow_le_rpow (listAbs_nonneg _ _) h1.2 hpInv)
    (Real.rpow_le_rpow (listAbs_nonneg _ _) h2.2 hqInv)
    (Real.rpow_nonneg (listAbs_nonneg _ _) _)
    (Real.rpow_nonneg ((listAbs_nonneg _ _).trans h1.2) _)

private theorem holder_rate {X T ρ A s q α β : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) (hρ : 0 ≤ ρ)
    (hA : 0 < A) (hs : 0 < s) (hq : 0 < q) (hsq : 1 / s + 1 / q = 1) :
    (X * (T ^ s * A ^ α)) ^ (1 / s) * (X * (ρ ^ (2 * q) * A ^ β)) ^ (1 / q) =
      X * T * ρ ^ 2 * A ^ (α / s + β / q) := by
  have hTs : (T ^ s) ^ (1 / s) = T := by
    rw [← Real.rpow_mul hT, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hρq : (ρ ^ (2 * q)) ^ (1 / q) = ρ ^ 2 := by
    rw [← Real.rpow_mul hρ, show 2 * q * (1 / q) = (2 : ℝ) by field_simp, Real.rpow_two]
  have hAs : (A ^ α) ^ (1 / s) = A ^ (α / s) := by
    rw [← Real.rpow_mul hA.le, mul_one_div]
  have hAq : (A ^ β) ^ (1 / q) = A ^ (β / q) := by
    rw [← Real.rpow_mul hA.le, mul_one_div]
  have hXX : X ^ (1 / s) * X ^ (1 / q) = X := by
    rw [← Real.rpow_add' hX (by rw [hsq]; norm_num), hsq, Real.rpow_one]
  rw [Real.mul_rpow hX (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg hA.le _)),
    Real.mul_rpow hX (mul_nonneg (Real.rpow_nonneg hρ _) (Real.rpow_nonneg hA.le _)),
    Real.mul_rpow (Real.rpow_nonneg hT _) (Real.rpow_nonneg hA.le _),
    Real.mul_rpow (Real.rpow_nonneg hρ _) (Real.rpow_nonneg hA.le _),
    hTs, hρq, hAs, hAq, Real.rpow_add hA]
  calc X ^ (1 / s) * (T * A ^ (α / s)) * (X ^ (1 / q) * (ρ ^ 2 * A ^ (β / q)))
      = (X ^ (1 / s) * X ^ (1 / q)) * T * ρ ^ 2 * (A ^ (α / s) * A ^ (β / q)) := by ring
    _ = _ := by rw [hXX]

private theorem rate_bound (u : ShortRun x Z) (w : Word) {a k : ℕ}
    (hak : a ≤ k) :
    (u.rateBase w a * x.v * u.testSize w) ^ (1 / u.testExp w) *
      (u.rateBase w a * x.v * u.pairSize w) ^ (1 / (u.pairExp w / 2)) ≤ u.localRate w k := by
  have hA1 : 1 ≤ x.A := x.one
  have hA : 0 < x.A := zero_lt_one.trans_le hA1
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hv : 0 < x.v := by
    have h := x.high
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) h
  have hρ : 0 ≤ x.radiusV := by
    unfold ShortCase.radiusV
    exact mul_nonneg hr.le (Real.rpow_nonneg (mul_nonneg hA.le hv.le) _)
  have hH : 0 < x.H := by
    unfold ShortCase.H rankWidth
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hW : 0 < x.W := by
    unfold ShortCase.W UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hθ : 0 ≤ u.Θ / u.S := by
    unfold ShortRun.Θ ShortRun.S
    split_ifs <;> positivity
  have hloss (m : ℕ) : 0 ≤ Sides.price w.length m * x.density * u.depthLoss w := by
    refine mul_nonneg (mul_nonneg (Sides.price_pos _ _).le (density_nonneg x)) ?_
    unfold ShortRun.depthLoss
    have h1 := Real.log_nonneg hA1
    have h2 : 0 ≤ Real.log ((u.j : ℝ) + 1) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) u.j; linarith)
    positivity
  have hRa : 0 ≤ u.rateBase w a := hloss a
  have hRk : u.rateBase w a ≤ u.rateBase w k := by
    unfold ShortRun.rateBase
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (density_nonneg x)) ?_
    · unfold Sides.price
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hak)
    · have h1 := Real.log_nonneg hA1
      have h2 : 0 ≤ Real.log ((u.j : ℝ) + 1) :=
        Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) u.j; linarith)
      unfold ShortRun.depthLoss
      positivity
  have hX : 0 ≤ u.rateBase w a * x.v := mul_nonneg hRa hv.le
  have hXk : u.rateBase w a * x.v ≤ u.rateBase w k * x.v :=
    mul_le_mul_of_nonneg_right hRk hv.le
  unfold ShortRun.testSize ShortRun.pairSize ShortRun.localRate ShortRun.testExp ShortRun.pairExp
  split_ifs with h0
  · have e1 : ((194 / 65 : ℝ)) = 2 * (97 / 65) := by norm_num
    have e2 : ((194 / 65 : ℝ) / 2) = 97 / 65 := by norm_num
    rw [e2, e1]
    rw [holder_rate hX (mul_nonneg hθ hρ) hρ hA (by norm_num) (by norm_num) (by norm_num)]
    have hexp : x.A ^ ((1 / 5 : ℝ) / (97 / 32) + (1 / 20) / (97 / 65)) ≤ x.A ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have hA0 : 0 ≤ x.A ^ ((1 / 5 : ℝ) / (97 / 32) + (1 / 20) / (97 / 65)) :=
      Real.rpow_nonneg hA.le _
    have hT : 0 ≤ u.Θ / u.S * x.radiusV := mul_nonneg hθ hρ
    have hρ2 : 0 ≤ x.radiusV ^ 2 := sq_nonneg _
    calc u.rateBase w a * x.v * (u.Θ / u.S * x.radiusV) * x.radiusV ^ 2 *
          x.A ^ ((1 / 5 : ℝ) / (97 / 32) + (1 / 20) / (97 / 65))
        ≤ u.rateBase w k * x.v * (u.Θ / u.S * x.radiusV) * x.radiusV ^ 2 * x.A ^ (1 / 5 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXk hT) hρ2) hexp hA0
            (mul_nonneg (mul_nonneg (mul_nonneg (hloss k) hv.le) hT) hρ2)
      _ = _ := by ring
  · have e0 : (1 : ℝ) ^ (4 : ℝ) * x.A ^ (0 : ℝ) = 1 := by simp
    have e1 : ((8 / 3 : ℝ)) = 2 * (4 / 3) := by norm_num
    have e2 : ((8 / 3 : ℝ) / 2) = 4 / 3 := by norm_num
    have key := holder_rate (T := 1) (s := 4) (q := 4 / 3) (α := 0) (β := 1 / 20)
      hX zero_le_one hρ hA (by norm_num) (by norm_num) (by norm_num)
    rw [e0] at key
    rw [e2, e1, key]
    have hexp : x.A ^ ((0 : ℝ) / 4 + (1 / 20) / (4 / 3)) ≤ x.A ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have hA0 : 0 ≤ x.A ^ ((0 : ℝ) / 4 + (1 / 20) / (4 / 3)) := Real.rpow_nonneg hA.le _
    have hρ2 : 0 ≤ x.radiusV ^ 2 := sq_nonneg _
    calc u.rateBase w a * x.v * 1 * x.radiusV ^ 2 * x.A ^ ((0 : ℝ) / 4 + (1 / 20) / (4 / 3))
        ≤ u.rateBase w k * x.v * 1 * x.radiusV ^ 2 * x.A ^ (1 / 5 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXk zero_le_one) hρ2)
            hexp hA0 (mul_nonneg (mul_nonneg (mul_nonneg (hloss k) hv.le) zero_le_one) hρ2)
      _ = _ := by ring

private theorem run_near_charge (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x)
    (w : Word) {a k : ℕ} (hak : a ≤ k)
    (h : u.Local f w a ∧ u.TestNorm f w a ∧ u.NearNorm f w a) :
    u.PairCharge f w true k := by
  obtain ⟨hL, hT, hN⟩ := h
  intro c R hoff o ho j hj hnear b
  have hn : u.near w c R o j := hnear.mpr rfl
  have h1 := hT c R hoff o ho b
  have h2 := hN c R hoff o ho j hj hn b
  have hp := near_pay u hu f w hL c R hoff.1 o j b h1 h2
  show u.payAt w R o (u.readPair f w c R b j) (u.localRate w k)
  exact ⟨hp.1, hp.2.trans (rate_bound u w hak)⟩

end Run

public theorem ShortNearCharge : SKSharp.ShortNearChargeStatement := by
  intro Z _ s a
  filter_upwards [eventually_ge_atTop a] with k hk
  exact .of_forall fun n x _ u hu f w _ h => run_near_charge u hu f w hk h

end
end SKSharp.Short.Proofs
