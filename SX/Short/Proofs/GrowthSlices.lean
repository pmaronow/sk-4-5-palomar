module
public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

private theorem g28_overlap_abs_le (N : ℕ) (σ τ : Configuration N) : |overlap N σ τ| ≤ 1 := by
  unfold overlap
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hN : (0:ℝ) < N := by exact_mod_cast h
    have hsum : |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)| ≤ N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hN)]
    calc 1 / (N:ℝ) * |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)|
        ≤ 1 / (N:ℝ) * N := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp

private theorem g28_vmo_abs_le (n : ℕ) (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) :
    |QuantitativeFollowup.vectorMeanOverlap (n := n) μ β t a ht q| ≤ 1 := by
  have := vectorMeasureDisorderTilt_probability (n := n) μ β t a ht
  have hI : ∀ l : Fin n, 0 ≤ ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a :=
    fun l => integral_nonneg fun _ => sq_nonneg _
  have hI1 : ∀ l : Fin n, ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a ≤ 1 := by
    intro l
    have hb : ∀ sample, ‖(vectorMeasureSpinMean μ β t ht q sample l)^2‖ ≤ 1 := by
      intro sample
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (vectorMeasureSpinMean_component_bound μ β t ht q sample l)
    have h := norm_integral_le_of_norm_le_const (μ := vectorMeasureDisorderTilt (n := n) μ β t a)
      (f := fun sample => (vectorMeasureSpinMean μ β t ht q sample l)^2) (C := 1)
      (Filter.Eventually.of_forall hb)
    have h1 : (vectorMeasureDisorderTilt (n := n) μ β t a).real univ = 1 := by simp
    rw [h1, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  unfold QuantitativeFollowup.vectorMeanOverlap
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set I : Fin n → ℝ := fun l => ∫ sample, (vectorMeasureSpinMean μ β t ht q sample l)^2
      ∂vectorMeasureDisorderTilt μ β t a with hIdef
  have hS0 : 0 ≤ ∑ l, I l := Finset.sum_nonneg fun l _ => hI l
  have hS1 : ∑ l, I l ≤ n := by
    calc ∑ l, I l ≤ ∑ _l : Fin n, (1:ℝ) := Finset.sum_le_sum fun l _ => hI1 l
      _ = n := by simp
  rw [abs_div, abs_of_nonneg hS0, abs_of_pos hn', div_le_one hn']
  exact hS1

private theorem g28_E_abs_le (D : SKUpper.Trial) (q : SKUpper.Level) :
    |SKUpper.expectedSelfOverlap D q| ≤ 1 :=
  g28_vmo_abs_le D.N D.positiveSize D.profile.val D.β (SKUpper.oldTime D) D.s
    (SKUpper.oldTimeBound D) q

private theorem g28_clip_abs_le {H : ℝ} (hH : 0 ≤ H) (u : ℝ) : |SKUpper.clip H u| ≤ H := by
  show |max (-H) (min H u)| ≤ H
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem g28_clipMean_abs_le (D : SKUpper.Trial) {H : ℝ} (hH : 0 ≤ H)
    (q : SKUpper.Level) : |UpperFlank.clipMeanAt D H q| ≤ H := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have h := norm_integral_le_of_norm_le_const (μ := SKUpper.physicalLaw D)
    (f := fun z => UpperFlank.pairClipAt D H q z) (C := H)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact UpperFlank.pairClipAt_abs_le D hH q z)
  have h1 : (SKUpper.physicalLaw D).real univ = 1 := by simp
  rw [h1, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem g28_slot_abs_le {H W : ℝ} (D : SKUpper.Trial) (hH : 0 < H) (hW : 0 < W)
    (cl : Bool) (q : SKUpper.Level) {u : ℝ} (hu : |u| ≤ 4)
    (hm : |UpperFlank.clipMeanAt D H q| ≤ H) :
    |SKSharp.shortGrowthSlot D H W cl q u| ≤ 2 + 4/W := by
  unfold SKSharp.shortGrowthSlot
  have h4 : 0 ≤ 4/W := div_nonneg (by norm_num) hW.le
  split_ifs with hc
  · rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
    have hcl : |SKUpper.clip H u| ≤ H := g28_clip_abs_le hH.le u
    have := abs_sub (SKUpper.clip H u) (UpperFlank.clipMeanAt D H q)
    nlinarith [mul_nonneg h4 hH.le]
  · rw [abs_div, abs_of_pos hW]
    have h5 : |u| / W ≤ 4 / W := by
      apply div_le_div_of_nonneg_right hu hW.le
    linarith

private theorem g28_repr {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (Φ : Ω → (O → Configuration D.N)),
      ∀ G : (O → Configuration D.N) → ℝ, jointExpect D ht T G = ∫ σ, G (Φ σ) ∂μ :=
  ⟨SKSharp.Heat.CompactShape.Outcome (Configuration D.N) (SKSharp.Heat.CompactShape.shapeOf T).1,
    inferInstance, inferInstance,
    SKSharp.Heat.CompactShape.outcomeSingleton (S := Configuration D.N)
      (SKSharp.Heat.CompactShape.shapeOf T).1,
    SKSharp.Heat.CompactShape.spinLaw (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s
      (SKSharp.Heat.CompactShape.shapeOf T).1 (SKSharp.Heat.CompactShape.shapeOf T).2,
    SKSharp.Heat.CompactShape.spinLaw_probability _ _ _ _ _,
    fun σ => SKSharp.Heat.Sites.old
      (SKSharp.Heat.CompactShape.readName (SKSharp.Heat.CompactShape.shapeOf T).1 σ),
    fun _ => rfl⟩

private theorem g28_jointExpect_abs_le {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hG : ∀ x, |G x| ≤ C) :
    |jointExpect D ht T G| ≤ C := by
  obtain ⟨Ω, _, _, _, μ, _, Φ, hr⟩ := g28_repr D ht T
  rw [hr]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun σ => G (Φ σ)) (C := C)
    (Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hG _)
  have h1 : μ.real univ = 1 := by simp
  rw [h1, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem g28_fold_abs_le {Y I : Type} (step : (Y → ℝ) → I → Y → ℝ) (V : ℝ)
    (hV : 0 ≤ V)
    (hstep : ∀ (g : Y → ℝ) (i : I) (C : ℝ), 0 ≤ C → (∀ y, |g y| ≤ C) →
      ∀ y, |step g i y| ≤ 2*V*C) :
    ∀ (L : List I) (g : Y → ℝ) (C : ℝ), 0 ≤ C → (∀ y, |g y| ≤ C) →
      ∀ y, |L.foldl step g y| ≤ (2*V)^L.length * C := by
  intro L
  induction L with
  | nil =>
    intro g C _ hg y
    simpa using hg y
  | cons a L ih =>
    intro g C hC hg y
    rw [List.foldl_cons]
    have h1 := ih (step g a) (2*V*C) (by positivity) (hstep g a C hC hg)
    rw [List.length_cons]
    calc |L.foldl step (step g a) y| ≤ (2*V)^L.length * (2*V*C) := h1 y
      _ = (2*V)^(L.length + 1) * C := by ring

section Inputs

variable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}

private theorem g28_ev_abs_le (w : GrowthInput R) (z : p.T) {C : ℝ}
    (g : (JointName w.h → Configuration R.D.N) → ℝ) (hg : ∀ x, |g x| ≤ C) :
    |w.ev z g| ≤ C :=
  g28_jointExpect_abs_le R.D w.ht.1 (jointTree (w.times z)) g hg

private theorem g28_partial_abs_le (w : GrowthInput R) {V : ℝ} (hV : 1 ≤ V)
    (hS : ∀ (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t| ≤ V)
    (z : p.T) (a : ℕ) (t : JointName w.h → Configuration R.D.N) :
    |w.partialTest z a t| ≤ (2*V)^a := by
  have key := g28_fold_abs_le (Y := JointName w.h → Configuration R.D.N) (I := Fin w.h)
    (fun g i => fun t => (g t - (if i.val < w.seed then 0 else w.ev z g)) * w.oldSlot z i t)
    V (by linarith)
    (fun g i C hC hg y => by
      have hc : |(if i.val < w.seed then (0:ℝ) else w.ev z g)| ≤ C := by
        split_ifs
        · simpa using hC
        · exact g28_ev_abs_le w z g hg
      have h1 : |g y - (if i.val < w.seed then (0:ℝ) else w.ev z g)| ≤ 2*C := by
        have := abs_sub (g y) (if i.val < w.seed then (0:ℝ) else w.ev z g)
        linarith [hg y]
      show |(g y - (if i.val < w.seed then (0:ℝ) else w.ev z g)) * w.oldSlot z i y| ≤ 2*V*C
      rw [abs_mul]
      calc |g y - (if i.val < w.seed then (0:ℝ) else w.ev z g)| * |w.oldSlot z i y|
          ≤ (2*C) * V := mul_le_mul h1 (hS z i y) (abs_nonneg _) (by linarith)
        _ = 2*V*C := by ring)
    ((List.finRange w.h).take a) (fun _ => 1) 1 zero_le_one (fun _ => by norm_num) t
  have hlen : ((List.finRange w.h).take a).length ≤ a := by
    rw [List.length_take]; exact min_le_left _ _
  have hpow : (2*V)^((List.finRange w.h).take a).length ≤ (2*V)^a :=
    pow_le_pow_right₀ (by linarith) hlen
  unfold GrowthInput.partialTest
  calc _ ≤ (2*V)^((List.finRange w.h).take a).length * 1 := key
    _ ≤ (2*V)^a * 1 := mul_le_mul_of_nonneg_right hpow zero_le_one
    _ = (2*V)^a := mul_one _

private theorem g28_coeff_abs_le (w : GrowthInput R) {V : ℝ} (hV : 1 ≤ V)
    (hS : ∀ (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t| ≤ V)
    (z : p.T) (i : Fin (w.h+1)) : |w.coeff z i| ≤ (2*V)^i.val := by
  unfold GrowthInput.coeff
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, pow_zero, abs_one]
    norm_num
  · simp only [h0, ↓reduceIte]
    by_cases hz : i.val < w.seed ∨ (i.val = w.h ∧ w.centered = false)
    · simp only [hz, ↓reduceIte, abs_zero]
      exact pow_nonneg (by linarith) _
    · simp only [hz, ↓reduceIte, abs_neg]
      exact g28_ev_abs_le w z (w.partialTest z i.val)
        (fun t => g28_partial_abs_le w hV hS z i.val t)

private theorem g28_card_range_le (w : GrowthInput R) (i l : ℕ) :
    (w.range i l).card ≤ w.h := by
  unfold GrowthInput.range
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem g28_poly_abs_le (w : GrowthInput R) {V : ℝ} (hV : 1 ≤ V)
    (hS : ∀ (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t| ≤ V)
    (z : p.T) (v : Fin w.h → ℝ) (hv : ∀ j, |v j| ≤ V) :
    |w.poly z v| ≤ ∑ i : Fin (w.h+1), (2*V)^i.val * V^w.h := by
  unfold GrowthInput.poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul (g28_coeff_abs_le w hV hS z i) ?_ (abs_nonneg _)
    (pow_nonneg (by linarith) _)
  rw [Finset.abs_prod]
  have hprod : ∏ j ∈ w.range i.val w.h, |v j| ≤ ∏ _j ∈ w.range i.val w.h, V := by
    gcongr with j hj
    exact hv j
  calc ∏ j ∈ w.range i.val w.h, |v j| ≤ ∏ _j ∈ w.range i.val w.h, V := hprod
    _ = V ^ (w.range i.val w.h).card := Finset.prod_const V
    _ ≤ V ^ w.h := pow_le_pow_right₀ hV (g28_card_range_le w i.val w.h)

private theorem g28_zero_abs_le (w : GrowthInput R) {V : ℝ} (hV : 1 ≤ V)
    (hS : ∀ (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t| ≤ V)
    (hN : ∀ (z : p.T) (i : Fin w.h) (t : SKUpper.Sample R.D), |w.newSlot z i t| ≤ V)
    (hPl : ∀ (z : p.T) (t : SKUpper.Sample R.D),
      w.planted z t = w.poly z (fun i => w.newSlot z i t))
    (z : p.T) (t : SKUpper.Sample R.D) :
    |w.zero z t| ≤ ∑ i : Fin (w.h+1), (2*V)^i.val * V^w.h := by
  unfold GrowthInput.zero
  by_cases hm : w.times z ∈ w.weak
  · simp only [hm, ↓reduceIte]
    rw [hPl]
    exact g28_poly_abs_le w hV hS z _ (fun j => hN z j t)
  · simp only [hm, ↓reduceIte]
    show |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

end Inputs

private theorem g28_slices_of_data {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (j k : ℕ)
    (hR : growthData R j) : growthSlices R k := by
  have hScales := hR.1.1.1
  have hExp := hR.2.1.1
  have hChart := hR.2.1.2
  obtain ⟨-, -, -, -, -, -, -, -, -, hHpos, hHW, -⟩ := hScales
  have hWpos : 0 < R.W := lt_of_lt_of_le hHpos hHW
  intro w η hη f hf hf1 a
  have hV1 : (1:ℝ) ≤ 2 + 4/R.W := by
    have : 0 ≤ 4/R.W := div_nonneg (by norm_num) hWpos.le
    linarith
  have hS : ∀ (z : p.T) (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t| ≤ 2 + 4/R.W := by
    intro z i t
    have hc : |w.charge z i t| ≤ 4 := by
      unfold GrowthInput.charge
      have h1 := g28_overlap_abs_le R.D.N (t (some i, false)) (t (some i, true))
      have h2 := g28_E_abs_le R.D ((w.times z).1 i)
      have := abs_sub (overlap R.D.N (t (some i, false)) (t (some i, true)))
        (SKUpper.expectedSelfOverlap R.D ((w.times z).1 i))
      linarith
    exact g28_slot_abs_le R.D hHpos hWpos (w.flag i) ((w.times z).1 i) hc
      (g28_clipMean_abs_le R.D hHpos.le _)
  have hN : ∀ (z : p.T) (i : Fin w.h) (t : SKUpper.Sample R.D), |w.newSlot z i t| ≤ 2 + 4/R.W := by
    intro z i t
    exact g28_slot_abs_le R.D hHpos hWpos (w.flag i) ((w.times z).1 i)
      (UpperFlank.rawPlanted_bound R.D _ t) (g28_clipMean_abs_le R.D hHpos.le _)
  have hPl : ∀ (z : p.T) (t : SKUpper.Sample R.D),
      w.planted z t = w.poly z (fun i => w.newSlot z i t) :=
    fun z t => (hExp w z).2.2.2 t
  have hZ : Measurable (Function.uncurry w.zero) := (hChart w).2.2.2.2
  have hzt : ∀ t : SKUpper.Sample R.D, Measurable (fun z : p.T => w.zero z t) := fun t =>
    hZ.comp (measurable_id.prodMk measurable_const)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ (z : p.T) (t : SKUpper.Sample R.D), |w.zero z t| ≤ M :=
    ⟨_, fun z t => g28_zero_abs_le w hV1 hS hN hPl z t⟩
  have hbound : ∀ (z : p.T) (t : SKUpper.Sample R.D),
      ‖f z * (a * w.zero z t)‖ ≤ |a| * M := by
    intro z t
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f z| * (|a| * |w.zero z t|) ≤ 1 * (|a| * M) :=
          mul_le_mul (hf1 z) (mul_le_mul_of_nonneg_left (hM z t) (abs_nonneg _))
            (by positivity) zero_le_one
      _ = |a| * M := one_mul _
  have hint : ∀ t : SKUpper.Sample R.D, Integrable (fun z => f z * (a * w.zero z t)) η := fun t =>
    Integrable.of_bound (hf.mul (measurable_const.mul (hzt t))).aestronglyMeasurable (|a| * M)
      (Filter.Eventually.of_forall fun z => hbound z t)
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob R.D
  have hGm : Measurable (fun x : SKUpper.Sample R.D × p.T => f x.2 * (a * w.zero x.2 x.1)) :=
    (hf.comp measurable_snd).mul
      (measurable_const.mul (hZ.comp (measurable_snd.prodMk measurable_fst)))
  have hTm : StronglyMeasurable (fun t : SKUpper.Sample R.D =>
      ∫ z, f z * (a * w.zero z t) ∂η) :=
    hGm.stronglyMeasurable.integral_prod_right' (ν := η)
  refine ⟨fun t => hint t, ?_⟩
  refine MemLp.of_bound hTm.aestronglyMeasurable (|a| * M * η.real univ)
    (Filter.Eventually.of_forall fun t => ?_)
  exact norm_integral_le_of_norm_le_const (f := fun z => f z * (a * w.zero z t))
    (Filter.Eventually.of_forall fun z => hbound z t)

public theorem GrowthSlices : SKSharp.GrowthSlicesStatement := by
  unfold SKSharp.GrowthSlicesStatement SKSharp.GrowthNext
  intro p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N => ?_
  intro R hR
  exact g28_slices_of_data R j k hR

end SKSharp.Short.Proofs
