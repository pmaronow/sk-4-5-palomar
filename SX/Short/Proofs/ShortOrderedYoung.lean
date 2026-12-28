module
public import SX.Short.Statements.OrderedDelay
import EnergyThermalSignedMoments
import HeatCubicTruncation
import UpperMeshTruncation
import UActualClock
import HeatCubicFrozen
import HeatCubicPanelIntegrate
import ShortMixedStampedLinear
import PlacementDomain
import UWindowScale

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology BigOperators
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactTree Heat.CompactShape
open Scalar Cavity UpperFlank Thermal SKSharp.Path

noncomputable section

private theorem prod_le_two_squares (I : Finset ℕ) (hI : 2 ≤ I.card)
    (f g : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i ∈ I, 0 ≤ f i) (hfg : ∀ i ∈ I, f i ≤ g i)
    (hcap : 2 < I.card → ∀ i ∈ I, f i ≤ b) :
    ∏ i ∈ I, f i ≤ b ^ (I.card - 2) * ∑ i ∈ I, (g i)^2 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hiCard := Finset.card_erase_of_mem hi
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase i).card)
  have hjI := Finset.mem_of_mem_erase hj
  have hji := Finset.ne_of_mem_erase hj
  have hcard : ((I.erase i).erase j).card = I.card - 2 := by
    rw [Finset.card_erase_of_mem hj, hiCard]
    omega
  have hrest : ∏ l ∈ (I.erase i).erase j, f l ≤ b ^ (I.card - 2) := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun l hl => hf l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) ?_
    intro l hl
    have hpos := Finset.card_pos.mpr ⟨l, hl⟩
    exact hcap (by omega) l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
  have hsum : (g i)^2 + (g j)^2 ≤ ∑ l ∈ I, (g l)^2 := by
    rw [← Finset.sum_pair (f := fun l => (g l)^2) hji.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hjI))
      (fun l _ _ => sq_nonneg (g l))
  have hpair : f i * f j ≤ ∑ l ∈ I, (g l)^2 := by
    refine (mul_le_mul (hfg i hi) (hfg j hjI) (hf j hjI) ((hf i hi).trans (hfg i hi))).trans ?_
    exact (show g i * g j ≤ (g i)^2 + (g j)^2 by
      nlinarith only [sq_nonneg (g i - g j), sq_nonneg (g i), sq_nonneg (g j)]).trans hsum
  rw [← Finset.mul_prod_erase I f hi, ← Finset.mul_prod_erase (I.erase i) f hj,
    ← mul_assoc, mul_comm (f i * f j)]
  exact mul_le_mul hrest hpair (mul_nonneg (hf i hi) (hf j hjI)) (pow_nonneg hb _)

private theorem young_fresh {x y s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ s * y + x ^ 2 * y / s := by
  have h : x * y * s ≤ (s * y + x ^ 2 * y / s) * s := by
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
    nlinarith [mul_nonneg (sq_nonneg (s - x)) hy, mul_nonneg hx hy, mul_nonneg hs.le hy]
  exact le_of_mul_le_mul_right h hs

private theorem young_cube {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    u * w ^ 2 ≤ u ^ 3 + w ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (u - w)) (add_nonneg hu hw), mul_nonneg (mul_nonneg hu hu) hw]

private theorem real_bound (I : Finset ℕ) (i0 : ℕ) (hi0 : i0 ∈ I) (h3 : 3 ≤ I.card)
    (h4 : I.card ≤ 4) (fresh : ℕ → Prop) [DecidablePred fresh] {s C g : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hg : |g| ≤ C)
    (x : ℕ → ℝ) (hx : ∀ i, |x i| ≤ 2) :
    |g * ∏ i ∈ I, x i| ≤ C * 2 * ∑ j ∈ I.erase i0,
      (if fresh j then s * |x j| ^ 2 + |x i0| ^ 2 * |x j| ^ 2 / s
        else |x i0| ^ 3 + |x j| ^ 3) := by
  have hcardE : (I.erase i0).card = I.card - 1 := Finset.card_erase_of_mem hi0
  have hprod : ∏ i ∈ I.erase i0, |x i| ≤ 2 ^ ((I.erase i0).card - 2) * ∑ i ∈ I.erase i0, |x i| ^ 2 :=
    prod_le_two_squares (I.erase i0) (by omega) (fun i => |x i|) (fun i => |x i|) (by norm_num)
      (fun _ _ => abs_nonneg _) (fun _ _ => le_rfl) (fun _ i _ => hx i)
  have hpow : (2:ℝ) ^ ((I.erase i0).card - 2) ≤ 2 := by
    rw [hcardE]
    calc (2:ℝ) ^ (I.card - 1 - 2) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 := pow_one 2
  have hS : 0 ≤ ∑ i ∈ I.erase i0, |x i| ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hprod2 : ∏ i ∈ I.erase i0, |x i| ≤ 2 * ∑ i ∈ I.erase i0, |x i| ^ 2 :=
    hprod.trans (mul_le_mul_of_nonneg_right hpow hS)
  have hterm : ∀ j ∈ I.erase i0, |x i0| * |x j| ^ 2 ≤
      (if fresh j then s * |x j| ^ 2 + |x i0| ^ 2 * |x j| ^ 2 / s else |x i0| ^ 3 + |x j| ^ 3) := by
    intro j _
    split
    · exact young_fresh hs (abs_nonneg _) (by positivity)
    · exact young_cube (abs_nonneg _) (abs_nonneg _)
  rw [abs_mul, Finset.abs_prod, ← Finset.mul_prod_erase I (fun i => |x i|) hi0]
  calc |g| * (|x i0| * ∏ i ∈ I.erase i0, |x i|)
      ≤ C * (|x i0| * (2 * ∑ i ∈ I.erase i0, |x i| ^ 2)) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_left hprod2 (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)) hC
    _ = C * 2 * ∑ j ∈ I.erase i0, |x i0| * |x j| ^ 2 := by
        rw [show C * (|x i0| * (2 * ∑ i ∈ I.erase i0, |x i| ^ 2)) =
          C * 2 * (|x i0| * ∑ i ∈ I.erase i0, |x i| ^ 2) by ring, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)

private theorem epm_realize {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (t : CompactShape (Name O)) (c : clocks t) :
    endpointProductMoment D ht φ G A (CompactShape.realize t c) =
      ∫ w, G (old (readName t w)) * ∏ i ∈ A,
        φ (markedFluctuation D i (CompactShape.realize t c) (readName t w))
        ∂spinLaw (trialCompleted D ht) D.profile.val D.s t
          (mapClocks id t (CompactShape.clip 0 t c)) := by
  rw [endpointProductMoment, endpointValue_realize]
  rfl

private theorem tree_bound {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (I : Finset ℕ) (i0 : ℕ) (hi0 : i0 ∈ I) (h3 : 3 ≤ I.card)
    (h4 : I.card ≤ 4) (fresh : ℕ → Prop) [DecidablePred fresh] {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (G : (O → Configuration D.N) → ℝ) (hG : ∀ w, |G w| ≤ C) :
    |endpointProductMoment D ht id G I T| ≤ C * 2 * ∑ j ∈ I.erase i0,
      (if fresh j then
        s * endpointProductMoment D ht (fun x => |x| ^ 2) (fun _ => 1) {j} T +
          endpointProductMoment D ht (fun x => |x| ^ 2) (fun _ => 1) {i0, j} T / s
      else endpointProductMoment D ht (fun x => |x| ^ 3) (fun _ => 1) {i0} T +
          endpointProductMoment D ht (fun x => |x| ^ 3) (fun _ => 1) {j} T) := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  rw [← he]
  simp only [epm_realize]
  set P := spinLaw (trialCompleted D ht) D.profile.val D.s t
    (mapClocks id t (CompactShape.clip 0 t c))
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  set U := CompactShape.realize t c
  let X (i : ℕ) (w : Outcome (Configuration D.N) t) := markedFluctuation D i U (readName t w)
  have hX (i : ℕ) (w) : |X i w| ≤ 2 := markedFluctuation_abs_le_two D U i _
  have hpt (w : Outcome (Configuration D.N) t) :
      |G (old (readName t w)) * ∏ i ∈ I, id (X i w)| ≤ C * 2 * ∑ j ∈ I.erase i0,
        (if fresh j then
          s * (1 * ∏ i ∈ ({j} : Finset ℕ), |X i w| ^ 2) +
            (1 * ∏ i ∈ ({i0, j} : Finset ℕ), |X i w| ^ 2) / s
        else (1 * ∏ i ∈ ({i0} : Finset ℕ), |X i w| ^ 3) +
            (1 * ∏ i ∈ ({j} : Finset ℕ), |X i w| ^ 3)) := by
    have h := real_bound I i0 hi0 h3 h4 fresh hs hC (hG (old (readName t w))) (fun i => X i w)
      (fun i => hX i w)
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i0 ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [one_mul, Finset.prod_singleton, Finset.prod_pair hne]
  calc _ ≤ ∫ w, |G (old (readName t w)) * ∏ i ∈ I, id (X i w)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ w, C * 2 * ∑ j ∈ I.erase i0,
        (if fresh j then
          s * (1 * ∏ i ∈ ({j} : Finset ℕ), |X i w| ^ 2) +
            (1 * ∏ i ∈ ({i0, j} : Finset ℕ), |X i w| ^ 2) / s
        else (1 * ∏ i ∈ ({i0} : Finset ℕ), |X i w| ^ 3) +
            (1 * ∏ i ∈ ({j} : Finset ℕ), |X i w| ^ 3)) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) Integrable.of_finite
          (.of_forall hpt)
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split
        · rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_div]
        · rw [integral_add Integrable.of_finite Integrable.of_finite]

private theorem chart_forks {a : ℕ} (c : ShortOrderedChart a) :
    (jointTree (![c.q], c.p)).forkNodes = {c.q, c.p} := by
  ext u
  simp [jointTree, comb_forks, jointPast, List.ofFn_succ]

private theorem chart_set_zero {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne]

private theorem chart_set_top {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 1 = 1 := by
  simp [ShortOrderedChart.set, c.ht.ne', (c.hp.trans c.ht).ne']

private theorem chart_set_old {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem chart_set_cur {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p := by
  simp [ShortOrderedChart.set]

private theorem chart_set_free {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (q p : Level) (σ : Times) {u : Level} (hu : u ∈ R.freeSlots) :
    c.set q p σ u = σ u := by
  have hout := freeSlots_disjoint c.panel.fresh hR hu
  change u ∉ insert 0 (jointTree (![c.q], c.p)).forkNodes at hout
  rw [chart_forks c] at hout
  have h0 : u ≠ 0 := fun h => hout (Finset.mem_insert.mpr (.inl h))
  have hq : u ≠ c.q := fun h => hout (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl h)))
  have hp : u ≠ c.p := fun h => hout (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h))))
  have h1 : u ≠ 1 := fun h => c.panel.route_top hR (h ▸ hu)
  simp only [ShortOrderedChart.set, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne hq, Function.update_of_ne hp]

private theorem set_continuous_p {a : ℕ} (c : ShortOrderedChart a) (q : Level) (σ : Times) :
    Continuous (fun p : Level => c.set q p σ) := by
  refine continuous_pi fun u => ?_
  by_cases h : u = c.p
  · subst u
    simp only [ShortOrderedChart.set, Function.update_self]
    exact continuous_id
  · simpa only [ShortOrderedChart.set, Function.update_of_ne h] using
      (continuous_const : Continuous (fun _ : Level => Function.update (Function.update (Function.update σ 0 0) 1 1) c.q q u))

private theorem set_continuous_q {a : ℕ} (c : ShortOrderedChart a) (p : Level) (σ : Times) :
    Continuous (fun q : Level => c.set q p σ) := by
  refine continuous_pi fun u => ?_
  by_cases h : u = c.p
  · subst u
    simp only [ShortOrderedChart.set, Function.update_self]
    exact continuous_const
  · by_cases h' : u = c.q
    · subst u
      simp only [ShortOrderedChart.set, Function.update_of_ne h, Function.update_self]
      exact continuous_id
    · simpa only [ShortOrderedChart.set, Function.update_of_ne h, Function.update_of_ne h'] using
        (continuous_const : Continuous (fun _ : Level => Function.update (Function.update σ 0 0) 1 1 u))

private theorem draw_allows_nhds (f : Level → Times) (hf : Continuous f) (v0 : Level)
    (e : Draw) (he : e.Allows (f v0)) : ∀ᶠ v in 𝓝 v0, e.Allows (f v) := by
  have hc (u : Level) : Continuous (fun v => f v u) := (continuous_apply u).comp hf
  cases e with
  | stay => exact .of_forall fun _ => trivial
  | join _ _ => exact .of_forall fun _ => trivial
  | birth u l b =>
      cases b with
      | none =>
          change (f v0 l < f v0 u) ∧ f v0 u ≤ 1 at he
          exact (((hc l).tendsto v0).eventually_lt ((hc u).tendsto v0) he.1).mono
              fun v hv => ⟨hv, (f v u).property.2⟩
      | some t =>
          change (f v0 l < f v0 u) ∧ f v0 u < f v0 t at he
          have hl := ((hc l).tendsto v0).eventually_lt ((hc u).tendsto v0) he.1
          have ht := ((hc u).tendsto v0).eventually_lt ((hc t).tendsto v0) he.2
          exact hl.and ht

private theorem allowed_nhds (draws : List Draw) (f : Level → Times) (hf : Continuous f)
    (v0 : Level) (h : ∀ e ∈ draws, e.Allows (f v0)) :
    ∀ᶠ v in 𝓝 v0, ∀ e ∈ draws, e.Allows (f v) := by
  have he := (draws.toFinset.eventually_all (l := 𝓝 v0)
    (p := fun e v => e.Allows (f v))).mpr
      (fun e he => draw_allows_nhds f hf v0 e (h e (List.mem_toFinset.mp he)))
  exact he.mono fun _ hv e he => hv e (List.mem_toFinset.mpr he)

private theorem route_ordered {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hqp : q < p) {σ : Times}
    (hlegal : c.legal R q p σ) : (R.tree.retimeClocks (c.set q p σ)).orderedForks := by
  refine ((order_route (c.set q p σ) hR).mpr ⟨?_, hlegal⟩).2
  have hp : c.set q p σ c.p = p := Function.update_self _ _ _
  simp [jointTree, jointPast, List.ofFn_succ, comb_cons, comb_empty, scalarPairTree,
    CompactTree.retimeClocks, CompactForest.retimeClocks, strict_fork, twig,
    orderedForest, CompactTree.orderedForks, chart_set_zero, chart_set_old, hp, hq, hqp]

private theorem weak_ordered_eq {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q : Level} (hq : 0 < q) (hq1 : q < 1) {σ : Times}
    (hl : c.legal R q q σ) : Deletion.Ordered 0 (R.tree.retimeClocks (c.set q q σ)) := by
  let _ : (𝓝[Ioi q] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq1⟩
  have hS := closed_ordered R.tree (fun v => c.set q v σ) (fun _ => 0) (set_continuous_p c q σ)
    continuous_const
  have hle := (allowed_nhds R.draws (fun v => c.set q v σ) (set_continuous_p c q σ) q hl).filter_mono
    (nhdsWithin_le_nhds (s := Ioi q))
  have hev : ∀ᶠ v in 𝓝[Ioi q] q, id v ∈ {r : Level | Deletion.Ordered ((fun _ => (0:Level)) r)
      (R.tree.retimeClocks ((fun v => c.set q v σ) r))} := by
    filter_upwards [self_mem_nhdsWithin, hle] with v hv hvl
    exact Deletion.from_strict (route_ordered c hR hq hv hvl)
  exact hS.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hev

private theorem weak_ordered {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) {σ : Times}
    (hl : c.legal R q p σ) : Deletion.Ordered 0 (R.tree.retimeClocks (c.set q p σ)) := by
  rcases hqp.lt_or_eq with h | h
  · exact Deletion.from_strict (route_ordered c hR hq h hl)
  · rw [← h] at hl ⊢
    exact weak_ordered_eq c hR hq hq1 hl

private theorem epm_weak {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O))
    (hT : Deletion.Ordered 0 T) :
    endpointProductMoment D ht φ G A T =
      T.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun z => G (old z) * ∏ i ∈ A, φ (markedFluctuation D i T z)) := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : clockOrdered 0 t c := Sites.forward 0 T hT
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho, mapClocks_id]
  conv_rhs => rw [← he, CompactTree.namedEval_realize]
  rfl

private theorem product_family_continuous {O : Type} (D : Trial) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (G : (O → Configuration D.N) → ℝ) (I : Labels) (t : CompactShape (Name O))
    (w : Outcome (Configuration D.N) t) :
    Continuous (fun q : clocks t => productEndpointFamily D φ G I t q w) := by
  have hMean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  simp only [productEndpointFamily]
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => hφ.comp ?_)
  simp only [markedFluctuation, shareLeaf_realize]
  by_cases h : coincide (mark i false) (mark i true) t
  · simpa only [ite_eq_left h] using (continuous_const : Continuous (fun _ : clocks t => (0 : ℝ)))
  · simp only [ite_eq_right h]
    exact continuous_const.sub (hMean.comp (continuous_sharedLevel _ _ t))

private theorem epm_continuous {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O))
    (f : Level → Times) (hf : Continuous f) :
    Continuous (fun v => endpointProductMoment D ht φ G A (T.retimeClocks (f v))) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let t := (shapeOf T).1
  let S := (shapeOf T).2
  let w (v : Level) := mapClocks (f v) t S
  have hC : clockTendsto (𝓝 p) t w (w p) :=
    treeClockTendsto_retime t S (fun u => (((continuous_apply u).comp hf).tendsto p))
  let F := productEndpointFamily D φ G A
  have he (v : Level) : T.retimeClocks (f v) = CompactShape.realize t (w v) := by
    simp only [t, w, S, realize_mapClocks_retime, realize_shapeOf]
  simp only [ContinuousAt, he, endpointProductMoment]
  exact endpointValue_tendsto (trialCompleted D ht) D.s tendsto_const_nhds
    monotone_id rfl continuous_id (fun _ => F) F t hC (fun v =>
      ((product_family_continuous D φ hφ G A t v).tendsto (w p)).comp ((clockTendsto_iff _ _ _).mp hC))

private theorem eq_of_eventually {f : Level → ℝ} {x : Level} {l : Filter Level} [l.NeBot]
    (hl : l ≤ 𝓝 x) (hf : ContinuousAt f x) {C : ℝ} (h : ∀ᶠ v in l, f v = C) : f x = C :=
  tendsto_nhds_unique (hf.tendsto.mono_left hl) (tendsto_const_nhds.congr' (h.mono fun _ hv => hv.symm))

private theorem fixed_level {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {i : ℕ} (hi : i ∈ Finset.range a)
    (hs : ¬R.tree.shareLeaf (mark i false) (mark i true))
    (hf : R.tree.sharedLevel (mark i false) (mark i true) ∉ R.freeSlots) :
    R.tree.sharedLevel (mark i false) (mark i true) = c.q ∨
      R.tree.sharedLevel (mark i false) (mark i true) = c.p := by
  have hNames : R.tree.labels = (MarkedNames.active (O := JointName 1) (Finset.range a)).val :=
    c.panel.route_labels hR
  have hmem (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hNames, Finset.mem_val]
    exact (active_mark _ _ b).mpr hi
  have hfork : R.tree.sharedLevel (mark i false) (mark i true) ∈ R.tree.forkNodes :=
    sharedLevel_mem (hNames.symm ▸ (MarkedNames.active _).nodup) (hmem false) (hmem true) hs
  have hold := ((route_has_slot hR _).mp hfork).resolve_left hf
  rw [chart_forks c] at hold
  rcases Finset.mem_insert.mp hold with h | h
  · exact .inl h
  · exact .inr (Finset.mem_singleton.mp h)

private theorem read_strict {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (hν : ∀ q, d.ν {q} = 0) (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hqp : q < p) {σ : Times}
    (hl : c.legal R q p σ) {i : ℕ} (hi : i ∈ Finset.range a)
    (hs : ¬R.tree.shareLeaf (mark i false) (mark i true)) {j : ℕ} (hj : j ≠ 0) :
    endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ j) (fun _ => 1) {i}
        (R.tree.retimeClocks (c.set q p σ)) =
      replicaMoment d.D (c.set q p σ (R.tree.sharedLevel (mark i false) (mark i true))) 1 j := by
  set T := R.tree.retimeClocks (c.set q p σ)
  have ho : T.orderedForks := route_ordered c hR hq hqp hl
  have hNames : T.labels = (MarkedNames.active (O := JointName 1) (Finset.range a)).val := by
    simpa only [T, CompactTree.retime_labels] using c.panel.route_labels hR
  have hsT : ¬T.shareLeaf (mark i false) (mark i true) :=
    fun h => hs ((CompactTree.retime_shareLeaf _ _ _ R.tree).mp h)
  rw [endpointProductMoment_ordered _ _ _ _ _ _ ho]
  simp only [one_mul, Finset.prod_singleton]
  rw [fluctuationPower_read d.D d.f.hm d.f.size d.f.ht d.f.hc hν T ho hNames hi hj,
    productReplicaPower, ite_eq_right hsT,CompactTree.retime_sharedLevel _ (chart_set_top c q p σ)]

private theorem read_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (hν : ∀ q, d.ν {q} = 0) (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q : Level} (hq : 0 < q) (hq1 : q < 1) {σ : Times}
    (hl : c.legal R q q σ) {i : ℕ} (hi : i ∈ Finset.range a)
    (hs : ¬R.tree.shareLeaf (mark i false) (mark i true)) {j : ℕ} (hj : j ≠ 0) :
    endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ j) (fun _ => 1) {i}
        (R.tree.retimeClocks (c.set q q σ)) =
      replicaMoment d.D (c.set q q σ (R.tree.sharedLevel (mark i false) (mark i true))) 1 j := by
  set u := R.tree.sharedLevel (mark i false) (mark i true)
  have hφ : Continuous (fun x : ℝ => |x| ^ j) := continuous_abs.pow j
  by_cases hp : u = c.p
  · let g := fun v : Level => c.set v q σ
    let _ : (𝓝[Iio q] q).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hq⟩
    have hle := (allowed_nhds R.draws g (set_continuous_q c q σ) q hl).filter_mono
      (nhdsWithin_le_nhds (s := Iio q))
    have hpos : ∀ᶠ v in 𝓝[Iio q] q, (0:Level) < v :=
      (lt_mem_nhds hq).filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ v in 𝓝[Iio q] q, endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ j)
        (fun _ => 1) {i} (R.tree.retimeClocks (g v)) =
          replicaMoment d.D (c.set q q σ u) 1 j := by
      filter_upwards [self_mem_nhdsWithin, hle, hpos] with v hv hvl hv0
      rw [read_strict d hν c hR hv0 hv hvl hi hs hj]
      congr 1
      change c.set v q σ u = c.set q q σ u
      rw [hp, chart_set_cur, chart_set_cur]
    exact eq_of_eventually nhdsWithin_le_nhds
      ((epm_continuous d.D d.f.ht.1 _ hφ _ {i} R.tree g (set_continuous_q c q σ)).continuousAt) hev
  · let g := fun v : Level => c.set q v σ
    let _ : (𝓝[Ioi q] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq1⟩
    have hle := (allowed_nhds R.draws g (set_continuous_p c q σ) q hl).filter_mono
      (nhdsWithin_le_nhds (s := Ioi q))
    have hev : ∀ᶠ v in 𝓝[Ioi q] q, endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ j)
        (fun _ => 1) {i} (R.tree.retimeClocks (g v)) =
          replicaMoment d.D (c.set q q σ u) 1 j := by
      filter_upwards [self_mem_nhdsWithin, hle] with v hv hvl
      rw [read_strict d hν c hR hq hv hvl hi hs hj]
      congr 1
      change c.set q v σ u = c.set q q σ u
      simp only [ShortOrderedChart.set, Function.update_of_ne hp]
    exact eq_of_eventually nhdsWithin_le_nhds
      ((epm_continuous d.D d.f.ht.1 _ hφ _ {i} R.tree g (set_continuous_p c q σ)).continuousAt) hev

private theorem read_closed {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (hν : ∀ q, d.ν {q} = 0) (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) {σ : Times}
    (hl : c.legal R q p σ) {i : ℕ} (hi : i ∈ Finset.range a)
    (hs : ¬R.tree.shareLeaf (mark i false) (mark i true)) {j : ℕ} (hj : j ≠ 0) :
    endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ j) (fun _ => 1) {i}
        (R.tree.retimeClocks (c.set q p σ)) =
      replicaMoment d.D (c.set q p σ (R.tree.sharedLevel (mark i false) (mark i true))) 1 j := by
  rcases hqp.lt_or_eq with h | h
  · exact read_strict d hν c hR hq h hl hi hs hj
  · rw [← h] at hl ⊢
    exact read_eq d hν c hR hq hq1 hl hi hs hj

private theorem mixed_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) {σ : Times}
    (hl : c.legal R q p σ) {i j : ℕ} (hij : i ≠ j) :
    endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 2) (fun _ => 1) {i, j}
        (R.tree.retimeClocks (c.set q p σ)) =
      (R.tree.retimeClocks (c.set q p σ)).namedEval (trialCompleted d.D d.f.ht.1)
        d.D.profile.val d.D.s
        (fun w => (markedFluctuation d.D i (R.tree.retimeClocks (c.set q p σ)) w)^2 *
          (markedFluctuation d.D j (R.tree.retimeClocks (c.set q p σ)) w)^2) := by
  rw [epm_weak _ _ _ _ _ _ (weak_ordered c hR hq hq1 hqp hl)]
  simp only [one_mul, Finset.prod_pair hij, sq_abs]

section Meas
variable {s : ShortScope} {n a : ℕ}
variable (d : ShortOrderedData s n) (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels)

private theorem clip_measurable (b : ℝ) : Measurable (SKUpper.clip b) := by
  unfold SKUpper.clip
  exact (continuous_const.max (continuous_const.min continuous_id)).measurable

private theorem clocks_measurable {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => c.set x.1.2 (p x.1) x.2) := by
  have h₀ : Measurable (fun x : ShortOrderedZ × Times => Function.update x.2 0 (0 : Level)) :=
    measurable_update'.comp (measurable_snd.prodMk measurable_const)
  have h₁ : Measurable (fun x : ShortOrderedZ × Times =>
      Function.update (Function.update x.2 0 (0 : Level)) 1 (1 : Level)) :=
    measurable_update'.comp (h₀.prodMk measurable_const)
  have hq : Measurable (fun x : ShortOrderedZ × Times =>
      Function.update (Function.update (Function.update x.2 0 (0 : Level)) 1 (1 : Level)) c.q x.1.2) :=
    measurable_update'.comp (h₁.prodMk measurable_fst.snd)
  exact measurable_update'.comp (hq.prodMk (hp.comp measurable_fst))

private theorem draw_allows_measurable (e : Draw) : MeasurableSet {τ : Times | e.Allows τ} := by
  cases e with
  | stay | join => simp [Draw.Allows]
  | birth u q p =>
    exact (Draw.measurableDomain q p).preimage (measurable_id.prodMk (measurable_pi_apply u))

private theorem legal_measurable {p : ShortOrderedZ → Level} (hp : Measurable p) :
    MeasurableSet {x : ShortOrderedZ × Times | c.legal R x.1.2 (p x.1) x.2} := by
  have h (draws : List Draw) : MeasurableSet {τ : Times | ∀ e ∈ draws, e.Allows τ} := by
    induction draws with
    | nil => simp
    | cons e draws ih =>
      simpa only [List.forall_mem_cons, Set.ofPred_and] using (draw_allows_measurable e).inter ih
  exact (h R.draws).preimage (clocks_measurable c hp)

private theorem coefficient_regular (hR : R ∈ c.panels) :
    Regular (fun τ : Times => R.factor d.weights τ * scalarFactor d.Q d.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (Finset.range a) (R.tree.retimeClocks τ)) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have h := scalar_admissible d.Q d.D.profile.val
    (Heat.Sites.pair (O := JointName 1) (none, false) (none, true))
    (fun w => (pair_abs (none, false) (none, true) w).le) (Finset.range a)
  obtain ⟨B, hB, hb⟩ := h.bdd
  exact R.regular_panel (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν) h.scalar_treeMeasurable hB hb hR

private theorem coeff_measurable (hR : R ∈ c.panels) {p : ShortOrderedZ → Level}
    (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => d.coeff c R x.1.2 (p x.1) x.2) :=
  (coefficient_regular d c R hR).meas.comp (clocks_measurable c hp)

private theorem coeff_zero {q p : Level} {σ : Times} (h : ¬c.legal R q p σ) :
    d.coeff c R q p σ = 0 := by
  unfold ShortOrderedData.coeff
  dsimp only
  rw [R.factor_eq, ite_eq_right (show ¬R.allowed (c.set q p σ) from h), zero_mul]

private theorem phys_measurable {φ : ℝ → ℝ} (hφ : Measurable φ)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times => d.phys c R I φ x.1.2 (p x.1) x.2) := by
  have hm : Measurable (expectedSelfOverlap d.D) :=
    (continuous_vectorMeanOverlap d.D.profile.val d.D.β (oldTime d.D) d.D.s (oldTimeBound d.D)).measurable
  have hG (w : JointName 1 → Configuration d.D.N) :
      Measurable (fun z : ShortOrderedZ => shortTieClip d.D d.H z.2 w) := by
    unfold shortTieClip centeredPairClipAt
    exact ((clip_measurable d.H).comp (measurable_const.sub (hm.comp measurable_snd))).sub
      ((clipMeanAt_measurable d.D d.f.ht.1 d.H).comp measurable_snd)
  have h := endpointProductMoment_measurable d.D d.f.ht.1 φ hφ
    (fun z : ShortOrderedZ => shortTieClip d.D d.H z.2) hG I
  exact (times_family_eval _ h R.tree).comp (measurable_fst.prodMk (clocks_measurable c hp))

private theorem phys_bound (hH : 0 ≤ d.H) {φ : ℝ → ℝ} (hφ : ∀ x, |x| ≤ 2 → |φ x| ≤ 2)
    (q p : Level) (σ : Times) :
    ‖d.phys c R I φ q p σ‖ ≤ (2 * d.H) * 2 ^ I.card :=
  endpointProductMoment_bound d.D d.f.ht.1 φ (by norm_num) (by positivity) hφ _
    (fun _ => centeredPairClipAt_bound d.D hH q _ _) I _

private theorem panel_regular (hR : R ∈ c.panels) (hH : 0 ≤ d.H)
    {p : ShortOrderedZ → Level} (hp : Measurable p) :
    Measurable (fun x : ShortOrderedZ × Times =>
      d.coeff c R x.1.2 (p x.1) x.2 * d.phys c R I id x.1.2 (p x.1) x.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ShortOrderedZ × Times,
        ‖d.coeff c R x.1.2 (p x.1) x.2 * d.phys c R I id x.1.2 (p x.1) x.2‖ ≤ C := by
  refine ⟨(coeff_measurable d c R hR hp).mul (phys_measurable d c R I measurable_id hp), ?_⟩
  obtain ⟨B, hB, hb⟩ := (coefficient_regular d c R hR).bound
  refine ⟨B * ((2 * d.H) * 2 ^ I.card), by positivity, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hb _) (phys_bound d c R I hH (fun _ hx => hx) _ _ _) (norm_nonneg _) hB

private theorem placement_integrable {Z : Type*} [MeasurableSpace Z]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (χ : Measure Z) [IsFiniteMeasure χ]
    (slots : List ClockLevel) (F : Z × Times → ℝ)
    (h : Measurable F ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun z => integrateSlots ν (fun σ => F (z, σ)) slots id) χ ∧
      ∀ z, Regular (fun σ => F (z, σ)) := by
  obtain ⟨hm, C, hC, hb⟩ := h
  refine ⟨?_, fun z => ⟨hm.comp (measurable_const.prodMk measurable_id), C, hC, fun σ => hb (z, σ)⟩⟩
  have hI := (measurable_integrateSlots_family ν slots F hm).comp
    ((measurable_id (α := Z)).prodMk (measurable_const (a := (id : Times))))
  exact Integrable.of_bound hI.aestronglyMeasurable (ν.real univ ^ slots.length * C)
    (.of_forall fun z => integrateSlots_norm_le ν slots _ hC (fun σ => hb (z, σ)) id)

private theorem mixed_regular {p : ShortOrderedZ → Level} (hp : Measurable p) (z : ShortOrderedZ)
    (A : Labels) :
    Regular (fun σ => if c.legal R z.2 (p z) σ then
      endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 2) (fun _ => 1) A
        (R.tree.retimeClocks (c.set z.2 (p z) σ)) else 0) := by
  have hφ : Measurable (fun x : ℝ => |x| ^ 2) := (continuous_abs.pow 2).measurable
  have h := endpointProductMoment_measurable (O := JointName 1) d.D d.f.ht.1
    (fun x : ℝ => |x| ^ 2) hφ
    (fun _ : ShortOrderedZ => fun _ : JointName 1 → Configuration d.D.N => (1:ℝ))
    (fun _ => measurable_const) A
  have hE := ((times_family_eval _ h R.tree).comp
    (measurable_fst.prodMk (clocks_measurable c hp))).comp
      (measurable_const.prodMk measurable_id : Measurable (fun σ : Times => (z, σ)))
  have hL : MeasurableSet {σ : Times | c.legal R z.2 (p z) σ} :=
    (legal_measurable c R hp).preimage (measurable_const.prodMk measurable_id)
  refine ⟨Measurable.ite hL hE measurable_const, 1 * 4 ^ A.card, by positivity, fun σ => ?_⟩
  split
  · exact endpointProductMoment_bound d.D d.f.ht.1 _ (by norm_num) zero_le_one
      (fun x hx => by
        rw [abs_pow, abs_abs]
        nlinarith [abs_nonneg x]) _ (fun _ => by norm_num) A _
  · rw [norm_zero]
    positivity

private theorem replica_regular (t : Level) :
    Regular (fun σ : Times => replicaMoment d.D (σ t) 1 2) := by
  have he (q : Level) : replicaMoment d.D q 1 2 = evenReplicaCharge d.D 1 q :=
    replicaMoment_even_eq d.D 1 q
  simp only [he]
  exact ⟨(evenReplicaCharge_measurable d.D d.f.ht.1 1).comp (measurable_pi_apply t), 4,
    by norm_num, fun σ => (evenReplicaCharge_bound d.D 1 (σ t)).trans_eq (by norm_num)⟩

end Meas

private theorem free_mass_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, freeMeasure, parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem integrate_slots_abs_le (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (slots : List ClockLevel) (σ : Times) {F G : Times → ℝ} (hF : Regular F) (hG : Regular G)
    (h : ∀ τ, |F τ| ≤ G τ) :
    |integrateSlots ν F slots σ| ≤ integrateSlots ν G slots σ := by
  induction slots generalizing σ with
  | nil => exact h σ
  | cons u slots ih =>
    simp only [integrateSlots]
    exact abs_integral_le_integral_abs.trans
      (integral_mono ((hF.integrateSlots ν slots).integrable σ u).abs
        ((hG.integrateSlots ν slots).integrable σ u) (fun r => ih (Function.update σ u r)))

private theorem integrate_one_slot (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) (f : ClockLevel → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hf0 : ∀ x, 0 ≤ f x) (t : ClockLevel) :
    ∀ (L : List ClockLevel), t ∈ L → ∀ σ : Times,
      integrateSlots ν (fun τ => f (τ t)) L σ ≤ ∫ x, f x ∂ν := by
  have hreg : Regular (fun τ : Times => f (τ t)) :=
    ⟨hf.comp (measurable_pi_apply t), B, (norm_nonneg _).trans (hB 0), fun σ => hB _⟩
  have hI0 : 0 ≤ ∫ x, f x ∂ν := integral_nonneg hf0
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)
  intro L
  induction L with
  | nil => intro h; cases h
  | cons u L ih =>
    intro ht σ
    simp only [integrateSlots]
    by_cases hL : t ∈ L
    · calc (∫ r, integrateSlots ν (fun τ => f (τ t)) L (Function.update σ u r) ∂ν)
          ≤ ∫ _r, (∫ x, f x ∂ν) ∂ν :=
            integral_mono ((hreg.integrateSlots ν L).integrable σ u) (integrable_const _)
              (fun r => ih hL _)
        _ = ν.real univ * ∫ x, f x ∂ν := by rw [integral_const, smul_eq_mul]
        _ ≤ ∫ x, f x ∂ν := mul_le_of_le_one_left hI0 hν
    · have hu : u = t := ((List.mem_cons.mp ht).resolve_right hL).symm
      subst hu
      have hconst (r : ClockLevel) : integrateSlots ν (fun τ => f (τ u)) L (Function.update σ u r) =
          f r * ν.real univ ^ L.length := by
        have h := integrateSlots_factor ν L (fun τ => f (τ u)) (fun _ => 1)
          (fun v hv τ x => by
            rw [Function.update_of_ne (fun h : u = v => hL (by rw [h]; exact hv))])
          (Function.update σ u r)
        simp only [mul_one] at h
        rw [h, integrateSlots_constant, mul_one, Function.update_self]
      simp only [hconst]
      rw [integral_mul_const]
      exact mul_le_of_le_one_right hI0 (pow_le_one₀ measureReal_nonneg hν)

private theorem epm_nonneg {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) (A : Labels) (T : CompactTree (Name O)) :
    0 ≤ endpointProductMoment D ht φ (fun _ => 1) A T := by
  rw [← realize_shapeOf T, epm_realize]
  exact integral_nonneg fun w => mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ => hφ _)

private theorem slot_bound {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hν : ∀ q, d.ν {q} = 0) (hH : 0 ≤ d.H) (c : ShortOrderedChart a) (ha : a ∈ Finset.Icc 3 4)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) (hlive : shortOrderedLive R (Finset.range a))
    {i0 : ℕ} (hi0 : i0 ∈ Finset.range a)
    (hloc : R.tree.sharedLevel (mark i0 false) (mark i0 true) ∉ R.freeSlots)
    (b : Bool) {sc : ℝ} (hsc : 0 < sc) (z : ShortOrderedZ) (hz : z.2 ∈ Ioo (0:Level) 1)
    (hzp : z.2 ≤ shortOrderedEnd b z)
    (hcoef : ∀ σ, |d.coeff c R z.2 (shortOrderedEnd b z) σ| ≤ k) :
    |d.panel c R (Finset.range a) (shortOrderedEnd b) z| ≤
      k * (4 * d.H * ∑ j ∈ (Finset.range a).erase i0,
        (if R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots then
          sc * d.D₂ + integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc
        else 2 * (replicaMoment d.D z.2 1 3 + replicaMoment d.D (shortOrderedEnd b z) 1 3))) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have hpm : Measurable (shortOrderedEnd b) := by
    unfold shortOrderedEnd
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have h3 : 3 ≤ (Finset.range a).card := by
    rw [Finset.card_range]; exact (Finset.mem_Icc.mp ha).1
  have h4 : (Finset.range a).card ≤ 4 := by
    rw [Finset.card_range]; exact (Finset.mem_Icc.mp ha).2
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hCu : 0 ≤ replicaMoment d.D z.2 1 3 + replicaMoment d.D (shortOrderedEnd b z) 1 3 :=
    add_nonneg (Energy.replicaMoment_nonneg' _ _ _ _) (Energy.replicaMoment_nonneg' _ _ _ _)
  let E := (Finset.range a).erase i0
  let fr (j : ℕ) : Prop := R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots
  let Cu := replicaMoment d.D z.2 1 3 + replicaMoment d.D (shortOrderedEnd b z) 1 3
  let Mx (j : ℕ) (σ : Times) : ℝ := if c.legal R z.2 (shortOrderedEnd b z) σ then
      endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 2) (fun _ => 1) {i0, j}
        (R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)) else 0
  let Ft (j : ℕ) (σ : Times) : ℝ := if fr j then
      sc * replicaMoment d.D (σ (R.tree.sharedLevel (mark j false) (mark j true))) 1 2 +
        sc⁻¹ * Mx j σ
    else 2 * Cu
  have hMx0 (j : ℕ) (σ : Times) : 0 ≤ Mx j σ := by
    unfold Mx
    split
    · exact epm_nonneg _ _ _ (fun _ => by positivity) _ _
    · exact le_rfl
  have hFt0 (j : ℕ) (σ : Times) : 0 ≤ Ft j σ := by
    unfold Ft
    split
    · exact add_nonneg (mul_nonneg hsc.le (Energy.replicaMoment_nonneg' _ _ _ _))
        (mul_nonneg (inv_nonneg.mpr hsc.le) (hMx0 j σ))
    · exact mul_nonneg zero_le_two hCu

  have hpt (σ : Times) :
      |d.coeff c R z.2 (shortOrderedEnd b z) σ *
          d.phys c R (Finset.range a) id z.2 (shortOrderedEnd b z) σ| ≤
        (k * (2 * d.H * 2)) * ∑ j ∈ E, Ft j σ := by
    by_cases hl : c.legal R z.2 (shortOrderedEnd b z) σ
    · set T := R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ) with hT
      have htb := tree_bound d.D d.f.ht.1 T (Finset.range a) i0 hi0 h3 h4 fr hsc
        (mul_nonneg zero_le_two hH) (shortTieClip d.D d.H z.2)
        (fun w => centeredPairClipAt_bound d.D hH z.2 _ _)
      have hsum : (∑ j ∈ E, (if fr j then
          sc * endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 2) (fun _ => 1) {j} T +
            endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 2) (fun _ => 1) {i0, j} T / sc
        else endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 3) (fun _ => 1) {i0} T +
            endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 3) (fun _ => 1) {j} T)) ≤
          ∑ j ∈ E, Ft j σ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjI : j ∈ Finset.range a := Finset.mem_of_mem_erase hj
        by_cases hf : fr j
        · simp only [Ft, hf, ↓reduceIte, Mx, hl]
          rw [read_closed d hν c hR hz.1 hz.2 hzp hl hjI (hlive j hjI) two_ne_zero,
            chart_set_free c hR _ _ σ hf, div_eq_inv_mul]
        · simp only [Ft, hf, ↓reduceIte]
          have hlev (m : ℕ) (hm : m ∈ Finset.range a)
              (hmf : R.tree.sharedLevel (mark m false) (mark m true) ∉ R.freeSlots) :
              endpointProductMoment d.D d.f.ht.1 (fun x => |x| ^ 3) (fun _ => 1) {m} T ≤ Cu := by
            rw [read_closed d hν c hR hz.1 hz.2 hzp hl hm (hlive m hm) three_ne_zero]
            rcases fixed_level c hR hm (hlive m hm) hmf with h | h
            · rw [h, chart_set_old]
              exact le_add_of_nonneg_right (Energy.replicaMoment_nonneg' _ _ _ _)
            · rw [h, chart_set_cur]
              exact le_add_of_nonneg_left (Energy.replicaMoment_nonneg' _ _ _ _)
          linarith [hlev i0 hi0 hloc, hlev j hjI hf]
      have hphys : d.phys c R (Finset.range a) id z.2 (shortOrderedEnd b z) σ =
          endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) (Finset.range a) T := rfl
      rw [abs_mul, hphys]
      calc |d.coeff c R z.2 (shortOrderedEnd b z) σ| *
            |endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) (Finset.range a) T|
          ≤ k * (2 * d.H * 2 * ∑ j ∈ E, Ft j σ) :=
            mul_le_mul (hcoef σ) (htb.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
              (abs_nonneg _) hk0
        _ = _ := by ring
    · rw [coeff_zero d c R hl, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hFt0 j σ)

  have hreg := (placement_integrable d.ν (Measure.dirac z) R.freeSlots _
    (panel_regular d c R (Finset.range a) hR hH hpm)).2 z
  have hMxreg (j : ℕ) : Regular (Mx j) := mixed_regular d c R hpm z {i0, j}
  have hFtreg (j : ℕ) : Regular (Ft j) := by
    unfold Ft
    by_cases hf : fr j
    · simp only [hf, ↓reduceIte]
      exact (regular_mul (regular_const sc) (replica_regular d _)).add
        (regular_mul (regular_const _) (hMxreg j))
    · simp only [hf, ↓reduceIte]
      exact regular_const _
  have hBreg : Regular (fun σ => (k * (2 * d.H * 2)) * ∑ j ∈ E, Ft j σ) :=
    regular_mul (regular_const _) (regular_finsetSum E Ft fun j _ => hFtreg j)
  have hstep := integrate_slots_abs_le d.ν R.freeSlots id hreg hBreg hpt
  rw [integrateSlots_factor d.ν R.freeSlots (fun _ => k * (2 * d.H * 2)) _ (fun _ _ _ _ => rfl),
    integrateSlots_finsetSum d.ν R.freeSlots E Ft (fun j _ => hFtreg j)] at hstep
  have hν1 : d.ν.real univ ≤ 1 := free_mass_le_one d.D
  have hterm (j : ℕ) (hj : j ∈ E) : integrateSlots d.ν (Ft j) R.freeSlots id ≤
      (if R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots then
          sc * d.D₂ + integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc
        else 2 * Cu) := by
    have hne : i0 ≠ j := (Finset.ne_of_mem_erase hj).symm
    by_cases hf : fr j
    · have hfr : R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots := hf
      simp only [Ft, hf, hfr, ↓reduceIte]
      have hrr := replica_regular d (R.tree.sharedLevel (mark j false) (mark j true))
      rw [integrateSlots_add d.ν R.freeSlots _ _ (regular_mul (regular_const sc) hrr)
          (regular_mul (regular_const _) (hMxreg j)),
        integrateSlots_factor d.ν R.freeSlots (fun _ => sc) _ (fun _ _ _ _ => rfl),
        integrateSlots_factor d.ν R.freeSlots (fun _ => sc⁻¹) _ (fun _ _ _ _ => rfl)]
      have hmix : integrateSlots d.ν (Mx j) R.freeSlots id =
          integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id := by
        congr 1
        funext σ
        unfold Mx ShortOrderedData.mixedSquare
        dsimp only
        split
        · next hl => exact mixed_eq d c hR hz.1 hz.2 hzp hl hne
        · rfl
      have hD := integrate_one_slot d.ν hν1 (fun x => replicaMoment d.D x 1 2)
        (by
          rw [show (fun x => replicaMoment d.D x 1 2) = evenReplicaCharge d.D 1 from
            funext fun x => replicaMoment_even_eq d.D 1 x]
          exact evenReplicaCharge_measurable d.D d.f.ht.1 1)
        (fun x => (le_of_eq (congrArg norm (replicaMoment_even_eq d.D 1 x))).trans
          ((evenReplicaCharge_bound d.D 1 x).trans_eq (by norm_num : (2:ℝ) ^ (2 * 1) = 4)))
        (fun x => Energy.replicaMoment_nonneg' _ _ _ _) _ R.freeSlots hfr id
      rw [hmix, div_eq_inv_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hD hsc.le) le_rfl
    · have hfr : R.tree.sharedLevel (mark j false) (mark j true) ∉ R.freeSlots := hf
      simp only [Ft, hf, hfr, ↓reduceIte]
      rw [integrateSlots_constant]
      exact mul_le_of_le_one_left (mul_nonneg zero_le_two hCu) (pow_le_one₀ measureReal_nonneg hν1)
  refine hstep.trans ?_
  calc k * (2 * d.H * 2) * ∑ j ∈ E, integrateSlots d.ν (Ft j) R.freeSlots id
      ≤ k * (2 * d.H * 2) * ∑ j ∈ E, (if R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots then
          sc * d.D₂ + integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc
        else 2 * Cu) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = _ := by ring

private theorem final_arith {k L H M sc D r : ℝ} (hk : 5 ≤ k) (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hM : 0 < M) (hsc : 0 < sc) (hD : D ≤ k * sc ^ 2)
    (hr12 : r ^ 12 ≤ sc ^ 4) (hs3 : sc ^ 3 * M ≤ k ^ 2) :
    k * (4 * H * (3 * (2 * sc * D + k ^ 5 * (sc ^ 2 * D + r ^ 12) / sc + 4 * (k * L ^ 2 / M)))) ≤
      (k * L) ^ 12 * H / M := by
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hs3' : sc ^ 3 ≤ k ^ 2 / M := (le_div_iff₀ hM).mpr hs3
  have hA : sc * D ≤ k ^ 3 / M := by
    calc sc * D ≤ sc * (k * sc ^ 2) := mul_le_mul_of_nonneg_left hD hsc.le
      _ = k * sc ^ 3 := by ring
      _ ≤ k * (k ^ 2 / M) := mul_le_mul_of_nonneg_left hs3' hk0
      _ = k ^ 3 / M := by ring
  have hB : r ^ 12 / sc ≤ k ^ 2 / M := by
    refine le_trans ?_ hs3'
    rw [div_le_iff₀ hsc]
    calc r ^ 12 ≤ sc ^ 4 := hr12
      _ = sc ^ 3 * sc := by ring
  have e1 : k ^ 5 * (sc ^ 2 * D + r ^ 12) / sc = k ^ 5 * (sc * D) + k ^ 5 * (r ^ 12 / sc) := by
    field_simp
  have hG : 2 * sc * D + k ^ 5 * (sc ^ 2 * D + r ^ 12) / sc + 4 * (k * L ^ 2 / M) ≤
      (2 * k ^ 3 + k ^ 8 + k ^ 7 + 4 * k * L ^ 2) / M := by
    rw [e1]
    have h5 : 0 ≤ k ^ 5 := pow_nonneg hk0 5
    calc 2 * sc * D + (k ^ 5 * (sc * D) + k ^ 5 * (r ^ 12 / sc)) + 4 * (k * L ^ 2 / M)
        ≤ 2 * (k ^ 3 / M) + (k ^ 5 * (k ^ 3 / M) + k ^ 5 * (k ^ 2 / M)) + 4 * (k * L ^ 2 / M) := by
          have := mul_le_mul_of_nonneg_left hA h5
          have := mul_le_mul_of_nonneg_left hB h5
          nlinarith
      _ = (2 * k ^ 3 + k ^ 8 + k ^ 7 + 4 * k * L ^ 2) / M := by
          field_simp
          ring
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hX : 2 * k ^ 3 + k ^ 8 + k ^ 7 + 4 * k * L ^ 2 ≤ 8 * k ^ 8 * L ^ 2 := by
    have h38 : k ^ 3 ≤ k ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    have h78 : k ^ 7 ≤ k ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
    have h18 : k ≤ k ^ 8 := le_self_pow₀ hk1 (by norm_num)
    have hk8 : 0 ≤ k ^ 8 := pow_nonneg hk0 8
    nlinarith [mul_le_mul_of_nonneg_right h18 (by linarith : (0:ℝ) ≤ L ^ 2),
      mul_le_mul_of_nonneg_left hL2 hk8]
  have hfin : k * (12 * (8 * k ^ 8 * L ^ 2)) ≤ (k * L) ^ 12 := by
    have hk3 : 96 ≤ k ^ 3 := by nlinarith
    have hL12 : L ^ 2 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num)
    have hk9 : 0 ≤ k ^ 9 := pow_nonneg hk0 9
    calc k * (12 * (8 * k ^ 8 * L ^ 2)) = 96 * k ^ 9 * L ^ 2 := by ring
      _ ≤ k ^ 3 * k ^ 9 * L ^ 12 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hk3 hk9) hL12 (by positivity) (by positivity)
      _ = (k * L) ^ 12 := by ring
  calc k * (4 * H * (3 * (2 * sc * D + k ^ 5 * (sc ^ 2 * D + r ^ 12) / sc + 4 * (k * L ^ 2 / M))))
      ≤ k * (4 * H * (3 * ((2 * k ^ 3 + k ^ 8 + k ^ 7 + 4 * k * L ^ 2) / M))) := by
        gcongr
    _ ≤ k * (4 * H * (3 * (8 * k ^ 8 * L ^ 2 / M))) := by
        gcongr
    _ = (k * (12 * (8 * k ^ 8 * L ^ 2))) * H / M := by ring
    _ ≤ (k * L) ^ 12 * H / M := by
        gcongr

private theorem prescribed_main {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hg : d.Good k) (hscalar : d.Scalar k) (hcross : d.CrossCost k) : d.Prescribed k := by
  intro a c ha R hR hlive hnf b
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let _ : IsFiniteMeasure d.χ := hg.geom.finite
  obtain ⟨i0, hi0, hloc⟩ : ∃ i0 ∈ Finset.range a,
      R.tree.sharedLevel (mark i0 false) (mark i0 true) ∉ R.freeSlots := by
    by_contra h
    exact hnf fun i hi => by
      by_contra h'
      exact h ⟨i, hi, h'⟩

  have hN0 : 0 < d.D.N := d.D.positiveSize
  have hr : 0 < d.x.r := radius_pos hN0
  have hr1 : d.x.r ≤ 1 := radius_le hN0
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hA0 : 0 < d.x.A := zero_lt_one.trans_le hA1
  have hH : 0 ≤ d.H := mul_nonneg hr.le (Real.rpow_nonneg hA0.le _)
  have hρ0 : 0 < d.D.ρ := d.f.ht.1
  have hρ1 : d.D.ρ ≤ 1 / 2 := by
    have h := d.x.ht
    have he : d.D.ρ = d.x.ρ := d.x.time.2.2.1
    rw [he]; exact h
  have hAr : d.x.A * d.x.r ^ 2 = d.D.ρ := by
    have he : hardStart d.D.N = (radius d.D.N) ^ 2 := rfl
    change d.D.ρ / hardStart d.D.N * (radius d.D.N) ^ 2 = d.D.ρ
    rw [he]
    field_simp
  set w := d.x.A ^ (1/3:ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hA0 _
  have hw3 : w ^ 3 = d.x.A := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow hA1 (by norm_num)
  set sc := d.scale with hscdef
  have hsc : sc = d.x.r / w := by
    rw [hscdef, ShortOrderedData.scale, Real.rpow_neg hA0.le, div_eq_mul_inv, hw]
    norm_num
    ring
  have hsc0 : 0 < sc := by rw [hsc]; positivity
  have hD₂ : d.D₂ ≤ k * sc ^ 2 := by
    have h := hg.bounds.replica.2
    have he : d.x.A ^ (-(2/3:ℝ)) = (w ^ 2)⁻¹ := by
      rw [Real.rpow_neg hA0.le, hw, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      norm_num
    rw [he] at h
    rw [hsc, div_pow]
    calc d.D₂ ≤ k * d.x.r ^ 2 * (w ^ 2)⁻¹ := h
      _ = k * (d.x.r ^ 2 / w ^ 2) := by ring
  have hD0 : 0 ≤ d.D₂ := integral_nonneg fun _ => Energy.replicaMoment_nonneg' _ _ _ _
  have hr12 : d.x.r ^ 12 ≤ sc ^ 4 := by
    rw [hsc, div_pow, le_div_iff₀ (by positivity)]
    have hw4 : w ^ 4 ≤ d.x.A ^ 2 := by
      calc w ^ 4 = w * w ^ 3 := by ring
        _ ≤ w ^ 3 * w ^ 3 := by
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ hw1 (by norm_num)) (by positivity)
        _ = d.x.A ^ 2 := by rw [hw3]; ring
    have hrr : d.x.r ^ 4 ≤ 1 := pow_le_one₀ hr.le hr1
    calc d.x.r ^ 12 * w ^ 4 ≤ d.x.r ^ 12 * d.x.A ^ 2 :=
          mul_le_mul_of_nonneg_left hw4 (by positivity)
      _ = d.x.r ^ 4 * (d.x.A * d.x.r ^ 2) ^ 2 * d.x.r ^ 4 := by ring
      _ ≤ 1 * 1 * d.x.r ^ 4 := by
          rw [hAr]
          gcongr
          nlinarith
      _ = d.x.r ^ 4 := by ring
  have hM : d.x.M = d.D.β ^ 2 * d.x.A / d.x.r ^ 3 :=
    SKSharp.UpperFlank.physical_clockMass hN0 rfl
  have hβ0 : 0 < d.D.β := d.D.positiveBeta
  have hβk : d.D.β ≤ k := by
    have h := hg.geom.constants.1
    have he : d.D.β = s.β := d.x.time.2.1
    rw [he]; exact h
  have hM0 : 0 < d.x.M := by rw [hM]; positivity
  have hs3 : sc ^ 3 * d.x.M ≤ (k:ℝ) ^ 2 := by
    rw [hM, hsc, div_pow, hw3]
    have key : ∀ A r β : ℝ, 0 < A → 0 < r → r ^ 3 / A * (β ^ 2 * A / r ^ 3) = β ^ 2 := by
      intro A r β hA hr
      field_simp
    rw [key _ _ _ hA0 hr]
    exact pow_le_pow_left₀ hβ0.le hβk 2
  have hk5 : (5:ℝ) ≤ k := by
    exact_mod_cast (show 5 ≤ k from le_trans (by decide) hg.geom.large)
  have hL : 1 ≤ d.L := by
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith [Real.log_nonneg hA1]

  have hstart : hardStart d.x.O.N ≤ d.x.O.ρ := by
    rw [d.x.time.1, d.x.time.2.2.1]
    exact d.x.hρ
  have hν : ∀ u, d.ν {u} = 0 := trialCenterAtomless d.x.O d.D hstart d.x.penalty
  have hqMap : ∀ᵐ q ∂d.χ.map Prod.snd, q ∈ Ioo (0:Level) 1 :=
    (hg.geom.carrier.mono fun _ h => h.1.1).filter_mono
      (ae_mono (show d.χ.map Prod.snd ≤ d.x.η from hg.geom.dom false))
  have hq : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 :=
    ae_of_ae_map measurable_snd.aemeasurable hqMap
  have hac : (d.x.χ d.π).AbsolutelyContinuous d.π :=
    Measure.absolutelyContinuous_of_le d.pair.history.dominated
  have hord : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    (Filter.Eventually.filter_mono hac.ae_le d.pair.actual.pair).mono fun z hz => hz.1.le
  have hχ : d.χ.real univ ≤ 2 := calc
    _ ≤ 2 * d.x.v := hg.geom.small
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left d.x.band (by norm_num)
    _ = 2 := mul_one 2
  have hpm : Measurable (shortOrderedEnd b) := by
    unfold shortOrderedEnd
    cases b
    · exact measurable_snd
    · exact measurable_fst

  have hpanel : Integrable (d.panel c R (Finset.range a) (shortOrderedEnd b)) d.χ :=
    (placement_integrable d.ν d.χ R.freeSlots _
      (panel_regular d c R (Finset.range a) hR hH hpm)).1

  let E := (Finset.range a).erase i0
  let Cu (z : ShortOrderedZ) := replicaMoment d.D z.2 1 3 + replicaMoment d.D (shortOrderedEnd b z) 1 3
  let g (j : ℕ) (z : ShortOrderedZ) : ℝ :=
    if R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots then
      sc * d.D₂ + integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc
    else 2 * Cu z
  have hcube0 : d.Cost (fun z => replicaMoment d.D z.2 1 3) (k * d.L ^ 2 / d.x.M) :=
    hg.bounds.cube false
  have hcubeb := hg.bounds.cube b
  have hCuInt : Integrable Cu d.χ := hcube0.1.add hcubeb.1
  have hCuInt' : ∫ z, Cu z ∂d.χ ≤ 2 * (k * d.L ^ 2 / d.x.M) := by
    rw [integral_add hcube0.1 hcubeb.1]
    have h1 : ∫ z, replicaMoment d.D z.2 1 3 ∂d.χ ≤ k * d.L ^ 2 / d.x.M :=
      (integral_mono hcube0.1 hcube0.1.abs fun _ => le_abs_self _).trans hcube0.2
    have h2 : ∫ z, replicaMoment d.D (shortOrderedEnd b z) 1 3 ∂d.χ ≤ k * d.L ^ 2 / d.x.M :=
      (integral_mono hcubeb.1 hcubeb.1.abs fun _ => le_abs_self _).trans hcubeb.2
    linarith
  let Gb : ℝ := 2 * sc * d.D₂ + (k:ℝ) ^ 5 * (sc ^ 2 * d.D₂ + d.x.r ^ 12) / sc +
    4 * (k * d.L ^ 2 / d.x.M)
  have hgj (j : ℕ) (hj : j ∈ E) : Integrable (g j) d.χ ∧ ∫ z, g j z ∂d.χ ≤ Gb := by
    have hjI : j ∈ Finset.range a := Finset.mem_of_mem_erase hj
    have hne : i0 ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hcubeNN : 0 ≤ k * d.L ^ 2 / d.x.M := by positivity
    have hG1 : 0 ≤ 2 * sc * d.D₂ := by positivity
    have hG2 : 0 ≤ (k:ℝ) ^ 5 * (sc ^ 2 * d.D₂ + d.x.r ^ 12) / sc := by positivity
    by_cases hf : R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots
    · have hdbl : ShortOrderedData.double c R i0 j :=
        ⟨ha, hR, hlive, hi0, hjI, hloc, fun h => h hf⟩
      obtain ⟨hmi, hml⟩ := hcross c R i0 j hdbl b
      have hInt : Integrable (g j) d.χ := by
        have : g j = fun z => sc * d.D₂ +
            integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc := by
          funext z; simp only [g, hf, ↓reduceIte]
        rw [this]
        exact (integrable_const _).add (hmi.div_const sc)
      refine ⟨hInt, ?_⟩
      have : g j = fun z => sc * d.D₂ +
          integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id / sc := by
        funext z; simp only [g, hf, ↓reduceIte]
      rw [this, integral_add (integrable_const _) (hmi.div_const sc), integral_const, smul_eq_mul,
        integral_div]
      have hmix : ∫ z, integrateSlots d.ν (fun σ => d.mixedSquare c R i0 j b σ z) R.freeSlots id ∂d.χ ≤
          (k:ℝ) ^ 5 * (sc ^ 2 * d.D₂ + d.x.r ^ 12) :=
        (integral_mono hmi hmi.abs fun _ => le_abs_self _).trans hml
      have h1 : d.χ.real univ * (sc * d.D₂) ≤ 2 * sc * d.D₂ := by
        calc d.χ.real univ * (sc * d.D₂) ≤ 2 * (sc * d.D₂) :=
              mul_le_mul_of_nonneg_right hχ (by positivity)
          _ = 2 * sc * d.D₂ := by ring
      have h2 := div_le_div_of_nonneg_right hmix hsc0.le
      show _ ≤ 2 * sc * d.D₂ + (k:ℝ) ^ 5 * (sc ^ 2 * d.D₂ + d.x.r ^ 12) / sc +
        4 * (k * d.L ^ 2 / d.x.M)
      linarith
    · have : g j = fun z => 2 * Cu z := by
        funext z; simp only [g, hf, ↓reduceIte]
      rw [this]
      refine ⟨hCuInt.const_mul 2, ?_⟩
      rw [integral_const_mul]
      show _ ≤ 2 * sc * d.D₂ + (k:ℝ) ^ 5 * (sc ^ 2 * d.D₂ + d.x.r ^ 12) / sc +
        4 * (k * d.L ^ 2 / d.x.M)
      linarith
  let Φ (z : ShortOrderedZ) : ℝ := k * (4 * d.H * ∑ j ∈ E, g j z)
  have hΦint : Integrable Φ d.χ :=
    ((integrable_finsetSum E fun j hj => (hgj j hj).1).const_mul (4 * d.H)).const_mul k
  have hbound : ∀ᵐ z ∂d.χ, |d.panel c R (Finset.range a) (shortOrderedEnd b) z| ≤ Φ z := by
    have hsc_ae := hscalar c (Finset.Icc_subset_Icc (by norm_num) le_rfl ha) R hR
    filter_upwards [hq, hord, hsc_ae] with z hz hzz hcz
    have hzp : z.2 ≤ shortOrderedEnd b z := by
      unfold shortOrderedEnd
      cases b
      · exact le_rfl
      · exact hzz
    have hpI : shortOrderedEnd b z ∈ Icc z.2 z.1 := by
      unfold shortOrderedEnd
      cases b
      · exact ⟨le_rfl, hzz⟩
      · exact ⟨hzz, le_rfl⟩
    exact slot_bound d k hν hH c ha hR hlive hi0 hloc b hsc0 z hz hzp
      (fun σ => (hcz _ hpI σ).1)
  refine ⟨hpanel, ?_⟩
  have hcardE : (E.card : ℝ) ≤ 3 := by
    have : E.card = a - 1 := by
      rw [Finset.card_erase_of_mem hi0, Finset.card_range]
    rw [this]
    have := (Finset.mem_Icc.mp ha).2
    exact_mod_cast (by omega : a - 1 ≤ 3)
  have hGb0 : 0 ≤ Gb := by positivity
  calc listAbs d.χ (d.panel c R (Finset.range a) (shortOrderedEnd b))
      ≤ ∫ z, Φ z ∂d.χ := integral_mono_ae hpanel.abs hΦint hbound
    _ = k * (4 * d.H * ∑ j ∈ E, ∫ z, g j z ∂d.χ) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum E fun j hj => (hgj j hj).1]
    _ ≤ k * (4 * d.H * (3 * Gb)) := by
        gcongr
        calc ∑ j ∈ E, ∫ z, g j z ∂d.χ ≤ ∑ _j ∈ E, Gb := Finset.sum_le_sum fun j hj => (hgj j hj).2
          _ = E.card * Gb := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * Gb := mul_le_mul_of_nonneg_right hcardE hGb0
    _ ≤ (k * d.L) ^ 12 * d.H / d.x.M :=
        final_arith hk5 hL hH hM0 hsc0 hD₂ hr12 hs3

public theorem ShortOrderedYoung : SKSharp.ShortOrderedYoungStatement := by
  intro s
  refine .of_forall fun k => .of_forall fun n => ?_
  intro d _ hg hscalar hcross
  exact prescribed_main d k hg hscalar hcross

end
end SKSharp.Short.Proofs
