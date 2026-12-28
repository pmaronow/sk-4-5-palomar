module
public import SX.Short.Statements.OrderedPanels
import EnergyThermalSignedMoments
import HeatCubicTruncation
import UpperMeshTruncation
import UActualClock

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

private theorem endpoint_bound {O : Type} [Fintype O] (D : Trial) {m : ℕ}
    (hm : 0 < m) (hN : D.N = m + 1) (hρ : D.ρ ∈ Ioo (0 : ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {J I : Labels}
    (hNames : T.labels = (MarkedNames.active (O := O) J).val) (hIJ : I ⊆ J) (hne : I.Nonempty)
    (hSep : ∀ i ∈ I, ¬T.shareLeaf (mark i false) (mark i true))
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (G : (O → Configuration D.N) → ℝ) (hG : ∀ w, |G w| ≤ C) :
    |endpointProductMoment D hρ.1 (if I.card ≤ 2 then id else SKUpper.clip b) G I T| ≤
      C * ∑ i ∈ I, (if I.card = 1 then Real.sqrt (replicaMoment D (T.sharedLevel (mark i false) (mark i true)) 1 2)
        else b ^ (I.card - 2) * replicaMoment D (T.sharedLevel (mark i false) (mark i true)) 1 2) := by
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let X (i : ℕ) (w : Outcome (Configuration D.N) t) := markedFluctuation D i T (readName t w)
  let q (i : ℕ) := T.sharedLevel (mark i false) (mark i true)
  let V (j i : ℕ) := replicaMoment D (q i) 1 j
  have hRead (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ≠ 0) : (∫ w, |X i w|^j ∂P) = V j i := by
    change T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun w => |markedFluctuation D i T w|^j) = _
    rw [fluctuationPower_read D hm hN hρ clock hν T ho hNames (hIJ hi) hj,
      productReplicaPower, ite_eq_right (hSep i hi)]
  rw [endpointProductMoment_ordered _ _ _ _ _ _ ho]
  change |∫ w, G (old (readName t w)) * ∏ i ∈ I, (if I.card ≤ 2 then id else SKUpper.clip b) (X i w) ∂P| ≤
    C * ∑ i ∈ I, (if I.card = 1 then Real.sqrt (V 2 i) else b ^ (I.card - 2) * V 2 i)
  by_cases hOne : I.card = 1
  · have hTwo : I.card ≤ 2 := by omega
    simp only [ite_eq_left hOne, ite_eq_left hTwo, id_eq]
    obtain ⟨i, hI⟩ := Finset.card_eq_one.mp hOne
    have hi : i ∈ I := hI.symm ▸ Finset.mem_singleton_self i
    rw [hI, Finset.sum_singleton]
    simp only [Finset.prod_singleton]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (g := fun w => C * |X i w|)
      (.of_forall fun _ => abs_nonneg _) Integrable.of_finite
      (.of_forall fun w => ?_)).trans ?_)
    · dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)
    · rw [integral_const_mul, show (∫ w, |X i w| ∂P) = V 1 i from by
        simpa only [pow_one] using hRead i hi 1 one_ne_zero]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_one, V] using Energy.replicaMoment_jensen D (q i) 1 1) hC
  · have hTwo : 2 ≤ I.card := by have := Finset.card_pos.mpr hne; omega
    let φ : ℝ → ℝ := if I.card ≤ 2 then id else SKUpper.clip b
    let F (w : Outcome (Configuration D.N) t) := G (old (readName t w)) * ∏ i ∈ I, φ (X i w)
    have hPoint (w : Outcome (Configuration D.N) t) :
        |F w| ≤ C * (b ^ (I.card - 2) * ∑ i ∈ I, |X i w|^2) := by
      unfold F
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hG _) (prod_le_two_squares I hTwo _ _ hb (fun _ _ => abs_nonneg _) ?_ ?_)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
      · intro i _
        by_cases h : I.card ≤ 2
        · simp [φ, h]
        · simpa only [φ, ite_eq_right h] using (clip_abs_le_input (x := X i w) hb)
      · intro h i _
        simpa only [φ, ite_eq_right (not_le.mpr h)] using (clip_abs_bound (x := X i w) hb)
    change |∫ w, F w ∂P| ≤ _
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall hPoint)).trans_eq ?_)
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp only [ite_eq_right hOne, ← Finset.mul_sum]
    exact congrArg (fun x : ℝ => C * (b ^ (I.card - 2) * x))
      (Finset.sum_congr rfl (fun i hi => hRead i hi 2 (by decide)))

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

private theorem route_ordered {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hqp : q < p) {σ : Times}
    (hlegal : c.legal R q p σ) : (R.tree.retimeClocks (c.set q p σ)).orderedForks := by
  refine ((order_route (c.set q p σ) hR).mpr ⟨?_, hlegal⟩).2
  have hp : c.set q p σ c.p = p := Function.update_self _ _ _
  simp [jointTree, jointPast, List.ofFn_succ, comb_cons, comb_empty, scalarPairTree,
    CompactTree.retimeClocks, CompactForest.retimeClocks, strict_fork, twig,
    orderedForest, CompactTree.orderedForks, chart_set_zero, chart_set_old, hp, hq, hqp]

private theorem route_mark_level {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {I : Labels} (hI : I ⊆ Finset.range a) (ha : c.active R I)
    (q p : Level) (σ : Times) (i : ℕ) (hi : i ∈ I) :
    (R.tree.retimeClocks (c.set q p σ)).sharedLevel (mark i false) (mark i true) =
      if R.tree.sharedLevel (mark i false) (mark i true) ∈ R.freeSlots
        then σ (R.tree.sharedLevel (mark i false) (mark i true)) else q := by
  let u := R.tree.sharedLevel (mark i false) (mark i true)
  have hNames : R.tree.labels = (MarkedNames.active (O := JointName 1) (Finset.range a)).val :=
    c.panel.route_labels hR
  have hmem (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hNames, Finset.mem_val]
    exact (active_mark _ _ b).mpr (hI hi)
  have hfork : u ∈ R.tree.forkNodes :=
    sharedLevel_mem (hNames.symm ▸ (MarkedNames.active _).nodup) (hmem false) (hmem true) (ha i hi).1
  rw [CompactTree.retime_sharedLevel _ (chart_set_top c q p σ)]
  change c.set q p σ u = if u ∈ R.freeSlots then σ u else q
  split_ifs with hf
  · exact chart_set_free c hR q p σ hf
  · have hold := ((route_has_slot hR u).mp hfork).resolve_left hf
    rw [chart_forks c] at hold
    have he : u = c.q := (Finset.mem_insert.mp hold).resolve_right fun hp =>
      (ha i hi).2 (Finset.mem_singleton.mp hp)
    rw [he, chart_set_old]

private theorem slots_ae_mem {ν : Measure Level} {S : Set Level} (hS : ∀ᵐ r ∂ν, r ∈ S)
    (L : List Level) (σ : Times) (u : Level) (hu : u ∈ L) :
    SlotsAE ν (fun τ => τ u ∈ S) L σ := by
  induction L generalizing σ with
  | nil => cases hu
  | cons v L ih =>
      change ∀ᵐ r ∂ν, SlotsAE ν (fun τ => τ u ∈ S) L (Function.update σ v r)
      by_cases hs : u ∈ L
      · exact .of_forall fun r => ih (Function.update σ v r) hs
      · have huv : u = v := (List.mem_cons.mp hu).resolve_right hs
        subst v
        refine hS.mono fun r hr => SlotsAE.if_invariant L (Function.update σ u r) _ ?_ ?_
        · simpa only [Function.update_self] using hr
        · intro v hv τ t hτ
          rw [Function.update_of_ne (fun h : u = v => hs (h.symm ▸ hv))]
          exact hτ

private theorem chart_set_continuous {a : ℕ} (c : ShortOrderedChart a) (q : Level) (σ : Times)
    (u : Level) : Continuous (fun p : Level => c.set q p σ u) := by
  by_cases h : u = c.p
  · subst u
    simp only [ShortOrderedChart.set, Function.update_self]
    exact continuous_id
  · simpa only [ShortOrderedChart.set, Function.update_of_ne h] using
      (continuous_const : Continuous (fun _ : Level => Function.update (Function.update (Function.update σ 0 0) 1 1) c.q q u))

private theorem draw_allows_nhds {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times)
    (e : Draw) (he : e.Allows (c.set q p σ)) : ∀ᶠ v in 𝓝 p, e.Allows (c.set q v σ) := by
  cases e with
  | stay => exact .of_forall fun _ => trivial
  | join _ _ => exact .of_forall fun _ => trivial
  | birth u l b =>
      cases b with
      | none =>
          change (c.set q p σ l < c.set q p σ u) ∧ c.set q p σ u ≤ 1 at he
          exact (((chart_set_continuous c q σ l).tendsto p).eventually_lt
            ((chart_set_continuous c q σ u).tendsto p) he.1).mono
              fun v hv => ⟨hv, (c.set q v σ u).property.2⟩
      | some t =>
          change (c.set q p σ l < c.set q p σ u) ∧ c.set q p σ u < c.set q p σ t at he
          have hl := ((chart_set_continuous c q σ l).tendsto p).eventually_lt
            ((chart_set_continuous c q σ u).tendsto p) he.1
          have ht := ((chart_set_continuous c q σ u).tendsto p).eventually_lt
            ((chart_set_continuous c q σ t).tendsto p) he.2
          exact hl.and ht

private theorem legal_nhds {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (q p : Level) (σ : Times) (h : c.legal R q p σ) : ∀ᶠ v in 𝓝 p, c.legal R q v σ := by
  have he := (R.draws.toFinset.eventually_all (l := 𝓝 p)
    (p := fun e v => e.Allows (c.set q v σ))).mpr
      (fun e he => draw_allows_nhds c q p σ e (h e (List.mem_toFinset.mp he)))
  exact he.mono fun _ hv e he => hv e (List.mem_toFinset.mpr he)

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

private theorem phys_continuous {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (q : Level) (σ : Times) :
    Continuous (fun p : Level => d.phys c R I φ q p σ) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let t := (shapeOf R.tree).1
  let S := (shapeOf R.tree).2
  let w (v : Level) := mapClocks (c.set q v σ) t S
  have hC : clockTendsto (𝓝 p) t w (w p) :=
    treeClockTendsto_retime t S (fun u => (chart_set_continuous c q σ u).tendsto p)
  let G := shortTieClip d.D d.H q
  let F := productEndpointFamily d.D φ G I
  have he (v : Level) : R.tree.retimeClocks (c.set q v σ) = CompactShape.realize t (w v) := by
    simp only [t, w, S, realize_mapClocks_retime, realize_shapeOf]
  simp only [ContinuousAt, ShortOrderedData.phys, he, endpointProductMoment]
  exact endpointValue_tendsto (trialCompleted d.D d.f.ht.1) d.D.s tendsto_const_nhds
    monotone_id rfl continuous_id (fun _ => F) F t hC (fun v =>
      ((product_family_continuous d.D φ hφ G I t v).tendsto (w p)).comp ((clockTendsto_iff _ _ _).mp hC))

private def physicalBounds {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels) (q p : Level) (σ : Times) : Prop :=
  |d.phys c R I (d.clipIns I.card) q p σ| ≤ k * d.H * d.envelope R I q σ ∧
    |d.phys c R I id q p σ - d.phys c R I (d.clipIns I.card) q p σ| ≤
      (if I.card ≤ 2 then 0 else d.H * d.x.r^10)

private theorem envelope_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (R : ShortOrderedRoute) (I : Labels) (q : Level) (σ : Times) (hb : 0 ≤ d.cut) :
    0 ≤ d.envelope R I q σ := by
  unfold ShortOrderedData.envelope
  refine Finset.sum_nonneg fun i _ => ?_
  dsimp only
  split
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (pow_nonneg hb _) (Energy.replicaMoment_nonneg' d.D _ _ _)

private theorem clip_budget {j : ℕ} (hj : j ≤ 4) {H r : ℝ} (hH : 0 ≤ H)
    (hsmall : 256*r^20 ≤ r^10) :
    (2*H*(2*(2:ℝ)^j))*((j:ℝ)*r^20) ≤ H*r^10 := by
  have hpow : (2:ℝ)^j ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq (by norm_num)
  have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  calc
    _ ≤ (2*H*(2*16))*(4*r^20) := by gcongr
    _ = H*(256*r^20) := by ring
    _ ≤ H*r^10 := mul_le_mul_of_nonneg_left hsmall hH

private theorem clip_error {O : Type} [Fintype O] (D : Trial) {m : ℕ}
    (hm : 0 < m) (hN : D.N = m + 1) (hρ : D.ρ ∈ Ioo (0 : ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name O)) (ho : T.orderedForks) {J I : Labels}
    (hNames : T.labels = (MarkedNames.active (O := O) J).val) (hIJ : I ⊆ J)
    {b C ε : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (G : (O → Configuration D.N) → ℝ) (hG : ∀ w, |G w| ≤ C)
    (hTail : ∀ i ∈ I, let q := T.sharedLevel (mark i false) (mark i true)
      (replicaLaw D q).real {w | b < |centeredOverlap D q w|} ≤ ε) :
    |productMoment D hρ.1 G I T - truncatedProductMoment D hρ.1 b G I T| ≤
      (C * (2 * (2:ℝ)^I.card)) * ((I.card:ℝ) * ε) := by
  let t := (shapeOf T).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s t (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let X (i : ℕ) (w : Outcome (Configuration D.N) t) := markedFluctuation D i T (readName t w)
  let F (w : Outcome (Configuration D.N) t) := G (old (readName t w)) * ∏ i ∈ I, X i w
  let Fc (w : Outcome (Configuration D.N) t) := G (old (readName t w)) * ∏ i ∈ I, SKUpper.clip b (X i w)
  let E (i : ℕ) (w : Outcome (Configuration D.N) t) := if b < |X i w| then (1:ℝ) else 0
  let B := C * (2 * (2:ℝ)^I.card)
  have hB : 0 ≤ B := mul_nonneg hC (by positivity)
  have hE (i : ℕ) (w : Outcome (Configuration D.N) t) : 0 ≤ E i w := by
    unfold E
    split <;> norm_num
  have hProd (w : Outcome (Configuration D.N) t) (f : ℕ → ℝ) (hf : ∀ i ∈ I, |f i| ≤ 2) :
      |G (old (readName t w)) * ∏ i ∈ I, f i| ≤ C * (2:ℝ)^I.card := by
    rw [abs_mul, Finset.abs_prod, ← Finset.prod_const]
    exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf) (by positivity) hC
  have hPoint (w : Outcome (Configuration D.N) t) : |F w - Fc w| ≤ B * ∑ i ∈ I, E i w := by
    by_cases hex : ∃ i ∈ I, b < |X i w|
    · obtain ⟨i, hi, hw⟩ := hex
      have hsum : 1 ≤ ∑ j ∈ I, E j w :=
        (show E i w = 1 from ite_eq_left hw) ▸ Finset.single_le_sum (fun j _ => hE j w) hi
      have hF : |F w| ≤ C * (2:ℝ)^I.card := hProd w _ fun i _ => markedFluctuation_abs_le_two D T i _
      have hFc : |Fc w| ≤ C * (2:ℝ)^I.card := hProd w _ fun i _ =>
        (clip_abs_le_input hb).trans (markedFluctuation_abs_le_two D T i _)
      calc
        _ ≤ |F w| + |Fc w| := abs_sub _ _
        _ ≤ C * (2:ℝ)^I.card + C * (2:ℝ)^I.card := add_le_add hF hFc
        _ = B * 1 := by dsimp only [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum hB
    · have hEq : F w = Fc w := by
        unfold F Fc
        exact congrArg (G (old (readName t w)) * ·) (Finset.prod_congr rfl fun i hi =>
          (clip_eq_input (le_of_not_gt (fun h => hex ⟨i, hi, h⟩))).symm)
      rw [hEq, sub_self, abs_zero]
      exact mul_nonneg hB (Finset.sum_nonneg fun i _ => hE i w)
  change |(∫ w, F w ∂P) - ∫ w, Fc w ∂P| ≤ B * ((I.card:ℝ) * ε)
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall hPoint)).trans ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ ∑ _ ∈ I, ε := Finset.sum_le_sum fun i hi =>
      (fluctuationTail_read_le D hm hN hρ clock hν T ho hNames (hIJ hi) hb).trans (hTail i hi)
    _ = (I.card:ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem strict_physical {s : ShortScope} {n a k : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels) (hiso : ShortOrderedData.isolates I.card I c R)
    (hk : (2:ℝ) ≤ k) (hν : ∀ q, d.ν {q} = 0) (hH : 0 ≤ d.H) (hr : 0 ≤ d.x.r)
    (hsmall : 256*d.x.r^20 ≤ d.x.r^10) {q p : Level} {σ : Times}
    (hq : 0 < q) (hqp : q < p) (hl : c.legal R q p σ)
    (hTail : ∀ u ∈ R.freeSlots,
      (replicaLaw d.D (σ u)).real {w | d.cut < |centeredOverlap d.D (σ u) w|} ≤ d.x.r^20) :
    physicalBounds d k c R I q p σ := by
  obtain ⟨ha, hR, hSub, hNe, -, hActive, hFresh⟩ := hiso
  let T := R.tree.retimeClocks (c.set q p σ)
  let G := shortTieClip d.D d.H q
  have hG (w : JointName 1 → Configuration d.D.N) : |G w| ≤ 2*d.H :=
    centeredPairClipAt_bound d.D hH q _ _
  have ho : T.orderedForks := route_ordered c hR hq hqp hl
  have hNames : T.labels = (MarkedNames.active (O := JointName 1) (Finset.range a)).val := by
    simpa only [T, CompactTree.retime_labels] using c.panel.route_labels hR
  have hSep (i : ℕ) (hi : i ∈ I) : ¬T.shareLeaf (mark i false) (mark i true) :=
    fun h => (hActive i hi).1 ((CompactTree.retime_shareLeaf _ _ _ R.tree).mp h)
  have hLevel (i : ℕ) (hi : i ∈ I) :
      T.sharedLevel (mark i false) (mark i true) =
        if R.tree.sharedLevel (mark i false) (mark i true) ∈ R.freeSlots
          then σ (R.tree.sharedLevel (mark i false) (mark i true)) else q :=
    route_mark_level c hR hSub hActive q p σ i hi
  have hb : 0 ≤ d.cut := Real.rpow_nonneg hr _
  have hC : 0 ≤ 2*d.H := mul_nonneg (by norm_num) hH
  unfold physicalBounds
  constructor
  · have hbnd := endpoint_bound d.D d.f.hm d.f.size d.f.ht d.f.hc hν T ho hNames hSub hNe hSep hC hb G hG
    have hEnv : (∑ i ∈ I, (if I.card = 1 then Real.sqrt (replicaMoment d.D (T.sharedLevel (mark i false) (mark i true)) 1 2)
        else d.cut ^ (I.card - 2) * replicaMoment d.D (T.sharedLevel (mark i false) (mark i true)) 1 2)) =
        d.envelope R I q σ := by
      unfold ShortOrderedData.envelope
      apply Finset.sum_congr rfl
      intro i hi
      rw [hLevel i hi]
    rw [hEnv] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hH)
      (envelope_nonneg d R I q σ hb))
  · by_cases hTwo : I.card ≤ 2
    · simp [ShortOrderedData.clipIns, hTwo]
    · have hFresh' := hFresh (by omega : 3 ≤ I.card)
      have hTail' (i : ℕ) (hi : i ∈ I) :
          let u := T.sharedLevel (mark i false) (mark i true)
          (replicaLaw d.D u).real {w | d.cut < |centeredOverlap d.D u w|} ≤ d.x.r^20 := by
        dsimp only
        rw [hLevel i hi, ite_eq_left (hFresh' i hi)]
        exact hTail _ (hFresh' i hi)
      have hCard : I.card ≤ 4 := by
        have h := Finset.card_le_card hSub
        rw [Finset.card_range] at h
        exact h.trans (Finset.mem_Icc.mp ha).2
      simp only [ShortOrderedData.phys, ShortOrderedData.clipIns, ite_eq_right hTwo]
      change |endpointProductMoment d.D d.f.ht.1 id G I T -
        endpointProductMoment d.D d.f.ht.1 (SKUpper.clip d.cut) G I T| ≤ _
      rw [endpointProductMoment_ordered d.D d.f.ht.1 id G I T ho,
        endpointProductMoment_ordered d.D d.f.ht.1 (SKUpper.clip d.cut) G I T ho]
      exact (clip_error d.D d.f.hm d.f.size d.f.ht d.f.hc hν T ho hNames hSub hb hC G hG hTail').trans
        (clip_budget hCard hH hsmall)

private theorem physical_at_closed {s : ShortScope} {n a k : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels) {q p : Level} {σ : Times}
    (hq : q < 1) (hqp : q ≤ p) (hl : c.legal R q p σ)
    (hstrict : ∀ v, q < v → c.legal R q v σ → physicalBounds d k c R I q v σ) :
    physicalBounds d k c R I q p σ := by
  by_cases he : p = q
  · subst p
    let _ : (𝓝[Ioi q] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hq⟩
    have hNear : ∀ᶠ v in 𝓝[Ioi q] q, physicalBounds d k c R I q v σ := by
      have hgt : ∀ᶠ v in 𝓝[Ioi q] q, q < v := self_mem_nhdsWithin
      filter_upwards [hgt, (legal_nhds c R q q σ hl).filter_mono nhdsWithin_le_nhds] with v hv hvl
      exact hstrict v hv hvl
    have hφ : Continuous (d.clipIns I.card) := by
      unfold ShortOrderedData.clipIns
      split
      · exact continuous_id
      · exact continuous_const.max (continuous_const.min continuous_id)
    have hClip := ((phys_continuous d c R I _ hφ q σ).tendsto q).mono_left
      (show 𝓝[Ioi q] q ≤ 𝓝 q from nhdsWithin_le_nhds)
    have hId := ((phys_continuous d c R I id continuous_id q σ).tendsto q).mono_left
      (show 𝓝[Ioi q] q ≤ 𝓝 q from nhdsWithin_le_nhds)
    exact ⟨le_of_tendsto hClip.abs (hNear.mono fun _ hv => hv.1),
      le_of_tendsto (hId.sub hClip).abs (hNear.mono fun _ hv => hv.2)⟩
  · exact hstrict p (lt_of_le_of_ne hqp (Ne.symm he)) hl

private theorem physical_of_tails {s : ShortScope} {n k : ℕ} (d : ShortOrderedData s n)
    (hg : d.Good k) (hr : 0 ≤ d.x.r) (hsmall : 256*d.x.r^20 ≤ d.x.r^10)
    (hTail : ∀ᵐ u ∂d.ν,
      (replicaLaw d.D u).real {w | d.cut < |centeredOverlap d.D u w|} ≤ d.x.r^20) : d.Physical k := by
  have hstart : hardStart d.x.O.N ≤ d.x.O.ρ := by
    rw [d.x.time.1, d.x.time.2.2.1]
    exact d.x.hρ
  have hν : ∀ u, d.ν {u} = 0 := trialCenterAtomless d.x.O d.D hstart d.x.penalty
  have hk : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from le_trans (by decide) hg.geom.large)
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  have hqMap : ∀ᵐ q ∂d.χ.map Prod.snd, q ∈ Ioo (0:Level) 1 :=
    (hg.geom.carrier.mono fun _ h => h.1.1).filter_mono
      (ae_mono (show d.χ.map Prod.snd ≤ d.x.η from hg.geom.dom false))
  have hq : ∀ᵐ z ∂d.χ, z.2 ∈ Ioo (0:Level) 1 :=
    ae_of_ae_map measurable_snd.aemeasurable hqMap
  intro a c R I hiso p hp
  filter_upwards [hq, hp.2] with z hz hpz
  let S : Set Level := {u | (replicaLaw d.D u).real {w | d.cut < |centeredOverlap d.D u w|} ≤ d.x.r^20}
  have hS : ∀ᵐ u ∂d.ν, u ∈ S := hTail
  have hSlots := SlotsAE.forall_list R.freeSlots R.freeSlots id (fun σ u => σ u ∈ S)
    (fun u hu => slots_ae_mem hS R.freeSlots id u hu)
  refine SlotsAE.mono _ _ hSlots fun σ hσ hl => ?_
  exact physical_at_closed d c R I hz.2 hpz.1 hl
    (fun v hv hvl => strict_physical d c R I hiso hk hν hH hr hsmall hz.1 hv hvl hσ)

private theorem case_rho_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) (hn : 0 < n) :
    x.ρ ≤ LowerTruncation.parameter n ^ 32 := by
  have hr := radius_pos hn
  have hcap := x.cap
  change x.O.ρ / radius x.O.N ^ 2 ≤ radius n ^ (-(7/20:ℝ)) at hcap
  rw [x.time.1, x.time.2.2.1] at hcap
  calc
    x.ρ ≤ radius n ^ (-(7/20:ℝ)) * radius n ^ 2 := (div_le_iff₀ (pow_pos hr 2)).mp hcap
    _ = radius n ^ (33/20:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      norm_num
    _ ≤ LowerTruncation.parameter n ^ 32 := by
      rw [LowerTruncation.parameter_sqrt, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by norm_num)

private theorem tail_scales (C : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧
    C * LowerTruncation.parameter n ^ 2 ≤ radius n ^ (3/100:ℝ) ∧
    256 * radius n ^ 20 ≤ radius n ^ 10 := by
  have hCut : Tendsto (fun n => C * radius n ^ (1/800:ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) (1/800:ℝ) (Or.inr (by norm_num))).tendsto.comp smallRadius
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1/800:ℝ) ≠ 0), mul_zero] using h.const_mul C
  have hTiny : Tendsto (fun n => 256 * radius n ^ 10) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (10:ℕ) ≠ 0), mul_zero] using (smallRadius.pow 10).const_mul (256:ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ), hCut.eventually_le_const zero_lt_one,
    hTiny.eventually_le_const zero_lt_one] with n hn hc ht
  have hr := radius_pos hn
  refine ⟨hn, ?_, ?_⟩
  · calc
      C * LowerTruncation.parameter n ^ 2 = (C * radius n ^ (1/800:ℝ)) * radius n ^ (3/100:ℝ) := by
        rw [LowerTruncation.parameter, ← Real.rpow_mul_natCast hr.le, mul_assoc, ← Real.rpow_add hr]
        norm_num
      _ ≤ radius n ^ (3/100:ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le (3/100:ℝ))
  · calc
      256 * radius n ^ 20 = (256 * radius n ^ 10) * radius n ^ 10 := by rw [mul_assoc, ← pow_add]
      _ ≤ radius n ^ 10 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (pow_nonneg hr.le 10)

public theorem ShortOrderedPhysical : SKSharp.ShortOrderedPhysicalStatement := by
  intro s
  obtain ⟨C, -, hMesh⟩ := SKSharp.Path.mesh_truncation s.beta
  refine .of_forall fun k => ?_
  filter_upwards [hMesh 20, tail_scales C] with n mesh hs
  intro d _ hg
  obtain ⟨hn, hcut, hsmall⟩ := hs
  have hEq : d.x.r = radius n := congrArg radius d.x.time.1
  apply physical_of_tails d hg (by rw [hEq]; exact (radius_pos hn).le) (by rwa [hEq])
  have hMeshBound := mesh d.x.ρ d.x.hρ (case_rho_bound d.x hn) d.x.O d.x.time
    d.x.ordinary d.x.μ d.x.penalty
  have hb : C * LowerTruncation.parameter n ^ 2 ≤ d.cut := by
    change _ ≤ d.x.r ^ (3/100:ℝ)
    rwa [hEq]
  refine (show ∀ᵐ u ∂d.ν, u ∈ freeSupport d.D from Measure.support_mem_ae).mono fun u hu => ?_
  let _ : IsProbabilityMeasure (replicaLaw d.D u) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  refine (measureReal_mono (μ := replicaLaw d.D u) (fun _ hw => hb.trans_lt hw) (measure_ne_top _ _)).trans ?_
  rw [hEq]
  exact hMeshBound u hu

end
end SKSharp.Short.Proofs
