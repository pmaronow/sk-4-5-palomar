module
public import SKUpper.Statements.II.DepartureProjectionParts

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SKUpper

private theorem measurableSet_prod_countable {I Ω : Type*} [mI : MeasurableSpace I]
    [mΩ : MeasurableSpace Ω] {s : Set (I × Ω)} (hs : MeasurableSet s) :
    ∃ C : Set (Set Ω), C.Countable ∧ (∀ t ∈ C, MeasurableSet t) ∧
      MeasurableSet[mI.prod (generateFrom C)] s := by
  classical
  have prodMono {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) :
      mI.prod m₁ ≤ mI.prod m₂ :=
    sup_le_sup le_rfl (comap_mono h)
  rw [← generateFrom_prod] at hs
  change GenerateMeasurable _ s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨u, hu, t, ht, rfl⟩ := hs
    exact ⟨{t}, countable_singleton _, fun v hv => (mem_singleton_iff.mp hv).symm ▸ ht,
      hu.prod (measurableSet_generateFrom (mem_singleton _))⟩
  | empty =>
    refine ⟨∅, countable_empty, by simp, ?_⟩
    exact @MeasurableSet.empty (I × Ω) (mI.prod (generateFrom ∅))
  | compl s hs ih =>
    obtain ⟨C, hc, hm, hs⟩ := ih
    exact ⟨C, hc, hm, hs.compl⟩
  | iUnion s hs ih =>
    choose C hc hm hs' using ih
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_, MeasurableSet.iUnion fun n => ?_⟩
    · intro t ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact hm n t hn
    · exact prodMono (generateFrom_mono (subset_iUnion C n)) _ (hs' n)

private theorem factor_terminal {I Ω : Type*} [mI : MeasurableSpace I]
    [mΩ : MeasurableSpace Ω] {A : I → Ω → ℝ} (hA : Measurable (uncurry A)) :
    ∃ (Y : Ω → ℕ → Bool) (H : I × (ℕ → Bool) → ℝ),
      Measurable Y ∧ Measurable H ∧ ∀ i x, A i x = H (i, Y x) := by
  classical
  let E := natGeneratingSequence ℝ
  have hE (n : ℕ) : MeasurableSet ((uncurry A) ⁻¹' E n) :=
    hA (measurableSet_natGeneratingSequence (α := ℝ) n)
  choose C hc hm hC using fun n => measurableSet_prod_countable (hE n)
  let M : MeasurableSpace Ω := generateFrom (⋃ n, C n)
  have hM : M ≤ mΩ := generateFrom_le fun t ht => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact hm n t hn
  have : @CountablyGenerated Ω M := ⟨⟨⋃ n, C n, countable_iUnion hc, rfl⟩⟩
  let Y := @mapNatBool Ω M _
  have hY : Measurable[M] Y := @measurable_mapNatBool Ω M _
  have hcomap : (inferInstance : MeasurableSpace (ℕ → Bool)).comap Y = M := by
    refine le_antisymm hY.comap_le ?_
    rw [← @generateFrom_natGeneratingSequence Ω M _]
    refine generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨{z : ℕ → Bool | z n = true}, (measurable_pi_apply n) (measurableSet_singleton _), ?_⟩
    ext x
    simp [Y, mapNatBool]
  have hA' : Measurable[mI.prod M] (uncurry A) := by
    have hgen : generateFrom (range E) = (inferInstance : MeasurableSpace ℝ) :=
      generateFrom_natGeneratingSequence ℝ
    refine (@measurable_generateFrom _ _ (mI.prod M) (range E) (uncurry A) ?_).mono le_rfl hgen.ge
    rintro _ ⟨n, rfl⟩
    exact (sup_le_sup le_rfl
      (comap_mono (generateFrom_mono (subset_iUnion C n)))) _ (hC n)
  have hA'' : Measurable[(inferInstance : MeasurableSpace (I × (ℕ → Bool))).comap
      (Prod.map id Y)] (uncurry A) := by
    change Measurable[(mI.prod (inferInstance : MeasurableSpace (ℕ → Bool))).comap
      (Prod.map id Y)] (uncurry A)
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id, hcomap]
    exact hA'
  obtain ⟨H, hH, heq⟩ := hA''.exists_eq_measurable_comp
  exact ⟨Y, H, hY.mono hM le_rfl, hH, fun i x => congr_fun heq (i, x)⟩

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ᵐ x ∂P, |f x| ≤ B) : Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hB)

private theorem condExp_abs_bound {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {M : MeasurableSpace Ω} (hM : M ≤ m) {f : Ω → ℝ}
    (hf : Integrable f P) {B : ℝ} (hB : ∀ᵐ x ∂P, |f x| ≤ B) :
    ∀ᵐ x ∂P, |P[f | M] x| ≤ B := by
  have hlo : (fun _ : Ω => -B) ≤ᵐ[P] f := hB.mono fun x hx => (abs_le.mp hx).1
  have hhi : f ≤ᵐ[P] (fun _ : Ω => B) := hB.mono fun x hx => (abs_le.mp hx).2
  have h₁ := condExp_mono (m := M) (integrable_const (-B)) hf hlo
  have h₂ := condExp_mono (m := M) hf (integrable_const B) hhi
  rw [condExp_const hM] at h₁ h₂
  exact (h₁.and h₂).mono fun _ hx => abs_le.mpr hx

private def clip (B a : ℝ) : ℝ := max (-B) (min B a)

private theorem abs_clip {B : ℝ} (hB : 0 ≤ B) (a : ℝ) : |clip B a| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {B a : ℝ} (h : |a| ≤ B) : clip B a = a := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private theorem joint_condExp {I Ω : Type*} [mI : MeasurableSpace I] [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : MeasurableSpace Ω) (hM : M ≤ m)
    {A : I → Ω → ℝ} (hA : Measurable[mI.prod m] (uncurry A)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i, ∀ᵐ x ∂P, |A i x| ≤ B) :
    ∃ g : I → Ω → ℝ, Measurable[mI.prod M] (uncurry g) ∧ (∀ i x, |g i x| ≤ B) ∧
      ∀ i, g i =ᵐ[P] P[A i | M] := by
  obtain ⟨Y, H, hY, hH, hfactor⟩ := @factor_terminal I Ω mI m A hA
  have hId : @Measurable Ω Ω m M id := hM
  let κ := @condDistrib Ω Ω (ℕ → Bool) _ _ _ m M Y id P _
  let g : I → Ω → ℝ := fun i x => clip B (∫ y, H (i, y) ∂κ x)
  have hg : Measurable[mI.prod M]
      (fun z : I × Ω => ∫ y, H (z.1, y) ∂κ z.2) := by
    have h := StronglyMeasurable.integral_kernel_prod_right'
      (κ := κ.comap (Prod.snd : I × Ω → Ω) (@measurable_snd I Ω _ M))
      (hH.stronglyMeasurable.comp_measurable
        (measurable_fst.fst.prodMk measurable_snd))
    simpa [ProbabilityTheory.Kernel.comap_apply] using h.measurable
  refine ⟨g, measurable_const.max (measurable_const.min hg), fun i x => abs_clip hB _, fun i => ?_⟩
  have hAi : Integrable (A i) P :=
    @integrable_bounded Ω m P _ (A i) (hA.comp (@measurable_prodMk_left I Ω mI m i)) _ (hbound i)
  have hHi : Integrable (fun x => H (i, Y x)) P := by
    simpa only [← hfactor i] using hAi
  have hHiMeas : Measurable (fun y => H (i, y)) := hH.comp measurable_prodMk_left
  have hEq := condExp_ae_eq_integral_condDistrib (mβ := M) (μ := P)
    hId hY.aemeasurable hHiMeas.stronglyMeasurable hHi
  simp_rw [MeasurableSpace.comap_id, ← hfactor i, id_eq] at hEq
  have hCE := @condExp_abs_bound Ω m P _ M hM (A i) hAi B (hbound i)
  filter_upwards [hEq, hCE] with x hx hb
  exact (congr_arg (clip B) hx.symm).trans (clip_eq hb)

private abbrev ProjectionTime := Paper.Overlap

private def gridIndex (d : ℕ → ProjectionTime) (n k : ℕ) : ℕ :=
  if hk : k < n then (Tuple.sort (fun j : Fin n => d j) ⟨k, hk⟩).val else 0

private def gridPosition (d : ℕ → ProjectionTime) (n j : ℕ) : ℕ :=
  if hj : j < n then ((Tuple.sort (fun k : Fin n => d k)).symm ⟨j, hj⟩).val else 0

private theorem gridPosition_lt (d : ℕ → ProjectionTime) {n j : ℕ} (hj : j < n) :
    gridPosition d n j < n := by
  simpa only [gridPosition, dite_eq_left hj] using
    ((Tuple.sort (fun k : Fin n => d k)).symm ⟨j, hj⟩).isLt

private theorem gridIndex_position (d : ℕ → ProjectionTime) {n j : ℕ} (hj : j < n) :
    gridIndex d n (gridPosition d n j) = j := by
  have heq : (⟨gridPosition d n j, gridPosition_lt d hj⟩ : Fin n) =
      (Tuple.sort (fun k : Fin n => d k)).symm ⟨j, hj⟩ :=
    Fin.ext (by simp [gridPosition, hj])
  rw [gridIndex, dite_eq_left (gridPosition_lt d hj), heq, Equiv.apply_symm_apply]

private theorem monotone_grid {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤) (n : ℕ) :
    Monotone (fun k => d (gridIndex d n k)) := by
  intro j k hjk
  by_cases hk : k < n
  · have hj := hjk.trans_lt hk
    simp only [gridIndex, dite_eq_left hj, dite_eq_left hk]
    exact Tuple.monotone_sort (fun l : Fin n => d l) (show (⟨j, hj⟩ : Fin n) ≤ ⟨k, hk⟩ from hjk)
  · simp [gridIndex, hk, h₀]

private theorem gridPosition_lt_of_lt {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤)
    {n j k : ℕ} (hj : j < n) (hk : k < n) (h : d j < d k) :
    gridPosition d n j < gridPosition d n k := by
  apply lt_of_not_ge
  intro hge
  have hle := monotone_grid h₀ n hge
  change d (gridIndex d n (gridPosition d n k)) ≤ d (gridIndex d n (gridPosition d n j)) at hle
  rw [gridIndex_position d hk, gridIndex_position d hj] at hle
  exact (not_le_of_gt h) hle

private theorem rightFilter_neBot {d : ℕ → ProjectionTime} (hd : DenseRange d)
    {q : ProjectionTime} (hq : q ≠ ⊤) : (Filter.comap d (𝓝[>] q)).NeBot := by
  refine ((nhdsGT_basis_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hq⟩).comap d).neBot_iff.2 ?_
  intro r hr
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hd.exists_between hr
  exact ⟨k, hk⟩

private theorem exists_approachIndex {d : ℕ → ProjectionTime} (hd : DenseRange d)
    (n : ℕ) (q : ProjectionTime) :
    ∃ k, q = ⊤ ∨ (q < d k ∧ dist (d k) q < 1 / ((n : ℝ) + 1)) := by
  by_cases hq : q = ⊤
  · exact ⟨0, Or.inl hq⟩
  have := rightFilter_neBot hd hq
  have hball : Metric.ball q (1 / ((n : ℝ) + 1)) ∩ Ioi q ∈ 𝓝[>] q :=
    Metric.nhdsWithin_basis_ball.mem_of_mem (by positivity)
  obtain ⟨k, hk⟩ := Filter.nonempty_of_mem (preimage_mem_comap (m := d) hball)
  exact ⟨k, Or.inr ⟨hk.2, hk.1⟩⟩

private def approachIndex (d : ℕ → ProjectionTime) (hd : DenseRange d) (n : ℕ)
    (q : ProjectionTime) : ℕ := by
  classical
  exact Nat.find (exists_approachIndex hd n q)

private theorem approachIndex_measurable {d : ℕ → ProjectionTime} (hd : DenseRange d) (n : ℕ) :
    Measurable (approachIndex d hd n) := by
  classical
  refine measurable_find (exists_approachIndex hd n) fun k => ?_
  exact (measurableSet_singleton (⊤ : ProjectionTime)).union
    ((measurableSet_lt measurable_id (measurable_const (a := d k))).inter
      (measurableSet_lt (measurable_const.dist measurable_id) measurable_const))

private theorem approachIndex_spec {d : ℕ → ProjectionTime} (hd : DenseRange d)
    (n : ℕ) {q : ProjectionTime} (hq : q ≠ ⊤) :
    q < d (approachIndex d hd n q) ∧ dist (d (approachIndex d hd n q)) q < 1 / ((n : ℝ) + 1) := by
  classical
  exact (Nat.find_spec (exists_approachIndex hd n q)).resolve_left hq

private theorem approachIndex_tendsto {d : ℕ → ProjectionTime} (hd : DenseRange d)
    {q : ProjectionTime} (hq : q ≠ ⊤) :
    Tendsto (fun n => approachIndex d hd n q) atTop (Filter.comap d (𝓝[>] q)) := by
  apply tendsto_comap_iff.mpr
  apply Metric.nhdsWithin_basis_ball.tendsto_right_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 _ hε]
    with n hn
  exact ⟨(approachIndex_spec hd n hq).2.trans hn, (approachIndex_spec hd n hq).1⟩

private theorem ae_finite_crossings {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Filtration ProjectionTime m) {d : ℕ → ProjectionTime}
    (h₀ : d 0 = ⊤) {Z : Ω → ℝ} {u : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j, Measurable[F (d j)] (u j)) (hb : ∀ j x, |u j x| ≤ B)
    (heq : ∀ j, u j =ᵐ[P] P[Z | F (d j)]) {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂P, liminf (fun n : ℕ =>
      (upcrossingsBefore a b (fun k => u (gridIndex d n k)) n x : ℝ≥0∞)) atTop < ∞ := by
  let C (n : ℕ) (x : Ω) : ℕ := upcrossingsBefore a b (fun k => u (gridIndex d n k)) n x
  let G (n : ℕ) : Filtration ℕ m :=
    ⟨fun k => F (d (gridIndex d n k)), fun _ _ h => F.mono (monotone_grid h₀ n h), fun _ => F.le _⟩
  have hmart n : Martingale (fun k => u (gridIndex d n k)) (G n) P :=
    (martingale_condExp Z (G n) P).congr
      (fun k => (hu (gridIndex d n k)).stronglyMeasurable) (fun k => (heq (gridIndex d n k)).symm)
  have hmeas n : Measurable (fun x => (C n x : ℝ≥0∞)) :=
    measurable_from_top.comp ((hmart n).stronglyAdapted.measurable_upcrossingsBefore hab)
  have hbound n : ∫⁻ x, (C n x : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((B + |a|) / (b - a)) := by
    have huInt : Integrable (fun x => (u (gridIndex d n n) x - a)⁺) P :=
      (((hmart n).integrable n).sub (integrable_const a)).pos_part
    have huLe : ∫ x, (u (gridIndex d n n) x - a)⁺ ∂P ≤ B + |a| := by
      calc
        _ ≤ ∫ _ : Ω, B + |a| ∂P := by
          refine integral_mono huInt (integrable_const _) fun x => ?_
          rw [posPart_def]
          exact max_le (by linarith [(abs_le.mp (hb (gridIndex d n n) x)).2, neg_abs_le a])
            (add_nonneg hB (abs_nonneg _))
        _ = B + |a| := by simp
    have hreal : (∫ x, (C n x : ℝ) ∂P) ≤ (B + |a|) / (b - a) := by
      apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
      rw [mul_comm]
      exact ((hmart n).submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part a b n).trans huLe
    have hint : Integrable (fun x => (C n x : ℝ)) P :=
      (hmart n).stronglyAdapted.integrable_upcrossingsBefore hab
    calc
      _ = ENNReal.ofReal (∫ x, (C n x : ℝ) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => Nat.cast_nonneg _)]
        simp only [ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  change ∀ᵐ x ∂P, liminf (fun n => (C n x : ℝ≥0∞)) atTop < ∞
  refine ae_lt_top ?_ ?_
  · rw [show (fun x => liminf (fun n => (C n x : ℝ≥0∞)) atTop) =
        fun x => ⨆ n : ℕ, ⨅ i ≥ n, (C i x : ℝ≥0∞) from
        funext fun _ => liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun n => Measurable.iInf fun i => Measurable.iInf fun _ : i ≥ n => hmeas i
  · refine (lt_of_le_of_lt (lintegral_liminf_le hmeas) ?_).ne
    exact (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently).trans_lt
      ENNReal.ofReal_lt_top

private theorem no_right_oscillation {Ω : Type*} {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤)
    {q : ProjectionTime} (hq : q ≠ ⊤) (u : ℕ → Ω → ℝ) (x : Ω) {a b : ℝ} (hab : a < b)
    (hfinite : liminf (fun n : ℕ =>
      (upcrossingsBefore a b (fun k => u (gridIndex d n k)) n x : ℝ≥0∞)) atTop < ∞) :
    ¬ ((∃ᶠ j in Filter.comap d (𝓝[>] q), u j x < a) ∧
      ∃ᶠ j in Filter.comap d (𝓝[>] q), b < u j x) := by
  rintro ⟨hlo, hhi⟩
  have hBasis := (nhdsGT_basis_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hq⟩).comap d
  have low := hBasis.frequently_iff.mp hlo
  have high := hBasis.frequently_iff.mp hhi
  let C (n m : ℕ) : ℕ :=
    upcrossingsBefore a b (fun k => u (gridIndex d n k)) m x
  have build (K : ℕ) (r : ProjectionTime) (hr : q < r) :
      ∃ j, d j ∈ Ioo q r ∧ ∃ N, j < N ∧
        ∀ n ≥ N, ∀ m ≤ gridPosition d n j, C n m + K ≤ C n n := by
    induction K with
    | zero =>
      obtain ⟨j, hj, _⟩ := low r hr
      refine ⟨j, hj, j + 1, Nat.lt_succ_self _, fun n hn m hm => ?_⟩
      simpa using upcrossingsBefore_mono hab (hm.trans (gridPosition_lt d (lt_of_lt_of_le
        (Nat.lt_succ_self j) hn)).le) x
    | succ K ih =>
      obtain ⟨j, hj, N, hjN, hrest⟩ := ih
      obtain ⟨k, hk, hkv⟩ := high (d j) hj.1
      obtain ⟨l, hl, hlv⟩ := low (d k) hk.1
      refine ⟨l, ⟨hl.1, hl.2.trans (hk.2.trans hj.2)⟩, max N (max k l + 1), by omega, ?_⟩
      intro n hn m hm
      have hjn : j < n := by omega
      have hkn : k < n := by omega
      have hln : l < n := by omega
      have hlk := gridPosition_lt_of_lt h₀ hln hkn hl.2
      have hkj := gridPosition_lt_of_lt h₀ hkn hjn hk.2
      have hnext := upcrossingsBefore_lt_of_exists_upcrossing
        (f := fun k => u (gridIndex d n k)) (ω := x) hab hm
        (show u (gridIndex d n (gridPosition d n l)) x < a from by
          rwa [gridIndex_position d hln])
        hlk.le
        (show b < u (gridIndex d n (gridPosition d n k)) x from by
          rwa [gridIndex_position d hkn])
      change C n m < C n (gridPosition d n k + 1) at hnext
      have htail : C n (gridPosition d n k + 1) + K ≤ C n n :=
        hrest n (by omega) _ (Nat.succ_le_of_lt hkj)
      omega
  have hevent (K : ℕ) : ∀ᶠ n in atTop, (K : ℝ≥0∞) ≤ (C n n : ℝ≥0∞) := by
    obtain ⟨j, _, N, _, hN⟩ := build K ⊤ (lt_top_iff_ne_top.mpr hq)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    exact_mod_cast (Nat.le_add_left K (C n 0)).trans (hN n hn 0 (Nat.zero_le _))
  have htop : (∞ : ℝ≥0∞) ≤ liminf (fun n => (C n n : ℝ≥0∞)) atTop := by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le fun K => le_liminf_of_le (h := hevent K)
  exact (not_lt_of_ge htop) hfinite

private theorem ae_rightLimits {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Filtration ProjectionTime m)
    {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤) {Z : Ω → ℝ} {u : ℕ → Ω → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ j, Measurable[F (d j)] (u j))
    (hb : ∀ j x, |u j x| ≤ B) (heq : ∀ j, u j =ᵐ[P] P[Z | F (d j)]) :
    ∀ᵐ x ∂P, ∀ q : ProjectionTime, q ≠ ⊤ →
      ∃ c, Tendsto (fun j => u j x) (Filter.comap d (𝓝[>] q)) (𝓝 c) := by
  have hfinite : ∀ᵐ x ∂P, ∀ a b : ℚ, (a : ℝ) < (b : ℝ) →
      liminf (fun n : ℕ =>
        (upcrossingsBefore (a : ℝ) (b : ℝ) (fun k => u (gridIndex d n k)) n x : ℝ≥0∞))
        atTop < ∞ := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    exact fun _ _ hab => ae_finite_crossings F h₀ hB hu hb heq hab
  filter_upwards [hfinite] with x hx q hq
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact no_right_oscillation h₀ hq u x hab (hx a b hab)
  · exact ⟨B, eventually_map.mpr (Eventually.of_forall fun k => (abs_le.mp (hb k x)).2)⟩
  · exact ⟨-B, eventually_map.mpr (Eventually.of_forall fun k => (abs_le.mp (hb k x)).1)⟩

private def rightValue {S : Type*} (d : ℕ → ProjectionTime) (hd : DenseRange d)
    (u : ℕ → S → ℝ) (B : ℝ) (q : ProjectionTime) (x : S) : ℝ := by
  classical
  exact if q = ⊤ then u 0 x else clip B (limUnder atTop (fun n => u (approachIndex d hd n q) x))

private theorem rightValue_top {S : Type*} {d : ℕ → ProjectionTime} (hd : DenseRange d)
    (u : ℕ → S → ℝ) (B : ℝ) : rightValue d hd u B ⊤ = u 0 :=
  funext fun x => by simp [rightValue]

private theorem rightValue_bound {S : Type*} {d : ℕ → ProjectionTime} (hd : DenseRange d)
    {u : ℕ → S → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j x, |u j x| ≤ B) (q : ProjectionTime) (x : S) :
    |rightValue d hd u B q x| ≤ B := by
  unfold rightValue
  split_ifs
  · exact hb 0 x
  · exact abs_clip hB _

private theorem rightValue_measurable {S : Type*} [MeasurableSpace S]
    {d : ℕ → ProjectionTime} (hd : DenseRange d) {u : ℕ → S → ℝ}
    (hu : ∀ j, Measurable (u j)) (B : ℝ) :
    Measurable (fun z : ProjectionTime × S => rightValue d hd u B z.1 z.2) := by
  classical
  have hU : Measurable (fun p : ℕ × S => u p.1 p.2) :=
    measurable_from_prod_countable_right hu
  have hseq (n : ℕ) : Measurable (fun z : ProjectionTime × S => u (approachIndex d hd n z.1) z.2) :=
    hU.comp (((approachIndex_measurable hd n).comp measurable_fst).prodMk measurable_snd)
  have hlim := (StronglyMeasurable.limUnder (l := atTop) fun n => (hseq n).stronglyMeasurable).measurable
  exact Measurable.ite ((measurableSet_singleton (⊤ : ProjectionTime)).preimage measurable_fst)
    ((hu 0).comp measurable_snd) (measurable_const.max (measurable_const.min hlim))

private theorem rightValue_tendsto {S : Type*} {d : ℕ → ProjectionTime} (hd : DenseRange d)
    {u : ℕ → S → ℝ} {B : ℝ} {x : S} (hb : ∀ j, |u j x| ≤ B) {q : ProjectionTime}
    (hq : q ≠ ⊤) (h : ∃ c, Tendsto (fun j => u j x) (Filter.comap d (𝓝[>] q)) (𝓝 c)) :
    Tendsto (fun j => u j x) (Filter.comap d (𝓝[>] q)) (𝓝 (rightValue d hd u B q x)) := by
  obtain ⟨c, hc⟩ := h
  have hs : Tendsto (fun n => u (approachIndex d hd n q) x) atTop (𝓝 c) :=
    hc.comp (approachIndex_tendsto hd hq)
  have hcB : |c| ≤ B :=
    (isClosed_le continuous_abs continuous_const).mem_of_tendsto hs
      (Eventually.of_forall fun n => hb (approachIndex d hd n q))
  simpa only [rightValue, ite_eq_right hq, hs.limUnder_eq, clip_eq hcB] using hc

private theorem rightValue_continuous {S : Type*} {d : ℕ → ProjectionTime} (hd : DenseRange d)
    {u : ℕ → S → ℝ} {B : ℝ} {x : S}
    (h : ∀ q : ProjectionTime, q ≠ ⊤ →
      Tendsto (fun j => u j x) (Filter.comap d (𝓝[>] q)) (𝓝 (rightValue d hd u B q x)))
    (q : ProjectionTime) :
    ContinuousWithinAt (fun r => rightValue d hd u B r x) (Ici q) q := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  show Tendsto _ (𝓝[>] q) _
  by_cases hq : q = ⊤
  · simp [hq]
  apply (closed_nhds_basis _).tendsto_right_iff.mpr
  intro s hs
  have hBasis := (nhdsGT_basis_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hq⟩).comap d
  obtain ⟨t, ht, hsmall⟩ := hBasis.eventually_iff.mp ((h q hq).eventually hs.1)
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  have hr' : r ≠ ⊤ := ne_top_of_lt hr.2
  have := rightFilter_neBot hd hr'
  apply hs.2.mem_of_tendsto (h r hr')
  filter_upwards [preimage_mem_comap (m := d) (Ioo_mem_nhdsGT hr.2)] with k hk
  exact hsmall ⟨hr.1.trans hk.1, hk.2⟩

private theorem rightValue_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ProjectionTime m) [F.IsRightContinuous]
    {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤) (hd : DenseRange d) {u : ℕ → Ω → ℝ}
    (hu : ∀ j, Measurable[F (d j)] (u j)) (B : ℝ) (q : ProjectionTime) :
    Measurable[F q] (rightValue d hd u B q) := by
  classical
  by_cases hq : q = ⊤
  · subst q
    rw [rightValue_top]
    exact h₀ ▸ hu 0
  have later (r : ProjectionTime) (hr : q < r) : Measurable[F r] (rightValue d hd u B q) := by
    have hT := tendsto_comap_iff.mp (approachIndex_tendsto hd hq)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (Ioo_mem_nhdsGT hr))
    let f (n : ℕ) : Ω → ℝ := if N ≤ n then u (approachIndex d hd n q) else fun _ => 0
    have hf (n : ℕ) : Measurable[F r] (f n) := by
      by_cases hn : N ≤ n
      · simpa [f, hn] using (hu (approachIndex d hd n q)).mono (F.mono (hN n hn).2.le) le_rfl
      · simpa only [f, ite_eq_right hn] using
          (measurable_const : Measurable[F r] (fun _ : Ω => (0 : ℝ)))
    let _ : MeasurableSpace Ω := F r
    have hlim : Measurable (fun x => limUnder atTop (fun n => f n x)) :=
      (StronglyMeasurable.limUnder (l := atTop) fun n => (hf n).stronglyMeasurable).measurable
    have hsame (x : Ω) :
        limUnder atTop (fun n => f n x) = limUnder atTop (fun n => u (approachIndex d hd n q) x) :=
      congrArg Filter.lim (Filter.map_congr (eventually_atTop.mpr ⟨N, fun n hn => by simp [f, hn]⟩))
    have hvalue : rightValue d hd u B q = fun x => clip B (limUnder atTop (fun n => f n x)) := by
      funext x
      simp only [rightValue, ite_eq_right hq, hsame x]
    rw [hvalue]
    exact measurable_const.max (measurable_const.min hlim)
  intro s hs
  apply Filtration.IsRightContinuous.measurableSet (𝓕 := F)
  rw [F.rightCont_eq_of_not_isMax (not_isMax_iff_ne_top.mpr hq)]
  exact measurableSet_iInf.mpr fun r => measurableSet_iInf.mpr fun hr => later r hr hs

private theorem rightValue_condExp {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ProjectionTime m) [F.IsRightContinuous]
    {d : ℕ → ProjectionTime} (h₀ : d 0 = ⊤) (hd : DenseRange d)
    {Z : Ω → ℝ} (hZ : Integrable Z P) {u : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j, Measurable[F (d j)] (u j)) (hb : ∀ j x, |u j x| ≤ B)
    (heq : ∀ j, u j =ᵐ[P] P[Z | F (d j)])
    (hlim : ∀ᵐ x ∂P, ∀ q : ProjectionTime, q ≠ ⊤ →
      Tendsto (fun j => u j x) (Filter.comap d (𝓝[>] q)) (𝓝 (rightValue d hd u B q x)))
    (q : ProjectionTime) : rightValue d hd u B q =ᵐ[P] P[Z | F q] := by
  classical
  by_cases hq : q = ⊤
  · simpa only [hq, rightValue_top, h₀] using heq 0
  have hm := rightValue_adapted F h₀ hd hu B q
  have hint : Integrable (rightValue d hd u B q) P :=
    integrable_bounded (hm.mono (F.le q) le_rfl)
      (ae_of_all _ (rightValue_bound hd hB hb q))
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le q) hZ
    (fun _ _ _ => hint.integrableOn) ?_ hm.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  let k (n : ℕ) := approachIndex d hd n q
  have hseq : Tendsto (fun n => ∫ x in s, u (k n) x ∂P) atTop
      (𝓝 (∫ x in s, rightValue d hd u B q x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((hu (k n)).mono (F.le _) le_rfl).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb (k n) x
    · exact ae_restrict_of_ae (hlim.mono fun x hx => (hx q hq).comp (approachIndex_tendsto hd hq))
  have hevery (n : ℕ) : ∫ x in s, u (k n) x ∂P = ∫ x in s, Z x ∂P := by
    rw [integral_congr_ae (ae_restrict_of_ae (heq (k n)))]
    exact setIntegral_condExp (F.le _) hZ (F.mono (approachIndex_spec hd n hq).1.le _ hs)
  exact tendsto_nhds_unique hseq (tendsto_const_nhds.congr fun n => (hevery n).symm)

public theorem departureProjectionJointTerminalVersion_of_deps :
    DepartureProjectionJointTerminalVersionStatement := by
  intro I Ω mI m μ _ P _ F hF A B hB hA hbound
  have : F.IsRightContinuous := hF.2.1
  let d : ℕ → ProjectionTime
    | 0 => ⊤
    | n + 1 => TopologicalSpace.denseSeq ProjectionTime n
  have h₀ : d 0 = ⊤ := rfl
  have hd : DenseRange d := by
    apply (TopologicalSpace.denseRange_denseSeq ProjectionTime).mono
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  choose g hg hb heq using fun k => joint_condExp P (F (d k)) (F.le (d k)) hA hB hbound
  have hgProd (k : ℕ) : Measurable (uncurry (g k)) :=
    (hg k).mono (sup_le_sup le_rfl (comap_mono (F.le _))) le_rfl
  refine ⟨fun i q x => rightValue d hd (fun k => g k i) B q x, ?_, ?_, ?_⟩
  · exact (rightValue_measurable hd hgProd B).comp
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  · exact fun i q x => rightValue_bound hd hB (fun k => hb k i) q x
  apply ae_of_all μ
  intro i
  have hgi (k : ℕ) : Measurable[F (d k)] (g k i) := (hg k).of_uncurry_left
  have hAi : Integrable (A i) P := integrable_bounded hA.of_uncurry_left (hbound i)
  have hlim : ∀ᵐ x ∂P, ∀ q : ProjectionTime, q ≠ ⊤ →
      Tendsto (fun j => g j i x) (Filter.comap d (𝓝[>] q))
        (𝓝 (rightValue d hd (fun k => g k i) B q x)) :=
    (ae_rightLimits F h₀ hB hgi (fun k => hb k i) (fun k => heq k i)).mono
      fun x hx q hq => rightValue_tendsto hd (fun k => hb k i x) hq (hx q hq)
  exact ⟨rightValue_condExp F h₀ hd hAi hB hgi (fun k => hb k i) (fun k => heq k i) hlim,
    hlim.mono fun _ hx => rightValue_continuous hd hx⟩

end SKUpper
