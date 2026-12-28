module
public import SX.Long.Statements.TaylorRest
public import HeatBirthVariation
public import HeatInsertionGeometry
public import HeatRankMass
public import HeatFarFubini
public import HeatRankThermal
public import HeatTrimSelected
public import HeatJointVariation
public import PlacementComb
public import HeatGridRetained

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.Long.Proofs
noncomputable section

open SKSharp.Heat SKSharp.Heat.CompactTree SKSharp.Heat.ChoiceChart SKSharp.Heat.MarkedNames
open SKSharp.Heat.Sites SKSharp.Cavity QuantitativePaper QuantitativeFollowup
open SKSharp.Long.Taylor (Base Moments Cut Fourth SingleBound SingleStatement Strict oldTree
  singles basicMass shared markedLevel)

section Pair
variable {n : ℕ} {O : Type}

private theorem pair_price_bound (D : Trial) (Q : CompactRow n)
    (hν : ∀ q, freeMeasure D {q} = 0)
    (H : (O → QuantitativePaper.Configuration n) → ℝ) (hH : ∀ w, 0 ≤ H w) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w, |H w| ≤ C) (i : ℕ) (T : CompactTree (Name O))
    (ho : T.orderedForks) (hLive : T.occupied)
    (E : Option ClockLevel → Option ClockLevel → ℝ) (hE : ∀ q r, 0 ≤ E q r)
    (hI : ∀ q, Integrable (fun r => E q (some r)) (freeMeasure D))
    (hI' : Integrable (fun q => price (freeMeasure D) (E (some q))) (freeMeasure D))
    (hPoint : ∀ (q : Option ClockLevel) (U : CompactTree (Name O)),
      ChoiceResult (mark i false) 0 T q U →
      ∀ (s : Option ClockLevel) (V : CompactTree (Name O)),
        ChoiceResult (mark i true) 0 U s V →
        fits (freeSupport D) q → fits (freeSupport D) s →
        Q.powerMoment D.profile.val H {i} (singlePower i 4) V ≤ E q s) :
    Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) H {i} (singlePower i 4) T ≤
      (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2) *
        price (freeMeasure D) (fun q => price (freeMeasure D) (E q)) := by
  let ν := freeMeasure D
  let W := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure W.free := inferInstanceAs (IsFiniteMeasure ν)
  let f := Q.powerMoment D.profile.val H {i} (singlePower i 4)
  have hF : ∀ U, 0 ≤ f U := Q.powerMoment_nonneg _ H hH _ _
  have hLeft := CompactWeights.ofFree_agree D.s ν hν
  have hRight : ∀ q, W.right q ∈ Icc (0:ℝ) 1 := Sites.trialFree_right_range D
  have hsupp : ∀ᵐ q ∂W.free, q ∈ freeSupport D := Measure.support_mem_ae (μ := ν)
  have HBound (q : Option ClockLevel) (U : CompactTree (Name O))
      (_ : ChoiceResult (mark i false) 0 T q U)
      (s : Option ClockLevel) (V : CompactTree (Name O))
      (_ : ChoiceResult (mark i true) 0 U s V) :
      f V ≤ C * Q.scalarRate^4 :=
    Spine.CompactRow.powerMoment_single_bound Q _ H hC i V
  change T.variation W (tags marks {i}) f ≤ _
  rw [CompactTree.variation_eq_runPositive W hLeft,
    show tags (marks (O := O)) ({i}:Labels) = [mark i false, mark i true] by simp [tags, marks]]
  exact choosePositive_pair_price_ae W hRight _ _ 0 T ho hLive f hF
    (mul_nonneg hC0 (pow_nonneg Q.scalarRate_pos.le _)) E hE hI hI' (freeSupport D) hsupp HBound
    hPoint

end Pair

private theorem int_affine (ν : Measure ClockLevel) [IsFiniteMeasure ν] (g : ClockLevel → ℝ)
    (hg : Integrable g ν) (p c : ℝ) :
    ∫ r, (p + c * g r) ∂ν = p * ν.real univ + c * ∫ r, g r ∂ν := by
  rw [integral_add (integrable_const p) (hg.const_mul c), integral_const, integral_const_mul,
    smul_eq_mul]
  ring

private theorem two_price (ν : Measure ClockLevel) [IsFiniteMeasure ν] (g : ClockLevel → ℝ)
    (hg : Integrable g ν)
    (hg0 : ∀ x, 0 ≤ g x) (φ : Option ClockLevel → ℝ) (hφ : ∀ x, φ (some x) = g x)
    (hφ0 : φ none = 0) (hν1 : ν.real univ ≤ 1) (k c : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (E : Option ClockLevel → Option ClockLevel → ℝ)
    (hE : ∀ q s, E q s = k + c * φ q + c * φ s) :
    (∀ q, Integrable (fun r => E q (some r)) ν) ∧
    Integrable (fun q => price ν (E (some q))) ν ∧
    price ν (fun q => price ν (E q)) ≤ 4 * k + 4 * (c * ∫ x, g x ∂ν) := by
  have hI0 : 0 ≤ ∫ x, g x ∂ν := integral_nonneg hg0
  have hν0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hEs : ∀ (q : Option ClockLevel) (r : ClockLevel),
      E q (some r) = (k + c * φ q) + c * g r := by
    intro q r
    rw [hE, hφ]
  have step1 : ∀ q, price ν (E q) =
      (k + c * φ q) * (1 + ν.real univ) + c * ∫ x, g x ∂ν := by
    intro q
    unfold price
    rw [hE q none, hφ0]
    simp only [hEs]
    rw [int_affine ν g hg (k + c * φ q) c]
    ring
  have hfunI : (fun q => price ν (E (some q))) =
      fun q => (k * (1 + ν.real univ) + c * ∫ x, g x ∂ν) + (c * (1 + ν.real univ)) * g q := by
    funext q
    rw [step1, hφ]
    ring
  have hI_fun : ∀ q, Integrable (fun r => E q (some r)) ν := by
    intro q
    have hfun : (fun r => E q (some r)) = fun r => (k + c * φ q) + c * g r :=
      funext (hEs q)
    rw [hfun]
    exact (integrable_const _).add (hg.const_mul c)
  have hI' : Integrable (fun q => price ν (E (some q))) ν := by
    rw [hfunI]
    exact (integrable_const _).add (hg.const_mul _)
  refine ⟨hI_fun, hI', ?_⟩
  have hG : price ν (fun q => price ν (E q)) =
      price ν (E none) + ∫ q, price ν (E (some q)) ∂ν := rfl
  have hint : ∫ q, price ν (E (some q)) ∂ν =
      (k * (1 + ν.real univ) + c * ∫ x, g x ∂ν) * ν.real univ +
        (c * (1 + ν.real univ)) * ∫ x, g x ∂ν := by
    rw [hfunI, int_affine ν g hg]
  rw [hG, step1 none, hφ0, hint]
  nlinarith [mul_nonneg hk (show (0:ℝ) ≤ 4 - (1 + ν.real univ)^2 by nlinarith),
    mul_nonneg (mul_nonneg hc hI0) (sub_nonneg.2 hν1)]

private def m4o (d : Row) : Option ClockLevel → ℝ
  | none => 0
  | some x => SKSharp.Long.Taylor.m d 4 x

private def kc (d : Row) (t : ℝ) (z : SKSharp.LongList) : ℝ :=
  t * d.H * (SKSharp.Long.Taylor.m d 4 z.1 + SKSharp.Long.Taylor.m d 4 z.2 + 1 / d.M)

private def ac (d : Row) (t : ℝ) : ℝ := t * d.H

private def E4 (d : Row) (t : ℝ) (z : SKSharp.LongList) (q s : Option ClockLevel) : ℝ :=
  kc d t z + ac d t * m4o d q + ac d t * m4o d s

private theorem m4o_nonneg (d : Row) (hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.m d 4 x)
    (q : Option ClockLevel) : 0 ≤ m4o d q := by
  cases q with
  | none => simp [m4o]
  | some x => exact hnn x

private theorem addedLevels_mem {q : Option ClockLevel} {x : ClockLevel}
    (hx : x ∈ addedLevels q) : ∃ y, q = some y ∧ x = y := by
  cases q with
  | none => simp [addedLevels] at hx
  | some y => exact ⟨y, rfl, by simpa [addedLevels] using hx⟩

private theorem mass_levels (d : Row) (z : SKSharp.LongList)
    (hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.m d 4 x)
    (q s : Option ClockLevel) (x : ClockLevel)
    (hx : x ∈ ({z.1, z.2} : Finset ClockLevel) ∪ addedLevels q ∪ addedLevels s) :
    SKSharp.Long.Taylor.m d 4 x ≤
      SKSharp.Long.Taylor.m d 4 z.1 + SKSharp.Long.Taylor.m d 4 z.2 + m4o d q + m4o d s := by
  have h1 := m4o_nonneg d hnn q
  have h2 := m4o_nonneg d hnn s
  have h3 := hnn z.1
  have h4 := hnn z.2
  rw [Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith
  · obtain ⟨y, rfl, rfl⟩ := addedLevels_mem hx
    show SKSharp.Long.Taylor.m d 4 x ≤ _ + m4o d (some x) + _
    have : m4o d (some x) = SKSharp.Long.Taylor.m d 4 x := rfl
    linarith
  · obtain ⟨y, rfl, rfl⟩ := addedLevels_mem hx
    have : m4o d (some x) = SKSharp.Long.Taylor.m d 4 x := rfl
    linarith

private theorem levels_support (d : Row) (z : SKSharp.LongList) (hz : Strict d z)
    (q s : Option ClockLevel) (hq : fits (freeSupport d.D) q) (hs : fits (freeSupport d.D) s)
    (x : ClockLevel) (hx : x ∈ ({z.1, z.2} : Finset ClockLevel) ∪ addedLevels q ∪ addedLevels s) :
    x ∈ freeSupport d.D := by
  obtain ⟨-, h1, h2, -, -⟩ := hz
  rw [Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1.2
    · exact h2.2
  · obtain ⟨y, rfl, rfl⟩ := addedLevels_mem hx
    exact hq
  · obtain ⟨y, rfl, rfl⟩ := addedLevels_mem hx
    exact hs

private theorem E4_nonneg (d : Row) (t : ℝ) (z : SKSharp.LongList) (ht : 0 ≤ t)
    (hd : 0 ≤ d.H) (hM : 0 < d.M) (hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.m d 4 x)
    (q s : Option ClockLevel) : 0 ≤ E4 d t z q s := by
  have hTH : 0 ≤ t * d.H := mul_nonneg ht hd
  have hk : 0 ≤ kc d t z :=
    mul_nonneg hTH (add_nonneg (add_nonneg (hnn _) (hnn _)) (one_div_nonneg.2 hM.le))
  unfold E4 ac
  have h1 := m4o_nonneg d hnn q
  have h2 := m4o_nonneg d hnn s
  have := mul_nonneg hTH h1
  have := mul_nonneg hTH h2
  linarith

private theorem old_eq (d : Row) (z : SKSharp.LongList) :
    oldTree d z = CompactTree.fork z.2
      (CompactForest.cons (CompactTree.twig (Sum.inl ((some 0 : Option (Fin 1)), false)))
        (CompactForest.cons (CompactTree.twig (Sum.inl ((some 0 : Option (Fin 1)), true)))
          (CompactForest.cons
            (CompactTree.fork z.1
              (CompactForest.cons (CompactTree.twig (Sum.inl ((none : Option (Fin 1)), false)))
                (CompactForest.cons (CompactTree.twig (Sum.inl ((none : Option (Fin 1)), true)))
                  CompactForest.nil)))
            CompactForest.nil))) := rfl

private theorem old_ordered (d : Row) (z : SKSharp.LongList) (h : z.2 < z.1) :
    (oldTree d z).orderedForks := by
  rw [old_eq]
  simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig, h]

private theorem old_occupied (d : Row) (z : SKSharp.LongList) :
    (oldTree d z).occupied := by
  rw [old_eq]
  simp [CompactTree.occupied, CompactForest.occupied, CompactTree.twig, CompactForest.length]

private theorem old_forks (d : Row) (z : SKSharp.LongList) :
    (oldTree d z).forkNodes ⊆ ({z.1, z.2} : Finset ClockLevel) := by
  rw [old_eq]
  intro x hx
  simp [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem old_size (d : Row) (z : SKSharp.LongList) :
    (oldTree d z).size = 6 := by
  rw [old_eq]
  simp [CompactTree.size, CompactForest.size, CompactTree.twig]

private theorem old_labels (d : Row) (z : SKSharp.LongList) :
    (oldTree d z).labels = (active (O := SKSharp.JointName 1) ∅).val := by
  have hnd : (oldTree d z).labels.Nodup := by
    rw [old_eq]
    simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
  apply (Multiset.Nodup.ext hnd (Finset.nodup _)).2
  intro x
  rw [old_eq, Finset.mem_val]
  rcases x with y | ⟨j, b⟩
  · rcases y with ⟨o, c⟩
    rcases o with _ | ⟨k⟩
    · cases c <;> simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, active]
    · have hk : k = 0 := Fin.ext (by omega)
      subst hk
      cases c <;> simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, active]
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, active]

private theorem single_term (d : Row) {t : ℝ} (hB : Base d) (hM : Moments d t) (hC : Cut d t)
    (hF : Fourth d t) (ht : 1 ≤ t) {z : SKSharp.LongList} (hz : Strict d z) (i : ℕ) :
    singlePrice d.D d.Q (SKSharp.Long.Taylor.clip d z d.m) (oldTree d z) i 4 ≤
      9216 * (4 * kc d t z + 4 * (ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D)) := by
  obtain ⟨hF2, -⟩ := hC z hz
  have hlt : z.2 < z.1 := by
    obtain ⟨h, -⟩ := hz
    exact h
  have hM0 : 0 < d.M := hB.signs.1
  have hd0 : 0 < d.H := hB.signs.2.2.2.1
  have ht0 : 0 ≤ t := by linarith
  have hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.m d 4 x := fun x => ((hM.bound 4).2 x).1
  have hint : Integrable (fun x => SKSharp.Long.Taylor.m d 4 x) (freeMeasure d.D) := hM.fourth.1
  have : IsFiniteMeasure (freeMeasure d.D) := parisiFreeMeasure_finite _ _
  have hν : ∀ q, freeMeasure d.D {q} = 0 := fun q => hB.noAtoms q
  have hν1 : (freeMeasure d.D).real univ ≤ 1 := Spine.freeReal_mass d.D le_rfl
  have hTH : 0 ≤ t * d.H := mul_nonneg ht0 hd0.le
  have hk : 0 ≤ kc d t z :=
    mul_nonneg hTH (add_nonneg (add_nonneg (hnn _) (hnn _)) (one_div_nonneg.2 hM0.le))
  obtain ⟨hI, hI', hP2⟩ := two_price (freeMeasure d.D) (fun x => SKSharp.Long.Taylor.m d 4 x) hint
    hnn (m4o d) (fun x => rfl) rfl hν1 (kc d t z) (ac d t) hk hTH (E4 d t z) (fun q s => rfl)
  have hbound : ∀ w, |(|SKSharp.Long.Taylor.clip d z d.m w|)| ≤ 2 * d.H := fun w => by
    rw [abs_abs]
    exact hF2 w
  have hPoint : ∀ (q : Option ClockLevel) (U : CompactTree (Name (SKSharp.JointName 1))),
      ChoiceResult (mark i false) 0 (oldTree d z) q U →
      ∀ (s : Option ClockLevel) (V : CompactTree (Name (SKSharp.JointName 1))),
        ChoiceResult (mark i true) 0 U s V →
        fits (freeSupport d.D) q → fits (freeSupport d.D) s →
        d.Q.powerMoment d.D.profile.val (fun w => |SKSharp.Long.Taylor.clip d z d.m w|) {i} (singlePower i 4) V ≤
          E4 d t z q s := by
    intro q U hU s V hV hq hs
    obtain ⟨-, hVl⟩ := ChoiceResult.empty_to_singleLabels (old_labels d z) hU hV
    have hVn : V.labels.Nodup := by
      rw [hVl]
      exact Finset.nodup _
    have hlev : V.forkNodes ⊆ ({z.1, z.2} : Finset ClockLevel) ∪ addedLevels q ∪ addedLevels s :=
      hV.levels.trans (Finset.union_subset_union
        (hU.levels.trans (Finset.union_subset_union (old_forks d z) subset_rfl)) subset_rfl)
    have hsupp : ∀ x ∈ V.forkNodes, x ∈ freeSupport d.D := fun x hx =>
      levels_support d z hz q s hq hs x (hlev hx)
    have hFV := hF z hz i V hV.ordered hVl hsupp
    dsimp only at hFV
    have hmem1 : mark (O := SKSharp.JointName 1) i false ∈ V.labels := by
      rw [hVl, Finset.mem_val]
      exact (active_mark {i} i false).2 (Finset.mem_singleton_self i)
    have hmem2 : mark (O := SKSharp.JointName 1) i true ∈ V.labels := by
      rw [hVl, Finset.mem_val]
      exact (active_mark {i} i true).2 (Finset.mem_singleton_self i)
    by_cases hS : V.shareLeaf (mark i false) (mark i true)
    · have hS' : shared V i := hS
      simp only [hS', ↓reduceIte] at hFV
      rw [hFV]
      exact E4_nonneg d t z ht0 hd0.le hM0 hnn q s
    · have hS' : ¬ shared V i := hS
      simp only [hS', ↓reduceIte] at hFV
      have hLmem : markedLevel V i ∈ V.forkNodes :=
        CompactTree.sharedLevel_mem hVn hmem1 hmem2 hS
      have hLb := mass_levels d z hnn q s _ (hlev hLmem)
      refine hFV.trans ?_
      have hk' := mul_le_mul_of_nonneg_left
        (show SKSharp.Long.Taylor.m d 4 (markedLevel V i) + 1 / d.M ≤
          (SKSharp.Long.Taylor.m d 4 z.1 + SKSharp.Long.Taylor.m d 4 z.2 + 1 / d.M) +
            m4o d q + m4o d s by linarith) hTH
      unfold E4 kc ac
      linarith [hk']
  have key := pair_price_bound d.D d.Q hν (fun w => |SKSharp.Long.Taylor.clip d z d.m w|) (fun w => abs_nonneg _)
    (by linarith) hbound i (oldTree d z) (old_ordered d z hlt) (old_occupied d z) (E4 d t z)
    (fun q r => E4_nonneg d t z ht0 hd0.le hM0 hnn q r) hI hI' hPoint
  have hsz : (4 * ((oldTree d z).size : ℝ) ^ 2 * (((oldTree d z).size : ℝ) + 2) ^ 2) = 9216 := by
    rw [old_size]
    norm_num
  unfold singlePrice
  rw [hsz] at key
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_left hP2 (by norm_num)

private theorem single_bound_of (d : Row) {t : ℝ} (hB : Base d) (hM : Moments d t)
    (hC : Cut d t) (hF : Fourth d t) (ht : 294912 ≤ t) : SingleBound d t := by
  intro z hz
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hM0 : 0 < d.M := hB.signs.1
  have hd0 : 0 < d.H := hB.signs.2.2.2.1
  have hnn : ∀ x, 0 ≤ SKSharp.Long.Taylor.m d 4 x := fun x => ((hM.bound 4).2 x).1
  have hterm : ∀ i ∈ SKSharp.Long.pool, singlePrice d.D d.Q (SKSharp.Long.Taylor.clip d z d.m) (oldTree d z) i 4 ≤
      9216 * (4 * kc d t z + 4 * (ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D)) :=
    fun i _ => single_term d hB hM hC hF ht1 hz i
  have hρ : ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D ≤ t / d.M := hM.fourth.2
  have hρ0 : 0 ≤ ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D :=
    integral_nonneg hnn
  set P := d.H * (1 / d.M + SKSharp.Long.Taylor.m d 4 z.1 + SKSharp.Long.Taylor.m d 4 z.2)
    with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact mul_nonneg hd0.le (by linarith [hnn z.1, hnn z.2, one_div_nonneg.2 hM0.le])
  have hk_eq : kc d t z = t * P := by
    unfold kc
    rw [hPdef]
    ring
  have hac : ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D ≤ t ^ 2 * P := by
    unfold ac
    calc t * d.H * (∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D)
        ≤ t * d.H * (t / d.M) := mul_le_mul_of_nonneg_left hρ (mul_nonneg ht0 hd0.le)
      _ = t ^ 2 * (d.H * (1 / d.M)) := by ring
      _ ≤ t ^ 2 * P := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        rw [hPdef]
        exact mul_le_mul_of_nonneg_left (by linarith [hnn z.1, hnn z.2]) hd0.le
  have h1 : t * P ≤ t ^ 2 * P := mul_le_mul_of_nonneg_right (by nlinarith) hP0
  have ht2 : (294912:ℝ) ≤ t ^ 2 := by nlinarith
  have h2 : 294912 * (t ^ 2 * P) ≤ t ^ 2 * (t ^ 2 * P) :=
    mul_le_mul_of_nonneg_right ht2 (mul_nonneg (sq_nonneg t) hP0)
  have hsum : ∑ i ∈ SKSharp.Long.pool, singlePrice d.D d.Q (SKSharp.Long.Taylor.clip d z d.m) (oldTree d z) i 4 ≤
      4 * (9216 * (4 * kc d t z + 4 * (ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D))) := by
    calc ∑ i ∈ SKSharp.Long.pool, singlePrice d.D d.Q (SKSharp.Long.Taylor.clip d z d.m) (oldTree d z) i 4
        ≤ ∑ i ∈ SKSharp.Long.pool,
            9216 * (4 * kc d t z + 4 * (ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D)) :=
          Finset.sum_le_sum hterm
      _ = 4 * (9216 * (4 * kc d t z + 4 * (ac d t * ∫ r, SKSharp.Long.Taylor.m d 4 r ∂freeMeasure d.D))) := by
          simp [SKSharp.Long.pool]
  show singles d z ≤ t ^ 4 * (d.H * basicMass d 4 z)
  unfold singles
  refine hsum.trans ?_
  unfold basicMass
  rw [hk_eq] at hsum ⊢
  have hfin : t ^ 4 * (d.H * (1 / d.M + SKSharp.Long.Taylor.m d 4 z.1 + SKSharp.Long.Taylor.m d 4 z.2))
      = t ^ 4 * P := by rw [hPdef]
  rw [hfin]
  nlinarith [h1, h2, hac]

public theorem TaylorSingle : SKSharp.Long.Taylor.SingleStatement := by
  intro β _ K R _
  refine ⟨294912, 0, by norm_num, le_rfl, Filter.Eventually.of_forall fun n d _ _ _ _ t ht => ?_⟩
  rw [Real.rpow_zero, mul_one] at ht
  intro hB hM hC hF
  exact single_bound_of d hB hM hC hF ht

end
end SKSharp.Long.Proofs
