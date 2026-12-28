module
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import SKUpper.Marked.ScheduledRecords
import SKUpper.Marked.GenealogyObservations
import all SKUpper.Marked.GenealogyRanks
import SKUpper.Marked.ClusterExitGeometry
import SKUpper.W.K_S_OriginalMarginalStatement_2_39d5b9e83c62.Main
import Mathlib.Probability.Kernel.WithDensity

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace SKUpper
open FourPapersCommon QuantitativePaper

private def spinLaw {m k : ℕ} (R : CascadeRow m) (G : OriginalTree k) :
    Measure (Fin k → Configuration m) :=
  (rawLaw R G.level G.tree).map
    (fun z i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2)

private theorem measurable_spinRead {m k : ℕ} (G : OriginalTree k) :
    Measurable (fun z : Marked.RawSample m G.tree => fun i =>
      spinAt (E := VectorBrownianSample m) (G.labels i) z.2) :=
  Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

private theorem integral_spinLaw {m k : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (f : (Fin k → Configuration m) → ℝ) :
    (∫ σ, f σ ∂spinLaw R G) =
      ∫ z, f (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2)
        ∂rawLaw R G.level G.tree :=
  integral_map (measurable_spinRead G).aemeasurable (measurable_of_finite f).aestronglyMeasurable

private def imageSchedule {k : ℕ} (D : Trial) (clock : VarianceClockGeometry D)
    (G : OriginalTree k) : OriginalTree k :=
  { G with level := varianceMap D ∘ G.level
           schedule := ⟨clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1,
             by rw [Function.comp_apply, G.schedule.2.1, clock.2.2.2.2.2.2.1],
             by rw [Function.comp_apply, G.schedule.2.2, clock.2.2.2.2.2.1]⟩ }

private def pairCumulant {k : ℕ} (p : Fin 3 → Fin k × Fin k)
    (μ : Measure (Fin k → Configuration 1)) : ℝ :=
  let m := fun B : Finset (Fin 3) =>
    ∫ σ, ∏ b ∈ B, Paper.spinSign (σ (p b).1 0) * Paper.spinSign (σ (p b).2 0) ∂μ
  m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
    m {2} * m {0,1} + 2 * m {0} * m {1} * m {2}

private def pairPhysical {k : ℕ} (D : Trial) (G : OriginalTree k)
    (p : Fin 3 → Fin k × Fin k) : ℝ :=
  ∫ σ, physicalRawPair D G (p 1) σ * physicalRawPair D G (p 2) σ
    ∂spinLaw (physicalRow D) G

private def pairPayment {k : ℕ} (D : Trial) (clock : VarianceClockGeometry D)
    (G : OriginalTree k) (p : Fin 3 → Fin k × Fin k) : ℝ :=
  pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock G)) *
    pairPhysical D G p

private theorem pairPayment_summand {k : ℕ} {H : HistoryTree k} (D : Trial)
    (clock : VarianceClockGeometry D) (X : ConnectedSummand H) (i j : Fin k) :
    pairPayment D clock X.history.original (X.pair i j) =
      scalarSourceCumulant D X i j * physicalSourceMoment D X i j (fun _ => 1) := by
  let G := X.history.original
  have hc (B : Finset (Fin 3)) :
      (∫ σ, ∏ b ∈ B, Paper.spinSign (σ (X.pair i j b).1 0) *
        Paper.spinSign (σ (X.pair i j b).2 0)
        ∂spinLaw (responseScalarRow D) (imageSchedule D clock G)) = scalarPairMoment D X i j B := by
    rw [integral_spinLaw]
    rfl
  have hp : pairPhysical D G (X.pair i j) = physicalSourceMoment D X i j (fun _ => 1) := by
    unfold pairPhysical
    rw [integral_spinLaw]
    let path : Fin 3 → Fin X.arity := fun b =>
      if b = 0 then X.original i else if b = 1 then X.first.1 else X.second.1
    let mark : Fin 3 → Level := fun b =>
      if b = 0 then pairMeet G (X.original i, X.original j)
      else if b = 1 then pairMeet G X.first else pairMeet G X.second
    let f := fun σ : Fin X.arity → Configuration D.N =>
      physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
    let read (z : Marked.RawSample D.N G.tree) : ObservedTreeSample D.N X.arity 3 :=
      (z.1, (fun a => spinAt (G.labels a) z.2),
        fun b => fieldAlong (physicalRow D) G.level G.tree (G.labels (path b)) 0 z.2 (mark b))
    have hread : Measurable read := measurable_fst.prodMk
      ((measurable_spinRead G).prodMk (Measurable.of_eval fun b =>
        (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels (path b)) (mark b)).comp
          (measurable_const.prodMk measurable_snd)))
    have he := integral_map (μ := rawLaw (physicalRow D) G.level G.tree)
      hread.aemeasurable
      ((measurable_of_finite f).comp (measurable_snd.fst : Measurable
        (fun z : ObservedTreeSample D.N X.arity 3 => z.2.1))).aestronglyMeasurable
    simpa [f, read, path, mark, G, physicalSourceMoment, physicalSummandLaw,
      observedTreeLaw, ConnectedSummand.pair, Function.comp_def] using he.symm
  unfold pairPayment pairCumulant scalarSourceCumulant
  simp only [hc, hp, G]

private theorem measurable_pairPayment {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (G : OriginalTree k) (p : Fin 3 → Fin k × Fin k)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun x => q x j))
    (hs : ∀ x, Antitone (q x) ∧ q x 0 = 1 ∧ q x G.depth = 0) :
    Measurable (fun x => pairPayment D clock {G with level := q x, schedule := hs x} p) := by
  let J (x : I) : OriginalTree k := {G with level := q x, schedule := hs x}
  let S := responseScalarRow D
  have hS := responseScalarRow_admissibleV4 D clock mass
  have hQ (j : ℕ) : Measurable (fun x => varianceMap D (q x j)) :=
    clock.2.2.2.2.1.monotone.measurable.comp (hq j)
  let κ : Kernel I (Marked.RawSample 1 G.tree) :=
    ⟨_, Marked.scheduledRawLaw S hS (fun x => varianceMap D ∘ q x) hQ G.tree⟩
  let _ : IsMarkovKernel κ := ⟨fun x =>
    let J' := imageSchedule D clock (J x)
    (Marked.normalizedRowLawsV3.1 _ _ hS).2.2.2.2.2.2.2 _ J'.level J'.tree
      J'.schedule.2.1 J'.schedule.1 J'.schedule.2.2⟩
  let m (B : Finset (Fin 3)) (x : I) :=
    ∫ σ, ∏ b ∈ B, Paper.spinSign (σ (p b).1 0) * Paper.spinSign (σ (p b).2 0)
      ∂spinLaw S (imageSchedule D clock (J x))
  have hm (B : Finset (Fin 3)) : Measurable (m B) := by
    simp only [m, integral_spinLaw]
    have hf : Measurable (fun σ : Fin k → Configuration 1 =>
        ∏ b ∈ B, Paper.spinSign (σ (p b).1 0) * Paper.spinSign (σ (p b).2 0)) :=
      measurable_of_finite _
    exact (hf.comp (measurable_spinRead G)).stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  have hC : Measurable (fun x => pairCumulant p (spinLaw S (imageSchedule D clock (J x)))) :=
    ((((hm {0,1,2}).sub ((hm {0}).mul (hm {1,2}))).sub ((hm {1}).mul (hm {0,2}))).sub
      ((hm {2}).mul (hm {0,1}))).add ((((hm {0}).const_mul 2).mul (hm {1})).mul (hm {2}))
  let R := physicalRow D
  have hR := physicalSourceRow_admissible D
  let ν : Kernel I (Marked.RawSample D.N G.tree) :=
    ⟨_, Marked.scheduledRawLaw R hR q hq G.tree⟩
  let _ : IsMarkovKernel ν := ⟨fun x =>
    (Marked.normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 _ (q x) G.tree
      (hs x).2.1 (hs x).1 (hs x).2.2⟩
  have hpart (ab : Fin k × Fin k) : Measurable (fun z : I × Marked.RawSample D.N G.tree =>
      physicalRawPair D (J z.1) ab (fun i => spinAt (G.labels i) z.2.2)) :=
    ((measurable_of_finite (fun σ : Fin k → Configuration D.N =>
      overlap D.N (σ ab.1) (σ ab.2))).comp ((measurable_spinRead G).comp measurable_snd)).sub
      ((QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _).measurable.comp
        ((hq (observationCommonLevel G.tree (G.labels ab.1) (G.labels ab.2))).comp measurable_fst))
  have hP : Measurable (fun x => pairPhysical D (J x) p) := by
    simp only [pairPhysical, integral_spinLaw]
    exact ((hpart (p 1)).mul (hpart (p 2))).stronglyMeasurable.integral_kernel_prod_right' (κ := ν) |>.measurable
  exact hC.mul hP

private theorem pairPayment_relabel {k l : ℕ} (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (G : OriginalTree k) (J : OriginalTree l) (e : Fin k ≃ Fin l)
    (hk : 0 < k) (p : Fin 3 → Fin k × Fin k)
    (hm : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel J.level (J.labels (e i)) (J.labels (e j))) :
    pairPayment D clock G p = pairPayment D clock J (fun i => (e (p i).1, e (p i).2)) := by
  let G' : OriginalTree k := ⟨J.depth, J.tree, J.level, J.schedule, e.trans J.labels⟩
  let S := responseScalarRow D
  have phys : spinLaw (physicalRow D) G = spinLaw (physicalRow D) G' :=
    matchLabelledAncestorLevels_of_deps _ _ _ (physicalSourceRow_admissible D) hk G G' hm
  have scal : spinLaw S (imageSchedule D clock G) = spinLaw S (imageSchedule D clock G') :=
    matchLabelledAncestorLevels_of_deps _ _ _ (responseScalarRow_admissibleV4 D clock mass) hk _ _
      (fun i j => congrArg (varianceMap D) (hm i j))
  have eqS (B : Finset (Fin 3)) :
      (∫ σ, ∏ b ∈ B, Paper.spinSign (σ (p b).1 0) * Paper.spinSign (σ (p b).2 0)
        ∂spinLaw S (imageSchedule D clock G)) =
      ∫ σ, ∏ b ∈ B, Paper.spinSign (σ (e (p b).1) 0) * Paper.spinSign (σ (e (p b).2) 0)
        ∂spinLaw S (imageSchedule D clock J) := by
    rw [scal, integral_spinLaw, integral_spinLaw]
    rfl
  have eqP : pairPhysical D G p = pairPhysical D J (fun i => (e (p i).1, e (p i).2)) := by
    unfold pairPhysical
    rw [phys, integral_spinLaw, integral_spinLaw]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [physicalRawPair, pairMeet, hm, G', Equiv.trans_apply]
  simp only [pairPayment, pairCumulant, eqP, eqS, S]

private theorem measurable_choiceLevel {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hl : ∀ i, Measurable (fun x => (T x).level i)) :
    Measurable (fun z : I × AddressChoice v => (choiceAddress D (T z.1) z.2).2) := by
  have hvertex : Measurable (fun z : I × Fin (v+1) => (T z.1).level z.2) :=
    measurable_from_prod_countable_left hl
  have hfree := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  let f : (I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ)) → Level :=
    Sum.elim (fun z => (T z.1).level z.2) (fun z => freeQuantile D z.2.2)
  have hf : Measurable f := measurable_fun_sum hvertex (hfree.comp measurable_snd.snd)
  convert hf.comp (MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)).measurable using 1
  funext z
  rcases z with ⟨x, a | a⟩ <;> rfl

private theorem measurable_rankLaw {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hl : ∀ i, Measurable (fun x => (T x).level i))
    (hp : ∀ i, Measurable (fun x => (T x).level ((T x).parent i)))
    (hd : ∀ i, Measurable (fun x => outgoingCount (T x) i)) :
    Measurable (fun x => addressRankMeasure D (T x)) := by
  classical
  let τ := freeRanks D.s
  let _ : IsFiniteMeasure τ := Marked.freeRanks_finite D
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hcut (i : Fin (v+1)) : MeasurableSet {z : I × ℝ |
      legalAddress (T z.1) (i, freeQuantile D z.2)} := by
    have hr := hq.comp (measurable_snd : Measurable (Prod.snd : I × ℝ → ℝ))
    have hi := (hl i).comp (measurable_fst : Measurable (Prod.fst : I × ℝ → I))
    have hpi := (hp i).comp (measurable_fst : Measurable (Prod.fst : I × ℝ → I))
    exact (measurableSet_eq_fun hr hi).union ((measurableSet_lt (measurable_subtype_coe.comp hpi) (measurable_subtype_coe.comp hr)).inter
      (measurableSet_lt (measurable_subtype_coe.comp hr) (measurable_subtype_coe.comp hi)))
  let fiber (i : Fin (v+1)) (x : I) : ℝ → ℝ≥0∞ :=
    {w | legalAddress (T x) (i, freeQuantile D w)}.indicator 1
  have hF (i : Fin (v+1)) : Measurable (Function.uncurry (fiber i)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator (hcut i)
  let K (i : Fin (v+1)) := (Kernel.const I τ).withDensity (fiber i)
  have hK (i : Fin (v+1)) (x : I) :
      K i x = τ.restrict {w | legalAddress (T x) (i, freeQuantile D w)} := by
    change ((Kernel.const I τ).withDensity (fiber i)) x = _
    rw [Kernel.withDensity_apply _ (hF i), Kernel.const_apply]
    apply withDensity_indicator_one
    exact measurable_prodMk_left (hcut i)
  let f (i : Fin (v+1)) (w : ℝ) : AddressChoice v := .inr (i,w)
  have hf (i : Fin (v+1)) : Measurable (f i) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  let J (i : Fin (v+1)) : Kernel I (AddressChoice v) := (K i).map (f i)
  have hJ (i : Fin (v+1)) (x : I) :
      J i x = (τ.restrict {w | legalAddress (T x) (i, freeQuantile D w)}).map (f i) := by
    change (K i |>.map (f i)) x = _
    rw [Kernel.map_apply _ (hf i), hK i x]
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [addressRankMeasure, Measure.finsetSum_apply, Measure.add_apply, Measure.smul_apply]
  apply Finset.measurable_sum
  intro i _
  have hc : Measurable (fun x => ENNReal.ofReal (((outgoingCount (T x) i : ℝ) - 1) *
      cdf D ((T x).level i))) :=
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hd i) |>.sub_const 1).mul
      ((Paper.parisiCDF_measurable D.profile.val).comp (measurable_subtype_coe.comp (hl i)))).ennreal_ofReal
  exact (hc.mul_const _).add (by simpa only [hJ, f, τ] using (J i).measurable_coe hs)

private structure MeasurableSourceFamily {I : Type} [MeasurableSpace I] {v k : ℕ}
    (F : I → RankedSourceTests v k) : Prop where
  oldPair : ∀ i j, Measurable (fun x => (F x).oldPair i j)
  oldFresh : ∀ i, Measurable (fun z : I × AddressChoice v => (F z.1).oldFresh i z.2)
  separate : Measurable (fun z : I × AddressChoice v × AddressChoice v =>
    (F z.1).separate z.2.1 z.2.2)
  same : Measurable (fun z : I × AddressChoice v => (F z.1).same z.2)
  branch : Measurable (fun z : I × AddressChoice v × ℝ => (F z.1).branch z.2.1 z.2.2)
  independent : Measurable (fun z : I × ℝ => (F z.1).independent z.2)

private theorem measurable_rankedEvaluation {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (hk : 0 < k) (T : I → MarkedSkeleton v k)
    (hl : ∀ i, Measurable (fun x => (T x).level i))
    (hp : ∀ i, Measurable (fun x => (T x).level ((T x).parent i)))
    (hd : ∀ i, Measurable (fun x => outgoingCount (T x) i))
    (F : I → RankedSourceTests v k) (hF : MeasurableSourceFamily F) :
    Measurable (fun x => rankedSourceEvaluation D (T x) (F x)) := by
  classical
  let κ : Kernel I (AddressChoice v) := ⟨_, measurable_rankLaw D T hl hp hd⟩
  let _ : IsFiniteKernel κ := by
    refine ⟨⟨k, ENNReal.natCast_lt_top _, fun x => ?_⟩⟩
    have htop := (Marked.finite_addressRankMeasure D (T x)).measure_univ_lt_top
    have hle := ENNReal.ofReal_le_ofReal (Marked.addressRankMeasure_real_univ_le D (T x) hk)
    change addressRankMeasure D (T x) univ ≤ (k : ℝ≥0∞)
    simpa only [measureReal_def, ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_natCast] using hle
  let _ := Marked.freeRanks_finite D
  let τ : Kernel I ℝ := Kernel.const I (freeRanks D.s)
  let κ' : Kernel (I × AddressChoice v) (AddressChoice v) := κ.comap (Prod.fst : I × AddressChoice v → I) measurable_fst
  let τ' : Kernel (I × AddressChoice v) ℝ := τ.comap (Prod.fst : I × AddressChoice v → I) measurable_fst
  have hflat {B : Type} [MeasurableSpace B] (f : I × AddressChoice v × B → ℝ)
      (hf : Measurable f) :
      Measurable (fun z : (I × AddressChoice v) × B => f (z.1.1, z.1.2, z.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hop : Measurable (fun x => ∑ i : Fin k, ∑ j : Fin k,
      if i = j then 0 else (F x).oldPair i j) := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases he : i = j
    · simp [he]
    · simpa only [ite_eq_right he] using hF.oldPair i j
  have hfr := Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun i _ =>
    (hF.oldFresh i).stronglyMeasurable.integral_kernel_prod_right' (κ := κ) |>.measurable
  have hsep := (hflat _ hF.separate).stronglyMeasurable.integral_kernel_prod_right' (κ := κ') |>.integral_kernel_prod_right' (κ := κ) |>.measurable
  have ht := measurable_choiceLevel D T hl
  have hsame := (((Paper.parisiCDF_measurable D.profile.val).comp
    (measurable_subtype_coe.comp ht)).mul hF.same).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ) |>.measurable
  let cut := {z : I × AddressChoice v × ℝ |
    (choiceAddress D (T z.1) z.2.1).2 < freeQuantile D z.2.2}
  have hquant := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hcut : MeasurableSet cut :=
    measurableSet_lt (ht.comp (measurable_fst.prodMk measurable_snd.fst))
      (hquant.comp measurable_snd.snd)
  have hbr := (hflat _ (hF.branch.indicator hcut)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := τ') |>.integral_kernel_prod_right' (κ := κ) |>.measurable
  have hbr_eq (x : I) (a : AddressChoice v) :
      (∫ b, cut.indicator (fun z : I × AddressChoice v × ℝ => (F z.1).branch z.2.1 z.2.2)
        (x,a,b) ∂freeRanks D.s) =
      ∫ b in {w | (choiceAddress D (T x) a).2 < freeQuantile D w},
        (F x).branch a b ∂freeRanks D.s := by
    let L := {w | (choiceAddress D (T x) a).2 < freeQuantile D w}
    have hL : MeasurableSet L := measurableSet_lt measurable_const hquant
    rw [← integral_indicator hL]
    rfl
  change Measurable (fun x => ∫ a, (∫ b, _ ∂freeRanks D.s) ∂addressRankMeasure D (T x)) at hbr
  simp only [hbr_eq] at hbr
  have hind := hF.independent.stronglyMeasurable.integral_kernel_prod_right' (κ := τ) |>.measurable
  exact ((((hop.sub (hfr.const_mul 2)).add hsep).add hsame).add hbr).add (hind.const_mul D.s)

private def Ancestor {v k : ℕ} (T : MarkedSkeleton v k) (x y : Fin (v+1)) : Prop :=
  ∃ n, ascend T y n = x

private theorem ascend_root {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ) :
    ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ih, T.rootParent]

private theorem ascend_from_parent {v k : ℕ} (T : MarkedSkeleton v k)
    (y : Fin (v+1)) (n : ℕ) : ascend T y (n+1) = ascend T (T.parent y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ih, ← ascend]

private theorem ascend_bound {v k : ℕ} (T : MarkedSkeleton v k) (y : Fin (v+1)) (n : ℕ) :
    (ascend T y n).val ≤ y.val - n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      rw [ascend]
      by_cases hz : ascend T y n = 0
      · simp [hz, T.rootParent]
      · have h := (T.parentEarlier _ hz).1
        change (T.parent (ascend T y n)).val < (ascend T y n).val at h
        omega

private theorem ancestor_iff {v k : ℕ} (T : MarkedSkeleton v k) (x y : Fin (v+1)) :
    Ancestor T x y ↔ onAncestry T x y := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases h : n ≤ v
    · exact ⟨n, h, hn⟩
    · have zeroAt : ∀ m, v ≤ m → ascend T y m = 0 := by
        intro m hm
        apply Fin.ext
        have hbound := ascend_bound T y m
        have hy := y.isLt
        change (ascend T y m).val = 0
        omega
      exact ⟨v, le_rfl, (zeroAt v le_rfl).trans ((zeroAt n (by omega)).symm.trans hn)⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

private theorem ancestor_split {v k : ℕ} {T : MarkedSkeleton v k} {x y : Fin (v+1)} :
    Ancestor T x y ↔ x = y ∨ Ancestor T x (T.parent y) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n => exact Or.inr ⟨n, (ascend_from_parent T y n).symm.trans hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n+1, (ascend_from_parent T y n).trans hn⟩

private theorem ancestor_trans {v k : ℕ} {T : MarkedSkeleton v k} {x y z : Fin (v+1)}
    (hxy : Ancestor T x y) (hyz : Ancestor T y z) : Ancestor T x z := by
  obtain ⟨n, hn⟩ := hxy
  obtain ⟨m, hm⟩ := hyz
  refine ⟨m+n, ?_⟩
  have add (j : ℕ) : ascend T z (m+j) = ascend T (ascend T z m) j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T.parent ih
  rw [add, hm, hn]

private theorem ancestor_level_le {v k : ℕ} {T : MarkedSkeleton v k} {x y : Fin (v+1)}
    (h : Ancestor T x y) : T.level x ≤ T.level y := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [ascend]
      by_cases hz : ascend T y n = 0
      · simpa [hz, T.rootParent] using ih
      · exact (T.parentEarlier _ hz).2.le.trans ih

private theorem ancestor_level_lt {v k : ℕ} {T : MarkedSkeleton v k} {x y : Fin (v+1)}
    (h : Ancestor T x y) (hne : x ≠ y) : T.level x < T.level y := by
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := h
    exact hne ((ascend_root T n).symm.trans hn).symm
  exact (ancestor_level_le ((ancestor_split.mp h).resolve_left hne)).trans_lt
    (T.parentEarlier y hy).2

private theorem level_eq_zero {v k : ℕ} (T : MarkedSkeleton v k) {i : Fin (v+1)}
    (h : T.level i = 0) : i = 0 := by
  by_contra hi
  have hp := (T.parentEarlier i hi).2
  rw [h] at hp
  exact (not_lt_of_ge (show (0 : Level) ≤ T.level (T.parent i) from (T.level _).2.1)) hp

private theorem legal_vertex {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    legalAddress T (i, T.level i) := Or.inl rfl

private theorem legal_le {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) : a.2 ≤ T.level a.1 :=
  ha.elim le_of_eq (fun h => h.2.le)

private theorem legal_parent_lt {v k : ℕ} {T : MarkedSkeleton v k} {a : TreeAddress v}
    (ha : legalAddress T a) (hn : a.1 ≠ 0) : T.level (T.parent a.1) < a.2 :=
  ha.elim (fun e => e ▸ (T.parentEarlier _ hn).2) And.left

private theorem strict_ancestor_lt_address {v k : ℕ} {T : MarkedSkeleton v k}
    {x : Fin (v+1)} {a : TreeAddress v}
    (ha : legalAddress T a) (h : Ancestor T x a.1) (hne : x ≠ a.1) :
    T.level x < a.2 := by
  have hn : a.1 ≠ 0 := by
    intro hz
    obtain ⟨n, hn⟩ := h
    rw [hz, ascend_root] at hn
    exact hne (hn.symm.trans hz.symm)
  exact (ancestor_level_le ((ancestor_split.mp h).resolve_left hne)).trans_lt
    (legal_parent_lt ha hn)

private def AddressAncestor {v k : ℕ} (T : MarkedSkeleton v k) (a b : TreeAddress v) : Prop :=
  Ancestor T a.1 b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2)

private theorem root_onAncestry {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T 0 i := by
  refine ⟨v, le_rfl, Fin.ext ?_⟩
  have hbound := ascend_bound T i v
  have hi := i.isLt
  change (ascend T i v).val = 0
  omega

private theorem addressAncestor_iff {v k : ℕ} {T : MarkedSkeleton v k}
    {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b) :
    AddressAncestor T a b ↔ addressMeet T a b = a.2 := by
  unfold AddressAncestor addressMeet
  by_cases h : a.1 = b.1
  · simp [h, Ancestor, show ∃ n, ascend T b.1 n = b.1 from ⟨0, rfl⟩]
  rw [ite_eq_right h]
  by_cases hab : onAncestry T a.1 b.1
  · simp [hab, h, (ancestor_iff _ _ _).mpr hab]
  rw [ite_eq_right hab]
  have notAncestor := mt (ancestor_iff T a.1 b.1).mp hab
  simp only [notAncestor, false_and, false_iff]
  by_cases hba : onAncestry T b.1 a.1
  · rw [ite_eq_left hba]
    exact ne_of_lt ((legal_le hb).trans_lt
      (strict_ancestor_lt_address ha ((ancestor_iff _ _ _).mpr hba) (Ne.symm h)))
  rw [ite_eq_right hba]
  let S : Set ℝ := {r | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)}
  have hS : ∀ r ∈ S, r ≤ (T.level (T.parent a.1) : ℝ) := by
    rintro r ⟨i, hi, hib, rfl⟩
    have hi' : i ≠ a.1 := by
      rintro rfl
      exact hab hib
    exact ancestor_level_le ((ancestor_split.mp ((ancestor_iff _ _ _).mpr hi)).resolve_left hi')
  have hne : S.Nonempty :=
    ⟨_, 0, root_onAncestry T _, root_onAncestry T _, rfl⟩
  have hsup := csSup_le hne hS
  have hzero : 0 ≤ sSup S := by
    obtain ⟨r, hr⟩ := hne
    have hr0 : 0 ≤ r := by
      obtain ⟨i, _, _, rfl⟩ := hr
      exact (T.level i).2.1
    exact hr0.trans (le_csSup ⟨_, hS⟩ hr)
  have hrange : sSup S ∈ Icc (0 : ℝ) 1 :=
    ⟨hzero, hsup.trans (T.level _).2.2⟩
  have hnr : a.1 ≠ 0 := fun h0 => hab (h0 ▸ root_onAncestry T b.1)
  change projIcc 0 1 _ (sSup S) ≠ a.2
  rw [projIcc_of_mem _ hrange]
  exact ne_of_lt (show sSup S < (a.2 : ℝ) from hsup.trans_lt (legal_parent_lt ha hnr))

private theorem address_at_level {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (s r : Level) (hs : legalAddress T (i,s)) (hr : r ≤ s) :
    ∃ b, legalAddress T b ∧ AddressAncestor T b (i,s) ∧ b.2 = r := by
  by_cases h : r ≤ T.level (T.parent i)
  · by_cases hi : i = 0
    · subst i
      have h0 : r = 0 := le_antisymm (by simpa [T.rootParent, T.rootLevel] using h) r.2.1
      subst r
      exact ⟨(0,0), Or.inl T.rootLevel.symm, ⟨⟨0,rfl⟩, fun _ => s.2.1⟩, rfl⟩
    · obtain ⟨b, hb, hbi, ht⟩ :=
        address_at_level T (T.parent i) (T.level (T.parent i)) r (legal_vertex T _) h
      refine ⟨b, hb, ⟨ancestor_trans hbi.1 ⟨1,rfl⟩, ?_⟩, ht⟩
      intro e
      have hl := ancestor_level_le hbi.1
      change b.1 = i at e
      rw [e] at hl
      exact ((T.parentEarlier i hi).2.not_ge hl).elim
  · have htop : r ≤ T.level i := hr.trans (legal_le hs)
    refine ⟨(i,r), ?_, ⟨⟨0,rfl⟩, fun _ => hr⟩, rfl⟩
    exact htop.eq_or_lt.elim Or.inl (fun hlt => Or.inr ⟨lt_of_not_ge h, hlt⟩)
termination_by i.val
decreasing_by exact (T.parentEarlier i hi).1

private theorem located_time {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (h : Located U a i) : U.after.skeleton.level i = a.2 := by
  have ht := U.keep.same_time _ ha
  rw [show U.keep.point a = _ from h] at ht
  exact ht

private theorem located_ancestor {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a b : TreeAddress H.vertices} {i j : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hi : Located U a i) (hj : Located U b j) :
    Ancestor U.after.skeleton i j ↔ AddressAncestor H.skeleton a b := by
  have h := (addressAncestor_iff (T := U.after.skeleton) (U.keep.legality _ ha)
    (U.keep.legality _ hb)).trans (by rw [U.keep.ancestry a b ha hb, U.keep.same_time a ha])
  rw [← addressAncestor_iff ha hb] at h
  change U.keep.point a = _ at hi
  change U.keep.point b = _ at hj
  rw [hi, hj] at h
  exact (show Ancestor U.after.skeleton i j ↔
      AddressAncestor U.after.skeleton (i, U.after.skeleton.level i) (j, U.after.skeleton.level j) from
    ⟨fun h' => ⟨h', fun e => le_of_eq (congrArg U.after.skeleton.level e)⟩, And.left⟩).trans h

private theorem parent_located {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (U.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hi : Located U a i) :
    ∃ b, legalAddress H.skeleton b ∧ Located U b (U.after.skeleton.parent i) := by
  let T := U.after.skeleton
  have htime : T.level (T.parent i) ≤ a.2 :=
    (ancestor_level_le (T := T) (x := T.parent i) (y := i) ⟨1,rfl⟩).trans_eq (located_time ha hi)
  obtain ⟨b, hb, hba, ht⟩ := address_at_level H.skeleton a.1 a.2 _ ha htime
  have e : (a.1,a.2) = a := Prod.eta _
  rw [e] at hba
  refine ⟨b, hb, ?_⟩
  have hlegal := U.keep.legality b hb
  have hbt : (U.keep.point b).2 = T.level (T.parent i) := (U.keep.same_time b hb).trans ht
  have hord := (addressAncestor_iff hlegal (U.keep.legality a ha)).mpr
    (by rw [U.keep.ancestry b a hb ha, U.keep.same_time b hb, ← addressAncestor_iff hb ha]
        exact hba)
  change U.keep.point a = _ at hi
  rw [hi] at hord
  have howner : (U.keep.point b).1 = T.parent i := by
    by_cases h0 : i = 0
    · obtain ⟨n, hn⟩ := hord.1
      rw [h0, ascend_root] at hn
      exact hn.symm.trans (by rw [h0, T.rootParent])
    · have hni : (U.keep.point b).1 ≠ i := by
        intro e'
        have hno : (U.keep.point b).1 ≠ 0 := e' ▸ h0
        have hlt := legal_parent_lt hlegal hno
        rw [hbt, e'] at hlt
        exact lt_irrefl _ hlt
      have hap := (ancestor_split.mp hord.1).resolve_left hni
      by_contra hne
      have hlt := ancestor_level_lt hap hne
      have hle := legal_le hlegal
      rw [hbt] at hle
      exact hlt.not_ge hle
  exact Prod.ext howner hbt

private theorem native_common {n : ℕ} (U : FiniteTerminalGenealogy n) (a b : SpinAddress U) :
    fieldNodeDepth U (commonFieldPath U a b) = some (observationCommonLevel U a b) ∧
      ∀ p : List FieldStep, p <+: commonFieldPath U a b ↔
        p <+: terminalNode U a ∧ p <+: terminalNode U b := by
  induction U with
  | leaf => simp [commonFieldPath, terminalNode, fieldNodeDepth, observationCommonLevel]
  | advance U ih =>
    obtain ⟨hd, hp⟩ := ih a b
    refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
    rintro (_ | ⟨x, p⟩)
    · simp
    · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
  | fork U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨hd, hp⟩ := ihU a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · refine ⟨rfl, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · cases x <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons]
    · obtain ⟨hd, hp⟩ := ihV a b
      refine ⟨by simpa [commonFieldPath, fieldNodeDepth, observationCommonLevel] using hd, ?_⟩
      rintro (_ | ⟨x, p⟩)
      · simp
      · simp [commonFieldPath, terminalNode, List.cons_prefix_cons, hp, and_assoc, and_left_comm]

private theorem ascentFromParent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascend T (T.parent i) n = ascend T i (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih]

private theorem contractionIndexStep {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree (p ++ [s]) = some b)
    (hne : (C.point (p ++ [s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧ T.parent (C.point (p ++ [s])).1 = (C.point p).1 := by
  have h := C.edge p s a b hp hq
  split_ifs at h
  · exact (hne (congrArg Prod.fst h)).elim
  · rcases h.2 with same | ⟨htop, _, hparent⟩
    · exact (hne same.symm).elim
    · exact ⟨htop, hparent⟩

private theorem contractionAncestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (suffix : List FieldStep) {d : ℕ}
    (hvalid : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have climb : ∃ h, ascend T (C.point (p ++ suffix)).1 h = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp only [List.append_nil, ascend]⟩
    | append_singleton suffix s ih =>
      rw [← List.append_assoc] at hvalid ⊢
      obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ suffix) [s] hvalid
      obtain ⟨h, hh⟩ := ih ha
      by_cases heq : (C.point ((p ++ suffix) ++ [s])).1 = (C.point (p ++ suffix)).1
      · exact ⟨h, heq.symm ▸ hh⟩
      · have hpar := (contractionIndexStep C (p ++ suffix) s ha hvalid heq).2
        exact ⟨h+1, (ascentFromParent T _ h).symm.trans (hpar.symm ▸ hh)⟩
  obtain ⟨h, hh⟩ := climb
  by_cases hv : h ≤ v
  · exact ⟨h, hv, hh⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (MarkedSkeleton.ascend_eq_root T _ _ hi).trans
    ((MarkedSkeleton.ascend_eq_root T _ _ (hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge hv)))).symm.trans hh)⟩

private theorem contractionParentPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) :
    ∃ q j, q <+: p ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = (T.parent (C.point p).1, T.level (T.parent (C.point p).1)) := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    have depthAtRoot {n : ℕ} (tree : FiniteTerminalGenealogy n) :
        fieldNodeDepth tree [] = some n := by cases tree <;> rfl
    exact ⟨[], G.depth, List.nil_prefix, depthAtRoot G.tree, by rw [C.root, T.rootParent, T.rootLevel]⟩
  | append_singleton p s ih =>
    obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree p [s] hp
    by_cases heq : (C.point (p ++ [s])).1 = (C.point p).1
    · obtain ⟨q, j, hpre, hq, hpoint⟩ := ih ha
      exact ⟨q, j, hpre.trans (List.prefix_append _ _), hq, by rw [heq]; exact hpoint⟩
    · obtain ⟨htop, hpar⟩ := contractionIndexStep C p s ha hp heq
      exact ⟨p, a, List.prefix_append _ _, ha, by rw [hpar]; exact Prod.ext rfl htop⟩

private theorem contractedVertexPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin k) (a : Fin (v+1)) (ha : onAncestry T a (T.terminal i)) :
    ∃ p j, p <+: terminalNode G.tree (G.labels i) ∧ fieldNodeDepth G.tree p = some j ∧
      C.point p = (a, T.level a) := by
  obtain ⟨h, hv, rh⟩ := ha
  rw [← rh]
  clear rh a hv
  induction h with
  | zero =>
    refine ⟨_, 0, List.prefix_refl _, Marked.fieldNodeDepth_terminalNode _ _, ?_⟩
    rw [C.terminals, ascend, T.ends]
  | succ h ih =>
    obtain ⟨p, j, hpre, hp, hpoint⟩ := ih
    obtain ⟨q, d, hqpre, hq, hqpoint⟩ := contractionParentPrefix C p hp
    exact ⟨q, d, hqpre.trans hpre, hq, by simpa only [hpoint, ascend] using hqpoint⟩

private theorem testedVertex_spec {k : ℕ} (H : HistoryTree k) (a b : Fin k) :
    let c := H.testedVertex (a,b)
    let T := H.skeleton
    onAncestry T c (T.terminal a) ∧ onAncestry T c (T.terminal b) ∧
    T.level c = pairMeet H.original (a,b) ∧
    ∀ u, onAncestry T u (T.terminal a) → onAncestry T u (T.terminal b) →
      T.level u ≤ T.level c := by
  let G := H.original
  let T := H.skeleton
  let C := H.contraction
  let p := commonFieldPath G.tree (G.labels a) (G.labels b)
  let d := observationCommonLevel G.tree (G.labels a) (G.labels b)
  have hnative := native_common G.tree (G.labels a) (G.labels b)
  have hp : fieldNodeDepth G.tree p = some d := hnative.1
  have hprefix (i : Fin k) (h : p <+: terminalNode G.tree (G.labels i)) :
      onAncestry T (C.point p).1 (T.terminal i) := by
    obtain ⟨s, hs⟩ := h
    have hvalid : fieldNodeDepth G.tree (p ++ s) = some 0 :=
      hs ▸ Marked.fieldNodeDepth_terminalNode G.tree (G.labels i)
    have ha := contractionAncestry C p s hvalid
    rwa [hs, C.terminals] at ha
  have ha := hprefix a ((hnative.2 _).1 (List.prefix_refl _)).1
  have hb := hprefix b ((hnative.2 _).1 (List.prefix_refl _)).2
  have hmax (u : Fin (H.vertices+1)) (ua : onAncestry T u (T.terminal a))
      (ub : onAncestry T u (T.terminal b)) : T.level u ≤ G.level d := by
    obtain ⟨pa, da, hpa, hda, hca⟩ := contractedVertexPrefix C a u ua
    obtain ⟨pb, db, hpb, hdb, hcb⟩ := contractedVertexPrefix C b u ub
    obtain ⟨r, sa, sb, dr, ea, eb, hr, er, _⟩ := C.zeroOnly pa pb da db hda hdb
      (hca.trans hcb.symm)
    have pre : r <+: p := (hnative.2 r).2 ⟨(show r <+: pa from ⟨sa, ea.symm⟩).trans hpa,
      (show r <+: pb from ⟨sb, eb.symm⟩).trans hpb⟩
    obtain ⟨suffix, eh⟩ := pre
    obtain ⟨j, hj, hjd⟩ := Marked.fieldNodeDepth_prefix G.tree r suffix (eh ▸ hp)
    have ej := Option.some.inj (hj.symm.trans hr)
    have hl : G.level dr = T.level u :=
      er.trans ((C.location pa da hda).2.symm.trans (congrArg Prod.snd hca))
    rw [← hl]
    exact G.schedule.1 (ej ▸ hjd)
  have hlevel : T.level (C.point p).1 = G.level d := by
    apply le_antisymm (hmax _ ha hb)
    rw [← (C.location p d hp).2]
    exact legal_le (C.location p d hp).1
  exact ⟨ha, hb, hlevel, fun u hu hv => (hmax u hu hv).trans_eq hlevel.symm⟩

private theorem ascend_add_steps {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (m n : ℕ) :
    ascend T i (m+n) = ascend T (ascend T i m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

private theorem ancestry_comparable {v k : ℕ} {T : MarkedSkeleton v k}
    {a b c : Fin (v+1)} (ha : Ancestor T a c) (hb : Ancestor T b c) :
    Ancestor T a b ∨ Ancestor T b a := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rcases le_total j i with hj | hi
  · exact Or.inl ⟨i-j, by rw [← ascend_add_steps, Nat.add_sub_of_le hj]⟩
  · exact Or.inr ⟨j-i, by rw [← ascend_add_steps, Nat.add_sub_of_le hi]⟩

private structure VertexMatch {v k w l : ℕ} (T : MarkedSkeleton v k)
    (U : MarkedSkeleton w l) (e : Level ≃o Level) where
  vertex : Fin (v+1) ≃ Fin (w+1)
  level : ∀ i, U.level (vertex i) = e (T.level i)
  ancestry : ∀ i j, Ancestor U (vertex i) (vertex j) ↔ Ancestor T i j

namespace VertexMatch
variable {v k w l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    {e : Level ≃o Level} (C : VertexMatch T U e)

private theorem root : C.vertex 0 = 0 :=
  level_eq_zero U ((C.level 0).trans ((congrArg e T.rootLevel).trans (e.map_bot : e 0 = 0)))

private theorem parent (j : Fin (v+1)) : C.vertex (T.parent j) = U.parent (C.vertex j) := by
  by_cases hj : j = 0
  · rw [hj, T.rootParent, C.root, U.rootParent]
  let i := C.vertex.symm (U.parent (C.vertex j))
  have hi : C.vertex i = U.parent (C.vertex j) := C.vertex.apply_symm_apply _
  have np : C.vertex j ≠ 0 := fun h => hj (C.vertex.injective (h.trans C.root.symm))
  have down₁ : C.vertex (T.parent j) ≠ C.vertex j :=
    fun h => (T.parentEarlier j hj).1.ne (C.vertex.injective h)
  have down₂ : i ≠ j := fun h => (U.parentEarlier _ np).1.ne (hi.symm.trans (congrArg C.vertex h))
  have ha : Ancestor U (C.vertex (T.parent j)) (U.parent (C.vertex j)) :=
    (ancestor_split.mp ((C.ancestry _ _).2 ⟨1,rfl⟩)).resolve_left down₁
  have hb : Ancestor T i (T.parent j) :=
    (ancestor_split.mp ((C.ancestry i j).mp (hi.symm ▸ (show Ancestor U (U.parent (C.vertex j)) (C.vertex j) from ⟨1,rfl⟩)))).resolve_left down₂
  rw [← hi] at ha
  exact hi ▸ congrArg C.vertex (by
    by_contra h
    exact (ancestor_level_lt ((C.ancestry _ _).mp ha) h).not_ge (ancestor_level_le hb))

private def address (a : TreeAddress v) : TreeAddress w := (C.vertex a.1, e a.2)

private theorem legal (a : TreeAddress v) : legalAddress U (C.address a) ↔ legalAddress T a := by
  simp only [legalAddress, address, ← C.parent, C.level, e.injective.eq_iff, mem_Ioo, e.lt_iff_lt]

private theorem addressAnc (a b : TreeAddress v) :
    AddressAncestor U (C.address a) (C.address b) ↔ AddressAncestor T a b := by
  simp only [AddressAncestor, address, C.ancestry, e.le_iff_le, C.vertex.injective.eq_iff]

end VertexMatch

private def markShape {v : ℕ} (m : HistoryMark v) : ℕ × Bool × Fin (v+1) :=
  (m.name, m.rank.isSome, m.vertex)

private def moveMarkShape {v w : ℕ} (f : Fin (v+1) → Fin (w+1))
    (m : ℕ × Bool × Fin (v+1)) : ℕ × Bool × Fin (w+1) := (m.1,m.2.1,f m.2.2)

private structure HistoryMatch {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) (e : Level ≃o Level) where
  tree : VertexMatch H.skeleton J.skeleton e
  spin : Fin k ≃ Fin l
  terminal : ∀ i, J.skeleton.terminal (spin i) = tree.vertex (H.skeleton.terminal i)
  nextMark : J.nextMark = H.nextMark
  marks : J.marks.map markShape = (H.marks.map markShape).map (moveMarkShape tree.vertex)

namespace HistoryMatch
variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} {e : Level ≃o Level}
    (C : HistoryMatch H J e)

private theorem tested (a b : Fin k) :
    J.testedVertex (C.spin a,C.spin b) = C.tree.vertex (H.testedVertex (a,b)) := by
  obtain ⟨ha,hb,_,hm⟩ := testedVertex_spec H a b
  obtain ⟨ja,jb,_,jm⟩ := testedVertex_spec J (C.spin a) (C.spin b)
  simp only [C.terminal] at ja jb
  let ch := H.testedVertex (a,b)
  let cj := J.testedVertex (C.spin a,C.spin b)
  change cj = C.tree.vertex ch
  change onAncestry J.skeleton cj (C.tree.vertex (H.skeleton.terminal a)) at ja
  change onAncestry J.skeleton cj (C.tree.vertex (H.skeleton.terminal b)) at jb
  have ma : Ancestor J.skeleton (C.tree.vertex ch) (C.tree.vertex (H.skeleton.terminal a)) :=
    (C.tree.ancestry _ _).2 ((ancestor_iff _ _ _).2 ha)
  have mb : Ancestor J.skeleton (C.tree.vertex ch) (C.tree.vertex (H.skeleton.terminal b)) :=
    (C.tree.ancestry _ _).2 ((ancestor_iff _ _ _).2 hb)
  have lev₁ : J.skeleton.level (C.tree.vertex ch) ≤ J.skeleton.level cj :=
    jm _ (by rw [C.terminal]; exact (ancestor_iff _ _ _).1 ma)
         (by rw [C.terminal]; exact (ancestor_iff _ _ _).1 mb)
  obtain ⟨c, hc⟩ := C.tree.vertex.surjective cj
  rw [← hc] at ja jb
  have lc := hm c ((ancestor_iff _ _ _).1 ((C.tree.ancestry _ _).1 ((ancestor_iff _ _ _).2 ja)))
    ((ancestor_iff _ _ _).1 ((C.tree.ancestry _ _).1 ((ancestor_iff _ _ _).2 jb)))
  have lev₂ : J.skeleton.level cj ≤ J.skeleton.level (C.tree.vertex ch) := by
    rw [← hc, C.tree.level, C.tree.level]
    exact e.monotone lc
  by_contra he
  rcases ancestry_comparable ((ancestor_iff _ _ _).2 (hc ▸ ja)) ma with h | h
  · exact (ancestor_level_lt h he).not_ge lev₁
  · exact (ancestor_level_lt h (Ne.symm he)).not_ge lev₂

private theorem meet (a b : Fin k) :
    pairMeet J.original (C.spin a,C.spin b) = e (pairMeet H.original (a,b)) := by
  rw [← (testedVertex_spec H a b).2.2.1,
    ← (testedVertex_spec J (C.spin a) (C.spin b)).2.2.1, C.tested, C.tree.level]

private def leafRankEquiv : AddressChoice H.vertices ≃ AddressChoice J.vertices :=
  Equiv.sumCongr C.tree.vertex (Equiv.prodCongr C.tree.vertex (Equiv.refl ℝ))

end HistoryMatch

private structure VertexPairing {v k w l : ℕ} (T : MarkedSkeleton v k)
    (S : MarkedSkeleton w l) (e : Level ≃o Level)
    (R : Fin (v+1) → Fin (w+1) → Prop) : Prop where
  left : ∀ {i j j'}, R i j → R i j' → j = j'
  right : ∀ {i i' j}, R i j → R i' j → i = i'
  level : ∀ {i j}, R i j → S.level j = e (T.level i)
  ancestry : ∀ {i i' j j'}, R i j → R i' j' → (Ancestor S j j' ↔ Ancestor T i i')

namespace VertexPairing
variable {v k w l : ℕ} {T : MarkedSkeleton v k} {S : MarkedSkeleton w l}
  {e : Level ≃o Level} {R : Fin (v+1) → Fin (w+1) → Prop}

private def finish (C : VertexPairing T S e R)
    (hl : ∀ i, ∃ j, R i j) (hr : ∀ j, ∃ i, R i j) : VertexMatch T S e := by
  classical
  let f (i : Fin (v+1)) := (hl i).choose
  have hf (i : Fin (v+1)) : R i (f i) := (hl i).choose_spec
  let eqv := Equiv.ofBijective f ⟨fun i i' h => C.right (hf i) (h ▸ hf i'), fun j => by
    obtain ⟨i, hi⟩ := hr j
    exact ⟨i, C.left (hf i) hi⟩⟩
  exact ⟨eqv, fun i => C.level (hf i), fun i j => C.ancestry (hf i) (hf j)⟩

private theorem finish_pair (C : VertexPairing T S e R) (hl hr) {i j} (h : R i j) :
    (C.finish hl hr).vertex i = j :=
  C.left (hl i).choose_spec h

private theorem extend {i j} (C : VertexPairing T S e R)
    (hl : S.level j = e (T.level i)) (hp : R (T.parent i) (S.parent j))
    (ha : ∀ {a b}, R a b → ¬Ancestor T i a ∧ ¬Ancestor S j b) :
    VertexPairing T S e (fun a b => R a b ∨ a = i ∧ b = j) := by
  have hn {a b} (h : R a b) : i ≠ a ∧ j ≠ b :=
    ⟨fun eq => (ha h).1 ⟨0,eq.symm⟩, fun eq => (ha h).2 ⟨0,eq.symm⟩⟩
  constructor
  · rintro a b c (hab | ⟨rfl,rfl⟩) (hac | ⟨he,rfl⟩)
    · exact C.left hab hac
    · exact ((hn hab).1 he.symm).elim
    · exact ((hn hac).1 rfl).elim
    · rfl
  · rintro a b c (hac | ⟨rfl,rfl⟩) (hbc | ⟨rfl,he⟩)
    · exact C.right hac hbc
    · exact ((hn hac).2 he.symm).elim
    · exact ((hn hbc).2 rfl).elim
    · rfl
  · rintro a b (h | ⟨rfl,rfl⟩)
    · exact C.level h
    · exact hl
  · rintro a a' b b' (h | ⟨rfl,rfl⟩) (h' | ⟨rfl,rfl⟩)
    · exact C.ancestry h h'
    · rw [ancestor_split, ancestor_split (T := T), or_iff_right (hn h).1.symm,
        or_iff_right (hn h).2.symm]
      exact C.ancestry h hp
    · exact ⟨fun H => ((ha h').2 H).elim, fun H => ((ha h').1 H).elim⟩
    · exact ⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨0,rfl⟩⟩

private theorem add {i j} (C : VertexPairing T S e R)
    (h : R i j ∨ (S.level j = e (T.level i) ∧ R (T.parent i) (S.parent j) ∧
      ∀ {a b}, R a b → ¬Ancestor T i a ∧ ¬Ancestor S j b)) :
    VertexPairing T S e (fun a b => R a b ∨ a = i ∧ b = j) := by
  rcases h with h | ⟨hl,hp,hn⟩
  · have eq : (fun a b => R a b ∨ a = i ∧ b = j) = R := by
      funext a b
      exact propext ⟨fun H => H.elim id (fun ⟨ha,hb⟩ => ha.symm ▸ hb.symm ▸ h), Or.inl⟩
    exact eq.symm ▸ C
  · exact C.extend hl hp hn

end VertexPairing

private def LocatedPair {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J)
    (i : Fin (U.after.vertices+1)) (j : Fin (V.after.vertices+1)) : Prop :=
  ∃ a, legalAddress H.skeleton a ∧ Located U a i ∧ Located V (C.tree.address a) j

private theorem locatedPair_base {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J) :
    VertexPairing U.after.skeleton V.after.skeleton e (LocatedPair C U V) := by
  have he {n : ℕ} {F : HistoryTree n} {B : AddressedAppend F}
      {a b : TreeAddress F.vertices} {i j : Fin (B.after.vertices+1)}
      (ha : legalAddress F.skeleton a) (hb : legalAddress F.skeleton b)
      (hi : Located B a i) (hj : Located B b j) : i = j ↔ a = b := by
    constructor
    · rintro rfl
      exact B.keep.point_injective _ _ ha hb (hi.trans hj.symm)
    · rintro rfl
      exact congrArg Prod.fst (hi.symm.trans hj)
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j j' ⟨a,ha,hi,hj⟩ ⟨b,hb,hi',hj'⟩
    exact (he ((C.tree.legal a).2 ha) ((C.tree.legal b).2 hb) hj hj').2
      (congrArg C.tree.address ((he ha hb hi hi').1 rfl))
  · rintro i i' j ⟨a,ha,hi,hj⟩ ⟨b,hb,hi',hj'⟩
    have hp := (he ((C.tree.legal a).2 ha) ((C.tree.legal b).2 hb) hj hj').1 rfl
    exact (he ha hb hi hi').2
      (Prod.ext (C.tree.vertex.injective (congrArg Prod.fst hp)) (e.injective (congrArg Prod.snd hp)))
  · rintro i j ⟨a,ha,hi,hj⟩
    exact (located_time ((C.tree.legal a).2 ha) hj).trans (congrArg e (located_time ha hi).symm)
  · rintro i i' j j' ⟨a,ha,hi,hj⟩ ⟨b,hb,hi',hj'⟩
    exact (located_ancestor ((C.tree.legal a).2 ha) ((C.tree.legal b).2 hb) hj hj').trans
      ((C.tree.addressAnc a b).trans (located_ancestor ha hb hi hi').symm)

private theorem locatedPair_vertex {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J)
    (i : Fin (H.vertices+1)) : LocatedPair C U V (U.keep.vertex i) (V.keep.vertex (C.tree.vertex i)) := by
  refine ⟨(i,H.skeleton.level i), legal_vertex _ _, U.keep.keep_vertex i, ?_⟩
  rw [VertexMatch.address, ← C.tree.level]
  exact V.keep.keep_vertex _

private theorem outside_not_ancestor {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {i j} (hx : OutsideOld U i) {a : TreeAddress H.vertices}
    (ha : legalAddress H.skeleton a) (hj : Located U a j) :
    ¬Ancestor U.after.skeleton i j := by
  rintro ⟨n,hn⟩
  have hprev (n : ℕ) : ∃ b, legalAddress H.skeleton b ∧ Located U b (ascend U.after.skeleton j n) := by
    induction n with
    | zero => exact ⟨a,ha,hj⟩
    | succ n ih =>
      obtain ⟨b,hb,hu⟩ := ih
      exact parent_located hb hu
  obtain ⟨b,hb,hu⟩ := hprev n
  exact hx b hb (hn ▸ hu)

private theorem pair_add_stem {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J)
    {i j} (hl : V.after.skeleton.level j = e (U.after.skeleton.level i))
    (hp : LocatedPair C U V (U.after.skeleton.parent i) (V.after.skeleton.parent j))
    (ho : OutsideOld U i) (ho' : OutsideOld V j) :
    VertexPairing U.after.skeleton V.after.skeleton e
      (fun a b => LocatedPair C U V a b ∨ a = i ∧ b = j) :=
  (locatedPair_base C U V).extend hl hp (fun ⟨a,ha,hu,hv⟩ =>
    ⟨outside_not_ancestor ho ha hu, outside_not_ancestor ho' ((C.tree.legal a).2 ha) hv⟩)

private theorem pair_add_exit {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} {U : AddressedAppend H} {V : AddressedAppend J}
    {R : Fin (U.after.vertices+1) → Fin (V.after.vertices+1) → Prop}
    (C : VertexPairing U.after.skeleton V.after.skeleton e R)
    {i j a b} (hp : R i j) (hU : FreshExit U i a) (hV : FreshExit V j b)
    (hnew : ∀ {x y}, R x y → U.after.skeleton.level i ≠ 1 →
      OutsideOld U (U.after.skeleton.terminal a) →
      OutsideOld V (V.after.skeleton.terminal b) →
      U.after.skeleton.terminal a ≠ x ∧ V.after.skeleton.terminal b ≠ y) :
    VertexPairing U.after.skeleton V.after.skeleton e
      (fun x y => R x y ∨ x = U.after.skeleton.terminal a ∧ y = V.after.skeleton.terminal b) := by
  let T := U.after.skeleton
  let S := V.after.skeleton
  have eOne : e 1 = 1 := e.map_top
  have he : S.level j = 1 ↔ T.level i = 1 := by
    change V.after.skeleton.level j = 1 ↔ U.after.skeleton.level i = 1
    rw [C.level hp]
    exact ⟨fun h => e.injective (h.trans eOne.symm), fun h => (congrArg e h).trans eOne⟩
  by_cases hu : T.level i = 1
  · have hv := he.2 hu
    have h₁ : T.terminal a = i := by simpa only [T, hu, ite_true] using hU.2
    have h₂ : S.terminal b = j := by simpa only [S, hv, ite_true] using hV.2
    exact C.add (Or.inl (h₁.symm ▸ h₂.symm ▸ hp))
  · have hv := mt he.1 hu
    dsimp only [T] at hu
    dsimp only [S] at hv
    obtain ⟨_, hup, huo⟩ : T.terminal a ≠ 0 ∧ T.parent (T.terminal a) = i ∧ OutsideOld U (T.terminal a) := by
      simpa only [ite_eq_right hu] using hU.2
    obtain ⟨_, hvp, hvo⟩ : S.terminal b ≠ 0 ∧ S.parent (S.terminal b) = j ∧ OutsideOld V (S.terminal b) := by
      simpa only [ite_eq_right hv] using hV.2
    refine C.extend ((S.ends b).trans (eOne.symm.trans (congrArg e (T.ends a).symm)))
      (hup.symm ▸ hvp.symm ▸ hp) (fun hxy => ?_)
    obtain ⟨hnx,hny⟩ := hnew hxy hu huo hvo
    exact ⟨fun hx => ((T.ends a) ▸ ancestor_level_lt hx hnx).not_ge (T.level _).2.2,
      fun hy => ((S.ends b) ▸ ancestor_level_lt hy hny).not_ge (S.level _).2.2⟩

private theorem exit_not_located {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} {C : HistoryMatch H J e} {U : AddressedAppend H} {V : AddressedAppend J}
    {i j a b} (h : LocatedPair C U V i j) (ha : OutsideOld U a) (hb : OutsideOld V b) :
    a ≠ i ∧ b ≠ j := by
  obtain ⟨p,hp,hu,hv⟩ := h
  exact ⟨fun he => ha p hp (he.symm ▸ hu),
    fun he => hb _ ((C.tree.legal p).2 hp) (he.symm ▸ hv)⟩

private theorem pair_two_exits {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} {U : AddressedAppend H} {V : AddressedAppend J}
    {R : Fin (U.after.vertices+1) → Fin (V.after.vertices+1) → Prop}
    (C : VertexPairing U.after.skeleton V.after.skeleton e R) {i j z w}
    (hij : R i j) (hzw : R z w)
    (hf : FreshExit U i U.first) (hf' : FreshExit V j V.first)
    (hs : FreshExit U z U.second) (hs' : FreshExit V w V.second)
    (dU : DistinctExitFields U i z) (dV : DistinctExitFields V j w)
    (hnew : ∀ {a b c d}, R a b → OutsideOld U c → OutsideOld V d →
      U.after.skeleton.level c = 1 → V.after.skeleton.level d = 1 →
      (U.after.skeleton.level z ≠ 1 ∨ U.after.skeleton.level i ≠ 1) →
      c ≠ a ∧ d ≠ b) :
    VertexPairing U.after.skeleton V.after.skeleton e
      (fun a b => (R a b ∨ a = U.after.skeleton.terminal U.first ∧ b = V.after.skeleton.terminal V.first)
        ∨ a = U.after.skeleton.terminal U.second ∧ b = V.after.skeleton.terminal V.second) := by
  have C' := pair_add_exit C hij hf hf' fun h hn ho ho' =>
    hnew h ho ho' (U.after.skeleton.ends _) (V.after.skeleton.ends _) (Or.inr hn)
  apply pair_add_exit C' (Or.inl hzw) hs hs'
  intro a b hab hn ho ho'
  rcases hab with h | ⟨rfl,rfl⟩
  · exact hnew h ho ho' (U.after.skeleton.ends _) (V.after.skeleton.ends _) (Or.inl hn)
  · have hn' : V.after.skeleton.level w ≠ 1 := fun h => hn (e.injective
      ((C.level hzw).symm.trans (h.trans (show e 1 = 1 from e.map_top).symm)))
    exact ⟨fun he => hn (((dU he.symm).1 ▸ (dU he.symm).2)),
           fun he => hn' (((dV he.symm).1 ▸ (dV he.symm).2))⟩

private def equivOfFibers {α β γ : Type} (f : α → β) (g : α → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : β ≃ γ := by
  let t (x : β) := g (hf x).choose
  have ht (a : α) : t (f a) = g a := (h _ _).1 (hf (f a)).choose_spec
  refine Equiv.ofBijective t ⟨?_,?_⟩
  · intro x y he
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    rw [ht, ht] at he
    exact (h a b).2 he
  · intro y
    obtain ⟨a,rfl⟩ := hg y
    exact ⟨f a, ht a⟩

private theorem equivOfFibers_apply {α β γ : Type} (f : α → β) (g : α → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) (a : α) :
    equivOfFibers f g hf hg h (f a) = g a :=
  (h _ _).1 (hf (f a)).choose_spec

private structure AppendMatch {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J) where
  after : HistoryMatch U.after V.after e
  old : ∀ i, after.spin (U.keep.spin i) = V.keep.spin (C.spin i)
  first : after.spin U.first = V.first
  second : after.spin U.second = V.second

private def finishAppend {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) {U : AddressedAppend H} {V : AddressedAppend J}
    {R : Fin (U.after.vertices+1) → Fin (V.after.vertices+1) → Prop}
    (B : VertexPairing U.after.skeleton V.after.skeleton e R)
    (hl : ∀ i, ∃ j, R i j) (hr : ∀ j, ∃ i, R i j)
    (hv : ∀ i, R (U.keep.vertex i) (V.keep.vertex (C.tree.vertex i)))
    (f : R (U.after.skeleton.terminal U.first) (V.after.skeleton.terminal V.first))
    (s : R (U.after.skeleton.terminal U.second) (V.after.skeleton.terminal V.second))
    (fOld : ∀ i, U.keep.spin i = U.first ↔ V.keep.spin (C.spin i) = V.first)
    (sOld : ∀ i, U.keep.spin i = U.second ↔ V.keep.spin (C.spin i) = V.second)
    {xs : List (HistoryMark U.after.vertices)} {ys : List (HistoryMark V.after.vertices)}
    (hmU : AppendMarks U xs) (hmV : AppendMarks V ys)
    (hms : ys.map markShape = (xs.map markShape).map (moveMarkShape (B.finish hl hr).vertex)) :
    AppendMatch C U V := by
  let X := B.finish hl hr
  let a : Fin k ⊕ Bool → Fin U.arity := Sum.elim U.keep.spin (fun b => if b then U.second else U.first)
  let b : Fin k ⊕ Bool → Fin V.arity := Sum.elim (V.keep.spin ∘ C.spin)
    (fun b => if b then V.second else V.first)
  have sa : Function.Surjective a := by
    intro i
    rcases U.exhaustive i with ⟨j,rfl⟩ | rfl | rfl
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩
  have sb : Function.Surjective b := by
    intro i
    rcases V.exhaustive i with ⟨j,rfl⟩ | rfl | rfl
    · obtain ⟨q,rfl⟩ := C.spin.surjective j
      exact ⟨.inl q,rfl⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩
  have h (x y : Fin k ⊕ Bool) : a x = a y ↔ b x = b y := by
    rcases x with x | ( _ | _ ) <;> rcases y with y | ( _ | _ ) <;>
      simp [a,b,U.keep.spin_injective.eq_iff,V.keep.spin_injective.eq_iff,U.distinct,V.distinct,
        Ne.symm U.distinct, Ne.symm V.distinct,fOld,sOld]
    · simpa only [eq_comm] using fOld y
    · simpa only [eq_comm] using sOld y
  let σ := equivOfFibers a b sa sb h
  have hσ (x : Fin k ⊕ Bool) : σ (a x) = b x := equivOfFibers_apply a b sa sb h x
  have hT (i : Fin U.arity) : V.after.skeleton.terminal (σ i) = X.vertex (U.after.skeleton.terminal i) := by
    obtain ⟨x,rfl⟩ := sa i
    rw [hσ]
    rcases x with x | (_ | _)
    · change V.after.skeleton.terminal (V.keep.spin (C.spin x)) =
        X.vertex (U.after.skeleton.terminal (U.keep.spin x))
      rw [← U.keep.terminals, ← V.keep.terminals, C.terminal x, B.finish_pair hl hr (hv (H.skeleton.terminal x))]
    · exact (B.finish_pair hl hr f).symm
    · exact (B.finish_pair hl hr s).symm
  refine ⟨⟨X,σ,hT,hmV.1.trans (congrArg (·+2) C.nextMark |>.trans hmU.1.symm),?_⟩,
    fun i => hσ (.inl i),hσ (.inr false),hσ (.inr true)⟩
  rw [hmU.2,hmV.2,List.map_append,List.map_append,List.map_append,hms]
  congr 1
  simp only [List.map_map]
  rw [show List.map (markShape ∘ fun m : HistoryMark J.vertices =>
      ⟨m.name,m.rank,V.keep.vertex m.vertex⟩) J.marks =
      (J.marks.map markShape).map (moveMarkShape V.keep.vertex) by simp [List.map_map, markShape,moveMarkShape,Function.comp_def]]
  rw [C.marks]
  simp only [List.map_map]
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, markShape, moveMarkShape]
  rw [show X.vertex (U.keep.vertex m.vertex) = _ from B.finish_pair hl hr (hv m.vertex)]

private def sampledChoice {v : ℕ} : AddressChoice v → Bool
  | .inl _ => false
  | .inr _ => true

private theorem newMarkShape {v w x y : ℕ} (n : ℕ) (f : Fin (x+1) → Fin (y+1))
    {i : Fin (x+1)} {j : Fin (y+1)} (h : f i = j)
    {a : AddressChoice v} {b : AddressChoice w} (kind : sampledChoice a = sampledChoice b) :
    (newChoiceMark n j b).map markShape =
      ((newChoiceMark n i a).map markShape).map (moveMarkShape f) := by
  cases a <;> cases b <;> simp_all [sampledChoice, newChoiceMark, markShape, moveMarkShape]

private def LegalMove {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : WithinMove v k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b | .same b => legalChoice D T b
  | .separate b c => legalChoice D T b ∧ legalChoice D T c
  | .branch b w => legalChoice D T b ∧ w ∈ Ioo 0 (1-D.s) ∧
    (choiceAddress D T b).2 < freeQuantile D w

private def MoveChoiceMatch {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (D : Trial) (C : HistoryMatch H J e)
    (a : AddressChoice H.vertices) (b : AddressChoice J.vertices) : Prop :=
  C.tree.address (choiceAddress D H.skeleton a) = choiceAddress D J.skeleton b ∧
    sampledChoice a = sampledChoice b

private inductive MoveMatch {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (D : Trial) (C : HistoryMatch H J e) :
    WithinMove H.vertices k → WithinMove J.vertices l → Prop
  | old (i j) (h : i ≠ j) :
      MoveMatch D C (.oldPair i j h) (.oldPair (C.spin i) (C.spin j) (fun he => h (C.spin.injective he)))
  | fresh (i) {b c} (h : MoveChoiceMatch D C b c) :
      MoveMatch D C (.oldFresh i b) (.oldFresh (C.spin i) c)
  | separate {a b c d} (h : MoveChoiceMatch D C a c) (h' : MoveChoiceMatch D C b d) :
      MoveMatch D C (.separate a b) (.separate c d)
  | same {a b} (h : MoveChoiceMatch D C a b) : MoveMatch D C (.same a) (.same b)
  | branch {b c r s} (h : MoveChoiceMatch D C b c) (t : e (freeQuantile D r) = freeQuantile D s) :
      MoveMatch D C (.branch b r) (.branch c s)

private theorem leftOfListPair {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {x} (hx : x ∈ xs) : ∃ y, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | ht
    · exact ⟨_,hr⟩
    · exact ih ht

private theorem rightOfListPair {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y} (hy : y ∈ ys) : ∃ x, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | ht
    · exact ⟨_,hr⟩
    · exact ih ht

private theorem coverAppend {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) {U : AddressedAppend H} {V : AddressedAppend J}
    {R : Fin (U.after.vertices+1) → Fin (V.after.vertices+1) → Prop}
    (old : ∀ i j, LocatedPair C U V i j → R i j)
    {au av xu xv} (hu : OnlyAppendVertices U au xu) (hv : OnlyAppendVertices V av xv)
    (att : List.Forall₂ (fun a b => ∃ i j, Located U a i ∧ Located V b j ∧ R i j) au av)
    (ext : List.Forall₂ R xu xv) :
    (∀ i, ∃ j, R i j) ∧ ∀ j, ∃ i, R i j := by
  constructor
  · intro i
    rcases hu i with ⟨n, rfl⟩ | ⟨a, ha, hloc⟩ | hi
    · exact ⟨_,old _ _ (locatedPair_vertex C U V n)⟩
    · obtain ⟨b, i', j, hlu, _, hr⟩ := leftOfListPair att ha
      have h : i = i' := congrArg Prod.fst (hloc.symm.trans hlu)
      exact ⟨j,h.symm ▸ hr⟩
    · exact leftOfListPair ext hi
  · intro j
    rcases hv j with ⟨n, rfl⟩ | ⟨b, hb, hloc⟩ | hj
    · obtain ⟨i,rfl⟩ := C.tree.vertex.surjective n
      exact ⟨_,old _ _ (locatedPair_vertex C U V i)⟩
    · obtain ⟨a, i, j', _, hlv, hr⟩ := rightOfListPair att hb
      have h : j = j' := congrArg Prod.fst (hloc.symm.trans hlv)
      exact ⟨i,h.symm ▸ hr⟩
    · exact rightOfListPair ext hj

private theorem finishMatchedAppend {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) {U : AddressedAppend H} {V : AddressedAppend J}
    {R : Fin (U.after.vertices+1) → Fin (V.after.vertices+1) → Prop}
    (B : VertexPairing U.after.skeleton V.after.skeleton e R)
    (old : ∀ i j, LocatedPair C U V i j → R i j)
    {au av xu xv} (hu : OnlyAppendVertices U au xu) (hv : OnlyAppendVertices V av xv)
    (att : List.Forall₂ (fun a b => ∃ i j, Located U a i ∧ Located V b j ∧ R i j) au av)
    (ext : List.Forall₂ R xu xv)
    (f : R (U.after.skeleton.terminal U.first) (V.after.skeleton.terminal V.first))
    (s : R (U.after.skeleton.terminal U.second) (V.after.skeleton.terminal V.second))
    (fOld : ∀ i, U.keep.spin i = U.first ↔ V.keep.spin (C.spin i) = V.first)
    (sOld : ∀ i, U.keep.spin i = U.second ↔ V.keep.spin (C.spin i) = V.second)
    {xs ys} (hmU : AppendMarks U xs) (hmV : AppendMarks V ys)
    (hms : ∀ g : Fin (U.after.vertices+1) → Fin (V.after.vertices+1),
      (∀ {i j}, R i j → g i = j) →
      ys.map markShape = (xs.map markShape).map (moveMarkShape g)) : Nonempty (AppendMatch C U V) := by
  obtain ⟨hl,hr⟩ := coverAppend C old hu hv att ext
  exact ⟨finishAppend C B hl hr (fun i => old _ _ (locatedPair_vertex C U V i)) f s fOld sOld hmU hmV
    (hms _ (fun h => B.finish_pair hl hr h))⟩

private theorem locatedPair_terminal {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (U : AddressedAppend H) (V : AddressedAppend J)
    (i : Fin k) :
    LocatedPair C U V (U.after.skeleton.terminal (U.keep.spin i))
      (V.after.skeleton.terminal (V.keep.spin (C.spin i))) := by
  rw [← U.keep.terminals, ← V.keep.terminals, C.terminal]
  exact locatedPair_vertex C U V _

private theorem legalChoice_address {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {a : AddressChoice v} (h : legalChoice D T a) : legalAddress T (choiceAddress D T a) := by
  cases a with
  | inl i => exact legal_vertex _ i
  | inr a => exact h.2

private theorem matching_site {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} {C : HistoryMatch H J e} {U : AddressedAppend H} {V : AddressedAppend J}
    {a b i j} (hm : MoveChoiceMatch D C a b) (ha : legalChoice D H.skeleton a)
    (hi : Located U (choiceAddress D H.skeleton a) i)
    (hj : Located V (choiceAddress D J.skeleton b) j) : LocatedPair C U V i j :=
  ⟨_,legalChoice_address ha,hi,hm.1.symm ▸ hj⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
private theorem matchAppends {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e)
    (A : AddressedSource D H) (B : AddressedSource D J)
    (geomA : CanonicalAppendGeometry A) (geomB : CanonicalAppendGeometry B)
    {u : WithinMove H.vertices k} {v : WithinMove J.vertices l}
    (hm : MoveMatch D C u v) (hu : LegalMove D H.skeleton u) (hv : LegalMove D J.skeleton v) :
    Nonempty (AppendMatch C (u.apply A) (v.apply B)) := by
  cases hm <;> simp only [WithinMove.apply]
  case old i j h =>
    obtain ⟨ai,aj,ao,am⟩ := geomA.1 i j h
    obtain ⟨bi,bj,bo,bm⟩ := geomB.1 (C.spin i) (C.spin j) _
    exact finishMatchedAppend C (locatedPair_base C _ _) (fun _ _ h => h)
      ao bo .nil .nil (ai.symm ▸ bi.symm ▸ locatedPair_terminal C _ _ i)
      (aj.symm ▸ bj.symm ▸ locatedPair_terminal C _ _ j)
      (fun n => by
        rw [ai,bi]
        exact ((A.oldPair i j h).keep.spin_injective.eq_iff).trans
          (((B.oldPair (C.spin i) (C.spin j) _).keep.spin_injective.eq_iff).trans C.spin.injective.eq_iff).symm)
      (fun n => by
        rw [aj,bj]
        exact ((A.oldPair i j h).keep.spin_injective.eq_iff).trans
          (((B.oldPair (C.spin i) (C.spin j) _).keep.spin_injective.eq_iff).trans C.spin.injective.eq_iff).symm)
      am bm (fun _ _ => rfl)
  case fresh i a b h =>
    obtain ⟨m,hl,he,hf,ho,hs⟩ := geomA.2.1 i a hu
    obtain ⟨n,hl',he',hf',ho',hs'⟩ := geomB.2.1 (C.spin i) b hv
    have p := matching_site h hu hl hl'
    have vp := pair_add_exit (locatedPair_base C _ _) p hf hf'
      (fun h _ hU hV => exit_not_located h hU hV)
    refine finishMatchedAppend C vp (fun _ _ h => Or.inl h) ho ho'
      (.cons ⟨m,n,hl,hl',Or.inl p⟩ .nil) (.cons (Or.inr ⟨rfl,rfl⟩) .nil)
      (Or.inl (he.symm ▸ he'.symm ▸ locatedPair_terminal C _ _ i))
      (Or.inr ⟨rfl,rfl⟩) ?_ (fun j => iff_of_false (hf.1 j) (hf'.1 (C.spin j)))
      hs hs' (fun g hg => ?_)
    · intro j
      rw [he, he']
      exact ((A.oldFresh i a).keep.spin_injective.eq_iff).trans
        (((B.oldFresh (C.spin i) b).keep.spin_injective.eq_iff).trans C.spin.injective.eq_iff).symm
    · rw [C.nextMark]
      exact newMarkShape _ g (hg (Or.inl p)) h.2
  case separate a b c d h h' =>
    obtain ⟨i,j,hi,hj,hf,hs,hd,ho,hm⟩ := geomA.2.2.1 a b hu.1 hu.2
    obtain ⟨i',j',hi',hj',hf',hs',hd',ho',hm'⟩ := geomB.2.2.1 c d hv.1 hv.2
    have p := matching_site h hu.1 hi hi'
    have p' := matching_site h' hu.2 hj hj'
    have vp := pair_two_exits (locatedPair_base C _ _) p p' hf hf' hs hs' hd hd'
      (fun h hU hV _ _ _ => exit_not_located h hU hV)
    refine finishMatchedAppend C vp (fun _ _ h => Or.inl (Or.inl h)) ho ho'
      (.cons ⟨i,i',hi,hi',Or.inl (Or.inl p)⟩ (.cons ⟨j,j',hj,hj',Or.inl (Or.inl p')⟩ .nil))
      (.cons (Or.inl (Or.inr ⟨rfl,rfl⟩)) (.cons (Or.inr ⟨rfl,rfl⟩) .nil))
      (Or.inl (Or.inr ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩)
      (fun n => iff_of_false (hf.1 n) (hf'.1 (C.spin n)))
      (fun n => iff_of_false (hs.1 n) (hs'.1 (C.spin n))) hm hm' (fun g hg => ?_)
    rw [C.nextMark]
    simp only [List.map_append, newMarkShape _ g (hg (Or.inl (Or.inl p))) h.2,
      newMarkShape _ g (hg (Or.inl (Or.inl p'))) h'.2]
  case same a b h =>
    obtain ⟨i,hi,hf,hs,hd,ho,hm⟩ := geomA.2.2.2.1 a hu
    obtain ⟨i',hi',hf',hs',hd',ho',hm'⟩ := geomB.2.2.2.1 b hv
    have p := matching_site h hu hi hi'
    have vp := pair_two_exits (locatedPair_base C _ _) p p hf hf' hs hs' hd hd'
      (fun h hU hV _ _ _ => exit_not_located h hU hV)
    refine finishMatchedAppend C vp (fun _ _ h => Or.inl (Or.inl h)) ho ho'
      (.cons ⟨i,i',hi,hi',Or.inl (Or.inl p)⟩ .nil)
      (.cons (Or.inl (Or.inr ⟨rfl,rfl⟩)) (.cons (Or.inr ⟨rfl,rfl⟩) .nil))
      (Or.inl (Or.inr ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩)
      (fun n => iff_of_false (hf.1 n) (hf'.1 (C.spin n)))
      (fun n => iff_of_false (hs.1 n) (hs'.1 (C.spin n))) hm hm' (fun g hg => ?_)
    rw [C.nextMark]
    exact newMarkShape _ g (hg (Or.inl (Or.inl p))) h.2
  case branch a b r s h t =>
    obtain ⟨i,j,hi,hout,ht,_,hp,hf,hs,hd,ho,hm⟩ := geomA.2.2.2.2.1 a r hu.1 hu.2.1 hu.2.2
    obtain ⟨i',j',hi',hout',ht',_,hp',hf',hs',hd',ho',hm'⟩ := geomB.2.2.2.2.1 b s hv.1 hv.2.1 hv.2.2
    have p := matching_site h hu.1 hi hi'
    have htj := ht'.trans (t.symm.trans (congrArg e ht.symm))
    have vs := pair_add_stem C _ _ htj (hp.symm ▸ hp'.symm ▸ p) hout hout'
    have hj := Or.inr (And.intro (Eq.refl j) (Eq.refl j')) (a := LocatedPair C _ _ j j')
    have vp := pair_two_exits vs hj hj hf hf' hs hs' hd hd' (by
      intro a b c d hab hU hV hl hl' hn
      rcases hab with he | ⟨rfl,rfl⟩
      · exact exit_not_located he hU hV
      · have hnj := hn.elim id id
        exact ⟨fun h => hnj (h ▸ hl), fun h => hnj (e.injective (htj.symm.trans
          ((h ▸ hl').trans (show e 1 = 1 from e.map_top).symm)))⟩)
    refine finishMatchedAppend C vp (fun _ _ h => Or.inl (Or.inl (Or.inl h))) ho ho'
      (.cons ⟨i,i',hi,hi',Or.inl (Or.inl (Or.inl p))⟩ .nil)
      (.cons (Or.inl (Or.inl hj)) (.cons (Or.inl (Or.inr ⟨rfl,rfl⟩)) (.cons (Or.inr ⟨rfl,rfl⟩) .nil)))
      (Or.inl (Or.inr ⟨rfl,rfl⟩)) (Or.inr ⟨rfl,rfl⟩)
      (fun n => iff_of_false (hf.1 n) (hf'.1 (C.spin n)))
      (fun n => iff_of_false (hs.1 n) (hs'.1 (C.spin n))) hm hm' (fun g hg => ?_)
    rw [C.nextMark]
    simp only [List.map_append, newMarkShape _ g (hg (Or.inl (Or.inl (Or.inl p)))) h.2,
      List.map_cons, List.map_nil, markShape, Option.isSome_some, moveMarkShape, hg (Or.inl (Or.inl hj))]

private def HistoryMatch.rebase {k l n : ℕ} {H : HistoryTree k} {J : HistoryTree l} {Z : HistoryTree n}
    {e f : Level ≃o Level} (C : HistoryMatch H J e) (B : HistoryMatch H Z f)
    (m : Level ≃o Level) (hl : ∀ i, m (e (H.skeleton.level i)) = f (H.skeleton.level i)) :
    HistoryMatch J Z m := by
  let v := C.tree.vertex.symm.trans B.tree.vertex
  let s := C.spin.symm.trans B.spin
  refine ⟨⟨v, ?_, ?_⟩,s,?_, B.nextMark.trans C.nextMark.symm, ?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := C.tree.vertex.surjective j
    simpa [v,B.tree.level,C.tree.level] using (hl i).symm
  · intro i j
    obtain ⟨a,rfl⟩ := C.tree.vertex.surjective i
    obtain ⟨b,rfl⟩ := C.tree.vertex.surjective j
    simpa [v] using (B.tree.ancestry a b).trans (C.tree.ancestry a b).symm
  · intro j
    obtain ⟨i,rfl⟩ := C.spin.surjective j
    simp [s,v,C.terminal,B.terminal]
  · rw [C.marks,B.marks]
    change (H.marks.map markShape).map (moveMarkShape B.tree.vertex) =
      ((H.marks.map markShape).map (moveMarkShape C.tree.vertex)).map (moveMarkShape v)
    have eq : moveMarkShape B.tree.vertex = moveMarkShape v ∘ moveMarkShape C.tree.vertex := by
      funext x
      simp [moveMarkShape,v]
    rw [eq, ← List.map_map]

private def originName : TestedOrigin → Option ℕ
  | .drawn n _ => some n
  | _ => none

private def vertexDraw {v : ℕ} (m : ℕ × Bool × Fin (v+1)) : Option ℕ :=
  if m.2.1 then some m.1 else none

private theorem originName_eq {k : ℕ} (H : HistoryTree k) (a b : Fin k) :
    originName (H.testedOrigin (a,b)) =
      ((H.marks.map markShape).find? (fun m => decide (m.2.2 = H.testedVertex (a,b)))).bind vertexDraw := by
  rw [List.find?_map]
  change originName (H.testedOrigin (a,b)) =
    ((H.marks.find? (fun m => decide (m.vertex = H.testedVertex (a,b)))).map markShape).bind vertexDraw
  simp only [HistoryTree.testedOrigin]
  cases List.find? (fun M => decide (M.vertex = H.testedVertex (a,b))) H.marks with
  | none => simp [originName]
  | some m =>
    cases hr : m.rank with
    | none => by_cases hn : m.name = 0 <;> simp [markShape, hr, hn, originName, vertexDraw]
    | some r => simp [markShape, hr, originName, vertexDraw]

private theorem HistoryMatch.draw {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (a b : Fin k) :
    originName (J.testedOrigin (C.spin a,C.spin b)) = originName (H.testedOrigin (a,b)) := by
  rw [originName_eq, originName_eq, C.marks, C.tested, List.find?_map]
  simp only [Function.comp_apply, moveMarkShape, Equiv.apply_eq_iff_eq]
  cases (H.marks.map markShape).find? (fun m => decide (m.2.2 = H.testedVertex (a,b))) <;> rfl

private abbrev sameDrawTest (reuse : Bool) (a b : Option ℕ) : Prop :=
  (a.isSome && b.isSome) = true ∧ decide (a = b) = reuse

private theorem sameDrawTest_iff (reuse : Bool) (a b : TestedOrigin) :
    sameDrawTest reuse (originName a) (originName b) ↔
      (isDrawn a && isDrawn b) = true ∧ repeatedCreation a b = reuse := by
  cases a <;> cases b <;> simp [sameDrawTest, originName, isDrawn, repeatedCreation]

private def retimeOriginal {k : ℕ} (G : OriginalTree k) (e : Level ≃o Level) : OriginalTree k :=
  { G with level := e ∘ G.level
           schedule := ⟨e.monotone.comp_antitone G.schedule.1,
             (congrArg e G.schedule.2.1).trans (e.map_top : e 1 = 1),
             (congrArg e G.schedule.2.2).trans (e.map_bot : e 0 = 0)⟩ }

private theorem HistoryMatch.retimedPay {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hk : 0 < k) (p : Fin 3 → Fin k × Fin k) :
    pairPayment D clock (retimeOriginal H.original e) p =
      pairPayment D clock J.original (fun i => (C.spin (p i).1, C.spin (p i).2)) :=
  pairPayment_relabel D clock mass _ _ C.spin hk p (fun i j => (C.meet i j).symm)

private theorem singleForkBothFresh_eq_payment {D : Trial} (A : ConnectedAppends D 2) (reuse : Bool)
    (clock : VarianceClockGeometry D) (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    singleForkBothFreshPart A reuse u v =
      if sameDrawTest reuse (originName (X.history.testedOrigin X.first))
          (originName (X.history.testedOrigin X.second)) then
        pairPayment D clock X.history.original (X.pair 0 1)
      else 0 := by
  classical
  simp only [singleForkBothFreshPart, sameDrawTest_iff, pairPayment_summand]

private def retimeSkeleton {v k : ℕ} (T : MarkedSkeleton v k) (e : Level ≃o Level) :
    MarkedSkeleton v k where
  level := e ∘ T.level
  parent := T.parent
  terminal := T.terminal
  rootLevel := (congrArg e T.rootLevel).trans (e.map_bot : e 0 = 0)
  rootParent := T.rootParent
  parentEarlier := fun i hi => ⟨(T.parentEarlier i hi).1,e.strictMono (T.parentEarlier i hi).2⟩
  ends := fun i => (congrArg e (T.ends i)).trans (e.map_top : e 1 = 1)
  continues := fun i h => T.continues i (e.lt_iff_lt.mp (h.trans_eq (e.map_top : e 1 = 1).symm))
  occupied := fun i h => T.occupied i (e.injective (h.trans (e.map_top : e 1 = 1).symm))

namespace HistoryMatch
variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} {e : Level ≃o Level}
    (C : HistoryMatch H J e)

private def move : WithinMove H.vertices k → WithinMove J.vertices l
  | .oldPair i j h => .oldPair (C.spin i) (C.spin j) (fun he => h (C.spin.injective he))
  | .oldFresh i b => .oldFresh (C.spin i) (C.leafRankEquiv b)
  | .separate b c => .separate (C.leafRankEquiv b) (C.leafRankEquiv c)
  | .same b => .same (C.leafRankEquiv b)
  | .branch b w => .branch (C.leafRankEquiv b) w

private theorem measurable_leafRank : Measurable C.leafRankEquiv :=
  measurable_fun_sum (measurable_of_countable _) (measurable_inr.comp
    (((measurable_of_countable C.tree.vertex).comp measurable_fst).prodMk measurable_snd))

private theorem measurable_leafRank_symm : Measurable C.leafRankEquiv.symm :=
  measurable_fun_sum (measurable_of_countable _) (measurable_inr.comp
    (((measurable_of_countable C.tree.vertex.symm).comp measurable_fst).prodMk measurable_snd))

private def rankEquiv : AddressChoice H.vertices ≃ᵐ AddressChoice J.vertices :=
  ⟨C.leafRankEquiv,C.measurable_leafRank,C.measurable_leafRank_symm⟩

private theorem choiceLevel_eq (D : Trial) (a : AddressChoice H.vertices) :
    (choiceAddress D J.skeleton (C.leafRankEquiv a)).2 =
      (choiceAddress D (retimeSkeleton H.skeleton e) a).2 := by
  cases a with
  | inl i => exact C.tree.level i
  | inr a => rfl

private theorem legalRank (D : Trial) (a : AddressChoice H.vertices) :
    legalChoice D J.skeleton (C.leafRankEquiv a) ↔
      legalChoice D (retimeSkeleton H.skeleton e) a := by
  rcases a with i | ⟨i,w⟩
  · rfl
  · change (_ ∧ legalAddress J.skeleton (C.tree.vertex i,freeQuantile D w)) ↔
      (_ ∧ legalAddress (retimeSkeleton H.skeleton e) (i,freeQuantile D w))
    simp only [legalAddress, retimeSkeleton, ← C.tree.parent, C.tree.level, Function.comp_apply]
    rfl

private theorem legalMove (D : Trial) (u : WithinMove H.vertices k) :
    LegalMove D J.skeleton (C.move u) ↔ LegalMove D (retimeSkeleton H.skeleton e) u := by
  cases u <;> simp only [LegalMove, move, C.legalRank, C.choiceLevel_eq]

private theorem outgoing (i : Fin (H.vertices+1)) :
    outgoingCount J.skeleton (C.tree.vertex i) = outgoingCount H.skeleton i := by
  classical
  let ev := C.tree.vertex
  let es := C.spin
  have he₁ : (Finset.univ.filter fun j => j ≠ 0 ∧ J.skeleton.parent j = ev i) =
      (Finset.univ.filter fun j => j ≠ 0 ∧ H.skeleton.parent j = i).map ev.toEmbedding := by
    ext j
    obtain ⟨a,rfl⟩ := ev.surjective j
    simp [ev, ← C.tree.root, ← C.tree.parent]
  have he₂ : (Finset.univ.filter fun a => J.skeleton.terminal a = ev i) =
      (Finset.univ.filter fun a => H.skeleton.terminal a = i).map es.toEmbedding := by
    ext j
    obtain ⟨a,rfl⟩ := es.surjective j
    simp [es,ev,C.terminal]
  unfold outgoingCount
  rw [show C.tree.vertex i = ev i from rfl, he₁, he₂, Finset.card_map, Finset.card_map]

private theorem rankLaw (D : Trial) :
    (addressRankMeasure D (retimeSkeleton H.skeleton e)).map C.leafRankEquiv =
      addressRankMeasure D J.skeleton := by
  classical
  have hg := C.measurable_leafRank
  unfold addressRankMeasure
  rw [Measure.map_finset_sum' hg.aemeasurable, ← Equiv.sum_comp C.tree.vertex]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f (w : ℝ) : AddressChoice H.vertices := .inr (i,w)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hcut : {w | legalAddress (retimeSkeleton H.skeleton e) (i,freeQuantile D w)} =
      {w | legalAddress J.skeleton (C.tree.vertex i,freeQuantile D w)} := by
    ext w
    simp only [mem_ofPred_eq, legalAddress, ← C.tree.parent, C.tree.level, retimeSkeleton, Function.comp_apply]
  rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg,
    show (fun w => (Sum.inr (i,w) : AddressChoice H.vertices)) = f from rfl,
    Measure.map_map hg hf, hcut, C.outgoing, C.tree.level]
  rfl

private theorem integral_transport (D : Trial) (F : WithinMove J.vertices l → ℝ) :
    withinMoveIntegral (D := D) J F =
      rankedSourceEvaluation D (retimeSkeleton H.skeleton e) (singleForkWithinTests (F ∘ C.move)) := by
  classical
  let T := retimeSkeleton H.skeleton e
  let ν := addressRankMeasure D T
  let μ := addressRankMeasure D J.skeleton
  have pull (f : AddressChoice J.vertices → ℝ) :
      (∫ b, f b ∂μ) = ∫ a, f (C.leafRankEquiv a) ∂ν := by
    rw [show μ = ν.map C.leafRankEquiv from (C.rankLaw D).symm]
    exact C.rankEquiv.measurableEmbedding.integral_map f
  have old (i j : Fin k) :
      (if C.spin i = C.spin j then 0 else (singleForkWithinTests F).oldPair (C.spin i) (C.spin j)) =
        if i = j then 0 else (singleForkWithinTests (F ∘ C.move)).oldPair i j := by
    by_cases he : i = j
    · simp [he]
    · simp [he, C.spin.injective.ne he, singleForkWithinTests, move]
  have oldSum :
      (∑ i : Fin l, ∑ j : Fin l, if i = j then 0 else (singleForkWithinTests F).oldPair i j) =
        ∑ i : Fin k, ∑ j : Fin k,
          if i = j then 0 else (singleForkWithinTests (F ∘ C.move)).oldPair i j := by
    rw [← Equiv.sum_comp C.spin]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp C.spin]
    exact Finset.sum_congr rfl fun j _ => old i j
  have freshSum :
      (∑ i : Fin l, ∫ a, F (.oldFresh i a) ∂μ) =
        ∑ i : Fin k, ∫ a, F (C.move (.oldFresh i a)) ∂ν := by
    rw [← Equiv.sum_comp C.spin]
    exact Finset.sum_congr rfl fun i _ => pull (fun a => F (.oldFresh (C.spin i) a))
  have sepEq :
      (∫ a, (∫ b, F (.separate a b) ∂μ) ∂μ) =
        ∫ a, (∫ b, F (C.move (.separate a b)) ∂ν) ∂ν := by
    rw [pull (fun a => ∫ b, F (.separate a b) ∂μ)]
    exact integral_congr_ae (.of_forall fun a => pull (fun b => F (.separate (C.leafRankEquiv a) b)))
  have sameEq :
      (∫ a, cdf D (choiceAddress D J.skeleton a).2 * F (.same a) ∂μ) =
        ∫ a, cdf D (choiceAddress D T a).2 * F (C.move (.same a)) ∂ν := by
    rw [pull (fun a => cdf D (choiceAddress D J.skeleton a).2 * F (.same a))]
    simp only [C.choiceLevel_eq, T, move]
  have branchEq :
      (∫ a, (∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂freeRanks D.s) ∂μ) =
        ∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
          F (C.move (.branch a w)) ∂freeRanks D.s) ∂ν := by
    rw [pull (fun a => ∫ w in {w | (choiceAddress D J.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂freeRanks D.s)]
    simp only [C.choiceLevel_eq, T, move]
  change rankedSourceEvaluation D J.skeleton (singleForkWithinTests F) = _
  unfold rankedSourceEvaluation
  rw [oldSum]
  simpa only [singleForkWithinTests, Function.comp_apply] using
    (show _ = _ by
      rw [freshSum, sepEq, sameEq, branchEq])

end HistoryMatch

private def stretch {ι : Type} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  1 + ∑ p : ι × ι, |(g p.2 - g p.1) / (f p.2 - f p.1)|

private theorem stretch_pos {ι : Type} [Fintype ι] (f g : ι → ℝ) : 0 < stretch f g := by
  unfold stretch
  positivity

private theorem stretch_covers {ι : Type} [Fintype ι] (f g : ι → ℝ) (i j : ι)
    (hi : f i < f j) : g j - g i ≤ stretch f g * (f j - f i) := by
  apply (div_le_iff₀ (sub_pos.mpr hi)).mp
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => |(g p.2 - g p.1) / (f p.2 - f p.1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem interpolateLevels {α ι : Type} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    (f : ι → Level) (g : α → ι → Level) (hg : ∀ i, Measurable (g · i))
    (hord : ∀ a i j, f i ≤ f j ↔ g a i ≤ g a j) (z o : ι)
    (fz : f z = 0) (fo : f o = 1) (gz : ∀ a, g a z = 0) (go : ∀ a, g a o = 1) :
    ∃ e : α → Level ≃o Level, (∀ a i, e a (f i) = g a i) ∧ ∀ x, Measurable (fun a => e a x) := by
  classical
  let F (i) := (f i : ℝ)
  let G (a i) := (g a i : ℝ)
  let L (a) := (stretch (G a) F)⁻¹
  let H (a) := stretch F (G a)
  have hL (a) : 0 < L a := inv_pos.mpr (stretch_pos ..)
  have hH (a) : 0 < H a := stretch_pos ..
  have mg (i) : Measurable (G · i) := measurable_subtype_coe.comp (hg i)
  have mL : Measurable L := (measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (measurable_const.div ((mg p.2).sub (mg p.1))).abs)).inv
  have mH : Measurable H := measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (((mg p.2).sub (mg p.1)).div_const _).abs)
  let t (a i) (x : ℝ) := min (G a i + L a * (x-F i)) (G a i + H a * (x-F i))
  let u (a) (x : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i => t a i x)
  have hu (a j) : u a (F j) = G a j := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · have h' : G a i < G a j := lt_of_not_ge (fun he => h.not_ge ((hord a j i).mpr he))
        have hx := stretch_covers (G a) F i j h'
        have hr : L a * (F j - F i) ≤ G a j - G a i := by
          rw [show L a * (F j-F i) = (F j-F i) / stretch (G a) F by simp [L,div_eq_inv_mul]]
          apply (div_le_iff₀ (stretch_pos ..)).mpr
          simpa only [mul_comm] using hx
        exact (min_le_left ..).trans (by linarith)
      · have he : G a i = G a j := le_antisymm ((hord a i j).mp h.le) ((hord a j i).mp h.ge)
        have hf : F i = F j := congrArg Subtype.val h
        simp [t,he,hf]
      · have hx := stretch_covers F (G a) j i h
        apply (min_le_right ..).trans
        dsimp only [H]
        linarith
    · apply Finset.le_sup'_of_le (fun i => t a i (F j)) (Finset.mem_univ j)
      simp [t]
  have mono (a) : StrictMono (u a) := by
    intro x y h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => t a i x)
    change Finset.univ.sup' _ _ < _
    rw [he]
    apply lt_of_lt_of_le _ (Finset.le_sup' (fun i => t a i y) (Finset.mem_univ i))
    apply lt_min
    · apply (min_le_left ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hL a)) _
    · apply (min_le_right ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hH a)) _
  have cont (a) : Continuous (u a) := Continuous.finset_sup'_apply _ fun i _ =>
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have uz (a) : u a 0 = 0 := by simpa [F,G,fz,gz] using hu a z
  have uo (a) : u a 1 = 1 := by simpa [F,G,fo,go] using hu a o
  let v (a) (x : Level) : Level := ⟨u a x,(uz a) ▸ (mono a).monotone x.property.1,
    (uo a) ▸ (mono a).monotone x.property.2⟩
  have hm (a) : StrictMono (v a) := fun _ _ h => mono a h
  have hs (a) : Function.Surjective (v a) := by
    intro y
    have hh := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one (cont a).continuousOn
    rw [uz,uo] at hh
    obtain ⟨x,hx,he⟩ := hh y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  refine ⟨fun a => StrictMono.orderIsoOfSurjective (v a) (hm a) (hs a),
    fun a i => Subtype.ext (hu a i),?_⟩
  intro x
  apply Measurable.subtype_mk
  change Measurable (fun a => Finset.univ.sup' _ (fun i => t a i x))
  let w (i : ι) (a : α) := t a i x
  have hw : Measurable (Finset.univ.sup' Finset.univ_nonempty w) := Finset.measurable_sup' _ fun i _ =>
    ((mg i).add (mL.mul_const ((x : ℝ)-F i))).min ((mg i).add (mH.mul_const ((x : ℝ)-F i)))
  simpa only [Finset.sup'_apply] using (show Measurable (fun a => (Finset.univ.sup' Finset.univ_nonempty w) a) from hw)

private theorem measurable_by_countable_fibers {I K : Type} [MeasurableSpace I]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    {f : I → ℝ} (key : I → K) (hk : Measurable key)
    (h : ∀ c : K, Measurable (fun x : {i // key i = c} => f x)) :
    Measurable f := by
  intro s hs
  have eq : f ⁻¹' s = ⋃ c : K, Subtype.val '' {x : {i // key i = c} | f x ∈ s} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · exact fun hx => ⟨key x,⟨x,rfl⟩,hx,rfl⟩
    · rintro ⟨c,y,hy,rfl⟩
      exact hy
  rw [eq]
  apply MeasurableSet.iUnion
  intro c
  exact (MeasurableEmbedding.subtype_coe (hk (measurableSet_singleton c))).measurableSet_image.mpr (h c hs)

private def legalValue {I : Type} (S : Set I) (f : I → ℝ) : I → ℝ :=
  S.indicator f

private theorem measurable_legalValue {I : Type} [MeasurableSpace I] (S : Set I)
    (hS : MeasurableSet S) {f : I → ℝ} (hf : Measurable (fun x : S => f x)) :
    Measurable (legalValue S f) := by
  classical
  let key (x : I) := decide (x ∈ S)
  have hk : Measurable key := by
    have e : key = fun x => if x ∈ S then true else false := by
      funext x
      by_cases hx : x ∈ S <;> simp [key,hx]
    rw [e]
    exact Measurable.ite hS measurable_const measurable_const
  apply measurable_by_countable_fibers key hk
  intro c
  cases c with
  | false =>
    have h : ∀ x : {i // key i = false}, legalValue S f x = 0 := by
      intro x
      have hx : x.1 ∉ S := of_decide_eq_false x.2
      simp [legalValue, hx]
    simp_rw [h]
    exact measurable_const
  | true =>
    let f' (x : {i // key i = true}) : S := ⟨x.1, of_decide_eq_true x.2⟩
    have h (x : {i // key i = true}) : legalValue S f x = f (f' x) :=
      indicator_of_mem (f' x).2 _
    simp_rw [h]
    exact hf.comp measurable_subtype_coe.subtype_mk

private inductive SourceRow (k : ℕ)
  | old (i j : Fin k) (different : i ≠ j)
  | fresh (i : Fin k)
  | separate
  | same
  | branch

private def SourceRow.input {v k : ℕ} : SourceRow k → AddressChoice v → AddressChoice v → ℝ → WithinMove v k
  | .old i j h, _, _, _ => .oldPair i j h
  | .fresh i, a, _, _ => .oldFresh i a
  | .separate, a, b, _ => .separate a b
  | .same, a, _, _ => .same a
  | .branch, a, _, w => .branch a w

private def choiceOwner {v : ℕ} : AddressChoice v → Fin (v+1)
  | .inl i => i
  | .inr a => a.1

private theorem measurable_choiceOwner {v : ℕ} : Measurable (choiceOwner (v := v)) :=
  measurable_fun_sum measurable_id measurable_fst

private theorem measurable_sampledChoice {v : ℕ} : Measurable (sampledChoice (v := v)) :=
  measurable_fun_sum measurable_const measurable_const

private theorem choiceAddress_owner {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (a : AddressChoice v) :
    (choiceAddress D T a).1 = choiceOwner a := by cases a <;> rfl

private theorem measurable_legalRankFamily {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hl : ∀ i, Measurable (fun x => (T x).level i))
    (hp : ∀ i, Measurable (fun x => (T x).level ((T x).parent i))) :
    MeasurableSet {z : I × AddressChoice v | legalChoice D (T z.1) z.2} := by
  let p := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  let S := {z : I × AddressChoice v | legalChoice D (T z.1) z.2}
  suffices h : MeasurableSet (p.symm ⁻¹' S) by
    have e : p ⁻¹' (p.symm ⁻¹' S) = S := by ext x; simp
    change MeasurableSet S
    exact e ▸ p.measurable h
  apply measurableSet_sum_iff.mpr
  constructor
  · exact MeasurableSet.univ
  · have hi' : Measurable (fun z : I × Fin (v+1) => (T z.1).level z.2) :=
      measurable_from_prod_countable_left hl
    have hj' : Measurable (fun z : I × Fin (v+1) => (T z.1).level ((T z.1).parent z.2)) :=
      measurable_from_prod_countable_left hp
    have hmap : Measurable (fun z : I × (Fin (v+1) × ℝ) => (z.1,z.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have hi := hi'.comp hmap
    have hj := hj'.comp hmap
    have hw : Measurable (fun z : I × (Fin (v+1) × ℝ) => freeQuantile D z.2.2) :=
      (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp measurable_snd.snd
    exact (measurable_snd.snd measurableSet_Ioo).inter ((measurableSet_eq_fun hw hi).union
      ((measurableSet_lt (measurable_subtype_coe.comp hj) (measurable_subtype_coe.comp hw)).inter
        (measurableSet_lt (measurable_subtype_coe.comp hw) (measurable_subtype_coe.comp hi))))

private theorem measurable_legalInput {I : Type} [MeasurableSpace I] {v k : ℕ} (D : Trial)
    (T : I → MarkedSkeleton v k) (row : SourceRow k)
    (hl : ∀ i, Measurable (fun x => (T x).level i))
    (hp : ∀ i, Measurable (fun x => (T x).level ((T x).parent i)))
    {a b : I → AddressChoice v} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    MeasurableSet {x | LegalMove D (T x) (row.input (a x) (b x) (w x))} := by
  have hlegal := measurable_legalRankFamily D T hl hp
  have hA := (measurable_id.prodMk ha) hlegal
  have hB := (measurable_id.prodMk hb) hlegal
  cases row with
  | old => exact MeasurableSet.univ
  | fresh => exact hA
  | separate => exact hA.inter hB
  | same => exact hA
  | branch => exact hA.inter ((hw measurableSet_Ioo).inter
      (measurableSet_lt (measurable_subtype_coe.comp
        ((measurable_choiceLevel D T hl).comp (measurable_id.prodMk ha)))
        (measurable_subtype_coe.comp ((QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw))))

private abbrev Landmark (v : ℕ) := Fin (v+1) ⊕ Fin 5

private def landmarksOf {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a b : AddressChoice v) (w : ℝ) : Landmark v → Level :=
  Sum.elim T.level ![0,1,(choiceAddress D T a).2,(choiceAddress D T b).2,freeQuantile D w]

private theorem measurable_landmarksOf {I : Type} [MeasurableSpace I] {v k : ℕ} (D : Trial)
    (T : I → MarkedSkeleton v k) (hl : ∀ i, Measurable (fun x => (T x).level i))
    {a b : I → AddressChoice v} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) (i : Landmark v) :
    Measurable (fun x => landmarksOf D (T x) (a x) (b x) (w x) i) := by
  cases i with
  | inl i => exact hl i
  | inr i =>
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact (measurable_choiceLevel D T hl).comp (measurable_id.prodMk ha)
    · exact (measurable_choiceLevel D T hl).comp (measurable_id.prodMk hb)
    · exact (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw

private abbrev MoveKey (v : ℕ) :=
  ((Fin (v+1) × Bool) × (Fin (v+1) × Bool)) × (Landmark v → Landmark v → Bool)

private def moveKey {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (a b : AddressChoice v) (w : ℝ) : MoveKey v :=
  (((choiceOwner a,sampledChoice a),(choiceOwner b,sampledChoice b)),
    fun i j => decide (landmarksOf D T a b w i ≤ landmarksOf D T a b w j))

private theorem measurable_moveKey {I : Type} [MeasurableSpace I] {v k : ℕ} (D : Trial)
    (T : I → MarkedSkeleton v k) (hl : ∀ i, Measurable (fun x => (T x).level i))
    {a b : I → AddressChoice v} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    Measurable (fun x => moveKey D (T x) (a x) (b x) (w x)) := by
  refine (((measurable_choiceOwner.comp ha).prodMk (measurable_sampledChoice.comp ha)).prodMk
    ((measurable_choiceOwner.comp hb).prodMk (measurable_sampledChoice.comp hb))).prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  classical
  have M : Measurable (fun x => if landmarksOf D (T x) (a x) (b x) (w x) i ≤
      landmarksOf D (T x) (a x) (b x) (w x) j then true else false) := Measurable.ite
    (measurableSet_le (measurable_landmarksOf D T hl ha hb hw i)
      (measurable_landmarksOf D T hl ha hb hw j))
    (measurable_const (a := true)) (measurable_const (a := false))
  convert M using 1
  funext x
  by_cases h : landmarksOf D (T x) (a x) (b x) (w x) i ≤ landmarksOf D (T x) (a x) (b x) (w x) j <;>
    simp [h]

private theorem order_from_key {v k : ℕ} {D : Trial} {T U : MarkedSkeleton v k}
    {a b c d : AddressChoice v} {w r : ℝ} (h : moveKey D T a b w = moveKey D U c d r)
    (i j : Landmark v) :
    landmarksOf D T a b w i ≤ landmarksOf D T a b w j ↔
      landmarksOf D U c d r i ≤ landmarksOf D U c d r j := by
  have e := congrArg (fun q : MoveKey v => q.2 i j) h
  exact decide_eq_decide.1 e

private def HistoryMatch.fixed {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (he : ∀ i, e (H.skeleton.level i) = H.skeleton.level i) : HistoryMatch H H e where
  tree := ⟨Equiv.refl _,fun i => (he i).symm,fun _ _ => Iff.rfl⟩
  spin := Equiv.refl _
  terminal := fun _ => rfl
  nextMark := rfl
  marks := by
    rw [List.map_map]
    rfl

private abbrev MoveCell {I : Type} {v k : ℕ} (D : Trial) (T : I → MarkedSkeleton v k)
    (a b : I → AddressChoice v) (w : I → ℝ) (c : MoveKey v) :=
  {x : I // moveKey D (T x) (a x) (b x) (w x) = c}

private theorem measurable_on_moveCells {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k) (hl : ∀ i, Measurable (fun x => (T x).level i))
    {a b : I → AddressChoice v} {w : I → ℝ} (ha : Measurable a) (hb : Measurable b) (hw : Measurable w)
    (f : I → ℝ)
    (h : ∀ (c : MoveKey v) (x₀ : MoveCell D T a b w c)
      (e : MoveCell D T a b w c → Level ≃o Level),
      (∀ x i, e x (landmarksOf D (T x₀) (a x₀) (b x₀) (w x₀) i) =
        landmarksOf D (T x) (a x) (b x) (w x) i) →
      (∀ l, Measurable (fun x => e x l)) →
      Measurable (fun x : MoveCell D T a b w c => f x)) :
    Measurable f := by
  apply measurable_by_countable_fibers _ (measurable_moveKey D T hl ha hb hw)
  intro c
  by_cases hn : Nonempty (MoveCell D T a b w c)
  · obtain ⟨x₀⟩ := hn
    let g (x : MoveCell D T a b w c) := landmarksOf D (T x) (a x) (b x) (w x)
    obtain ⟨e, he, hm⟩ := interpolateLevels (g x₀) g
      (fun i => (measurable_landmarksOf D T hl ha hb hw i).comp measurable_subtype_coe)
      (fun x i j => order_from_key (x₀.2.trans x.2.symm) i j)
      (.inr 0) (.inr 1) rfl rfl (fun _ => rfl) (fun _ => rfl)
    exact h c x₀ e he hm
  · let _ : IsEmpty (MoveCell D T a b w c) := not_nonempty_iff.mp hn
    intro s _
    rw [show (fun x : MoveCell D T a b w c => f x) ⁻¹' s = ∅ from Set.eq_empty_iff_forall_notMem.mpr (fun x _ => isEmptyElim x)]
    exact MeasurableSet.empty

private theorem moveKey_left {v k : ℕ} {D : Trial} {T U : MarkedSkeleton v k}
    {a b c d : AddressChoice v} {w r : ℝ} (h : moveKey D T a b w = moveKey D U c d r) :
    choiceOwner a = choiceOwner c ∧ sampledChoice a = sampledChoice c :=
  ⟨congrArg (fun x : MoveKey v => x.1.1.1) h,congrArg (fun x : MoveKey v => x.1.1.2) h⟩

private theorem moveKey_right {v k : ℕ} {D : Trial} {T U : MarkedSkeleton v k}
    {a b c d : AddressChoice v} {w r : ℝ} (h : moveKey D T a b w = moveKey D U c d r) :
    choiceOwner b = choiceOwner d ∧ sampledChoice b = sampledChoice d :=
  ⟨congrArg (fun x : MoveKey v => x.1.2.1) h,congrArg (fun x : MoveKey v => x.1.2.2) h⟩

private theorem rebasedChoice {k l n : ℕ} {H : HistoryTree k} {J : HistoryTree l} {Z : HistoryTree n}
    {e f m : Level ≃o Level} (C : HistoryMatch H J e) (B : HistoryMatch H Z f)
    (hl : ∀ i, m (e (H.skeleton.level i)) = f (H.skeleton.level i)) (D : Trial)
    {a b : AddressChoice H.vertices} (hi : choiceOwner a = choiceOwner b)
    (hs : sampledChoice a = sampledChoice b)
    (ht : m (choiceAddress D (retimeSkeleton H.skeleton e) a).2 =
      (choiceAddress D (retimeSkeleton H.skeleton f) b).2) :
    MoveChoiceMatch D (C.rebase B m hl) (C.leafRankEquiv a) (B.leafRankEquiv b) := by
  have owner {g : Level ≃o Level} {j : ℕ} {X : HistoryTree j} (E : HistoryMatch H X g)
      (c : AddressChoice H.vertices) :
      (choiceAddress D X.skeleton (E.leafRankEquiv c)).1 = E.tree.vertex (choiceOwner c) := by
    cases c <;> rfl
  have kind {g : Level ≃o Level} {j : ℕ} {X : HistoryTree j} (E : HistoryMatch H X g)
      (c : AddressChoice H.vertices) : sampledChoice (E.leafRankEquiv c) = sampledChoice c := by
    cases c <;> rfl
  refine ⟨Prod.ext ?_ ?_, (kind C a).trans (hs.trans (kind B b).symm)⟩
  · change (C.rebase B m hl).tree.vertex (choiceAddress D J.skeleton (C.leafRankEquiv a)).1 = _
    rw [owner,owner,← hi]
    simp [HistoryMatch.rebase]
  · change m (choiceAddress D J.skeleton (C.leafRankEquiv a)).2 =
      (choiceAddress D Z.skeleton (B.leafRankEquiv b)).2
    rw [C.choiceLevel_eq,B.choiceLevel_eq,ht]

private theorem rebasedMove {k l n : ℕ} {H : HistoryTree k} {J : HistoryTree l} {Z : HistoryTree n}
    {e f m : Level ≃o Level} (C : HistoryMatch H J e) (B : HistoryMatch H Z f)
    (hl : ∀ i, m (e (H.skeleton.level i)) = f (H.skeleton.level i)) (D : Trial)
    (row : SourceRow k) {a b c d : AddressChoice H.vertices} {r s : ℝ}
    (ha : MoveChoiceMatch D (C.rebase B m hl) (C.leafRankEquiv a) (B.leafRankEquiv c))
    (hb : MoveChoiceMatch D (C.rebase B m hl) (C.leafRankEquiv b) (B.leafRankEquiv d))
    (hw : m (freeQuantile D r) = freeQuantile D s) :
    MoveMatch D (C.rebase B m hl) (C.move (row.input a b r)) (B.move (row.input c d s)) := by
  have he (i : Fin k) : (C.rebase B m hl).spin (C.spin i) = B.spin i := by simp [HistoryMatch.rebase]
  cases row with
  | old i j ne =>
    simpa only [HistoryMatch.move, SourceRow.input, he] using
      MoveMatch.old (D := D) (C := C.rebase B m hl) (C.spin i) (C.spin j) (C.spin.injective.ne ne)
  | fresh i =>
    simpa only [HistoryMatch.move, SourceRow.input, he] using MoveMatch.fresh (C.spin i) ha
  | separate => exact .separate ha hb
  | same => exact .same ha
  | branch => exact .branch ha hw

private theorem ae_rankChoice {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (hk : 0 < k) :
    ∀ᵐ b ∂addressRankMeasure D T, legalChoice D T b :=
  (addressRankMeasureLaw D v k T hk).2.1

private theorem ae_freeRank (D : Trial) : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) :=
  ae_restrict_mem measurableSet_Ioo

private theorem rankEval_congr {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (hk : 0 < k)
    {f g : WithinMove v k → ℝ} (h : ∀ u, LegalMove D T u → f u = g u) :
    rankedSourceEvaluation D T (singleForkWithinTests f) =
      rankedSourceEvaluation D T (singleForkWithinTests g) := by
  classical
  let ν := addressRankMeasure D T
  have hν := ae_rankChoice D T hk
  have old (i j : Fin k) : (singleForkWithinTests f).oldPair i j = (singleForkWithinTests g).oldPair i j := by
    by_cases he : i ≠ j
    · simp only [singleForkWithinTests, dite_eq_left he]
      exact h (.oldPair i j he) trivial
    · have hij : i = j := not_ne_iff.mp he
      subst j
      simp [singleForkWithinTests]
  have fr (i : Fin k) :
      (∫ a, f (.oldFresh i a) ∂ν) = ∫ a, g (.oldFresh i a) ∂ν :=
    integral_congr_ae (hν.mono (fun _ ha => h _ ha))
  have sep :
      (∫ a, (∫ b, f (.separate a b) ∂ν) ∂ν) = ∫ a, (∫ b, g (.separate a b) ∂ν) ∂ν :=
    integral_congr_ae (hν.mono (fun _ ha => integral_congr_ae (hν.mono (fun _ hb => h _ ⟨ha,hb⟩))))
  have same :
      (∫ a, cdf D (choiceAddress D T a).2 * f (.same a) ∂ν) =
        ∫ a, cdf D (choiceAddress D T a).2 * g (.same a) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hν] with a ha using congrArg (_ * ·) (h (.same a) ha)
  have branch :
      (∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
        f (.branch a w) ∂freeRanks D.s) ∂ν) =
      ∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
        g (.branch a w) ∂freeRanks D.s) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hν] with a ha
    apply integral_congr_ae
    have hm : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
    filter_upwards [ae_restrict_mem (μ := freeRanks D.s) hm,
      ae_restrict_of_ae (s := {w | (choiceAddress D T a).2 < freeQuantile D w}) (ae_freeRank D)]
      with b hb hw using h (.branch a b) ⟨ha,hw,hb⟩
  simp only [ν] at fr sep same branch
  unfold rankedSourceEvaluation
  simp only [old]
  simp only [singleForkWithinTests, fr, sep, same, branch]

private theorem rankSections_of_inputs {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) (f : WithinMove v k → ℝ)
    (h : ∀ {I : Type} [MeasurableSpace I] (row : SourceRow k)
      {a b : I → AddressChoice v} {w : I → ℝ},
      Measurable a → Measurable b → Measurable w →
      Measurable (legalValue {x | LegalMove D T (row.input (a x) (b x) (w x))}
        (fun x => f (row.input (a x) (b x) (w x))))) :
    SKUpper.Marked.RankedSourceSections D T (singleForkWithinTests f) := by
  classical
  let ν := addressRankMeasure D T
  let _ := Marked.finite_addressRankMeasure D T
  let _ := Marked.freeRanks_finite D
  have hν := ae_rankChoice D T hk
  have hB : Measurable (fun a => cdf D (choiceAddress D T a).2) :=
    (Paper.parisiCDF_measurable D.profile.val).comp
      (measurable_subtype_coe.comp ((measurable_choiceAddress D T).snd))
  have hlegal : MeasurableSet {a | legalChoice D T a} := measurable_legalChoice D T
  refine ⟨fun i => ?_,?_,?_,?_,measurable_const.aestronglyMeasurable⟩
  · have hA := h (.fresh i) (a := id) (b := fun _ => .inl 0) (w := fun _ => 0)
      measurable_id measurable_const measurable_const
    apply hA.aestronglyMeasurable.congr
    filter_upwards [hν] with a ha
    simp [legalValue, SourceRow.input, LegalMove, ha, singleForkWithinTests]
  · have hA := h .separate (a := Prod.fst) (b := Prod.snd) (w := fun _ => 0)
      measurable_fst measurable_snd measurable_const
    apply hA.aestronglyMeasurable.congr
    have hh : ∀ᵐ z ∂ν.prod ν, legalChoice D T z.1 ∧ legalChoice D T z.2 :=
      (Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : AddressChoice v × AddressChoice v |
        legalChoice D T z.1 ∧ legalChoice D T z.2} from
          (measurable_fst hlegal).inter (measurable_snd hlegal))).2
        (hν.mono fun a ha => hν.mono fun b hb => And.intro ha hb)
    filter_upwards [hh] with z hz
    simp [legalValue, SourceRow.input, LegalMove, hz, singleForkWithinTests, Function.uncurry]
  · have hA := h .same (a := id) (b := fun _ => .inl 0) (w := fun _ => 0)
      measurable_id measurable_const measurable_const
    apply (hB.mul hA).aestronglyMeasurable.congr
    filter_upwards [hν] with a ha
    simp [legalValue, SourceRow.input, LegalMove, ha, singleForkWithinTests, Pi.mul_apply]
  · have hA := h .branch (a := Prod.fst) (b := fun _ => .inl 0) (w := Prod.snd)
      measurable_fst measurable_const measurable_snd
    apply hA.aestronglyMeasurable.congr
    have hh : ∀ᵐ z ∂ν.prod (freeRanks D.s), legalChoice D T z.1 ∧ z.2 ∈ Ioo 0 (1-D.s) :=
      (Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : AddressChoice v × ℝ |
        legalChoice D T z.1 ∧ z.2 ∈ Ioo 0 (1-D.s)} from
          (measurable_fst hlegal).inter (measurable_snd measurableSet_Ioo))).2
        (hν.mono fun a ha => (ae_freeRank D).mono fun b hb => And.intro ha hb)
    filter_upwards [hh] with z hz
    by_cases hc : (choiceAddress D T z.1).2 < freeQuantile D z.2
    · have hm : z ∈ {x : AddressChoice v × ℝ |
          LegalMove D T (SourceRow.branch.input x.1 (.inl 0) x.2)} := ⟨hz.1,hz.2,hc⟩
      dsimp only [legalValue]
      rw [indicator_of_mem hm, ite_eq_left hc]
      rfl
    · have hm : z ∉ {x : AddressChoice v × ℝ |
          LegalMove D T (SourceRow.branch.input x.1 (.inl 0) x.2)} := fun h => hc h.2.2
      dsimp only [legalValue]
      rw [indicator_of_notMem hm, ite_eq_right hc]

set_option backward.isDefEq.respectTransparency false in
private theorem finalPay_retimed {D : Trial} (A : ConnectedAppends D 2) (reuse : Bool)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {u₀ u : A.FirstChoice} {v₀ : A.SecondChoice u₀} {v : A.SecondChoice u}
    {e : Level ≃o Level}
    {C : HistoryMatch (u₀.apply A.first).after (u.apply A.first).after e}
    (M : AppendMatch C (v₀.apply (A.second u₀)) (v.apply (A.second u)))
    (hOld : ∀ i, C.spin ((u₀.apply A.first).keep.spin i) = (u.apply A.first).keep.spin i)
    (hFirst : C.spin (u₀.apply A.first).first = (u.apply A.first).first)
    (hSecond : C.spin (u₀.apply A.first).second = (u.apply A.first).second) :
    let X := A.summand u₀ v₀
    singleForkBothFreshPart A reuse u v =
      if sameDrawTest reuse (originName (X.history.testedOrigin X.first))
          (originName (X.history.testedOrigin X.second)) then
        pairPayment D clock (retimeOriginal X.history.original e) (X.pair 0 1)
      else 0 := by
  classical
  let X := A.summand u₀ v₀
  let Y := A.summand u v
  have mo (i : Fin 2) : M.after.spin (X.original i) = Y.original i := by
    change M.after.spin ((v₀.apply (A.second u₀)).keep.spin ((u₀.apply A.first).keep.spin i)) = _
    rw [M.old,hOld]
    rfl
  have mf : (M.after.spin X.first.1, M.after.spin X.first.2) = Y.first := by
    apply Prod.ext
    · change M.after.spin ((v₀.apply (A.second u₀)).keep.spin (u₀.apply A.first).first) = _
      rw [M.old,hFirst]
      rfl
    · change M.after.spin ((v₀.apply (A.second u₀)).keep.spin (u₀.apply A.first).second) = _
      rw [M.old,hSecond]
      rfl
  have ms : (M.after.spin X.second.1, M.after.spin X.second.2) = Y.second :=
    Prod.ext M.first M.second
  have hp (i : Fin 3) : (M.after.spin (X.pair 0 1 i).1,M.after.spin (X.pair 0 1 i).2) = Y.pair 0 1 i := by
    fin_cases i
    · exact Prod.ext (mo 0) (mo 1)
    · exact mf
    · exact ms
  have d (p : Fin X.arity × Fin X.arity) :
      originName (Y.history.testedOrigin (M.after.spin p.1,M.after.spin p.2)) =
        originName (X.history.testedOrigin p) := by
    rcases p with ⟨a,b⟩
    exact M.after.draw a b
  have hF := (congrArg (fun p : Fin Y.arity × Fin Y.arity =>
    originName (Y.history.testedOrigin p)) mf).symm.trans (d X.first)
  have hS := (congrArg (fun p : Fin Y.arity × Fin Y.arity =>
    originName (Y.history.testedOrigin p)) ms).symm.trans (d X.second)
  have hpay : pairPayment D clock (retimeOriginal X.history.original e) (X.pair 0 1) =
      pairPayment D clock Y.history.original (Y.pair 0 1) := by
    have he := M.after.retimedPay D clock mass (Nat.zero_lt_of_lt X.first.1.isLt) (X.pair 0 1)
    exact he.trans (congrArg _ (funext hp))
  rw [singleForkBothFresh_eq_payment A reuse clock u v]
  change (if sameDrawTest reuse (originName (Y.history.testedOrigin Y.first))
      (originName (Y.history.testedOrigin Y.second)) then pairPayment D clock Y.history.original (Y.pair 0 1)
    else 0) = _
  rw [hF,hS,hpay]

set_option maxHeartbeats 1000000 in
private theorem measurable_innerInput {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (reuse : Bool) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (base : A.FirstChoice) (u : I → A.FirstChoice)
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.first).after ((u x).apply A.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.first).keep.spin i) = ((u x).apply A.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.first).first = ((u x).apply A.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.first).second = ((u x).apply A.first).second)
    (row : SourceRow (base.apply A.first).arity)
    {a b : I → AddressChoice (base.apply A.first).after.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    let T (x : I) := retimeSkeleton (base.apply A.first).after.skeleton (e x)
    Measurable (legalValue {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
      (fun x => singleForkBothFreshPart A reuse (u x) ((C x).move (row.input (a x) (b x) (w x))))) := by
  classical
  let H := (base.apply A.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let L := {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
  have hl (i : Fin (H.vertices+1)) : Measurable (fun x => (T x).level i) := he (H.skeleton.level i)
  have hLset : MeasurableSet L :=
    measurable_legalInput D T row hl (fun i => hl (H.skeleton.parent i)) ha hb hw
  apply measurable_legalValue L hLset
  let Ta (x : L) := T x
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let v (x : L) : A.SecondChoice (u x) := (C x).move (row.input (aa x) (bb x) (ww x))
  apply measurable_on_moveCells D Ta (fun i => (hl i).comp measurable_subtype_coe)
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x => singleForkBothFreshPart A reuse (u x) (v x))
  intro c x₀ E hE hme
  let Q := MoveCell D Ta aa bb ww c
  have hTime (x : Q) (i : Fin (H.vertices+1)) :
      E x (e x₀.1 (H.skeleton.level i)) = e x.1 (H.skeleton.level i) := hE x (.inl i)
  let B (x : Q) := (C x₀.1).rebase (C x.1) (E x) (hTime x)
  have aMatch (x : Q) := moveKey_left (x₀.2.trans x.2.symm)
  have bMatch (x : Q) := moveKey_right (x₀.2.trans x.2.symm)
  have mv (x : Q) : MoveMatch D (B x) (v x₀.1) (v x.1) :=
    rebasedMove (C x₀.1) (C x.1) (hTime x) D row
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (aMatch x).1 (aMatch x).2 (hE x (.inr 2)))
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (bMatch x).1 (bMatch x).2 (hE x (.inr 3)))
      (hE x (.inr 4))
  have hv (x : L) : LegalMove D ((u x).apply A.first).after.skeleton (v x) :=
    ((C x).legalMove D _).2 x.property
  let M (x : Q) := Classical.choice (matchAppends (B x) _ _ (A.secondGeometry (u x₀.1))
    (A.secondGeometry (u x.1)) (mv x) (hv x₀.1) (hv x.1))
  let X := A.summand (u x₀.1) (v x₀.1)
  have eq (x : Q) :
      singleForkBothFreshPart A reuse (u x.1) (v x.1) =
        if sameDrawTest reuse (originName (X.history.testedOrigin X.first))
            (originName (X.history.testedOrigin X.second)) then
          pairPayment D clock (retimeOriginal X.history.original (E x)) (X.pair 0 1)
        else 0 := by
    have hi (i : Fin (base.apply A.first).arity) : (B x).spin ((C x₀.1).spin i) = (C x.1).spin i := by
      simp [B, HistoryMatch.rebase]
    apply finalPay_retimed A reuse clock mass (M x)
    · intro i
      rw [← hO x₀.1 i, hi, hO]
    · rw [← hL x₀.1, hi, hL]
    · rw [← hR x₀.1, hi, hR]
  change Measurable (fun x : Q => singleForkBothFreshPart A reuse (u x.1) (v x.1))
  simp_rw [eq]
  by_cases hs : sameDrawTest reuse (originName (X.history.testedOrigin X.first))
      (originName (X.history.testedOrigin X.second))
  · simp only [ite_eq_left hs]
    exact measurable_pairPayment D clock mass _ _ (fun x => E x ∘ X.history.original.level)
      (fun j => hme _) (fun x => (retimeOriginal _ (E x)).schedule)
  · simp only [ite_eq_right hs]
    exact measurable_const

set_option maxHeartbeats 1000000 in
private theorem measurable_integral_on_firstCell {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (reuse : Bool) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (base : A.FirstChoice) (u : I → A.FirstChoice)
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.first).after ((u x).apply A.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.first).keep.spin i) = ((u x).apply A.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.first).first = ((u x).apply A.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.first).second = ((u x).apply A.first).second) :
    Measurable (fun x => withinMoveIntegral (D := D) ((u x).apply A.first).after
      (singleForkBothFreshPart A reuse (u x))) := by
  classical
  let H := (base.apply A.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let f (x : I) (v : WithinMove H.vertices (base.apply A.first).arity) : ℝ :=
    if LegalMove D (T x) v then singleForkBothFreshPart A reuse (u x) ((C x).move v) else 0
  have meas {J : Type} [MeasurableSpace J] (g : J → I) (hg : Measurable g)
      (row : SourceRow (base.apply A.first).arity)
      {a b : J → AddressChoice H.vertices} {w : J → ℝ}
      (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
      Measurable (fun x => f (g x) (row.input (a x) (b x) (w x))) := by
    have hm := measurable_innerInput A reuse clock mass base (u ∘ g) (e ∘ g)
      (fun r => (he r).comp hg) (fun x => C (g x)) (fun x => hO (g x))
      (fun x => hL (g x)) (fun x => hR (g x)) row ha hb hw
    convert hm using 1
    funext x
    simp only [f, legalValue, indicator_apply, mem_ofPred_eq, T, H, Function.comp_apply]
  let bad : AddressChoice H.vertices := .inl 0
  have measF : MeasurableSourceFamily (fun x => singleForkWithinTests (f x)) := by
    refine ⟨?_,?_,?_,?_,?_,measurable_const⟩
    · intro i j
      by_cases h : i ≠ j
      · simp only [singleForkWithinTests, dite_eq_left h]
        exact meas id measurable_id (.old i j h) (a := fun _ => bad) (b := fun _ => bad)
          (w := fun _ => 0) measurable_const measurable_const measurable_const
      · simp only [singleForkWithinTests, dite_eq_right h]
        exact measurable_const
    · intro i
      exact meas Prod.fst measurable_fst (.fresh i) (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × AddressChoice H.vertices)
        Prod.fst measurable_fst .separate (a := fun z => z.2.1) (b := fun z => z.2.2)
        (w := fun _ => 0) measurable_snd.fst measurable_snd.snd measurable_const
    · exact meas Prod.fst measurable_fst .same (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × ℝ)
        Prod.fst measurable_fst .branch (a := fun z => z.2.1) (b := fun _ => bad)
        (w := fun z => z.2.2) measurable_snd.fst measurable_const measurable_snd.snd
  have hk : 0 < (base.apply A.first).arity := Nat.zero_lt_of_lt (base.apply A.first).first.isLt
  have eq (x : I) :
      withinMoveIntegral (D := D) ((u x).apply A.first).after (singleForkBothFreshPart A reuse (u x)) =
        rankedSourceEvaluation D (T x) (singleForkWithinTests (f x)) := by
    rw [(C x).integral_transport D]
    apply rankEval_congr D (T x) hk
    intro v hv
    simp only [Function.comp_apply, f, ite_eq_left hv]
  simp_rw [eq]
  have hm (i : Fin (H.vertices+1)) : Measurable (fun x => outgoingCount (T x) i) := by
    change Measurable (fun _ : I => outgoingCount H.skeleton i)
    exact measurable_const
  exact measurable_rankedEvaluation D hk T (fun i => he (H.skeleton.level i))
    (fun i => he (H.skeleton.level (H.skeleton.parent i))) hm _ measF

set_option maxHeartbeats 1000000 in
private theorem measurable_outerInput {I : Type} [MeasurableSpace I] {D : Trial}
    (A : ConnectedAppends D 2) (reuse : Bool) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (row : SourceRow 2)
    {a b : I → AddressChoice A.base.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    Measurable (legalValue {x | LegalMove D A.base.skeleton (row.input (a x) (b x) (w x))}
      (fun x =>
        let u := row.input (a x) (b x) (w x)
        withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A reuse u))) := by
  let L := {x | LegalMove D A.base.skeleton (row.input (a x) (b x) (w x))}
  let T (_ : I) := A.base.skeleton
  have hL : MeasurableSet L := measurable_legalInput D T row
    (fun i => measurable_const (a := A.base.skeleton.level i))
    (fun i => measurable_const (a := A.base.skeleton.level (A.base.skeleton.parent i))) ha hb hw
  apply measurable_legalValue L hL
  let TS (_ : L) := A.base.skeleton
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let u (x : L) : A.FirstChoice := row.input (aa x) (bb x) (ww x)
  apply measurable_on_moveCells D TS (fun i => measurable_const (a := A.base.skeleton.level i))
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x =>
      withinMoveIntegral (D := D) ((u x).apply A.first).after (singleForkBothFreshPart A reuse (u x)))
  intro c x₀ e he hme
  let Q := MoveCell D TS aa bb ww c
  let C (x : Q) := HistoryMatch.fixed A.base (e x) (fun i => he x (.inl i))
  have aMatch (x : Q) : MoveChoiceMatch D (C x) (aa x₀) (aa x) := by
    have hx := moveKey_left (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 2)),hx.2⟩
    change (choiceAddress D A.base.skeleton (aa x₀)).1 = (choiceAddress D A.base.skeleton (aa x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have bMatch (x : Q) : MoveChoiceMatch D (C x) (bb x₀) (bb x) := by
    have hx := moveKey_right (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 3)),hx.2⟩
    change (choiceAddress D A.base.skeleton (bb x₀)).1 = (choiceAddress D A.base.skeleton (bb x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have um (x : Q) : MoveMatch D (C x) (u x₀.1) (u x.1) := by
    have hq : e x (freeQuantile D (ww x₀)) = freeQuantile D (ww x) := he x (.inr 4)
    cases row
    · exact .old _ _ _
    · exact .fresh _ (aMatch x)
    · exact .separate (aMatch x) (bMatch x)
    · exact .same (aMatch x)
    · exact .branch (aMatch x) hq
  let P (x : Q) := Classical.choice (matchAppends (C x) A.first A.first A.firstGeometry A.firstGeometry
    (um x) x₀.1.property x.1.property)
  exact measurable_integral_on_firstCell A reuse clock mass (u x₀.1) (fun x : Q => u x.1)
    e hme (fun x => (P x).after) (fun x i => (P x).old i) (fun x => (P x).first) (fun x => (P x).second)

end SKUpper

public theorem SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.main :
    SKUpper.Marked.SingleForkMaskedOuterSectionsV4 := by
  intro D K tag htag hD q _ choices realized reuse
  have hclock : SKUpper.VarianceClockGeometry D ∧ SKUpper.VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact SKUpper.Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact SKUpper.Marked.trialVarianceTransportV4 D K .middle hD
  let A := (SKUpper.Marked.singleForkRealizedAppendsV4 q choices realized).val
  apply SKUpper.rankSections_of_inputs D A.base.skeleton (by decide)
  intro I _ row a b w ha hb hw
  exact SKUpper.measurable_outerInput A reuse hclock.1 hclock.2 row ha hb hw
