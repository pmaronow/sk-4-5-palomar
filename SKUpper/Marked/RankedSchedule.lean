module
public import SKUpper.Marked.GenealogyIndependent
public import SKUpper.Marked.ScheduledRecords
public import SKUpper.Marked.SubdivisionSchedule

@[expose] public section
noncomputable section

open FourPapersCommon MeasureTheory ProbabilityTheory QuantitativePaper Set

namespace SKUpper

theorem measurable_extendedMean (D : Trial) : Measurable (extendedMean D) := by
  classical
  have anchorClosed : IsClosed (clockAnchors D) :=
    (((freeMeasure D).isClosed_support.isCompact).image continuous_subtype_val).isClosed.union
      ((finite_singleton (1 : ℝ)).insert 0).isClosed
  have anchorMeasurable : Measurable (anchorMean D) := by
    have overlapMeasurable :
        Measurable (fun x : ℝ => expectedSelfOverlap D (projIcc 0 1 zero_le_one x)) :=
      ((QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp continuous_projIcc).measurable
    unfold anchorMean
    exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const
      (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const overlapMeasurable)
  have leftMono : Monotone (fun q : Level => sSup (clockAnchors D ∩ Iic (q : ℝ))) := by
    intro a b hab
    change (a : ℝ) ≤ (b : ℝ) at hab
    have bound : BddAbove (clockAnchors D ∩ Iic (b : ℝ)) :=
      ⟨b, fun _ hx => hx.2⟩
    have nonempty : (clockAnchors D ∩ Iic (a : ℝ)).Nonempty :=
      ⟨0, by simp [clockAnchors], a.property.1⟩
    apply csSup_le_csSup bound nonempty
    exact fun x hx => ⟨hx.1, hx.2.trans hab⟩
  have rightMono : Monotone (fun q : Level => sInf (clockAnchors D ∩ Ici (q : ℝ))) := by
    intro a b hab
    change (a : ℝ) ≤ (b : ℝ) at hab
    have bound : BddBelow (clockAnchors D ∩ Ici (a : ℝ)) :=
      ⟨a, fun _ hx => hx.2⟩
    have nonempty : (clockAnchors D ∩ Ici (b : ℝ)).Nonempty :=
      ⟨1, by simp [clockAnchors], b.property.2⟩
    apply csInf_le_csInf bound nonempty
    exact fun x hx => ⟨hx.1, hab.trans hx.2⟩
  have left := leftMono.measurable
  have right := rightMono.measurable
  have level : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  unfold extendedMean
  exact Measurable.ite (level anchorClosed.measurableSet) (anchorMeasurable.comp level)
    ((anchorMeasurable.comp left).add
      (((level.sub left).div (right.sub left)).mul
        ((anchorMeasurable.comp right).sub (anchorMeasurable.comp left))))

namespace Subdivision

theorem measurableSet_splitCut {I : Type} [MeasurableSpace I] {level : I → ℕ → Level}
    (hlevel : ∀ j, Measurable (fun i => level i j)) (n : ℕ)
    {q : I → Level} (hq : Measurable q) :
    MeasurableSet {i | level i (n + 1) < q i ∧ q i ≤ level i n} := by
  change MeasurableSet {i | (level i (n + 1) : ℝ) < (q i : ℝ) ∧ (q i : ℝ) ≤ (level i n : ℝ)}
  exact (measurableSet_lt (measurable_subtype_coe.comp (hlevel (n + 1)))
    (measurable_subtype_coe.comp hq)).inter (measurableSet_le (measurable_subtype_coe.comp hq)
      (measurable_subtype_coe.comp (hlevel n)))

theorem measurable_splitSchedule {I : Type} [MeasurableSpace I] {level : I → ℕ → Level}
    (hlevel : ∀ j, Measurable (fun i => level i j)) (n : ℕ)
    {q : I → Level} (hq : Measurable q) (j : ℕ) :
    Measurable (fun i => splitSchedule (level i) n (q i) j) := by
  by_cases hj : j ≤ n
  · simpa [splitSchedule, hj] using hlevel j
  · by_cases he : j = n + 1
    · simpa [splitSchedule, hj, he] using hq
    · simpa [splitSchedule, hj, he] using hlevel (j - 1)

end Subdivision

namespace Marked

set_option maxHeartbeats 1200000 in

theorem measurable_graftValue_on_schedule {I : Type} [MeasurableSpace I] {k : ℕ}
    (hrow : RowKernelStatement) (D : Trial) (ζ : Fin 2 → Level)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (color : Fin 2)
    (G : Graft k) (P : (Fin k → Configuration ((D.N - 1) + 2)) → ℝ)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun i => q i j))
    (hSchedule : ∀ i, Antitone (q i) ∧ q i 0 = 1 ∧ q i G.depth = 0) :
    Measurable (fun i => graftValue D ζ color { G with level := q i, schedule := hSchedule i } P) := by
  let n := D.N - 1
  let m := n + 2
  let R := twoProbeRow D ζ
  let site : Fin m := ⟨n + color.val, by omega⟩
  let spin (a : SpinAddress G.tree) (y : RawSample m G.tree) : Configuration m := spinAt a y.2
  let rest (s t : Configuration m) : ℝ :=
    overlap n (fun i => s ⟨i.val, by omega⟩) (fun i => t ⟨i.val, by omega⟩)
  let sign (s : Configuration m) : ℝ := Paper.spinSign (s site)
  let meetIndex := observationCommonLevel G.tree G.first G.second
  let Z (z : I × RawSample m G.tree) : ℝ :=
    P (fun i => spin (G.original i) z.2) *
      (sign (spin G.first z.2) * sign (spin G.second z.2)) *
      (rest (spin G.first z.2) (spin G.second z.2) - extendedMean D (q z.1 meetIndex))
  have hspin (a : SpinAddress G.tree) : Measurable (fun z : I × RawSample m G.tree => spin a z.2) :=
    (measurable_observationLeafSpin G.tree a).comp measurable_snd.snd
  have htest : Measurable (fun z : I × RawSample m G.tree => P (fun i => spin (G.original i) z.2)) :=
    (measurable_of_countable P).comp (Measurable.of_eval fun i => hspin (G.original i))
  have hsign (a : SpinAddress G.tree) :
      Measurable (fun z : I × RawSample m G.tree => sign (spin a z.2)) :=
    (measurable_of_countable sign).comp (hspin a)
  have hrest : Measurable (fun z : I × RawSample m G.tree => rest (spin G.first z.2) (spin G.second z.2)) :=
    (measurable_of_countable (Function.uncurry rest)).comp ((hspin G.first).prodMk (hspin G.second))
  have hmean := (measurable_extendedMean D).comp ((hq meetIndex).comp
    (measurable_fst : Measurable (Prod.fst : I × RawSample m G.tree → I)))
  have hZ : Measurable Z := (htest.mul ((hsign G.first).mul (hsign G.second))).mul (hrest.sub hmean)
  let K : Kernel I (RawSample m G.tree) := ⟨_, scheduledRawLaw R hr q hq G.tree⟩
  letI : IsMarkovKernel K := ⟨fun i => by
    obtain ⟨anti, first, last⟩ := hSchedule i
    exact (hrow m R hr).2.2.2.2.2.2.2 G.depth (q i) G.tree first anti last⟩
  change Measurable (fun i => ∫ y, Z (i, y) ∂K i)
  exact (hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem measurable_independentPairGraftValue (hrow : RowKernelStatement) (D : Trial) (ζ : Fin 2 → Level)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (color : Fin 2) :
    Measurable (fun w =>
      graftValue D ζ color
        (pairGraft (IndependentGenealogy.pair (freeQuantile D w) w).history.original) (fun _ => 1)) := by
  let q (w : ℝ) := IndependentGenealogy.schedule (freeQuantile D w)
  let hs (w : ℝ) : Antitone (q w) :=
    (IndependentGenealogy.pair (freeQuantile D w) w).native.choose
  let orig (w : ℝ) : OriginalTree 2 :=
    ⟨2, IndependentGenealogy.tree, q w, ⟨hs w, rfl, rfl⟩, IndependentGenealogy.labels⟩
  have he (w : ℝ) : (IndependentGenealogy.pair (freeQuantile D w) w).history.original = orig w :=
    (IndependentGenealogy.pair (freeQuantile D w) w).native.choose_spec
  have hq (j : ℕ) : Measurable (fun w => q w j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
    | j + 2 => exact measurable_const
  simp_rw [he]
  exact measurable_graftValue_on_schedule hrow D ζ hr color (pairGraft (orig 0)) (fun _ => 1) q hq
    (fun w => ⟨hs w, rfl, rfl⟩)

theorem measurable_rankedSource_independent {k : ℕ} (hrow : RowKernelStatement) (D : Trial) {H : HistoryTree k}
    (A : AddressedSource D H)
    (hA : A.independent = fun w => (IndependentGenealogy.pair (freeQuantile D w) w).history)
    (ζ : Fin 2 → Level) (hr : AdmissibleRow (twoProbeRow D ζ)) (color : Fin 2)
    (P : (Fin k → Configuration ((D.N - 1) + 2)) → ℝ) :
    Measurable (rankedSourceTests D A ζ color P).independent := by
  simpa only [rankedSourceTests, hA] using
    (measurable_independentPairGraftValue hrow D ζ hr color).const_mul (originalTestValue D ζ H.original P)

end Marked
end SKUpper
