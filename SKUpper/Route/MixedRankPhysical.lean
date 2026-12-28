module
public import SKUpper.Assemblies.III.SingleForkMixedPartsV4
import SKUpper.Assemblies.VI.ReservedCanonicalPhysicalObservationV10
import SKUpper.Assemblies.VI.ReservedClassPhysicalScheduleV5
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

open private expectedSelfOverlap_measurableV6 jointEnteringSelf_measurableV6
  from SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
open private physicalPairPart_abs_leV4 realIntegral_abs_le_of_prob
  from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public def mixedObservedLaw (D : Trial) {k : ℕ} (G : OriginalTree k)
    (p : Fin 3 → Fin k × Fin k) : Measure (ObservedTreeSample D.N k 3) :=
  observedTreeLaw (physicalRow D) G (fun i => (p i).1) (fun i => pairMeet G (p i))

@[expose] public def mixedPartValue (D : Trial) {k : ℕ} (G : OriginalTree k)
    (p : Fin 3 → Fin k × Fin k) (part : SingleForkMixedPartV4)
    (y : ObservedTreeSample D.N k 3) : ℝ :=
  let first (a : OverlapPart) := physicalPairPart D G (p 1) y.1 y.2.1 (y.2.2 1) a
  let second (b : OverlapPart) := physicalPairPart D G (p 2) y.1 y.2.1 (y.2.2 2) b
  match part with
  | .bothPrefixes => first .prefix * second .prefix
  | .oneThermal => first .prefix * second .thermal + first .thermal * second .prefix
  | .bothThermal => first .thermal * second .thermal

@[expose] public def mixedMomentOnTree (D : Trial) {k : ℕ} (G : OriginalTree k)
    (p : Fin 3 → Fin k × Fin k) (part : SingleForkMixedPartV4) : ℝ :=
  ∫ y, mixedPartValue D G p part y ∂mixedObservedLaw D G p

public theorem mixedMomentOnTree_eq_summand (D : Trial) {H : HistoryTree 2}
    (X : ConnectedSummand H) (part : SingleForkMixedPartV4) :
    mixedMomentOnTree D X.history.original (X.pair 0 1) part =
      singleForkPartMomentV4 D X part := by
  have hl : mixedObservedLaw D X.history.original (X.pair 0 1) = physicalSummandLaw D X 0 1 := by
    unfold mixedObservedLaw physicalSummandLaw
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  rw [mixedMomentOnTree, hl, singleForkPartMomentV4]
  cases part <;> rfl

private theorem measurable_mixedPartValue {I : Type} [MeasurableSpace I] (D : Trial) {k : ℕ}
    (G : I → OriginalTree k) (p : Fin 3 → Fin k × Fin k)
    (hMeet : ∀ i, Measurable (fun x => pairMeet (G x) (p i))) (part : SingleForkMixedPartV4) :
    Measurable (fun z : I × ObservedTreeSample D.N k 3 => mixedPartValue D (G z.1) p part z.2) := by
  let Ω := I × ObservedTreeSample D.N k 3
  have field (i : Fin 3) : Measurable (fun z : Ω => z.2.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.snd
  have spin (j : Fin k) : Measurable (fun z : Ω => z.2.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.fst
  have partPay (i : Fin 3) (a : OverlapPart) :
      Measurable (fun z : Ω => physicalPairPart D (G z.1) (p i) z.2.1 z.2.2.1 (z.2.2.2 i) a) := by
    have level := (hMeet i).comp (measurable_fst : Measurable (Prod.fst : Ω → I))
    have entering := (jointEnteringSelf_measurableV6 D).comp
      (level.prodMk (measurable_snd.fst.prodMk (field i)))
    have mean := (expectedSelfOverlap_measurableV6 D).comp level
    have endPay := (measurable_of_finite (fun st : Configuration D.N × Configuration D.N =>
      overlap D.N st.1 st.2)).comp ((spin (p i).1).prodMk (spin (p i).2))
    cases a
    · exact entering.sub mean
    · exact endPay.sub entering
  cases part
  · exact (partPay 1 .prefix).mul (partPay 2 .prefix)
  · exact ((partPay 1 .prefix).mul (partPay 2 .thermal)).add
      ((partPay 1 .thermal).mul (partPay 2 .prefix))
  · exact (partPay 1 .thermal).mul (partPay 2 .thermal)

public theorem measurable_mixedMomentOnTree {I : Type} [MeasurableSpace I] (D : Trial) {k : ℕ}
    (G : OriginalTree k) (q : I → ℕ → Level)
    (hq : ∀ i, Measurable (fun x => q x i))
    (valid : ∀ x, Antitone (q x) ∧ q x 0 = 1 ∧ q x G.depth = 0)
    (p : Fin 3 → Fin k × Fin k) (part : SingleForkMixedPartV4) :
    Measurable (fun x => mixedMomentOnTree D {G with level := q x, schedule := valid x} p part) := by
  let J (x : I) : OriginalTree k := {G with level := q x, schedule := valid x}
  have hm (i : Fin 3) : Measurable (fun x => pairMeet (J x) (p i)) :=
    hq (observationCommonLevel G.tree (G.labels (p i).1) (G.labels (p i).2))
  exact measurable_observedTreeIntegralOnScheduleV5 (physicalRow D) (physicalSourceRow_admissible D)
    Marked.normalizedRowLawsV3.1 G.tree G.labels q hq valid (fun i => (p i).1)
    (fun x i => pairMeet (J x) (p i)) hm _ (measurable_mixedPartValue D J p hm part)

private theorem mixedMeet_relabel {k l : ℕ} (G : OriginalTree k) (J : OriginalTree l)
    (e : Fin k ≃ Fin l) (hm : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j)) (p : Fin k × Fin k) :
    pairMeet G p = pairMeet J (Prod.map e e p) := by
  rcases p with ⟨i,j⟩
  exact hm i j

set_option backward.isDefEq.respectTransparency false in
private theorem mixedObservedLaw_relabel (D : Trial) {k l : ℕ} (G : OriginalTree k)
    (J : OriginalTree l) (e : Fin k ≃ Fin l) (p : Fin 3 → Fin k × Fin k)
    (hm : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j)) :
    (mixedObservedLaw D J (fun i => Prod.map e e (p i))).map (reservedObservedRelabelV6 e) =
      mixedObservedLaw D G p := by
  let path (i : Fin 3) := (p i).1
  let mark (i : Fin 3) := pairMeet G (p i)
  have hmark : mark = fun i => pairMeet J (Prod.map e e (p i)) :=
    funext (fun i => mixedMeet_relabel G J e hm (p i))
  change (observedTreeLaw (physicalRow D) J (e ∘ path) (fun i => pairMeet J (Prod.map e e (p i)))).map _ =
    observedTreeLaw (physicalRow D) G path mark
  rw [← hmark, observedTreeLaw_namedRelabelV10]
  exact Marked.observedRecordSubdivisionV3 D.N k 3 (physicalRow D) (physicalSourceRow_admissible D)
    (reservedObservationOriginalRelabelV10 e J) G (fun i j => (hm i j).symm) path mark

private theorem mixedPartValue_relabel (D : Trial) {k l : ℕ} (G : OriginalTree k)
    (J : OriginalTree l) (e : Fin k ≃ Fin l) (p : Fin 3 → Fin k × Fin k)
    (hm : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j))
    (part : SingleForkMixedPartV4) (y : ObservedTreeSample D.N l 3) :
    mixedPartValue D G p part (reservedObservedRelabelV6 e y) =
      mixedPartValue D J (fun i => Prod.map e e (p i)) part y := by
  have hPart (i : Fin 3) (a : OverlapPart) :
      physicalPairPart D G (p i) y.1 (y.2.1 ∘ e) (y.2.2 i) a =
        physicalPairPart D J (Prod.map e e (p i)) y.1 y.2.1 (y.2.2 i) a := by
    cases a <;> simp only [physicalPairPart, ← mixedMeet_relabel G J e hm (p i),
      Function.comp_apply, Prod.map_fst, Prod.map_snd]
  cases part <;> simp only [mixedPartValue, reservedObservedRelabelV6, hPart]

public theorem mixedMomentOnTree_relabel (D : Trial) {k l : ℕ} (G : OriginalTree k) (J : OriginalTree l)
    (e : Fin k ≃ Fin l) (p : Fin 3 → Fin k × Fin k)
    (hm : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j)) (part : SingleForkMixedPartV4) :
    mixedMomentOnTree D G p part =
      mixedMomentOnTree D J (fun i => Prod.map e e (p i)) part := by
  let p' (i : Fin 3) := Prod.map e e (p i)
  let obs : ObservedTreeSample D.N l 3 ≃ᵐ ObservedTreeSample D.N k 3 :=
    { toFun := reservedObservedRelabelV6 e
      invFun := reservedObservedRelabelV6 e.symm
      left_inv := by intro y; simp [reservedObservedRelabelV6, Function.comp_def]
      right_inv := by intro y; simp [reservedObservedRelabelV6, Function.comp_def]
      measurable_toFun := measurable_reservedObservedRelabelV6 e
      measurable_invFun := measurable_reservedObservedRelabelV6 e.symm }
  let μ := mixedObservedLaw D J p'
  let ν := mixedObservedLaw D G p
  let F := mixedPartValue D G p part
  let F' := mixedPartValue D J p' part
  have hl : μ.map obs = ν := mixedObservedLaw_relabel D G J e p hm
  have h : (∫ y, F y ∂ν) = ∫ y, F (obs y) ∂μ :=
    hl ▸ integral_map_equiv (μ := μ) obs F
  have hp : (fun y => F (obs y)) = F' :=
    funext (mixedPartValue_relabel D G J e p hm part)
  change (∫ y, F y ∂ν) = ∫ y, F' y ∂μ
  exact h.trans (congrArg (fun W => ∫ y, W y ∂μ) hp)

public theorem mixedMomentOnTree_abs_le (D : Trial) {k : ℕ} (G : OriginalTree k)
    (p : Fin 3 → Fin k × Fin k) (part : SingleForkMixedPartV4) :
    |mixedMomentOnTree D G p part| ≤ 8 := by
  let μ := mixedObservedLaw D G p
  let _ : IsProbabilityMeasure μ :=
    Marked.observedTreeLaw_probability (physicalRow D) G _ _
      ((Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
        _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  apply realIntegral_abs_le_of_prob (μ := μ)
  intro y
  let f (a : OverlapPart) := physicalPairPart D G (p 1) y.1 y.2.1 (y.2.2 1) a
  let g (a : OverlapPart) := physicalPairPart D G (p 2) y.1 y.2.1 (y.2.2 2) a
  have h (a b : OverlapPart) : |f a * g b| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (physicalPairPart_abs_leV4 D G (p 1) y.1 y.2.1 (y.2.2 1) a)
      (physicalPairPart_abs_leV4 D G (p 2) y.1 y.2.1 (y.2.2 2) b) (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
  cases part
  · exact (h .prefix .prefix).trans (by norm_num)
  · exact (abs_add_le _ _).trans ((add_le_add (h .prefix .thermal) (h .thermal .prefix)).trans_eq (by norm_num))
  · exact (h .thermal .thermal).trans (by norm_num)

end SKUpper.Route
