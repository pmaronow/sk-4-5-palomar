module
public import SKUpper.Native.PhysicalSummandForkEntrance
public import SKUpper.MarkedAdapters.NativeThermalRawLawV3
public import SKUpper.MarkedAdapters.NativePhysicalTerminalV3
public import FourPapersCommon.CompProdComapMap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked

namespace SKUpper

private theorem rawLaw_map_thermalForkEntryV6 {m d : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) :
    (rawLaw R q T).map (rawThermalEntryV3 R q T a b) =
      (rowRoot R).bind (fun g => (edgeEndpoint R g 0 (meetLevel q a b) 0).map (Prod.mk g)) := by
  let j := observationCommonLevel T a b
  have hj : j ≤ d := fieldNodeDepth_le T _ (fieldNodeDepth_commonFieldPathV3 T a b)
  exact rawLaw_map_fieldAlong_knot R hR q h0 hq hd T a j hj

theorem rawLaw_map_thermalForkV6 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (hab : a ≠ b) :
    let enter := rawThermalEntryV3 R q T a b
    let μ := rawLaw R q T
    μ.map (fun y => (enter y, rawThermalDrawV3 a b y)) =
      (μ.map enter) ⊗ₘ thermalPairFromV3 R (meetLevel q a b) := by
  intro enter μ
  let keep := rawThermalRetainedV3 (m := m) q T a b
  let κ := thermalPairFromV3 R (meetLevel q a b)
  have henter : Measurable enter := measurable_rawThermalEntryV3 _ _ _ _ _
  have hkeep : Measurable keep := measurable_rawThermalRetainedV3 _ _ _ _
  have hdraw := measurable_rawThermalDrawV3 (m := m) T a b
  have hent : enter ∘ keep = enter :=
    funext (rawThermalEntryV3_retained R q hq T a b)
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 d q T h0 hq hd
  let _ : IsProbabilityMeasure (μ.map keep) :=
    (Measure.isProbabilityMeasure_map_iff hkeep.aemeasurable).2 inferInstance
  let _ := rowTerminalFromV3_markov R hR (meetLevel q a b)
  let _ : IsMarkovKernel κ := by dsimp [κ, thermalPairFromV3]; infer_instance
  have h := rawLaw_retainedThermalPairV3 R hR q h0 hq hd T a b hab
  change μ.map (fun y => (keep y, rawThermalDrawV3 a b y)) =
    (μ.map keep) ⊗ₘ κ.comap enter henter at h
  have hmap := congrArg (fun P : Measure (RawSample m T × (Configuration m × Configuration m)) =>
    P.map (fun p => (enter p.1, p.2))) h
  have hm : Measurable (fun p : RawSample m T × (Configuration m × Configuration m) =>
      (enter p.1, p.2)) := (henter.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map hm (hkeep.prodMk hdraw),
    compProd_comap_map_history (μ.map keep) enter henter κ, Measure.map_map henter hkeep, hent] at hmap
  have hcomp : (fun p : RawSample m T × (Configuration m × Configuration m) => (enter p.1, p.2)) ∘
      (fun y => (keep y, rawThermalDrawV3 a b y)) =
      fun y => (enter y, rawThermalDrawV3 a b y) :=
    funext fun y => Prod.ext (congrFun hent y) rfl
  rw [hcomp] at hmap
  exact hmap

theorem physicalRawFork_eq_nativeV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {k : ℕ} (G : OriginalTree k) (i j : Fin k) (hne : i ≠ j) :
    let R := physicalRow D
    let a := G.labels i
    let b := G.labels j
    let q := pairMeet G (i, j)
    (rawLaw R G.level G.tree).map (fun y =>
      (rawThermalEntryV3 R G.level G.tree a b y, rawThermalDrawV3 a b y)) =
        physicalNativeForkState D q ⊗ₘ (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) := by
  intro R a b q
  have hR := physicalSourceRow_admissible D
  have hentry : (rawLaw R G.level G.tree).map (rawThermalEntryV3 R G.level G.tree a b) =
      physicalSourceForkState D q :=
    rawLaw_map_thermalForkEntryV6 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree a b
  have hState := (physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3 D K tag domain q).1
  have hArm : thermalPairFromV3 R q = physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q := by
    ext z s hs
    let _ := rowTerminalFromV3_markov R hR q
    change (thermalPairFromV3 R q) z s = (physicalNativeForkArm D q ×ₖ physicalNativeForkArm D q) z s
    rw [thermalPairFromV3, Kernel.prod_apply, Kernel.prod_apply,
      physicalRowTerminalFromV3_eq_receivingSpinKernel D hρ]
    rfl
  have h := rawLaw_map_thermalForkV6 R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree a b
    (fun hab => hne (G.labels.injective hab))
  change _ = (rawLaw R G.level G.tree).map (rawThermalEntryV3 R G.level G.tree a b) ⊗ₘ
    thermalPairFromV3 R q at h
  rw [h, hentry, hState, hArm]

end SKUpper
