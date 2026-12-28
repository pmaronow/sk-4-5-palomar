module
public import SKUpper.MarkedAdapters.FiniteProfileRecordLawV5
public import SKUpper.MarkedAdapters.FiniteRootOldDisorderLawV4
public import SKUpper.MarkedAdapters.FiniteGaussianLogWeightJetsV4
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
public import FourPapersCommon.FiniteCascadeRecordTranslation
public import FourPapersCommon.FiniteCascadeTreeReferenceFlatDensity
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private fixedRowEdge_eq fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3

def finiteProfileRootRecordV5 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (z : RawSample m T) :
    FiniteStateField (Configuration m) × Records (FiniteStateField (Configuration m)) (Configuration m) T :=
  let H := finiteOldDisorderStateV4 R z.1
  (H,finiteCascadeShiftRecords H 1 T (finiteProfileRecordV5 R q T 0 z.2))

private theorem measurable_shiftRecords_joint {S : Type} [Fintype S] [MeasurableSpace S] {d : ℕ}
    (T : FiniteTerminalGenealogy d) :
    Measurable (fun z : FiniteStateField S × Records (FiniteStateField S) S T =>
      finiteCascadeShiftRecords z.1 1 T z.2) := by
  induction T with
  | leaf => exact measurable_snd
  | advance T ih =>
    change Measurable (fun z : FiniteStateField S × (FiniteStateField S × _) =>
      (z.2.1 + (1:ℝ) • z.1,finiteCascadeShiftRecords z.1 1 T z.2.2))
    simp only [one_smul]
    exact ((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
      (ih.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  | fork T U ihT ihU =>
    exact (ihT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (ihU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurable_finiteProfileRootRecordV5 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) : Measurable (finiteProfileRootRecordV5 R q T) := by
  have hH : Measurable (fun z : RawSample m T => finiteOldDisorderStateV4 R z.1) :=
    (measurable_finiteOldDisorderStateV4 R).comp measurable_fst
  exact hH.prodMk ((measurable_shiftRecords_joint T).comp
    (hH.prodMk ((measurable_finiteProfileRecordV5_at R q T 0).comp measurable_snd)))

theorem finiteProfile_jointRecordLawV5 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (hd : q d = 0)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) :
    (rawLaw R q T).map (finiteProfileRootRecordV5 R q T) =
      finiteCascadeTreeGaussianJointLaw (rowEnergy R 0 0) (fun j => Paper.parisiCDF R.μ (q (j+1)))
        (fun j => rowGaussianInput R (q (j+1)) (q j)) R.s T (rowBondGaussianInput R) 0 := by
  let V := rowEnergy R 0 0
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let φ := finiteOldDisorderStateV4 R
  let F := finiteCascadeTreeRecordKernel V a L T
  let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
  let K := rowRootRecordKernel R q E T
  let W := finiteProfileRootRecordV5 R q T
  have hφ : Measurable φ := measurable_finiteOldDisorderStateV4 R
  have hW : Measurable W := measurable_finiteProfileRootRecordV5 R q T
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  have he (j : ℕ) : IsMarkovKernel (E j) := fixedRowEdge_markov R hR _ _ (hq (Nat.le_succ j))
  have hf (j : ℕ) (u : RowEntrance m) : E j u = freshEdge R u.1 (q (j+1)) (q j) u.2 :=
    fixedRowEdge_eq R hR _ _ u
  let := (normalizedRowLawsV3.1 m R hR).1
  let := rowRecordKernel_markov R q E he T
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  let := isMarkovKernel_finiteCascadeTreeRecordKernel V a ha L T
  have hQ : (rowRoot R).map φ = (finiteStateGaussianRawKernel (rowBondGaussianInput R) 0).tilted
      (fun H => R.s * finiteStateGaussianTerminalCascade V a L d H) :=
    finiteProfile_oldDisorderRootLawV4 R hR q hq h0 d hd hMass
  have hC (g : Couplings m) :
      (K g).map (fun w => finiteCascadeShiftRecords (φ g) 1 T (finiteProfileRecordV5 R q T 0 w)) = F (φ g) := by
    change (K g).map (finiteCascadeShiftRecords (φ g) 1 T ∘ finiteProfileRecordV5 R q T 0) = _
    rw [← Measure.map_map (measurable_finiteCascadeShiftRecords (φ g) 1 T)
      (measurable_finiteProfileRecordV5_at R q T 0)]
    have hk : K g = treeContinuation R g q T 0 := by
      unfold K rowRootRecordKernel
      rw [Kernel.comap_apply, rowRecordKernel_eq_treeContinuation R q E he hf]
    rw [hk]
    change ((treeContinuation R g q T 0).map (finiteProfileRecordV5 R q T 0)).map
      (finiteCascadeShiftRecords (φ g) 1 T) = _
    rw [finiteProfile_recordLawV5 R hR q h0 hq T hMass g 0, rowEnergy_eq_oldStateV4,
      ← Kernel.map_apply _ (measurable_finiteCascadeShiftRecords (φ g) 1 T),
      finiteCascadeTreeRecordKernel_terminal_add V (φ g) a ha L T, Kernel.comap_apply]
    rw [show finiteProfileField (0 : Fin m → ℝ) = 0 by simp [finiteProfileField],zero_add]
  ext s hs
  rw [Measure.map_apply hW hs, rawLaw_eq_compProd R q E he hf, Measure.compProd_apply (hW hs)]
  change _ = (((finiteStateGaussianRawKernel (rowBondGaussianInput R) 0).tilted
    (fun H => R.s * finiteStateGaussianTerminalCascade V a L d H)) ⊗ₘ
      finiteCascadeTreeRecordKernel V a L T) s
  rw [← hQ,Measure.compProd_apply hs]
  have hsec : Measurable (fun H => F H ((Prod.mk H) ⁻¹' s)) := by
    have h : (fun H => F H ((Prod.mk H) ⁻¹' s)) = fun H => ((Kernel.id ×ₖ F) H) s :=
      funext fun H => (Kernel.id_prod_apply' (finiteCascadeTreeRecordKernel V a L T) H hs).symm
    rw [h]
    exact (Kernel.id ×ₖ F).measurable_coe hs
  rw [lintegral_map hsec hφ]
  apply lintegral_congr
  intro g
  have hm : Measurable (fun w => finiteCascadeShiftRecords (φ g) 1 T (finiteProfileRecordV5 R q T 0 w)) :=
    (measurable_finiteCascadeShiftRecords (φ g) 1 T).comp (measurable_finiteProfileRecordV5_at R q T 0)
  have hs' : MeasurableSet ((Prod.mk (φ g)) ⁻¹' s) := (measurable_const.prodMk measurable_id) hs
  have h := congrArg (fun μ : Measure (Records (FiniteStateField (Configuration m)) (Configuration m) T) =>
    μ ((Prod.mk (φ g)) ⁻¹' s)) (hC g)
  rw [Measure.map_apply hm hs'] at h
  exact h

private theorem finiteProfileRecord_vertex {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) (g : Couplings m)
    (x : Fin m → ℝ) (w : Records (VectorBrownianSample m) (Configuration m) T) :
    let A := finiteOldDisorderStateV4 R g
    v.field (finiteProfileField x + A) (finiteCascadeShiftRecords A 1 T (finiteProfileRecordV5 R q T x w)) =
      finiteProfileField (rowVertexEntrance R q v ((g,x),w)).2 + A := by
  intro A
  induction v generalizing x with
  | root T => rfl
  | @child j T v ih =>
    let y := edgeField R (q (j+1)) x w.1 (q j)
    change v.field (finiteProfileField y + (1:ℝ) • A)
      (finiteCascadeShiftRecords A 1 T (finiteProfileRecordV5 R q T y w.2)) = _
    rw [one_smul]
    exact ih y w.2
  | left v ih => exact ih x w.1
  | right v ih => exact ih x w.2

theorem finiteProfileRootRecord_vertexV5 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) (z : RawSample m T) :
    let p := finiteProfileRootRecordV5 R q T z
    v.field p.1 p.2 = finiteProfileField (nativeGraftEntranceV4 R q v z).2 + finiteOldDisorderStateV4 R z.1 := by
  have h := finiteProfileRecord_vertex R q v z.1 0 z.2
  dsimp only at h
  rw [show finiteProfileField (0 : Fin m → ℝ) = 0 by simp [finiteProfileField],zero_add] at h
  exact h

private theorem finiteProfileRecord_spin {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ) (K : FiniteStateField (Configuration m))
    (w : Records (VectorBrownianSample m) (Configuration m) T) (i : ObservationLeaf T) :
    observationLeafSpin T i (finiteCascadeShiftRecords K 1 T (finiteProfileRecordV5 R q T x w)) =
      observationLeafSpin T i w := by
  induction T generalizing x with
  | leaf => rfl
  | advance T ih => exact ih _ w.2 i
  | fork T U ihT ihU => cases i with
    | inl i => exact ihT x w.1 i
    | inr i => exact ihU x w.2 i

theorem finiteProfileRootRecord_spinV5 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (z : RawSample m T) (i : ObservationLeaf T) :
    observationLeafSpin T i (finiteProfileRootRecordV5 R q T z).2 = observationLeafSpin T i z.2 :=
  finiteProfileRecord_spin R q T 0 (finiteOldDisorderStateV4 R z.1) z.2 i

theorem finiteProfile_rootNormalizerV5 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) :
    rootNormalizer R = finiteCascadeTreeGaussianNormalizer (rowEnergy R 0 0)
      (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j))
      R.s d (rowBondGaussianInput R) 0 := by
  let V := rowEnergy R 0 0
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let U := finiteStateGaussianTerminalCascade V a L d
  let φ := finiteOldDisorderStateV4 R
  have hU : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz V a
    (fun _ => Paper.parisiCDF_nonneg _ _) L d).continuous.measurable
  have hμ : (couplingLaw m).map φ = finiteStateGaussianRawKernel (rowBondGaussianInput R) 0 := by
    have hC : couplingLaw m = (stdGaussian (FiniteStateGaussianInput (Edge m))).map WithLp.ofLp :=
      (stdGaussian_map_ofLp (I := Edge m)).symm
    rw [hC,Measure.map_map (measurable_finiteOldDisorderStateV4 R)
      (WithLp.measurable_ofLp 2 _),finiteStateGaussianRawKernel_apply]
    congr 1
    funext z
    simp [finiteOldDisorderStateV4]
  unfold rootNormalizer finiteCascadeTreeGaussianNormalizer
  rw [← hμ, integral_map (measurable_finiteOldDisorderStateV4 R).aemeasurable
    (hU.const_mul R.s).exp.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun g => congrArg (fun b => Real.exp (R.s*b)) (oldDisorderPotentialV4 R hR q hq h0 d hd hMass g)

theorem finiteProfile_flatRecord_integralV5 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (hd : q d = 0)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (P : FiniteStateField (Configuration m) × Records (FiniteStateField (Configuration m)) (Configuration m) T → ℝ)
    (hP : Measurable P) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let L := fun j => rowGaussianInput R (q (j+1)) (q j)
    let B := rowBondGaussianInput R
    rootNormalizer R * (∫ z, P (finiteProfileRootRecordV5 R q T z) ∂rawLaw R q T) =
      ∫ z, Real.exp (finiteGaussianFlatLogWeightV4 V a L R.s T B z) *
        P (finiteCascadeTreeReferenceRootFlatRecord L T B 0 z)
        ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=Configuration m) (I:=Fin m) (J:=Edge m) T := by
  intro V a L B
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=Configuration m) (I:=Fin m) (J:=Edge m) T
  let Y := finiteCascadeTreeReferenceRootFlatRecord L T B 0
  let Z := finiteCascadeTreeGaussianNormalizer V a L R.s d B 0
  have hZ : rootNormalizer R = Z := finiteProfile_rootNormalizerV5 R hR q h0 hq hd hMass
  have hZpos : 0 < Z := finiteCascadeTreeGaussianNormalizer_pos V a ha L R.s d B 0
  rw [← integral_map (measurable_finiteProfileRootRecordV5 R q T).aemeasurable hP.aestronglyMeasurable,
    finiteProfile_jointRecordLawV5 R hR q h0 hq T hd hMass,
    integral_finiteCascadeTreeGaussianJointLaw_eq_flat_density V a ha L R.s T B 0 P hP,
    hZ,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change Z * (Real.exp (finiteGaussianFlatLogWeightV4 V a L R.s T B z) / Z * P (Y z)) = _
    have hCancel (b : ℝ) : Z * (b / Z) = b := by field_simp
    rw [← mul_assoc,hCancel]

end SKUpper.Marked
