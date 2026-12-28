module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
import all SKUpper.Marked.SubdivisionObserved
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper

set_option maxHeartbeats 1200000

namespace SKUpper.Marked

open private map_compProd_comap_first from SKUpper.Marked.SubdivisionObserved

private theorem rowVertexEntrance_embed {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (v w : FiniteCascadeRecordVertex T)
    (x : RowEntrance m) (r : RowRecords m (finiteCascadeVertexGraft v)) :
    rowVertexEntrance R q (finiteCascadeGraftVertexEmbed v w) (x,r) =
      rowVertexEntrance R q w (x,(finiteCascadeGraftRecordExtract v r).1) := by
  revert w x
  induction v with
  | root T =>
    intro w x
    rfl
  | child v ih =>
    intro w x
    cases w with
    | root T => rfl
    | child w => exact ih r.2 w _
  | left v ih =>
    intro w x
    cases w with
    | root T => rfl
    | left w => exact ih r.1 w x
    | right w => rfl
  | right v ih =>
    intro w x
    cases w with
    | root T => rfl
    | left w => rfl
    | right w => exact ih r.2 w x

def readLinearGraftV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (z : RawSample m (finiteCascadeVertexGraft v)) :
    RawSample m T × Configuration m :=
  ((z.1,(finiteCascadeGraftRecordExtract v z.2).1),(finiteCascadeGraftRecordExtract v z.2).2)

theorem measurable_readLinearGraftV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : Measurable (readLinearGraftV4 (m := m) v) :=
  (measurable_fst.prodMk ((measurable_finiteCascadeGraftRecordExtract v).fst.comp measurable_snd)).prodMk
    ((measurable_finiteCascadeGraftRecordExtract v).snd.comp measurable_snd)

private theorem nativeCrossGraft_kernel {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (v w : FiniteCascadeRecordVertex T) :
    nativeGraftTerminalV4 R q (finiteCascadeGraftVertexEmbed v w) =
      (nativeGraftTerminalV4 R q w).comap (Prod.fst ∘ readLinearGraftV4 v)
        (measurable_readLinearGraftV4 v).fst := by
  ext z : 1
  simp only [nativeGraftTerminalV4, Kernel.comap_apply, finiteCascadeGraftVertexEmbed_depth]
  exact congrArg (rowTerminalFromV3 R (q w.depth)) (rowVertexEntrance_embed R q v w (z.1,0) z.2)

def readDoubleLinearGraftV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T)
    (s : FiniteCascadeRecordVertex (finiteCascadeVertexGraft v)) :
    RawSample m (finiteCascadeVertexGraft s) → RawSample m T × (Configuration m × Configuration m) :=
  MeasurableEquiv.prodAssoc ∘ Prod.map (readLinearGraftV4 v) id ∘ readLinearGraftV4 s

theorem measurable_readDoubleLinearGraftV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (s : FiniteCascadeRecordVertex (finiteCascadeVertexGraft v)) :
    Measurable (readDoubleLinearGraftV4 (m := m) v s) :=
  (MeasurableEquiv.measurable _).comp
    (((measurable_readLinearGraftV4 v).prodMap measurable_id).comp (measurable_readLinearGraftV4 s))

theorem nativeDoubleSpinGraftV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0) (v : FiniteCascadeRecordVertex T)
    (s : FiniteCascadeRecordVertex (finiteCascadeVertexGraft v))
    (κ₂ : Kernel (RawSample m T) (Configuration m)) [IsMarkovKernel κ₂]
    (hκ₂ : nativeGraftTerminalV4 R q s =
      κ₂.comap (Prod.fst ∘ readLinearGraftV4 v) (measurable_readLinearGraftV4 v).fst) :
    (rawLaw R q (finiteCascadeVertexGraft s)).map (readDoubleLinearGraftV4 v s) =
      rawLaw R q T ⊗ₘ (nativeGraftTerminalV4 R q v ×ₖ κ₂) := by
  let μ := rawLaw R q T
  let μ₁ := rawLaw R q (finiteCascadeVertexGraft v)
  let κ := nativeGraftTerminalV4 R q v
  let _ : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 d q T h0 hq hd
  let _ : IsProbabilityMeasure μ₁ :=
    (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 d q _ h0 hq hd
  let _ : IsMarkovKernel κ := nativeGraftTerminalV4_markov R hR q v
  let σ : Kernel (RawSample m T × Configuration m) (Configuration m) :=
    κ₂.comap Prod.fst measurable_fst
  let _ : IsMarkovKernel σ := Kernel.IsMarkovKernel.comap _ _
  let p : ((RawSample m T × Configuration m) × Configuration m) ≃ᵐ
      (RawSample m T × (Configuration m × Configuration m)) := MeasurableEquiv.prodAssoc
  have hs : nativeGraftTerminalV4 R q s = σ.comap (readLinearGraftV4 v) (measurable_readLinearGraftV4 v) := by
    rw [hκ₂]
    ext z : 1
    rfl
  have law₁ : μ₁.map (readLinearGraftV4 v) = μ ⊗ₘ κ :=
    nativeLinearSpinGraftV4_law R hR q h0 hq v
  have law₂ : (rawLaw R q (finiteCascadeVertexGraft s)).map (readLinearGraftV4 s) = μ₁ ⊗ₘ
      σ.comap (readLinearGraftV4 v) (measurable_readLinearGraftV4 v) := by
    rw [← hs]
    exact nativeLinearSpinGraftV4_law R hR q h0 hq s
  change (rawLaw R q (finiteCascadeVertexGraft s)).map
    (p ∘ Prod.map (readLinearGraftV4 v) id ∘ readLinearGraftV4 s) = μ ⊗ₘ (κ ×ₖ κ₂)
  rw [← Measure.map_map p.measurable ((measurable_readLinearGraftV4 v).prodMap
    measurable_id |>.comp (measurable_readLinearGraftV4 s)),
    ← Measure.map_map ((measurable_readLinearGraftV4 v).prodMap measurable_id) (measurable_readLinearGraftV4 s),
    law₂, map_compProd_comap_first _ _ (measurable_readLinearGraftV4 v) σ, law₁]
  apply Measure.ext_of_lintegral
  intro F hF
  have hFP : Measurable (fun a : (RawSample m T × Configuration m) × Configuration m => F (p a)) :=
    hF.comp p.measurable
  rw [lintegral_map hF p.measurable, Measure.lintegral_compProd hFP,
    Measure.lintegral_compProd hF]
  have hInner : Measurable (fun z => ∫⁻ w, F (p (z,w)) ∂σ z) :=
    hFP.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hInner]
  apply lintegral_congr
  intro x
  have hcont : Measurable (fun z : Configuration m × Configuration m => F (x,z)) :=
    hF.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod _ hcont.aemeasurable]
  refine lintegral_congr fun σ' => ?_
  rw [Kernel.comap_apply]
  rfl

theorem nativeCrossSpinGraftV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0) (v w : FiniteCascadeRecordVertex T) :
    (rawLaw R q (finiteCascadeCrossVertexGraft v w)).map
      (fun z => ((z.1,(finiteCascadeCrossGraftExtract v w z.2).1),
        (finiteCascadeCrossGraftExtract v w z.2).2)) =
      rawLaw R q T ⊗ₘ (nativeGraftTerminalV4 R q v ×ₖ nativeGraftTerminalV4 R q w) := by
  let _ := nativeGraftTerminalV4_markov R hR q w
  exact nativeDoubleSpinGraftV4_law R hR q h0 hq hd v (finiteCascadeGraftVertexEmbed v w)
    (nativeGraftTerminalV4 R q w) (nativeCrossGraft_kernel R q v w)

end SKUpper.Marked
