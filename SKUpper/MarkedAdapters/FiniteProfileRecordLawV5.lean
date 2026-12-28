module
public import SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
import all SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy SpinGlass.AT

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private measurable_finiteProfileField rowGibbs_finiteProfileV3 from SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
open private fixedRowEdge_eq fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3

@[reducible] def finiteProfileRecordV5 {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) →
      (Fin m → ℝ) → Records (VectorBrownianSample m) (Configuration m) T →
        Records (FiniteStateField (Configuration m)) (Configuration m) T
  | _, .leaf => fun _ σ => σ
  | _, @FiniteTerminalGenealogy.advance j T => fun x z =>
    let y := edgeField R (q (j+1)) x z.1 (q j)
    (finiteProfileField y,finiteProfileRecordV5 R q T y z.2)
  | _, .fork T U => fun x z =>
    (finiteProfileRecordV5 R q T x z.1,finiteProfileRecordV5 R q U x z.2)

theorem measurable_finiteProfileRecordV5 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) :
    Measurable (Function.uncurry (finiteProfileRecordV5 R q T)) := by
  induction T with
  | leaf => exact measurable_snd
  | @advance j T ih =>
    let Y := fun p : (Fin m → ℝ) × Records (VectorBrownianSample m) (Configuration m) (.advance T) =>
      edgeField R (q (j+1)) p.1 p.2.1 (q j)
    have hY : Measurable Y := (measurable_edgeField_fixed R _ _).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact ((measurable_finiteProfileField m).comp hY).prodMk
      (ih.comp (hY.prodMk (measurable_snd.comp measurable_snd)))
  | fork T U ihT ihU =>
    exact (ihT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (ihU.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurable_finiteProfileRecordV5_at {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ) :
    Measurable (finiteProfileRecordV5 R q T x) :=
  (measurable_finiteProfileRecordV5 R q T).comp (measurable_const.prodMk measurable_id)

theorem finiteProfile_recordLawV5 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (g : Couplings m) (x : Fin m → ℝ) :
    (treeContinuation R g q T x).map (finiteProfileRecordV5 R q T x) =
      finiteCascadeTreeRecordKernel (rowEnergy R g 0)
        (fun j => Paper.parisiCDF R.μ (q (j+1))) (fun j => rowGaussianInput R (q (j+1)) (q j))
        T (finiteProfileField x) := by
  let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let V := rowEnergy R g 0
  have he (j : ℕ) : IsMarkovKernel (E j) := fixedRowEdge_markov R hR _ _ (hq (Nat.le_succ j))
  have hf (j : ℕ) (u : RowEntrance m) : E j u = freshEdge R u.1 (q (j+1)) (q j) u.2 :=
    fixedRowEdge_eq R hR _ _ u
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  rw [← rowRecordKernel_eq_treeContinuation R q E he hf T (g,x)]
  induction T generalizing x with
  | leaf =>
    rw [rowRecordKernel,rowGibbsKernel_apply]
    change (rowGibbs R g x).map id = finiteStateGibbsKernel V (finiteProfileField x)
    rw [Measure.map_id]
    exact rowGibbs_finiteProfileV3 R g x
  | fork T U ihT ihU =>
    let := rowRecordKernel_markov R q E he T
    let := rowRecordKernel_markov R q E he U
    let := isMarkovKernel_finiteCascadeTreeRecordKernel V a ha L T
    let := isMarkovKernel_finiteCascadeTreeRecordKernel V a ha L U
    rw [rowRecordKernel,Kernel.prod_apply]
    change (_ : Measure (Records (VectorBrownianSample m) (Configuration m) T ×
      Records (VectorBrownianSample m) (Configuration m) U)).map
      (Prod.map (finiteProfileRecordV5 R q T x) (finiteProfileRecordV5 R q U x)) =
        (_ ×ₖ _) (finiteProfileField x)
    rw [← Measure.map_prod_map _ _ (measurable_finiteProfileRecordV5_at R q T x)
      (measurable_finiteProfileRecordV5_at R q U x),ihT hMass x,ihU hMass x,Kernel.prod_apply]
  | @advance j T ih =>
    let := he j
    let := rowRecordKernel_markov R q E he T
    let := isMarkovKernel_finiteCascadeTreeRecordKernel V a ha L T
    let := isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V a ha L j
    let N := rowRecordKernel R q E T
    let F : Kernel (FiniteStateField (Configuration m))
        (Records (FiniteStateField (Configuration m)) (Configuration m) T) :=
      finiteCascadeTreeRecordKernel V a L T
    let Q := finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) j
    let W := finiteProfileRecordV5 R q (.advance T) x
    let Y := fun w => edgeField R (q (j+1)) x w (q j)
    have hY : Measurable Y := (measurable_edgeField_fixed R _ _).comp
      (measurable_const.prodMk measurable_id)
    have hW : Measurable W := measurable_finiteProfileRecordV5_at R q (.advance T) x
    have hNext : (edgeEndpoint R g (q (j+1)) (q j) x).map finiteProfileField = Q (finiteProfileField x) :=
      finiteProfile_stepV3 R hR g q h0 hq j (fun i hi => hMass i (Nat.lt_succ_of_le hi)) x
    ext s hs
    rw [Measure.map_apply hW hs,rowRecordKernel,Kernel.compProd_apply (hW hs),hf]
    change _ = ((Kernel.id ×ₖ F) ∘ₖ Q) (finiteProfileField x) s
    rw [Kernel.comp_apply' _ _ _ hs,← hNext,edgeEndpoint,
      Measure.map_map (measurable_finiteProfileField m) hY,
      lintegral_map ((Kernel.id ×ₖ F).measurable_coe hs) ((measurable_finiteProfileField m).comp hY)]
    apply lintegral_congr
    intro w
    have hApply := Kernel.id_prod_apply' (finiteCascadeTreeRecordKernel V a L T)
      (finiteProfileField (Y w)) hs
    change ((Kernel.id ×ₖ F) (finiteProfileField (Y w))) s = _ at hApply
    rw [Kernel.comap_apply]
    change N (g,Y w) (Prod.mk w ⁻¹' W ⁻¹' s) = ((Kernel.id ×ₖ F) (finiteProfileField (Y w))) s
    rw [hApply]
    let H := fun z : Records (FiniteStateField (Configuration m)) (Configuration m) T =>
      (finiteProfileField (Y w), z)
    have hH : Measurable H := measurable_const.prodMk measurable_id
    have h := congrArg (fun μ : Measure (Records (FiniteStateField (Configuration m)) (Configuration m) T) =>
      μ (H ⁻¹' s)) (ih (fun i hi => hMass i (hi.trans (Nat.lt_succ_self j))) (Y w))
    rw [Measure.map_apply (measurable_finiteProfileRecordV5_at R q T (Y w)) (hH hs)] at h
    exact h

end SKUpper.Marked
