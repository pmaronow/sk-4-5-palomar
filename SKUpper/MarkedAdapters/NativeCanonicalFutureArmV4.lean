module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open Subdivision

open private rowEndpoint_apply_of_fresh rowFieldEndpointV3_self fixedRowEdge_markov
  from SKUpper.MarkedAdapters.NativeTerminalForkV3

structure DelayedSpinArmV4 (m d : ℕ) where
  tree : FiniteTerminalGenealogy d
  read : RowRecords m tree → Configuration m × Configuration m
  measurable_read : Measurable read

def delayedSpinArmV4 (m p : ℕ) : (d : ℕ) → DelayedSpinArmV4 m d
  | 0 => ⟨.fork .leaf .leaf, id, measurable_id⟩
  | d+1 =>
    if p < d+1 then
      let S := delayedSpinArmV4 m p d
      ⟨.advance S.tree, S.read ∘ Prod.snd, S.measurable_read.comp measurable_snd⟩
    else
      ⟨.fork (finiteCascadeLinearTerminalTree (d+1)) (finiteCascadeLinearTerminalTree (d+1)),
        Prod.map (finiteCascadeLinearRecordSpin (d+1)) (finiteCascadeLinearRecordSpin (d+1)),
        (measurable_finiteCascadeLinearRecordSpin (d+1)).prodMap
          (measurable_finiteCascadeLinearRecordSpin (d+1))⟩

private theorem fieldEndpoint_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) : IsMarkovKernel (rowFieldEndpointV3 R a b) := by
  let _ := fixedRowEdge_markov R hR a b hab
  unfold rowFieldEndpointV3 rowEndpointKernel
  infer_instance

private theorem map_advance_record {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) {T : FiniteTerminalGenealogy d} {A : Type}
    [MeasurableSpace A] (f : RowRecords m T → A) (hf : Measurable f) :
    (rowRecordKernel R q (rowScheduleKernel R q) (.advance T)).map (f ∘ Prod.snd) =
      (rowRecordKernel R q (rowScheduleKernel R q) T).map f ∘ₖ rowFieldEndpointV3 R (q (d+1)) (q d) := by
  let edge := rowScheduleKernel R q
  let _ := rowRecordKernel_markov_admissible R hR q hq T
  let _ := rowRecordKernel_markov_admissible R hR q hq (.advance T)
  let _ := rowScheduleKernel_markov_admissible R hR q hq d
  let _ := fieldEndpoint_markov R hR (q (d+1)) (q d) (hq (Nat.le_succ _))
  let _ : IsMarkovKernel ((rowRecordKernel R q edge T).map f) := Kernel.IsMarkovKernel.map _ hf
  have he : rowEndpointKernel R (q (d+1)) (q d) (edge d) =
      rowFieldEndpointV3 R (q (d+1)) (q d) := by
    ext z : 1
    rw [rowEndpoint_apply_of_fresh _ _ _ _ (rowScheduleKernel_apply_admissible R hR q d),
      rowFieldEndpointV3_apply R hR _ _ (hq (Nat.le_succ _))]
  ext z : 1
  apply Measure.ext_of_lintegral
  intro F hF
  have hParent : Measurable (fun z : RowRecords m (.advance T) => F (f z.2)) := hF.comp (hf.comp measurable_snd)
  let H := fun x : RowEntrance m => ∫⁻ y, F y ∂((rowRecordKernel R q edge T).map f) x
  have hh : Measurable H := hF.lintegral_kernel
  have hFuturePair : Measurable (fun y : VectorBrownianSample m × RowEntrance m => H y.2) :=
    hh.comp measurable_snd
  rw [Kernel.lintegral_map _ (hf.comp measurable_snd) _ hF]
  change (∫⁻ (r : RowRecords m (.advance T)), F (f r.2) ∂rowRecordKernel R q edge (.advance T) z) =
    ∫⁻ y, F y ∂((rowRecordKernel R q edge T).map f ∘ₖ rowFieldEndpointV3 R (q (d+1)) (q d)) z
  rw [lintegral_rowRecordKernel_advance R q edge (rowScheduleKernel_markov_admissible R hR q hq)
      T z _ hParent, Kernel.lintegral_comp _ _ _ hF, ← he, rowEndpointKernel,
    Kernel.lintegral_snd _ _ hh, Kernel.lintegral_compProd _ _ _ hFuturePair]
  apply lintegral_congr
  intro w
  rw [Kernel.lintegral_deterministic]
  let y := advanceRowEntrance R (q (d+1)) (q d) (z,w)
  change (∫⁻ r, F (f r) ∂rowRecordKernel R q edge T y) =
    ∫⁻ s, F s ∂((rowRecordKernel R q edge T).map f) y
  exact (Kernel.lintegral_map _ hf _ hF).symm

private theorem linearSpinKernel {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) :
    (rowRecordKernel R q (rowScheduleKernel R q) (finiteCascadeLinearTerminalTree d)).map
        (finiteCascadeLinearRecordSpin d) = rowTerminalFromV3 R (q d) := by
  have hm : (finiteCascadeLinearRecordSpin d : RowRecords m (finiteCascadeLinearTerminalTree d) →
      Configuration m) = spinAt (finiteCascadeLinearLeaf d) :=
    (funext (finiteCascadeLinearLeaf_spin d)).symm
  rw [hm]
  exact rowRecordKernel_map_spinAtV3 R hR q h0 hq _
    (rowScheduleKernel_markov_admissible R hR q hq) (rowScheduleKernel_apply_admissible R hR q) _ _

private theorem delayedPairKernel {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p d : ℕ) (hp : p ≤ d) :
    (rowRecordKernel R q (rowScheduleKernel R q) (delayedSpinArmV4 m p d).tree).map
      (delayedSpinArmV4 m p d).read =
      (rowTerminalFromV3 R (q p) ×ₖ rowTerminalFromV3 R (q p)) ∘ₖ rowFieldEndpointV3 R (q d) (q p) := by
  induction d with
  | zero =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp
    have he : rowGibbsKernel R = rowTerminalFromV3 R (q 0) := by
      rw [rowTerminalFromV3, h0, rowFieldEndpointV3_self R hR, Kernel.comp_id]
    rw [rowFieldEndpointV3_self R hR, Kernel.comp_id, ← he]
    change (rowRecordKernel R q _ (.fork .leaf .leaf)).map id = _
    simp only [Kernel.map_id, rowRecordKernel]
  | succ d ih =>
    by_cases h : p < d+1
    · have hp' : p ≤ d := by omega
      rw [delayedSpinArmV4, ite_eq_left h]
      rw [map_advance_record R hR q hq _ (delayedSpinArmV4 m p d).measurable_read, ih hp',
        Kernel.comp_assoc, rowFieldEndpointV3_comp R hR _ _ _ (hq (Nat.le_succ d)) (hq hp')]
    · have e : p = d+1 := le_antisymm hp (le_of_not_gt h)
      subst p
      rw [delayedSpinArmV4, ite_eq_right (lt_irrefl _)]
      let _ := rowRecordKernel_markov_admissible R hR q hq (finiteCascadeLinearTerminalTree (d+1))
      rw [rowFieldEndpointV3_self R hR, Kernel.comp_id, rowRecordKernel,
        ← Kernel.map_prod_map _ _ (measurable_finiteCascadeLinearRecordSpin (d+1))
          (measurable_finiteCascadeLinearRecordSpin (d+1)), linearSpinKernel R hR q h0 hq]

def nativeDelayedSpinAppendV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : ℕ) :
    RecordAppend m T (Configuration m × Configuration m) :=
  ⟨v, fun j => (delayedSpinArmV4 m p j).tree, fun j => (delayedSpinArmV4 m p j).read,
    fun j => (delayedSpinArmV4 m p j).measurable_read⟩

def nativeFuturePairKernelV4 {m : ℕ} (R : CascadeRow m) (a r : Level) :
    Kernel (RowEntrance m) (Configuration m × Configuration m) :=
  (rowTerminalFromV3 R r ×ₖ rowTerminalFromV3 R r) ∘ₖ rowFieldEndpointV3 R a r

theorem nativeFuturePairKernelV4_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a r : Level) (hr : a ≤ r) : IsMarkovKernel (nativeFuturePairKernelV4 R a r) := by
  let _ := rowTerminalFromV3_markov R hR r
  let _ := fieldEndpoint_markov R hR a r hr
  unfold nativeFuturePairKernelV4
  infer_instance

theorem nativeDelayedSpinAppendV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (v : FiniteCascadeRecordVertex T) (p : ℕ) (hp : p ≤ v.depth) :
    let B := nativeDelayedSpinAppendV4 (m := m) v p
    let κ := (nativeFuturePairKernelV4 R (q v.depth) (q p)).comap
      (nativeGraftEntranceV4 R q v) (measurable_nativeGraftEntranceV4 R q v)
    (rawLaw R q B.after).map B.read = rawLaw R q T ⊗ₘ κ := by
  have _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 _ R hR).1
  dsimp only
  rw [(nativeDelayedSpinAppendV4 v p).law R q _ (rowScheduleKernel_markov_admissible R hR q hq)
    (rowScheduleKernel_apply_admissible R hR q)]
  congr 1
  ext z : 1
  change ((rowRecordKernel R q (rowScheduleKernel R q) (delayedSpinArmV4 m p v.depth).tree).map
    (delayedSpinArmV4 m p v.depth).read) (nativeGraftEntranceV4 R q v z) =
      (nativeFuturePairKernelV4 R (q v.depth) (q p)) (nativeGraftEntranceV4 R q v z)
  rw [delayedPairKernel R hR q h0 hq p v.depth hp]
  rfl

theorem nativeFuturePairKernelV4_integral {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a r : Level) (hr : a ≤ r) (x : Fin m → ℝ) (F : Configuration m → ℝ) :
    (∫ z, F z.1 * F z.2 ∂nativeFuturePairKernelV4 R a r (g,x)) =
      sourceFutureSquare R g a r x F := by
  let K := rowTerminalFromV3 R r
  let _ := nativeFuturePairKernelV4_markov R hR a r hr
  let _ : IsMarkovKernel K := rowTerminalFromV3_markov R hR r
  let _ := fieldEndpoint_markov R hR a r hr
  let f := fun z : Configuration m × Configuration m => F z.1 * F z.2
  have hI : Integrable f (nativeFuturePairKernelV4 R a r (g,x)) := Integrable.of_finite
  have hY : Measurable (fun y : Fin m → ℝ => (g,y)) := measurable_const.prodMk measurable_id
  have hf : Measurable f := measurable_of_finite _
  have hg : Measurable (fun y : RowEntrance m => ∫ s, f s ∂(K ×ₖ K) y) :=
    (hf.stronglyMeasurable.integral_kernel (κ := K ×ₖ K)).measurable
  change (∫ z, f z ∂((K ×ₖ K) ∘ₖ rowFieldEndpointV3 R a r) (g,x)) = _
  rw [Kernel.integral_comp hI, rowFieldEndpointV3_apply R hR a r hr,
    integral_map hY.aemeasurable hg.aestronglyMeasurable]
  unfold edgeEndpoint sourceFutureSquare
  have hf' : Measurable (fun w : VectorBrownianSample m => edgeField R a x w r) :=
    (measurable_edgeField_fixed R a r).comp (measurable_const.prodMk measurable_id)
  change (∫ y, (fun y : Fin m → ℝ => ∫ s, f s ∂(K ×ₖ K) (g,y)) y ∂
      (freshEdge R g a r x).map (fun w => edgeField R a x w r)) = _
  have hm : Measurable (fun y : Fin m → ℝ => ∫ s, f s ∂(K ×ₖ K) (g,y)) := hg.comp hY
  rw [integral_map hf'.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with w
  rw [Kernel.prod_apply]
  unfold f
  rw [integral_prod_mul, pow_two]
  rw [sourceConditionalMean_eq_terminalV4 R hR]

end SKUpper.Marked
