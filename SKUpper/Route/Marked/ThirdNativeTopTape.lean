module
public import SKUpper.Route.Marked.ThirdNativeRankTape
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativeFollowup
namespace SKUpper.Route.MarkedHeat.ThirdNative

def TapeNoActiveTop (D : Trial) {n : ℕ} (r : Fin n → ℝ) : Prop :=
  ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1

theorem measurableSet_tapeNoActiveTop (D : Trial) (n : ℕ) :
    MeasurableSet {r : Fin n → ℝ | TapeNoActiveTop D r} := by
  have eq : {r : Fin n → ℝ | TapeNoActiveTop D r} =
      ⋂ i : Fin n, {r : Fin n → ℝ | r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1} := by
    ext r
    simp only [TapeNoActiveTop,Set.mem_ofPred_eq,mem_iInter]
  rw [eq]
  apply MeasurableSet.iInter
  intro i
  have e : {r : Fin n → ℝ | r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ≠ 1} =
      ({r : Fin n → ℝ | r i ∈ Ioo 0 (1-D.s)} ∩ {r | freeQuantile D (r i) = 1})ᶜ := by
    ext r
    exact not_and.symm
  rw [e]
  exact ((measurableSet_Ioo.preimage (measurable_pi_apply i)).inter
    (measurableSet_singleton _ |>.preimage ((parisiFreeQuantile_measurable D.profile.val D.s).comp
      (measurable_pi_apply i)))).compl

theorem ae_overlay_noActiveTop (D : Trial) (htop : freeMeasure D {1} = 0) :
    ∀ᵐ r ∂overlayRanks D, r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1 := by
  have hq := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have ht : ∀ᵐ z ∂freeMeasure D, z ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using htop
  have hFree : ∀ᵐ r ∂freeRanks D.s, freeQuantile D r ≠ 1 :=
    ae_of_ae_map hq.aemeasurable (hmap.symm ▸ ht)
  have hd : ∀ᵐ r ∂Measure.dirac (0:ℝ), r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1 := by
    have hm : MeasurableSet {r : ℝ | r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1} := by
      have e : {r : ℝ | r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1} =
          (Ioo 0 (1-D.s) ∩ {r | freeQuantile D r = 1})ᶜ := by
        ext r
        exact not_and.symm
      rw [e]
      exact (measurableSet_Ioo.inter ((measurableSet_singleton (1 : Level)).preimage hq)).compl
    exact (ae_dirac_iff hm).2 (by simp)
  have hf := hFree.mono (fun r h (_ : r ∈ Ioo 0 (1-D.s)) => h)
  rw [ae_iff] at hf hd ⊢
  rw [overlayRanks,Measure.add_apply,hf,hd,add_zero]

theorem ae_tapeNoActiveTop (D : Trial) (htop : freeMeasure D {1} = 0) (n : ℕ) :
    ∀ᵐ r ∂tapeLaw D n, TapeNoActiveTop D r := by
  simp only [TapeNoActiveTop,ae_all_iff]
  intro i
  let e : (Fin n → ℝ) → ℝ := Function.eval i
  have he : (tapeLaw D n).map e =
      (∏ _j ∈ (Finset.univ : Finset (Fin n)).erase i, (overlayRanks D) Set.univ) • overlayRanks D :=
    Measure.pi_map_eval (μ := fun _ : Fin n => overlayRanks D) i
  change ∀ᵐ a ∂tapeLaw D n, (fun r => r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1) (e a)
  apply ae_of_ae_map (p := fun r => r ∈ Ioo 0 (1-D.s) → freeQuantile D r ≠ 1)
    (show Measurable e from measurable_pi_apply i).aemeasurable
  have h := ae_overlay_noActiveTop D htop
  rw [ae_iff] at h ⊢
  rw [he,Measure.smul_apply,h,smul_zero]

open scoped Classical in
def tapeTopExtension (D : Trial) {n : ℕ} (B : ℝ) (g : (Fin n → ℝ) → ℝ) (r : Fin n → ℝ) : ℝ :=
  if TapeNoActiveTop D r then g r else B

theorem tapeTopExtension_measurable {D : Trial} {n : ℕ} (B : ℝ) {g : (Fin n → ℝ) → ℝ}
    (gm : Measurable g) : Measurable (tapeTopExtension D B g) :=
  gm.piecewise (measurableSet_tapeNoActiveTop D n) measurable_const

theorem tapeTopExtension_ae_eq {D : Trial} (htop : freeMeasure D {1} = 0) {n : ℕ}
    (B : ℝ) (g : (Fin n → ℝ) → ℝ) :
    tapeTopExtension D B g =ᵐ[tapeLaw D n] g :=
  (ae_tapeNoActiveTop D htop n).mono (fun r hr => by simp only [tapeTopExtension,ite_eq_left hr])

end SKUpper.Route.MarkedHeat.ThirdNative
