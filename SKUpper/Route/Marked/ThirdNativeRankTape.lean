module
public import SKUpper.Route.Marked.ThirdNativeMoveOverlay
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def tapeLaw (D : Trial) (n : ℕ) := Measure.pi (fun _ : Fin n => overlayRanks D)

instance tapeLaw_finite (D : Trial) (n : ℕ) : IsFiniteMeasure (tapeLaw D n) := by
  unfold tapeLaw
  infer_instance

def unconsRank (n : ℕ) :
    (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

def unconsPair (n : ℕ) :
    (Fin (n+2) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin n → ℝ) :=
  ((unconsRank (n+1)).trans ((MeasurableEquiv.refl ℝ).prodCongr (unconsRank n))).trans
    MeasurableEquiv.prodAssoc.symm

theorem unconsPair_preserving (D : Trial) (n : ℕ) : MeasurePreserving (unconsPair n)
    (tapeLaw D (n+2)) (((overlayRanks D).prod (overlayRanks D)).prod (tapeLaw D n)) := by
  let μ := overlayRanks D
  have mp (j) : MeasurePreserving (unconsRank j) (tapeLaw D (j+1)) (μ.prod (tapeLaw D j)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  exact (measurePreserving_prodAssoc (μa := μ) (μb := μ) (μc := tapeLaw D n)).symm.comp
    (((MeasurePreserving.id μ).prod (mp n)).comp (mp (n+1)))

def prependPair {n : ℕ} (r : ℝ × ℝ) (s : Fin n → ℝ) : Fin (n+2) → ℝ :=
  (unconsPair n).symm (r,s)

theorem prependPair_measurable (n : ℕ) : Measurable (Function.uncurry (@prependPair n)) :=
  (unconsPair n).symm.measurable

theorem prependPair_cons {n : ℕ} (r : ℝ × ℝ) (s : Fin n → ℝ) :
    prependPair r s = Fin.cons r.1 (Fin.cons r.2 s) := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).symm
    (r.1,(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (r.2,s)) = _
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,cast_eq]

theorem integrate_tape_pair {D : Trial} {n} (g : (Fin (n+2) → ℝ) → ℝ)
    (hi : Integrable g (tapeLaw D (n+2))) :
    (∫ s, g s ∂tapeLaw D (n+2)) =
      ∫ r, (∫ s, g (prependPair r s) ∂tapeLaw D n) ∂(overlayRanks D).prod (overlayRanks D) := by
  let e := unconsPair n
  let m := unconsPair_preserving D n
  rw [← m.symm.integral_comp' g]
  exact integral_prod _ ((m.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi)

theorem tape_integral_nil (D : Trial) (g : (Fin 0 → ℝ) → ℝ) :
    (∫ r, g r ∂tapeLaw D 0) = g Fin.elim0 := by rw [tapeLaw,Measure.pi_of_empty _ Fin.elim0,integral_dirac]

def rankSlots {A : Type*} : List A → ℕ
  | [] => 0
  | _::cs => rankSlots cs + 2

end SKUpper.Route.MarkedHeat.ThirdNative
