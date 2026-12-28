module
public import HeatCubicPanelAmplitude
public import KNamedScalarCumulantMove

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Scalar CompactShape CompactTree SKSharp.Heat.Cubic
open MarkedNames Cavity Placement

variable {O : Type} [Fintype O] {n : ℕ}

theorem panel_coeff_change (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (w : CompactWeights) {c M ε : ℝ} (hw : w.Bounded c M) (hε : 0≤ε)
    (a b : O) (hab : a≠b) (A : Labels)
    {u : ClockLevel} {l : List (Name O×ClockLevel)} {T : CompactTree (Name O)} {R : Route (Name O)}
    (hR : R∈routes u l T) (p : ClockLevel) (hP : R.tree.windowForks {p}=p ::ₘ 0)
    (hNames : R.tree.labels=(active (O := O) A).val)
    (σ : Times) (p' : ClockLevel)
    (hOrd : (R.tree.retimeClocks σ).orderedForks)
    (hOrd' : (R.tree.retimeClocks (Function.update σ p p')).orderedForks)
    (hLeft : ∀ q,|w.left (Function.update σ p p' q)-w.left (σ q)|≤ε)
    (hRight : ∀ q,|w.right (Function.update σ p p' q)-w.right (σ q)|≤ε) :
    let K := 1+((T.size+2*l.length:ℕ):ℝ)
    let W := (1+K*c)^l.length
    let S := cumulantMoveCap A.card*(scalarMovingSlopeCap (Real.sqrt Q.scalarRate) R.tree.size R.tree.size*
      |(Q.levelClock p':ℝ)-Q.levelClock (σ p)|)
    let τ := Function.update σ p p'
    let f (γ : Times) := R.multiplier w γ*scalarFactor Q μ (pair a b) A (R.tree.retimeClocks γ)
    |f τ-f σ|≤cumulantBound A*(l.length*(K*ε)*W)+W*S := by
  intro K W S τ f
  have e : Function.update σ p (σ p)=σ := Function.update_eq_self _ _
  have hS := scalarFactor_symbolicSlot_lipschitz Q μ a b hab A R.tree σ p (σ p) p' hP hNames
    (by rw [e]; exact Deletion.from_strict hOrd) (Deletion.from_strict hOrd')
  rw [e] at hS
  have hW : |R.multiplier w σ|≤W := by
    rw [←Real.norm_eq_abs]
    exact route_coeff_bound hw hR σ
  have hC : |scalarFactor Q μ (pair a b) A (R.tree.retimeClocks τ)|≤cumulantBound A :=
    abs_scalarFactor Q μ (pair a b) (fun z => (pair_abs a b z).le) A _
  have hD := route_multiplier_move u l T R hR w hw hε σ τ
    (fun q => by rw [abs_sub_comm]; exact hLeft q) (fun q => by rw [abs_sub_comm]; exact hRight q)
  have hc₀ := hw.b_nonneg
  exact attachedCoefficient_move (by unfold W K; positivity) (by unfold cumulantBound; positivity) hW hC ((abs_sub_comm _ _).le.trans hD) hS

end
end SKSharp.Heat.Sites
