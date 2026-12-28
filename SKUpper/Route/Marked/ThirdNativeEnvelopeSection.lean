module
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Route.MarkedHeat.ThirdNative

private theorem fixFirst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y → ℝ) (h : Measurable (fun xy : X × Y => f xy.1 xy.2)) (x : X) :
    Measurable (f x) :=
  Measurable.comp (g := fun xy : X × Y => f xy.1 xy.2) (f := fun y : Y => (x,y)) h
    (measurable_const.prodMk measurable_id)

theorem terminalEnvelope_section (D : Trial) (v : ℝ) (p q : Level) (n : ℕ)
    (hρ : 0 < D.ρ) (hm : Measurable (varianceMap D)) :
    Measurable (terminalEnvelope D v p q : (Fin n → ℝ) → ℝ) :=
  fixFirst (fun (pair : Level × Level) (r : Fin n → ℝ) => terminalEnvelope D v pair.1 pair.2 r)
    (terminalEnvelope_measurable D v (n := n) hρ hm) (p,q)

end SKUpper.Route.MarkedHeat.ThirdNative
