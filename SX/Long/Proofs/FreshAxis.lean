module
public import SX.Long.Statements.Fresh
public import MovingResidual
public import ShortThermalPath
public import LowerWindowScore

@[expose] public section

namespace SKSharp.Long.Proofs

open SKUpper

private lemma lfo_bound (D : Trial) (b : Bool) (y : Level) (ω : Path.Point D) :
    |longFreshObservation D b y ω| ≤ 4 := by
  cases b
  · have h := SKSharp.Path.centeredSelf_bound D y ω
    show |centeredSelf D y (show Sample D from ω)| ≤ 4
    linarith
  · have h := SKSharp.Thermal.directionBound D y y ω
    show |SKSharp.Thermal.direction D y y ω| ≤ 4
    linarith

private lemma lfo_meas (D : Trial) (b : Bool) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (Function.uncurry (longFreshObservation D b)) := by
  cases b
  · exact SKSharp.Moving.fluctuation_meas hN ht
  · exact SKSharp.Moving.xi_meas hN ht

private lemma freeQuantile_meas (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private lemma quantile_pair_meas (D : Trial) :
    Measurable (fun p : ℝ × Path.Point D => (freeQuantile D p.1, p.2)) :=
  (freeQuantile_meas D).comp measurable_fst |>.prodMk measurable_snd

private lemma ranked_meas (D : Trial) (b : Bool) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (Function.uncurry (ranked D b)) := by
  have h := (lfo_meas D b hN ht).comp (quantile_pair_meas D)
  exact h

public theorem FreshAxis : SKSharp.Long.FreshAxisStatement := by
  unfold SKSharp.Long.FreshAxisStatement
  intro D hD b
  have hN : 2 ≤ D.N := hD.1
  have ht : 0 < D.ρ := hD.2.2.1
  exact ⟨lfo_meas D b hN ht, fun y ω => lfo_bound D b y ω,
    ranked_meas D b hN ht, fun r ω => lfo_bound D b (freeQuantile D r) ω⟩

end SKSharp.Long.Proofs
