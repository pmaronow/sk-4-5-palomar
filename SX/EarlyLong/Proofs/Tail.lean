module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank SKSharp.BudgetScale

public theorem Tail : SKSharp.EL.TailStatement := by
  unfold SKSharp.EL.TailStatement
  intro β hβ K
  obtain ⟨top, C, Cw, Q, A₀, Cbase, G, -, -, -, -, -, -, hG, base⟩ :=
    earlyBaseBand_paid hβ
  refine ⟨G, hG.le, ?_⟩
  filter_upwards [base, ell_tendsto.eventually_ge_atTop A₀, eventually_gt_atTop (0:ℕ)]
    with n hbase hell hn
  intro x hN hL hsub
  rw [← hN] at hbase hell hn
  have hAL : A₀ ≤ x.A := (hell.trans (ell_le_logSize hn)).trans hL
  have : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  have hTI : Integrable (clipTailAt x.D x.H) (freeMeasure x.D) :=
    clipTailAt_integrable x.D x.H (freeMeasure x.D)
  have hIν : Integrable (clipTailAt x.D x.H)
      ((freeMeasure x.D).restrict (cdfBand x.D x.i)) :=
    hTI.restrict
  obtain ⟨-, hTB, -⟩ :=
    (hbase x.D.ρ x.start x.stop x.O x.node x.ord x.μ x.pen).2.2 hAL x.span x.i x.high x.last
  refine ⟨hIν.mono_measure hsub, ?_⟩
  have hmono := integral_mono_measure hsub
    (Filter.Eventually.of_forall (clipTailAt_nonneg x.D x.H)) hIν
  exact (hmono.trans hTB).trans_eq (mul_assoc _ _ _).symm

end SKSharp.EarlyLong.Proofs
