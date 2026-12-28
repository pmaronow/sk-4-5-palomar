module
public import SX.Long.Statements.ExteriorMotion
public import HeatCombPrefix
public import UShortClip
public import UQClipExterior

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper

private theorem seed_priorTest (D : Trial) (H : ℝ) (q : Level)
    (U : Finset SKSharp.LongTwig.O)
    (ha : SKSharp.Long.Exterior.a ∉ U) (hb : SKSharp.Long.Exterior.b ∉ U)
    (h0 : SKSharp.LongTwig.side false ∈ U) (h1 : SKSharp.LongTwig.side true ∈ U) :
    SKSharp.Heat.Sites.PriorTest SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b U
      (SKSharp.LongTwig.seed D H q) :=
  { left := ha
    right := hb
    supported := by
      intro f g hfg
      unfold SKSharp.LongTwig.seed
      rw [hfg _ h0, hfg _ h1] }

private theorem clip_cont_aux (H : ℝ) : Continuous (SKUpper.clip H) := by
  unfold SKUpper.clip
  fun_prop

private theorem seed_measurable (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    (y : SKSharp.LongTwig.O → (Fin D.N → Bool)) :
    Measurable (fun z : SKSharp.LongList => SKSharp.LongTwig.seed D H z.2 y) := by
  have hE : Continuous (SKUpper.expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  have hc : Continuous (fun q : Level =>
      SKUpper.clip H (QuantitativePaper.overlap D.N (y (SKSharp.LongTwig.side false))
        (y (SKSharp.LongTwig.side true)) - SKUpper.expectedSelfOverlap D q)) :=
    (clip_cont_aux H).comp (continuous_const.sub hE)
  have hm : Measurable (fun q : Level =>
      SKSharp.UpperFlank.centeredPairClipAt D H q (y (SKSharp.LongTwig.side false))
        (y (SKSharp.LongTwig.side true))) :=
    hc.measurable.sub (SKSharp.UpperFlank.clipMeanAt_measurable D hρ H)
  exact hm.comp measurable_snd

public theorem ExteriorPrior : SKSharp.Long.Exterior.PriorStatement := by
  intro d t hdata z
  have hH : 0 ≤ d.H := (hdata.scale.pos.2.2.1).le
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · apply seed_priorTest d.D d.H z.2
    · simp [SKSharp.Long.Exterior.a, SKSharp.LongTwig.current, SKSharp.LongTwig.side]
    · simp [SKSharp.Long.Exterior.b, SKSharp.LongTwig.current, SKSharp.LongTwig.side]
    · simp
    · simp
  · exact SKSharp.UpperFlank.centeredPairClipAt_bound d.D hH z.2
      (y (SKSharp.LongTwig.side false)) (y (SKSharp.LongTwig.side true))
  · exact seed_measurable d.D d.ht.1 d.H y

end SKSharp.Long.Proofs
