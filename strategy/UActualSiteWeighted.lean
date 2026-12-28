module
public import UActualSiteMoment
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.Assemblies.III.RouteSingleForkSiteSupportedMeets
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Route
open scoped Classical

namespace SKSharp
noncomputable section

open private PairedSiteWithinMoveAEV6.mono
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

theorem actualSingleForkSiteWeighted_cost
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {p : Level} (hp : prescribedOriginal D p)
    (packet : singleForkAppendsChoice D p) :
    let A := packet.val
    PairedSiteWithinMoveAEV6 D A.base (fun u =>
      PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        let X := A.summand u v
        |scalarSourceCumulant D X 0 1 *
          originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
          scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ 48 / (D.N : ℝ))) := by
  intro A
  have sr := actualPrivateForkScalarRow D clock mass
  refine (singleForkSite_supportedMeets hp packet).mono fun u hu => hu.mono fun v ⟨h₁,h₂⟩ => ?_
  let X := A.summand u v
  have mom (B : Finset (Fin 3)) : |scalarPairMoment D X 0 1 B| ≤ 1 :=
    PrivateForkGeometry.privateForkScalarMoment_abs_le_oneV6 D sr.admissible sr.monotone sr.zero sr.one X 0 1 B
  let s : Set (Fin 1) := {0}
  have hs : s.Subsingleton := fun a _ b _ => Subsingleton.elim a b
  have scalar : |scalarSourceCumulant D X 0 1| ≤ 6 := by
    exact (scalarCumulant_variation_of_blocks s (fun B _ => scalarPairMoment D X 0 1 B)
      (fun B _ _ => mom B) (fun B => by rw [eVariationOn.subsingleton _ hs]; norm_num)).1
        0 (mem_singleton _)
  have means := clock.2.2.2.2.2.2.2.2.2.2.1
  have site := actualSingleForkSiteMoment_cost hN clock X (means _ h₁).1 (means _ h₂).1
  change |scalarSourceCumulant D X 0 1 *
    originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
    scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ _
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul scalar site (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end
end SKSharp
