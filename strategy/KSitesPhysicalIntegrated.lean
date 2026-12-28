module
public import WeakClock
public import KSitesLinearPhysical

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar

variable {O : Type} [Fintype O] {n : ℕ}
variable {S : Spine (Name O)} {a b : O} {p₀ p₁ : ClockLevel}

theorem linearResponseOff_chart (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (i : ℕ)
    (geo : LinearSpineGeometry S a b p₀ p₁) {q : ClockLevel} (hq : p₀≤q) :
    linearResponseOff D hρ.1 (CompactRow.ofTrial D hn hρ clock) G a b (physicalPairChart D clock S a b q)
      i ((trialClockEquiv D clock).symm q) =
      scalarLinearOff D clock hρ.1 G a b i (imageProfile D) (S.pairChart (.inl a) (.inl b) q) q := by
  have h := physicalPairChart_facts D clock geo hq
  rw [linearResponseOff_eq_scalarLinearOff D hn hN hρ clock mass G a b hab i _ h.1 h.2.1 h.2.2,
    physicalPairChart_warp,varianceMap_trialClockEquiv_symm]

theorem linearResponseSecond_chart (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (geo : LinearSpineGeometry S a b p₀ p₁) {q : ClockLevel} (hq : p₀≤q) :
    linearResponseSecond D hρ.1 (CompactRow.ofTrial D hn hρ clock) G a b (physicalPairChart D clock S a b q)
      i j ((trialClockEquiv D clock).symm q) =
      scalarDerivativeAlong D clock hρ.1 G a b i j (imageProfile D) S q := by
  have h := physicalPairChart_facts D clock geo hq
  rw [linearResponseSecond_eq_scalarLinearDerivative D hn hN hρ clock mass G a b hab i j hij
    _ h.1 h.2.1 h.2.2,physicalPairChart_warp,varianceMap_trialClockEquiv_symm,
    scalarDerivativeAlong,kernelLevel_coe]

theorem linearResponseOff_integrated (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i j : ℕ) (hij : i≠j)
    (geo : LinearSpineGeometry S a b p₀ p₁)
    (l u : ClockLevel) (hl : l<p₀) (hu : p₁<u) (hS : S.avoidsWindow (Ioo l u)) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let T := physicalPairChart D clock S a b
    let ψ := (trialClockEquiv D clock).symm
    (∫ r in (p₀:ℝ)..(p₁:ℝ), linearResponseSecond D hρ.1 Q G a b (T (kernelLevel r)) i j (ψ (kernelLevel r))) =
      linearResponseOff D hρ.1 Q G a b (T p₁) i (ψ p₁) -
      linearResponseOff D hρ.1 Q G a b (T p₀) i (ψ p₀) := by
  intro Q T ψ
  have hν (q : ClockLevel) : parisiFreeMeasure (imageProfile D) D.s {q}=0 := by
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 q
  rw [linearResponseOff_chart D hn hN hρ clock mass G hab i geo geo.interval.le,
    linearResponseOff_chart D hn hN hρ clock mass G hab i geo le_rfl,
    ← scalarLinearOff_integrated D clock hρ.1 G hab hG i j hij (imageProfile D) mass.2.1 hν geo l u hl hu hS]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show (p₀:ℝ)≤p₁ from geo.interval.le)]
  intro r hr
  have hI : r∈Icc (0:ℝ) 1 := ⟨p₀.property.1.trans hr.1,hr.2.trans p₁.property.2⟩
  have hq : (kernelLevel r:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hI)
  have hqr : p₀≤kernelLevel r := by change (p₀:ℝ)≤(kernelLevel r:ℝ); rw [hq]; exact hr.1
  simpa only [hq] using linearResponseSecond_chart D hn hN hρ clock mass G hab i j hij geo hqr

theorem linearResponse_eq_off_add_tie (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (G : (O → Configuration D.N) → ℝ) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (geo : LinearSpineGeometry S a b p₀ p₁) (l q u : ClockLevel) (hq₀ : p₀≤q) (hq : q∈Ioo l u)
    (hS : S.avoidsWindow (Ioo l u)) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let T := physicalPairChart D clock S a b q
    let p := (trialClockEquiv D clock).symm q
    linearResponse D hρ.1 Q G (pair a b) T i =
      linearResponseOff D hρ.1 Q G a b T i p + scalarLinearTieValue D clock hρ.1 G i (imageProfile D) S q := by
  intro Q T p
  have hT := physicalPairChart_facts D clock geo hq₀
  have hν : parisiFreeMeasure (imageProfile D) D.s {q}=0 := by
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 q
  rw [linearResponse_eq_scalarLinearFull D hn hN hρ clock mass G a b hab i T hT.1 hT.2.1 hT.2.2,
    physicalPairChart_warp,linearResponseOff_chart D hn hN hρ clock mass G hab i geo hq₀,
    ← scalarLinearAlong_eq_off D clock hρ.1 G hab hG i (imageProfile D) mass.2.1 l q u hq hS geo hq₀ hν,
    scalarLinearAlong,kernelLevel_coe,sub_add_cancel]

end
end SKSharp.Heat.Sites
