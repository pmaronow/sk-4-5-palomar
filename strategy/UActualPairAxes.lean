module
public import UOrderedGroups
public import UActualClock
public import UNearMaskReceipts
import all UFarGeometry
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private farBand_upperCDF from UFarGeometry

def actualPairAxes (D : Trial) : Fin 5 → Level → ℝ :=
  ![Subtype.val, Subtype.val, expectedSelfOverlap D, fun q => (varianceMap D q:ℝ),
    fun q => cdf D q]

def actualPairWidths (H W : ℝ) : Fin 5 → ℝ := ![H,W,H,H,H]

def actualPairRadii (Q far v : ℝ) : Fin 5 → ℝ := ![Q*v,Q*v,3*far*v,far*v,2*v]

def actualPairCount (Q far v H W : ℝ) : ℕ :=
  commonCellCount (actualPairWidths H W) (actualPairRadii Q far v)

def actualPairCell (D : Trial) (S : Set Level) (Q far v H W : ℝ)
    (a : Fin (actualPairCount Q far v H W)) : Set Level :=
  commonCell (actualPairAxes D) (actualPairWidths H W) S a.val

private theorem actualPairAxes_monotone {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) :
    ∀ a : Fin 5, Monotone (actualPairAxes D a) := by
  intro a
  have hG := (spinMomentsBracketsMeanEvolution_of_base D hN clock.1.1).2.1
  fin_cases a
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact hG
  · exact fun _ _ h => clock.2.2.2.2.1.monotone h
  · exact fun _ _ h => Paper.parisiCDF_monotone _ h

theorem actualPairAxisData {D : Trial} (hN : 2 ≤ D.N) (hρ : D.ρ ≤ 1/2)
    (clock : VarianceClockGeometry D) (i : ℕ) {Q far : ℝ} (S : Set Level)
    (hSub : S ⊆ hardNear D i far ∩ freeSupport D)
    (hPhys : ∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i) :
    let v := bandValue D.s i
    let f := actualPairAxes D
    let R := actualPairRadii Q far v
    (∀ a, Monotone (f a)) ∧
      (∀ q ∈ S, ∀ a, 0 ≤ f a q) ∧ (∀ q ∈ S, ∀ a, f a q ≤ R a) := by
  intro v f R
  have h₀ (q : Level) (_ : q ∈ S) (a : Fin 5) : 0 ≤ f a q := by
    fin_cases a
    · exact q.property.1
    · exact q.property.1
    · exact (QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D)
        D.s (oldTimeBound D) q).1
    · exact (varianceMap D q).property.1
    · exact Paper.parisiCDF_nonneg _ _
  have hBound (q : Level) (hq : q ∈ S) (a : Fin 5) : f a q ≤ R a := by
    have hq' := hSub hq
    fin_cases a
    · exact hPhys q hq
    · exact hPhys q hq
    · exact (mean_le_three_varianceMap D hN hρ hq'.2).trans
        ((mul_le_mul_of_nonneg_left hq'.1.2 (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by
          change 3*(far*v) = 3*far*v
          ring))
    · exact hq'.1.2
    · exact farBand_upperCDF hq'.1.1
  exact ⟨actualPairAxes_monotone hN clock,h₀,hBound⟩

theorem actualPairCells {D : Trial} (hN : 2 ≤ D.N) (hρ : D.ρ ≤ 1/2)
    (clock : VarianceClockGeometry D) (i : ℕ) {Q far H W : ℝ} (hQ : 0 ≤ Q) (hFar : 0 ≤ far)
    (hH : 0 < H) (hW : 0 < W) (S : Set Level) (hS : MeasurableSet S)
    (hSub : S ⊆ hardNear D i far ∩ freeSupport D)
    (hPhys : ∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i) :
    let v := bandValue D.s i
    let m := actualPairCount Q far v H W
    let C := actualPairCell D S Q far v H W
    (∀ a, MeasurableSet (C a)) ∧
    Pairwise (fun a b => Disjoint (C a) (C b)) ∧
    (⋃ a, C a) = S ∧
    (m:ℝ) ≤ 1+(Q+4*far+2)*v/H+Q*v/W ∧
    ∀ a (p q : Level), p ∈ C a → q ∈ C a →
      |(p:ℝ)-(q:ℝ)| ≤ H ∧ |(p:ℝ)-(q:ℝ)| ≤ W ∧
      |expectedSelfOverlap D p-expectedSelfOverlap D q| ≤ H ∧
      |(varianceMap D p:ℝ)-(varianceMap D q:ℝ)| ≤ H ∧ |cdf D p-cdf D q| ≤ H := by
  intro v m C
  let f := actualPairAxes D
  let w := actualPairWidths H W
  let R := actualPairRadii Q far v
  have hv := Geometry.bandValue_pos D i
  have hF := actualPairAxes_monotone hN clock
  have hw (a : Fin 5) : 0 < w a := by
    fin_cases a <;> first | exact hH | exact hW
  have hR (a : Fin 5) : 0 ≤ R a := by
    fin_cases a <;> dsimp [R,actualPairRadii] <;> positivity
  obtain ⟨_,h₀,hBound⟩ := actualPairAxisData hN hρ clock i S hSub hPhys
  refine ⟨fun a => commonCell_measurable (fun a => (hF a).measurable) hS a.val,
    fun a b h => commonCell_disjoint f w S (fun e => h (Fin.ext e)),
    commonCell_cover (fun a => (hw a).le) hBound,?_ ,?_⟩
  · have h := commonCell_count (fun a => (hw a).le) hR
    change (m:ℝ) ≤ _ at h
    refine h.trans_eq ?_
    simp [R,w,actualPairRadii,actualPairWidths,Fin.sum_univ_succ]
    ring
  · intro a p q hp hq
    have h := commonCell_span hw (fun j => (hF j).monotoneOn S) h₀ hq hp
    exact ⟨h 0,h 1,h 2,h 3,h 4⟩

end
end SKSharp.UpperFlank
