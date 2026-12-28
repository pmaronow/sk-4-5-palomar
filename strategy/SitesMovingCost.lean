module
public import WeakClock
public import SitesMovingRow
public import HeatAbsoluteExpansion
public import HeatAbsolutePower

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

def singlePrice (D : Trial) (Q : CompactRow n) (F : (O → Configuration n) → ℝ)
    (T : CompactTree (Name O)) (i k : ℕ) : ℝ :=
  Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (fun w => |F w|) {i} (singlePower i k) T

def retention (r ℓ : ℕ) : ℝ := (2*((ℓ:ℝ)+2*(r+1:ℝ)))^(2*r)

theorem retain_price (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (F : (O → Configuration n) → ℝ)
    (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val)
    (ho : T.orderedForks) (hLive : T.occupied) (pool : Labels) (r : ℕ)
    (hr : pool.card = r+1) :
    let Q := ofTrial D hn hρ clock
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    Q.absoluteMomentSum D.profile.val v (fun w => |F w|) T pool r ≤
      retention r T.leafCount * ∑ i ∈ pool, singlePrice D Q F T i (r+1) := by
  intro Q v
  obtain ⟨B,hB,hF⟩ := finite_bound F
  let H w := |F w|
  have hH (w : O → Configuration n) : 0 ≤ H w := abs_nonneg _
  have hHB (w : O → Configuration n) : |H w| ≤ B := by
    unfold H; rw [abs_abs]; exact hF w
  have hA : pool.Nonempty := Finset.card_pos.mp (by omega)
  have h := Q.jointWeight_absolute_le D.profile.val D.profile.property hν H hH hB hHB hA T ht ho hLive
  have hset : pool.powersetCard (r+1) = {pool} := by rw [← hr,Finset.powersetCard_self]
  unfold absoluteMomentSum
  rw [hset,Finset.sum_singleton,Finset.mul_sum]
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [one_mul,hr]
  have hR : 2*((T.leafCount:ℝ)+((tags (marks (O := O)) pool).length:ℝ)) ≤
      2*((T.leafCount:ℝ)+2*(r+1:ℝ)) := by
    rw [tags_card,hr]; push_cast; exact le_rfl
  have hJ := Q.jointWeight_single_retain D.profile.val D.profile.property hν H hH hB hHB hi
    (r+1) T ht ho hLive hR
  simp only [tags_card,Finset.card_erase_of_mem hi,hr,Nat.add_sub_cancel] at hJ
  exact hJ

def expansionFactor (d : ℝ) (r ℓ : ℕ) :=
  jointRemainderFactor d r ℓ * retention r ℓ

theorem product_expansion (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0) (a b : O)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (G' : (O → Configuration D.N) → ℝ) (hG : Casts D hN G G')
    (hi : Invariant G) (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val)
    (ho : T.orderedForks) (hs : ∀ q ∈ T.forkNodes, q ∈ freeSupport D) (hLive : T.occupied)
    (pool : Labels) (r : ℕ) (hr : pool.card=r+1) :
    let Q := ofTrial D hn hρ clock
    let μ := D.profile.val
    |original Q μ (timesOverlap G a b) T - polynomial D hρ.1 Q G' a b T pool r| ≤
      expansionFactor (scalarSpeed D) r T.leafCount * (∑ i ∈ pool, singlePrice D Q F T i (r+1)) +
        siteBudget Q (freeMeasure D) r T.size (siteError Q μ F G T) := by
  intro Q μ
  obtain ⟨C,hC,hF⟩ := finite_bound F
  have hL (w : O → Bool) : |pair a b w| ≤ 1 := by
    unfold pair Paper.spinSign
    cases w a <;> cases w b <;> norm_num
  have h := Q.absoluteCompactExpansion μ D.profile.property hν F (pair a b) hC hF hL T ht ho hLive pool r hr.ge
  have hsingle := retain_price D hn hρ clock hν F T ht ho hLive pool r hr
  have hfac : 0 ≤ jointRemainderFactor Q.scalarRate r T.leafCount := by
    unfold jointRemainderFactor partitionLoss; positivity
  refine (product_row D hn hρ clock hN hν a b F G G' hG hi T ht ho hs pool r (by omega)).trans
    (add_le_add (h.trans ((mul_le_mul_of_nonneg_left hsingle hfac).trans_eq ?_)) le_rfl)
  unfold expansionFactor
  rw [← mul_assoc,show Q.scalarRate = scalarSpeed D from ofTrial_scalarRate D hn hN hρ clock]

end
end SKSharp.Heat.Sites
