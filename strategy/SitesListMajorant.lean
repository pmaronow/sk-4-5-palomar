module
public import WeakClock
public import SitesListPrice
public import HeatUnweightedBirth
public import HeatWeightLimit
public import SitesMovingCost

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Spine MarkedNames Cavity CompactRow SKSharp.Path SKSharp.Moving
variable (D : Trial) {O : Type} [Fintype O] {ι : Type*} [Fintype ι]
    {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
    {T : Y → CompactTree (Name O)} {a b : ι → O} {u : ι → Y → Level}
    {ℓ : ℕ} {J P W : ℝ}
variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ z, freeMeasure D {z} = 0)

structure PairFrame (χ : Measure Y) (T : Y → CompactTree (Name O)) (a b : ι → O)
    (u : ι → Y → Level) (ℓ : ℕ) (J : ℝ) : Prop where
  meas : ∀ j, Measurable (u j)
  diff : ∀ j, a j ≠ b j
  support : ∀ᵐ z ∂χ, ∀ j, u j z ∈ freeSupport D
  moment : ∀ᵐ z ∂χ, ∀ j, replicaMoment D (u j z) 1 8≤J
  diagram : ∀ᵐ z ∂χ, (T z).labels=(active (O := O) ∅).val ∧ (T z).orderedForks ∧ (T z).occupied ∧
    (T z).size ≤ ℓ ∧ (∀ q ∈ (T z).forkNodes, q ∈ range (fun j => u j z)) ∧
    ∀ j, ¬(T z).shareLeaf (.inl (a j)) (.inl (b j)) ∧
      (T z).sharedLevel (.inl (a j)) (.inl (b j)) = u j z

def frameFactor (ℓ : ℕ) : ℝ := 4*(ℓ:ℝ)^2*((ℓ:ℝ)+2)^2

theorem frameFactor_mono {k ℓ : ℕ} (h : k ≤ ℓ) : frameFactor k ≤ frameFactor ℓ := by
  have h' : (k:ℝ) ≤ ℓ := by exact_mod_cast h
  unfold frameFactor
  gcongr

def frameBill (D : Trial) (B : Budget) (v P J mass : ℝ) : ℝ :=
  restMultiplier D (B.j+1)*((1+(freeMeasure D).real univ)^2*localBirthBudget D B.w (B.j+1) P J*mass+
    20*(primary B v*(∫ q,fourthReplica D q ∂freeMeasure D)+16*secondary B v))

include hn hN hν in
set_option maxHeartbeats 1000000 in
theorem frame_price (F : PairFrame D χ T a b u ℓ J) (i : ℕ) (k : ι)
    {B : Budget} {v : ℝ} (hv : 0<v) (hw : 0<B.w) (hP : 0≤P)
    (d : B.Valid D χ (u k)) (hK : ∀ᵐ z ∂χ, replicaMoment D (u k z) B.w (2*(B.j+1))≤P)
    (hCut : ∀ j, ∀ᵐ z ∂χ, Moving.eligible B (u k z) 0 (u j z)) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D))
      (localOldRestPower Q (u k z) B.w (B.j+1) (a k) (b k)) {i} (singlePower i 4) (T z))
      (frameFactor ℓ * ((Fintype.card ι:ℝ)*frameBill D B v P J (χ.real univ))) := by
  intro Q
  let c (j : ι) (z : Y) := singletonPaid D hρ.1 (u k z) (u j z) B.w (B.j+1) P J
  have h := Majorant.finsetPrice Finset.univ c (C := frameBill D B v P J (χ.real univ))
    (fun j _ => singletonPaid_majorant D hρ.1 d hw hv d.localEstimates.hh (F.meas k) (F.meas j) (hCut j) hP J)
  rw [Finset.card_univ] at h
  refine (h.scale (show 0≤frameFactor ℓ by unfold frameFactor; positivity)).mono ?_
  filter_upwards [F.support,F.moment,F.diagram,hK] with z hs hj ht hk
  obtain ⟨hl,ho,hlive,hsize,hL,hpairs⟩ := ht
  refine (listSingleton_price D hn hN hρ clock hν (T z) hl ho hlive (F.diff k) (hpairs k).1
    (cuts := fun j => u j z) k (hpairs k).2 hL rfl hs i hw (B.j+1) hk hj).trans ?_
  apply mul_le_mul_of_nonneg_right (frameFactor_mono hsize)
  exact Finset.sum_nonneg fun j _ => singletonPaid_nonneg D d.localEstimates.hN hρ.1 _ _ hw _ hP _

end
end SKSharp.Heat.Sites
