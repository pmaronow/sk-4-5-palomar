module
public import WeakClock
public import SitesListMajorant
public import SitesSquareLists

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

include hn hN hν in
theorem frame_constant (F : PairFrame D χ T a b u ℓ J) (i : ℕ) (k : ι) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D))
      (fun _ => 1) {i} (singlePower i 4) (T z))
      (frameFactor ℓ * ((Fintype.card ι:ℝ)*unweightedPaid D J) * χ.real univ) := by
  intro Q
  have hD : 2≤D.N := by rw [hN]; omega
  have hw : 0<(1:ℝ) := by norm_num
  have hp := singletonPaid_nonneg D hD hρ.1 (0:Level) 0 hw 0 zero_le_one J
  rw [singletonPaid_zero D hD hρ.1] at hp
  have hf : 0 ≤ frameFactor ℓ := by unfold frameFactor; positivity
  refine ((mass_majorant χ).scale (mul_nonneg hf (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hp))).mono ?_
  filter_upwards [F.support,F.moment,F.diagram] with z hs hj ht
  obtain ⟨hl,ho,hlive,hsize,hL,hpairs⟩ := ht
  let _ : IsProbabilityMeasure (replicaLaw D (u k z)) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have H := listSingleton_price D hn hN hρ clock hν (T z) hl ho hlive (F.diff k) (hpairs k).1
    (cuts := fun j => u j z) k (hpairs k).2 hL rfl hs i hw 0
    (show replicaMoment D (u k z) 1 (2*0)≤1 by
      unfold replicaMoment
      simp only [mul_zero,pow_zero,integral_const,probReal_univ,one_smul,le_refl]) hj
  have he : localOldRestPower Q (u k z) 1 0 (a k) (b k)=(fun _ => 1) := funext fun _ => pow_zero _
  dsimp only at H
  rw [he] at H
  refine H.trans ?_
  simp only [singletonPaid_zero D hD hρ.1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (frameFactor_mono hsize) (by positivity)

variable {σ : Type} [Fintype σ]

def oldTestCharge (D : Trial) (ℓ m r : ℕ) (C J mass W : ℝ) :=
  C * (frameFactor ℓ * ((m:ℝ)*unweightedPaid D J) * mass + (r:ℝ)*W)

include hn hN hν in
set_option maxHeartbeats 1600000 in
theorem frame_sum (F : PairFrame D χ T a b u ℓ J) (i : ℕ) (k : ι) (d : σ → ι)
    (B : σ → Budget) (f : Y → (O → Configuration n) → ℝ) {C : ℝ} (hC : 0≤C)
    (hf : let Q := ofTrial D hn hρ clock
      ∀ᵐ z ∂χ, ∀ w, |f z w| ≤ C*(1+∑ j, localOldRestPower Q (u (d j) z)
        (B j).w ((B j).j+1) (a (d j)) (b (d j)) w))
    (h : ∀ j, let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D))
        (localOldRestPower Q (u (d j) z) (B j).w ((B j).j+1) (a (d j)) (b (d j)))
        {i} (singlePower i 4) (T z)) W) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => singlePrice D Q (f z) (T z) i 4)
      (oldTestCharge D ℓ (Fintype.card ι) (Fintype.card σ) C J (χ.real univ) W) := by
  intro Q
  let G (z : Y) : Option σ → (O → Configuration n) → ℝ
    | none => fun _ => 1
    | some j => localOldRestPower Q (u (d j) z) (B j).w ((B j).j+1) (a (d j)) (b (d j))
  let g (j : Option σ) (z : Y) := Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (G z j)
    {i} (singlePower i 4) (T z)
  have h₀ := frame_constant D hn hN hρ clock hν F i k
  have h₁ := Majorant.finsetPrice Finset.univ (fun j : σ => g (some j)) (C := W) (fun j _ => h j)
  rw [Finset.card_univ] at h₁
  refine ((h₀.add h₁).scale hC).mono ?_
  filter_upwards [hf,F.diagram] with z hz ht
  refine (Q.jointWeight_dom D.profile.val D.profile.property hν (fun w => |f z w|) (G z)
    (fun _ => C) (fun _ => abs_nonneg _) (fun w => ?_) {i} (singlePower i 4) (T z) ht.1 ht.2.1 ht.2.2.1).trans_eq ?_
  · rw [← Finset.mul_sum,Fintype.sum_option]
    exact hz w
  rw [← Finset.mul_sum,Fintype.sum_option]
  rfl

end
end SKSharp.Heat.Sites
