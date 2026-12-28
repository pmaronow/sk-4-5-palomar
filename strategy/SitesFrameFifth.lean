module
public import WeakClock
public import SitesFifthMark
public import SitesListCombined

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

variable {δ ε C : ℝ}

omit [Fintype O] in
include hn hN in
theorem old_rest_uniform {t : Level} (ht : t ∈ freeSupport D) {w : ℝ} (hw : 0<w)
    (m : ℕ) (a b : O) (z : O → Configuration n) :
    localOldRestPower (ofTrial D hn hρ clock) t w m a b z ≤ (2/w)^m := by
  have h₀ := (clock.2.2.2.2.2.2.2.2.2.2.1 t ht).1
  unfold localOldRestPower
  rw [(ofTrial_center D hn hN hρ clock t).trans h₀,abs_div,abs_of_pos hw]
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hw.le
  refine (abs_sub _ _).trans ?_
  have h := mean01 D t
  rw [abs_of_nonneg h.1]
  linarith only [abs_vectorOverlap_le_one hn (z a) (z b),h.2]

def priceTail (D : Trial) (w : ℝ) (m : ℕ) (ε : ℝ) :=
  (2/w)^m * (scalarSpeed D)^5 * ε * (1+(freeMeasure D).real univ)^2

include hn hN hν in
set_option maxHeartbeats 1200000 in
theorem frame_fifth (F : PairFrame D χ T a b u ℓ J) (i : ℕ) (k : ι)
    {w : ℝ} (hw : 0<w) (m : ℕ) (hP : 0≤P)
    (hδ : 0≤δ) (hε : 0≤ε) (hTail : HasTail D δ ε)
    (hK : ∀ᵐ z ∂χ, replicaMoment D (u k z) w (2*m)≤P)
    (h : ∀ j, Majorant χ (fun z => singletonPaid D hρ.1 (u k z) (u j z) w m P J) W) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D))
      (localOldRestPower Q (u k z) w m (a k) (b k)) {i} (singlePower i 5) (T z))
      (frameFactor ℓ * (markThreshold D δ * ((Fintype.card ι:ℝ)*W) + priceTail D w m ε * χ.real univ)) := by
  intro Q
  let c (j : ι) (z : Y) := singletonPaid D hρ.1 (u k z) (u j z) w m P J
  have h₁ := Majorant.finsetPrice Finset.univ c (C := W) (fun j _ => h j)
  rw [Finset.card_univ] at h₁
  have hD : 0 ≤ markThreshold D δ := mul_nonneg clock.2.1.le (by positivity)
  have hR := clock.2.2.1
  have hE : 0 ≤ (2/w)^m * (scalarSpeed D)^5 * ε := by positivity
  have hT : 0 ≤ priceTail D w m ε := mul_nonneg hE (sq_nonneg _)
  refine (((h₁.scale hD).add ((mass_majorant χ).scale hT)).scale
    (show 0≤frameFactor ℓ by unfold frameFactor; positivity)).mono ?_
  filter_upwards [F.support,F.moment,F.diagram,hK] with z hs hj ht hk
  obtain ⟨hl,ho,hlive,hsize,hL,hpairs⟩ := ht
  refine (listSingleton_affine D hn hN hρ clock hν (T z) hl ho hlive (F.diff k) (hpairs k).1
    (cuts := fun j => u j z) k (hpairs k).2 hL rfl hs i hw m hk hj 5 hD hE ?_).trans ?_
  · intro _ _ V hv hvl hvS
    have h₀ := fifth_small D hn hN hρ clock hν hδ hε hTail i V hv hvl hvS _
      (fun z => pow_nonneg (abs_nonneg _) _) (show 0≤(2/w)^m by positivity)
      (old_rest_uniform D hn hN hρ clock (hs k) hw m (a k) (b k))
    dsimp only at h₀
    rw [ofTrial_scalarRate D hn hN hρ clock] at h₀
    exact h₀
  · simp only [Pi.add_apply,mul_one]
    apply mul_le_mul_of_nonneg_right (frameFactor_mono hsize)
    have hN' : 2≤D.N := by rw [hN]; omega
    exact add_nonneg (mul_nonneg hD (Finset.sum_nonneg fun _ _ =>
      singletonPaid_nonneg D hN' hρ.1 _ _ hw _ hP _)) hT

end
end SKSharp.Heat.Sites
