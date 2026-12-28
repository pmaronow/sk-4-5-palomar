module
public import WeakClock
public import HeatCompactExpansion
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup

theorem trialVarianceClock_properties (D : Trial) (h : WeakClock D) :
    Continuous (varianceMap D) ∧ StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 := by
  rcases h with ⟨_,_,_,⟨e,he⟩,hm,hz,hh,_⟩
  have hre : varianceMap D = e := funext fun p => (he p).symm
  exact ⟨hre ▸ e.continuous,hm,hz,hh⟩

def trialClock (D : Trial) (r : ℝ) : ℝ := varianceMap D (projIcc 0 1 zero_le_one r)

def ofTrial (D : Trial) {n : ℕ} (hn : 0 < n)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (h : WeakClock D) : CompactRow n where
  n_pos := hn
  beta := D.β
  beta_pos := D.positiveBeta
  time := oldTime D
  time_range := ⟨sub_pos.mpr hρ.2,by unfold oldTime; linarith [hρ.1]⟩
  floor := D.s
  floor_range := ⟨D.floorRange.1,D.floorRange.2.trans (by norm_num)⟩
  clock := trialClock D
  clock_mono := fun a b hab => (trialVarianceClock_properties D h).2.1.monotone (monotone_projIcc zero_le_one hab)
  clock_continuous := continuous_subtype_val.comp ((trialVarianceClock_properties D h).1.comp continuous_projIcc)
  clock_zero := by
    rw [trialClock,projIcc_left]
    change (varianceMap D (0:Level):ℝ) = 0
    rw [(trialVarianceClock_properties D h).2.2.1]
    rfl
  clock_one := by
    rw [trialClock,projIcc_right]
    change (varianceMap D (1:Level):ℝ) = 1
    rw [(trialVarianceClock_properties D h).2.2.2]
    rfl

theorem ofTrial_levelClock (D : Trial) {n : ℕ} (hn : 0 < n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) : (ofTrial D hn hρ h).levelClock = varianceMap D := by
  funext p
  apply Subtype.ext
  change ↑(varianceMap D (projIcc 0 1 zero_le_one p)) = (varianceMap D p : ℝ)
  rw [projIcc_of_mem _ p.property]

theorem ofTrial_fieldRate (D : Trial) {n : ℕ} (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) : (ofTrial D hn hρ h).fieldRate = fieldSpeed D.β D.ρ := by
  change (1-(1-D.ρ))*D.β^2 = D.β^2*D.ρ
  ring

theorem ofTrial_alpha (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) : (ofTrial D hn hρ h).alpha = incidentVariance D := by
  change (n:ℝ)*(oldTime D*(D.β^2/(n+1:ℝ))) = incidentVariance D
  rw [incidentVariance,hN,Nat.cast_add,Nat.cast_one]
  ring

theorem ofTrial_scalarRate (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) : (ofTrial D hn hρ h).scalarRate = scalarSpeed D := by
  change (ofTrial D hn hρ h).fieldRate + (ofTrial D hn hρ h).alpha = _
  rw [ofTrial_fieldRate,ofTrial_alpha D hn hN hρ h]
  rfl

theorem ofTrial_center (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) (q : Level) : (ofTrial D hn hρ h).center q = extendedMean D q := by
  have he : (varianceMap D q : ℝ) =
      (fieldSpeed D.β D.ρ * (q:ℝ)+incidentVariance D*extendedMean D q)/scalarSpeed D := by
    rcases h with ⟨_,_,_,_,_,_,_,_,h,_,_,_⟩
    exact h q
  have hα : 0 < incidentVariance D := h.2.1
  have hd : 0 < scalarSpeed D := h.2.2.1
  have hφ : (ofTrial D hn hρ h).clock q = varianceMap D q :=
    congrArg (fun f : ClockLevel→ClockLevel => ((f q):ℝ)) (ofTrial_levelClock D hn hρ h)
  unfold center
  rw [ofTrial_scalarRate D hn hN hρ h,ofTrial_fieldRate,ofTrial_alpha D hn hN hρ h,hφ,he]
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
  have hx : fieldSpeed D.β D.ρ*(q:ℝ)+incidentVariance D*extendedMean D q-fieldSpeed D.β D.ρ*(q:ℝ) =
      incidentVariance D*extendedMean D q := by ring
  rw [hx,mul_div_cancel_left₀ _ hα.ne']

variable {n : ℕ} {O : Type} [Fintype O]

theorem trialCompactExpansion (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (T : CompactTree (MarkedNames.Name O)) (hT : T.labels = (MarkedNames.active (O := O) ∅).val)
    (ho : T.orderedForks) (hLive : T.occupied)
    (pool : Cavity.Labels) (r : ℕ) (hr : r+1 ≤ pool.card) :
    let Q := ofTrial D hn hρ clock
    |Q.W D.profile.val F L true ∅ ∅ T - ∑ j ∈ Finset.range (r+1),
      Cavity.poolAverage pool j (Q.coefficient D.profile.val (.ofFree D.s (freeMeasure D)) F L T) / (j ! : ℝ)| ≤
      SKRow.Schedule.uniformRemainder r T.leafCount (scalarSpeed D) C G := by
  let Q := ofTrial D hn hρ clock
  have h := Q.compactExpansion D.profile.val D.profile.property hν F L hC hG hF hL T hT ho hLive pool r hr
  rw [show Q.scalarRate = scalarSpeed D from ofTrial_scalarRate D hn hN hρ clock] at h
  exact h

end
end SKSharp.Heat.CompactRow
