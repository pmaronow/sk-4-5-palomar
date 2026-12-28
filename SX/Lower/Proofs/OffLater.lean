module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open SKSharp SKSharp.Low
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
open SKSharp.Moving (cumulantRectangleCap cumulantRectangleCap_nonneg)

private theorem slots_congr (ν : Measure ClockLevel) (F G : Times → ℝ) (l : List ClockLevel)
    (σ : Times) (h : ∀ τ : Times, (∀ u, u ∉ l → τ u = σ u) → F τ = G τ) :
    integrateSlots ν F l σ = integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => exact h σ (fun _ _ => rfl)
  | cons u l ih =>
    simp only [integrateSlots]
    congr 1
    funext v
    apply ih
    intro τ hτ
    apply h
    intro y hy
    simp only [List.mem_cons, not_or] at hy
    rw [hτ y hy.2, Function.update_of_ne hy.1]

private theorem weight_scale {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} {χ : Measure T} {H : T → Ω → ℝ} {C E a : ℝ}
    (h : Moving.Weight μ χ H C E) (ha : 0 ≤ a) :
    Moving.Weight μ χ (fun z ω => a * H z ω) (a^2*C) (a^2*E) := by
  refine ⟨mul_nonneg (sq_nonneg a) h.main, mul_nonneg (sq_nonneg a) h.error, ?_, ?_⟩
  · filter_upwards [h.bounded] with z hz
    exact ⟨hz.1.const_mul a, hz.2.mono fun ω hω => mul_nonneg ha hω⟩
  · intro Z M hZ
    have hm := (h.fixed hZ).scale (sq_nonneg a)
    have heq : (fun z => ∫ ω, (a * H z ω)^2 * Z ω ∂μ) =
        fun z => a^2 * (∫ ω, H z ω^2 * Z ω ∂μ) := by
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    rw [heq]
    refine hm.enlarge (le_of_eq ?_)
    ring

private theorem comb_retime_spine {O : Type} (g : ClockLevel → ClockLevel) (b : Observations O) :
    (comb b).retimeClocks g = comb (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [comb, Spine.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih,
      List.map_cons]

private theorem jointPast_map {j : ℕ} (g : ClockLevel → ClockLevel) (u : Fin j → ClockLevel) :
    (jointPast u).map (fun z => (g z.1, z.2)) = jointPast (fun a => g (u a)) := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem offset_le {P : Parameters} (X : Sample P) (w : History.Word) :
    X.offset w false ≤ X.offset w true := by
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  cases w with
  | nil => simp [Sample.offset]
  | cons a t =>
    have h0 : 0 ≤ shift X.r t.length := by unfold shift; positivity
    simp only [Sample.offset, Bool.false_eq_true, ite_false, ite_true]
    linarith

private theorem fits_mono {r η : ℝ} {d d' : ℕ} (hd : d ≤ d')
    (h : Sides.Fits r d' η) : Sides.Fits r d η :=
  ⟨h.1, fun i hi => h.2 i (hi.trans hd)⟩

private theorem route_cap {n : ℕ} (Q : CompactRow n) (m L : ℕ) (hL : 10 ≤ L)
    (hR : Real.exp Q.scalarRate ≤ (2:ℝ)^L) :
    routePairCap Q m 4 2 ≤ ((2:ℝ)^L)^(40*m+30) := by
  set E : ℝ := (2:ℝ)^L with hEdef
  have hE : (1024:ℝ) ≤ E := by
    have : (2:ℝ)^10 ≤ (2:ℝ)^L := pow_le_pow_right₀ (by norm_num) hL
    norm_num at this
    exact this
  have hE1 : (1:ℝ) ≤ E := by linarith
  have hE0 : (0:ℝ) ≤ E := by linarith
  have hrate0 : 0 ≤ Q.scalarRate := Q.scalarRate_pos.le
  set b := Real.sqrt Q.scalarRate with hb
  have hb2 : b^2 = Q.scalarRate := Real.sq_sqrt hrate0
  have hexp : Real.exp (b^2) ≤ E := by rw [hb2]; exact hR
  have hrate : b^2 ≤ E := by
    rw [hb2]
    have := Real.add_one_le_exp Q.scalarRate
    linarith
  have hm2 : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h2E : (2:ℝ)^m ≤ E^m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have hmE : (m:ℝ) ≤ E^m := hm2.trans h2E
  have hEm1 : (1:ℝ) ≤ E^m := one_le_pow₀ hE1
  have htree : scalarTreeSlopeCap b m ≤ E^m * E^m := by
    unfold scalarTreeSlopeCap
    exact mul_le_mul hmE (pow_le_pow_left₀ (Real.exp_nonneg _) hexp m)
      (by positivity) (by positivity)
  have htree0 : 0 ≤ scalarTreeSlopeCap b m := scalarTreeSlopeCap_nonneg b m
  have hmove : scalarMovingSlopeCap b m m * 3 ≤ E^(6*m+4) := by
    unfold scalarMovingSlopeCap
    have h1 : scalarTreeSlopeCap b m * Real.exp (b^2) ≤ E^m * E^m * E :=
      mul_le_mul htree hexp (Real.exp_nonneg _) (by positivity)
    have h2 : (scalarTreeSlopeCap b m * Real.exp (b^2))^2 ≤ (E^m * E^m * E)^2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (m:ℝ)^2 ≤ (E^m)^2 := pow_le_pow_left₀ (by positivity) hmE 2
    have h4 : (m:ℝ)^2 * (scalarTreeSlopeCap b m * Real.exp (b^2))^2 ≤
        (E^m)^2 * (E^m * E^m * E)^2 := mul_le_mul h3 h2 (by positivity) (by positivity)
    have h5 : b^2/2 ≤ E := by linarith [sq_nonneg b]
    have h6 : b^2/2 * ((m:ℝ)^2 * (scalarTreeSlopeCap b m * Real.exp (b^2))^2) ≤
        E * ((E^m)^2 * (E^m * E^m * E)^2) :=
      mul_le_mul h5 h4 (by positivity) hE0
    have h7 : b^2/2 * ((m:ℝ)^2 * (scalarTreeSlopeCap b m * Real.exp (b^2))^2) * 3 ≤
        E * ((E^m)^2 * (E^m * E^m * E)^2) * E :=
      mul_le_mul h6 (by linarith) (by norm_num) (by positivity)
    calc _ ≤ E * ((E^m)^2 * (E^m * E^m * E)^2) * E := h7
      _ = E^(6*m+4) := by ring
  set V := scalarMovingSlopeCap b m m * 3 with hV
  have hV0 : 0 ≤ V := mul_nonneg (scalarMovingSlopeCap_nonneg _ _ _) (by norm_num)
  set W : ℝ := E^(6*m+4) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ hE1
  have harm : scalarArmRectangleCap V V ≤ W^2 := by
    unfold scalarArmRectangleCap
    have hVW : V ≤ W^2 := hmove.trans (by nlinarith)
    have hVV : V * V ≤ W^2 := by
      calc V * V ≤ W * W := mul_le_mul hmove hmove hV0 (by linarith)
        _ = W^2 := by ring
    exact max_le (by nlinarith) (max_le hVW (max_le hVW hVV))
  set A := scalarArmRectangleCap V V with hA
  have hA1 : 1 ≤ A := one_le_scalarArmRectangleCap _ _
  have hcum : cumulantRectangleCap A 2 ≤ E * (W^2)^3 := by
    have he : cumulantRectangleCap A 2 = A + 16*A^2 + 128*A^3 := by
      simp only [cumulantRectangleCap]
      ring
    rw [he]
    have hA2 : A^2 ≤ A^3 := by nlinarith
    have hA3 : A ≤ A^2 := by nlinarith
    have hAW : A^3 ≤ (W^2)^3 := pow_le_pow_left₀ (by linarith) harm 3
    have h145 : A + 16*A^2 + 128*A^3 ≤ 145 * A^3 := by nlinarith
    calc A + 16*A^2 + 128*A^3 ≤ 145 * A^3 := h145
      _ ≤ E * (W^2)^3 := mul_le_mul (by linarith) hAW (by positivity) hE0
  have hlin : (1 + 3*(1+(m:ℝ))) ≤ E * E^m := by
    have : (1 + 3*(1+(m:ℝ))) ≤ 4 * (2:ℝ)^m := by
      have h1 : (m:ℝ) + 1 ≤ (2:ℝ)^m := by
        have := Nat.lt_two_pow_self (n := m)
        exact_mod_cast this
      linarith
    calc _ ≤ 4 * (2:ℝ)^m := this
      _ ≤ E * E^m := mul_le_mul (by linarith) h2E (by positivity) hE0
  have hlin4 : (1 + 3*(1+(m:ℝ)))^4 ≤ (E * E^m)^4 :=
    pow_le_pow_left₀ (by positivity) hlin 4
  have hconst : (4:ℝ) * (4:ℝ)^4 ≤ E := by norm_num; linarith
  unfold routePairCap
  simp only []
  calc 4*((4:ℝ)^4*(1+3*(1+(m:ℝ)))^4)*cumulantRectangleCap A 2
      = ((4:ℝ) * (4:ℝ)^4) * (1+3*(1+(m:ℝ)))^4 * cumulantRectangleCap A 2 := by ring
    _ ≤ E * (E * E^m)^4 * (E * (W^2)^3) := by
        apply mul_le_mul (mul_le_mul hconst hlin4 (by positivity) hE0) hcum
          (cumulantRectangleCap_nonneg (by linarith) _) (by positivity)
    _ = E^(40*m+30) := by rw [hW]; ring

private theorem pay_bound (c r3 Bs w2 : ℝ) (hc : 1 ≤ c) (hr : 0 < r3) (hw2 : 1 ≤ w2)
    (hB : Bs ≤ w2 * r3) :
    Moving.payment (c^2*c) (c^2*(c*r3)) 1 Bs r3 ≤ 2048 * c^3 * w2 * r3 := by
  unfold Moving.payment
  have hc3 : 1 ≤ c^3 := one_le_pow₀ hc
  have h1 : (c^2*c+1) * Bs ≤ (c^2*c+1) * (w2*r3) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hcw : 1 ≤ c^3 * w2 := by nlinarith
  have h2 : r3 ≤ c^3 * w2 * r3 := by nlinarith
  have h3 : c^2*(c*r3) ≤ c^3 * w2 * r3 := by
    have : c^2*(c*r3) = c^3 * r3 := by ring
    rw [this]
    have : c^3 * r3 ≤ c^3 * r3 * w2 := le_mul_of_one_le_right (by positivity) hw2
    linarith
  have h4 : (c^2*c+1) * (w2*r3) ≤ 2 * (c^3 * w2 * r3) := by
    have : (c^2*c+1) * (w2*r3) = c^3 * w2 * r3 + w2 * r3 := by ring
    rw [this]
    have : w2 * r3 ≤ c^3 * w2 * r3 := by
      have hw0 : 0 ≤ w2 * r3 := by positivity
      nlinarith
    linarith
  nlinarith

private theorem final_bound (d L w : ℕ) (pc pay r3 : ℝ) (hr3 : 0 ≤ r3)
    (hpc0 : 0 ≤ pc) (hpc : pc ≤ ((2:ℝ)^L)^(40*(3*d+14)+30))
    (hpay : pay ≤ 2048 * ((2:ℝ)^(w*(d+1)^2))^3 * (2:ℝ)^w * r3) :
    192 * pc * pay ≤ (2:ℝ)^((710*L+4*w+19)*(d+1)^2) * r3 := by
  have hpow : ∀ k : ℕ, (0:ℝ) ≤ (2:ℝ)^k := fun k => pow_nonneg (by norm_num) k
  have e1 : ((2:ℝ)^L)^(40*(3*d+14)+30) = (2:ℝ)^(L*(40*(3*d+14)+30)) := (pow_mul _ _ _).symm
  have e2 : ((2:ℝ)^(w*(d+1)^2))^3 = (2:ℝ)^(w*(d+1)^2*3) := (pow_mul _ _ _).symm
  rw [e1] at hpc
  rw [e2] at hpay
  generalize hk1 : L*(40*(3*d+14)+30) = k1 at hpc
  generalize hk2 : w*(d+1)^2*3 = k2 at hpay
  have hA := hpow k1
  have hB := hpow k2
  have hC := hpow w
  have hk : 0 ≤ 2048 * (2:ℝ)^k2 * (2:ℝ)^w * r3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) hC) hr3
  have h1 : 192 * pc * pay ≤ 192 * (2:ℝ)^k1 * (2048 * (2:ℝ)^k2 * (2:ℝ)^w * r3) := by
    have := mul_le_mul_of_nonneg_left hpay (mul_nonneg (by norm_num : (0:ℝ) ≤ 192) hpc0)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hk
  refine h1.trans ?_
  have hP : (0:ℝ) ≤ (2:ℝ)^k1 * (2:ℝ)^k2 * (2:ℝ)^w * r3 :=
    mul_nonneg (mul_nonneg (mul_nonneg hA hB) hC) hr3
  have h2 : 192 * (2:ℝ)^k1 * (2048 * (2:ℝ)^k2 * (2:ℝ)^w * r3) ≤
      (2:ℝ)^19 * ((2:ℝ)^k1 * (2:ℝ)^k2 * (2:ℝ)^w * r3) := by
    have e : 192 * (2:ℝ)^k1 * (2048 * (2:ℝ)^k2 * (2:ℝ)^w * r3) =
        (192*2048) * ((2:ℝ)^k1 * (2:ℝ)^k2 * (2:ℝ)^w * r3) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) hP
  refine h2.trans ?_
  have h3 : (2:ℝ)^19 * ((2:ℝ)^k1 * (2:ℝ)^k2 * (2:ℝ)^w * r3) =
      (2:ℝ)^(19 + k1 + k2 + w) * r3 := by
    rw [pow_add, pow_add, pow_add]
    ring
  rw [h3]
  have hexp : 19 + k1 + k2 + w ≤ (710*L+4*w+19)*(d+1)^2 := by
    subst hk1 hk2
    have hd : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (by omega)
    have hd2 : d+1 ≤ (d+1)^2 := Nat.le_self_pow (by norm_num) _
    have hL1 : L*(40*(3*d+14)+30) ≤ 710*L*(d+1)^2 := by
      have h' : 40*(3*d+14)+30 ≤ 710*(d+1) := by omega
      have h'' : 710*(d+1) ≤ 710*(d+1)^2 := Nat.mul_le_mul_left _ hd2
      calc L*(40*(3*d+14)+30) ≤ L*(710*(d+1)^2) := Nat.mul_le_mul_left _ (h'.trans h'')
        _ = 710*L*(d+1)^2 := by ring
    have hw1 : w ≤ w*(d+1)^2 := Nat.le_mul_of_pos_right _ (by omega)
    have e3 : (710*L+4*w+19)*(d+1)^2 = 710*L*(d+1)^2 + 3*(w*(d+1)^2) + w*(d+1)^2 +
        19*(d+1)^2 := by ring
    have e4 : w*(d+1)^2*3 = 3*(w*(d+1)^2) := by ring
    rw [e3, e4]
    have : 19 ≤ 19*(d+1)^2 := by omega
    omega
  have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hexp
  exact mul_le_mul_of_nonneg_right this hr3

private theorem rate_le {P : Parameters} (X : Sample P) (hn1 : 0 < X.n - 1) :
    (CompactRow.ofTrial X.D hn1 X.ht X.hc).scalarRate ≤ 2 * P.β^2 := by
  have hN' : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  rw [CompactRow.ofTrial_scalarRate X.D hn1 hN' X.ht X.hc]
  have he := SKSharp.scalarSpeed_error_le X.D
  have hN1 : (1:ℝ) ≤ X.D.N := by
    have : 1 ≤ X.D.N := by rw [X.hN]; have := X.hn; omega
    exact_mod_cast this
  have hdiv : X.D.β^2 / (X.D.N:ℝ) ≤ X.D.β^2 := div_le_self (sq_nonneg _) hN1
  have hup := (abs_le.mp he).2
  rw [X.hβ] at hup hdiv
  linarith

private theorem moving_eq {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}
    (B : OffPanel X s i j) (R : OffRoute s) (hRmem : R ∈ routes B.q B.names B.base)
    (G : ℝ → Times → ℝ) (x : ℝ)
    (hG : ∀ τ : Times, B.aligned x τ → B.move R x τ = G x τ) :
    B.moving R x = integrateSlots (freeMeasure X.D) (G x) R.freeSlots
      (rootPanelAt B.q B.base (B.γ x) (fun _ => 0)) := by
  have hfree : ∀ u ∈ R.freeSlots, u ≠ B.q ∧ u ∉ B.base.forkNodes := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hRmem).subset hu)
    exact B.comb.fresh.2 z hz
  show integrateSlots (freeMeasure X.D) (B.move R x) R.freeSlots (B.γ x) = _
  rw [slots_congr _ _ (G x) _ _ ?_]
  · exact congrArg _ (B.root x)
  · intro τ hτ
    apply hG
    intro u hu
    apply hτ
    intro hmem
    obtain ⟨h1, h2⟩ := hfree u hmem
    rcases Finset.mem_insert.mp hu with h | h
    · exact h1 h
    · exact h2 h

public theorem OffLater : SKSharp.Low.OffLaterStatement := by
  intro _hShared P g w
  set L : ℕ := ⌈Real.exp (2*P.β^2)⌉₊ + 10 with hLdef
  have hL10 : 10 ≤ L := by omega
  have hLexp : Real.exp (2*P.β^2) ≤ (2:ℝ)^L := by
    have h1 : Real.exp (2*P.β^2) ≤ (⌈Real.exp (2*P.β^2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (2*P.β^2)⌉₊ : ℕ) : ℝ) ≤ (L:ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (2*P.β^2)⌉₊ ≤ L)
    have h3 : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    linarith
  refine ⟨710*L+4*w+19, Filter.Eventually.of_forall fun _ =>
    Filter.Eventually.of_forall fun _ X _ _ => ?_⟩
  intro hGeo hCharts hReg hRead hW s hs i j hij B R hR hInner
  have : IsFiniteMeasure X.χ := hGeo.finite
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hn1 : 0 < X.n - 1 := by have := X.hn; omega
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hr : 0 < X.r := radius_pos hn0
  have hd : depth (row s) ≤ X.d := by
    simp only [depth, row, List.length_append, List.length_singleton]; omega
  have hRmem : R ∈ routes B.q B.names B.base := (List.mem_filter.mp hR).1
  have hInner' := hInner
  obtain ⟨k, S, T, r, t, hFrame, hBoth⟩ := hInner

  have hRegM : MeasurableSet X.region := LowerFork.retainedRegion_measurable _ _ _ _ _ _
  have hAe : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hRegM

  obtain ⟨M0, hM0⟩ := hCharts.bounded (row s)
  let gt : ℝ → (JointName (row s).length → Configuration X.D.N) → ℝ :=
    fun x z => if x ∈ X.region then X.test (row s) x z else 0
  have hgEq : ∀ x ∈ X.region, gt x = X.test (row s) x := by
    intro x hx
    funext z
    simp only [gt, hx, ite_true]
  have hgb : ∀ x z, |gt x z| ≤ max M0 0 := by
    intro x z
    by_cases hx : x ∈ X.region
    · simp only [gt, hx, ite_true]
      exact (hM0 x z).trans (le_max_left _ _)
    · simp only [gt, hx, ite_false, abs_zero]
      exact le_max_right _ _
  have hgm : ∀ z, Measurable (fun x => gt x z) := by
    intro z
    have e : (fun x => gt x z) =
        X.region.piecewise (fun y => X.test (row s) y z) (fun _ => 0) := by
      funext x
      simp only [gt, Set.piecewise]
    rw [e]
    exact ContinuousOn.measurable_piecewise (hCharts.continuous (row s) hd z)
      continuousOn_const hRegM
  let U : Finset (JointName (row s).length) := (Finset.univ.erase (offL s)).erase (offR s)
  have hPrior : ∀ x, PriorTest (offL s) (offR s) U (gt x) := by
    intro x
    refine ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl,
      fun h => (Finset.mem_erase.mp h).1 rfl, ?_⟩
    intro f f' hff
    by_cases hx : x ∈ X.region
    · simp only [gt, hx, ite_true]
      exact hCharts.ignore (row s) x f f' (fun o hoa hob =>
        hff o (Finset.mem_erase.mpr ⟨hob, Finset.mem_erase.mpr ⟨hoa, Finset.mem_univ _⟩⟩))
    · simp only [gt, hx, ite_false]

  obtain ⟨hWt, hMom⟩ := hW.list s hs
  have hc1 : (1:ℝ) ≤ Sides.price s.length w := one_le_pow₀ (by norm_num)
  have hWt' := weight_scale hWt (by linarith : (0:ℝ) ≤ Sides.price s.length w)

  have hStage1 : Sides.Stage X.r (depth (row s)) (X.offset (row s) true) (X.width (row s)) :=
    (hCharts.stages (row s) hd).2 true
  have hη : 0 < P.η := by have := hGeo.fits.1; linarith
  have hFit : Sides.Fits X.r (depth (row s)) P.η := fits_mono hd hGeo.fits
  have hEnd : Moving.Endpoint X.χ (fun x => X.offEnd s true x) 1 :=
    Or.inr ⟨translatedMark_measurable _,
      hStage1.marginal hr hη hFit Measure.restrict_le_self hAe⟩
  have hTop : ∀ x ∈ X.region, P.J.a/2 ≤ (X.offEnd s true x : ℝ) := by
    intro x hx
    obtain ⟨hW1, hu, hw, _⟩ := hStage1.admissible hr hFit
    have hsupp := translatedMark_support hη hx hu (hr.trans_le hW1) hw
    have hsup2 := hStage1.support hr hη hFit hx
    have hv := translatedMark_val (Ioc_subset_Icc_self hsup2)
    show P.J.a/2 ≤ (translatedMark (X.offset (row s) true) x : ℝ)
    rw [hv]
    linarith [hsupp.1, P.J.start]
  have hOrd : ∀ x ∈ X.region, B.γ x B.p ≤ X.offEnd s true x := by
    intro x hx
    rw [B.now x hx]
    show translatedMark (X.offset (row s) false) x ≤ translatedMark (X.offset (row s) true) x
    unfold translatedMark
    exact monotone_projIcc zero_le_one (by linarith [offset_le X (row s)])
  have hRaw : ∀ x ∈ X.region,
      rawPrefixRead X.D ((comb (jointPast B.oldTime)).retimeClocks (B.γ x)) (gt x) =
        jointSideAverage X.D (X.times (row s) false x) (X.test (row s) x) := by
    intro x hx
    rw [comb_retime_spine, jointPast_map]
    have hp : (fun a => B.γ x (B.oldTime a)) = X.past (row s) x := funext fun a => B.past x hx a
    rw [hp, hgEq x hx]
    rfl
  have hγ : ∀ᵐ x ∂X.χ, B.γ x B.p ≤ X.offEnd s true x ∧
      (∀ q, X.offEnd s true x ≤ q → q ∈ cutoffBand (P.J.a/2)) ∧
      PriorTest (offL s) (offR s) U (gt x) ∧
      StronglyMeasurable[Path.past X.D (B.γ x B.p)]
        (fun ω => Sides.price s.length w * Real.sqrt (X.offWeight s x ω)) ∧
      (∀ᵐ ω ∂Path.law X.D,
        |rawPrefixRead X.D ((comb (jointPast B.oldTime)).retimeClocks (B.γ x)) (gt x) ω| ≤
          Sides.price s.length w * Real.sqrt (X.offWeight s x ω)) := by
    filter_upwards [hAe] with x hx
    obtain ⟨_, _, hSM, hBd⟩ := hMom x hx
    refine ⟨hOrd x hx, ?_, hPrior x, ?_, ?_⟩
    · intro q hq
      show P.J.a/2 ≤ (q:ℝ)
      exact (hTop x hx).trans hq
    · rw [B.now x hx]
      exact hSM.const_mul _
    · rw [hRaw x hx]
      exact hBd
  have hab : offL s ≠ offR s := by unfold offL offR; simp
  have key := pairMovement_later_price (D := X.D) (χ := X.χ) hN hn1 X.ht X.hc X.mass hab
    B.comb hRmem hFrame hBoth hWt' hGeo.mass_le (le_refl (1:ℝ)) (pow_pos hr 3) hEnd hγ
    (le_max_right M0 0) hgb hgm (translatedMark_measurable _) B.meas (fun _ => 0)

  have hEq : (fun x => |B.moving R x|) =ᵐ[X.χ] fun x =>
      |integrateSlots (freeMeasure X.D)
        (pairMovement X.D X.ht.1 (CompactRow.ofTrial X.D hn1 X.ht X.hc) (offL s) (offR s) (gt x)
          R i j B.p (X.offEnd s true x)) R.freeSlots
        (rootPanelAt B.q B.base (B.γ x) (fun _ => 0))| := by
    filter_upwards [hAe] with x hx
    congr 1
    refine moving_eq B R hRmem (fun x => pairMovement X.D X.ht.1
      (CompactRow.ofTrial X.D hn1 X.ht X.hc) (offL s) (offR s) (gt x)
          R i j B.p (X.offEnd s true x)) x ?_
    intro τ hτ
    rw [hgEq x hx]
    exact (hRead s hs i j hij B R hR).2.1 hInner' x hx τ hτ
  refine ⟨((hReg s hs i j hij B).2 R hR).2.1, ?_⟩
  rw [integral_congr_ae hEq]
  refine key.trans ?_

  have hpc0 := panelCap_nonneg (CompactRow.ofTrial X.D hn1 X.ht X.hc) {i,j} R (T r) (T t)
  have hpc := panelCap_le (CompactRow.ofTrial X.D hn1 X.ht X.hc) {i,j} hRmem hFrame r t
  have hsize : B.base.size = 3*(s.length+1)+3 := by
    show (combTree _ _ _ (jointPast B.oldTime)).size = _
    rw [comb_size]
    simp [jointPast, row]
  have hnames : B.names.length = 4 := by
    have hE := congrArg List.length B.comb.tags_eq
    rw [List.length_map, tags_len (fun _ => rfl), Finset.card_pair hij] at hE
    exact hE
  have hcard : ({i,j} : Labels).card = 2 := Finset.card_pair hij
  rw [hsize, hnames, hcard] at hpc
  have hm : 3*(s.length+1)+3+2*4 = 3*s.length+14 := by ring
  rw [hm] at hpc
  have hrc := route_cap (CompactRow.ofTrial X.D hn1 X.ht X.hc) (3*s.length+14) L hL10
    ((Real.exp_le_exp.mpr (rate_le X hn1)).trans hLexp)
  have hpay := pay_bound (Sides.price s.length w) (X.r^3)
    (∫ q in cutoffBand (P.J.a/2), Moving.scoreRate X.D q ∂freeMeasure X.D) ((2:ℝ)^w)
    hc1 (pow_pos hr 3) (one_le_pow₀ (by norm_num)) hW.later
  have := final_bound s.length L w _ _ (X.r^3) (pow_pos hr 3).le hpc0 (hpc.trans hrc) hpay
  exact this

end SKSharp.Lower.Proofs
