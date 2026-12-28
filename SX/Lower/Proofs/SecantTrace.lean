module
public import SX.Lower.Statements.Secant

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Scalar
open scoped Classical Topology

private theorem sec_jointPast_map_fst {j : ℕ} (u : Fin j → Level) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private def secLastClock : List Level → Level → Level
  | [], t => t
  | q :: B, _ => secLastClock B q

private theorem secLastClock_append (B : List Level) (q t : Level) :
    secLastClock (B ++ [q]) t = q := by
  induction B generalizing t with
  | nil => rfl
  | cons r B ih => exact ih r

private theorem sec_comb_cut {I : Type} (B : SKSharp.Heat.Placement.Observations I)
    (t : Level) :
    (SKSharp.Heat.Placement.comb B).cut t = secLastClock (B.map Prod.fst) t := by
  induction B generalizing t with
  | nil => rfl
  | cons z B ih =>
    rcases z with ⟨q,c,d⟩
    simp only [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.cut, List.map_cons]
    exact ih q

private theorem sec_jointPast_cut {j : ℕ} (u : Fin (j+1) → Level) :
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast u)).cut 0 = u (Fin.last j) := by
  rw [sec_comb_cut, sec_jointPast_map_fst]
  rw [List.ofFn_succ', List.concat_eq_append]
  exact secLastClock_append _ _ _

private theorem cut_gen (n k : ℕ) (hnk : n = k+1) (u : Fin n → Level) (l : Fin n)
    (hl : (l:ℕ) = k) : (SKSharp.Heat.Placement.comb (SKSharp.jointPast u)).cut 0 = u l := by
  subst hnk
  obtain rfl : l = Fin.last k := Fin.ext (by simpa using hl)
  exact sec_jointPast_cut u

private def secRowLastIndex (s : History.Word) : Fin (SKSharp.Low.row s).length :=
  ⟨s.length, by simp [SKSharp.Low.row]⟩

private theorem sec_past_last {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) (x : ℝ) :
    X.past (e :: s) x (Fin.last s.length) = X.mark s e x := by
  simp [SKSharp.Low.Sample.past, SKSharp.Low.Sample.mark, SKSharp.Low.Sample.offsets]

private theorem sec_row_last {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (x : ℝ) :
    X.past (SKSharp.Low.row s) x (secRowLastIndex s) =
      match s with
      | [] => X.mark [] false x
      | e :: t => X.mark (SKSharp.Low.row t) e x := by
  cases s with
  | nil =>
    have hi : secRowLastIndex [] = Fin.last 0 := by
      apply Fin.ext
      rfl
    rw [hi]
    change LowerFork.translatedMark (X.offsets [false] (Fin.last 0)) x =
      LowerFork.translatedMark (X.offset [] false) x
    rw [SKSharp.Low.Sample.offsets]
    change LowerFork.translatedMark (X.offset [] false) x = _
    rfl
  | cons e t =>
    change X.past (e :: SKSharp.Low.row t) x
      (secRowLastIndex (e :: t)) = _
    have hi : secRowLastIndex (e :: t) = Fin.last (SKSharp.Low.row t).length := by
      apply Fin.ext
      simp [secRowLastIndex, SKSharp.Low.row]
    rw [hi]
    exact sec_past_last X (SKSharp.Low.row t) e x

private theorem sec_cut_eq {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (x : ℝ) :
    X.secCut s x = varianceMap X.D
      (X.past (SKSharp.Low.row s) x (secRowLastIndex s)) := by
  unfold SKSharp.Low.Sample.secCut SKSharp.Low.Sample.secSpine
  exact cut_gen _ s.length (by simp [SKSharp.Low.row]) _ _ rfl

variable {D : Trial}

private theorem psi_vm (hc : WeakClock D) (q : Level) :
    (trialClockEquiv D hc).symm (varianceMap D q) = q := by
  rw [← trialClockEquiv_eq D hc, Homeomorph.symm_apply_apply]

private theorem vm_psi (hc : WeakClock D) (q : Level) :
    varianceMap D ((trialClockEquiv D hc).symm q) = q := by
  rw [← trialClockEquiv_eq D hc, Homeomorph.apply_symm_apply]

private theorem kl_coe {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ((kernelLevel y : Level) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)

private noncomputable def sSec (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) {m : ℕ} (Q : CompactRow m)
    (hc : WeakClock D) {n : ℕ} (G : JointTest n D.N) (u : Fin n → Level) (y : ℝ) : ℝ :=
  jointSecond D ht.1 Q G (none,false) (none,true) (jointPast u) 0 1
    ((trialClockEquiv D hc).symm (kernelLevel y))

private noncomputable def sOff (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) {m : ℕ} (Q : CompactRow m)
    (hc : WeakClock D) {n : ℕ} (G : JointTest n D.N) (u : Fin n → Level) (y : ℝ) : ℝ :=
  jointOff D ht.1 Q G (none,false) (none,true) (jointPast u) 0
    ((trialClockEquiv D hc).symm (kernelLevel y))

private noncomputable def sSlope (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) {m : ℕ} (Q : CompactRow m)
    {n : ℕ} (G : JointTest n D.N) (u : Fin n → Level) (t : Level) : ℝ :=
  jointSlope D ht.1 Q G (none,false) (none,true) (jointPast u) t

private noncomputable def sSlot (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) {m : ℕ} (Q : CompactRow m)
    {n : ℕ} (G : JointTest n D.N) (u : Fin n → Level) (p : Level) : ℝ :=
  combLinear D ht.1 Q ((none,false) : JointName n) (none,true) G (jointTree (u,p)) p
    (Finset.range 4)

private theorem pool_mul (K : Finset ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    c * Cavity.poolAverage K 1 f = Cavity.poolAverage K 1 (fun S => c * f S) := by
  unfold Cavity.poolAverage
  rw [mul_left_comm, Finset.mul_sum]

private theorem point {n0 : ℕ} (hn0 : 0 < n0) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (k : ℕ) (A Zw : JointTimes (k+1) × JointTest (k+1) D.N → ℝ)
    (hZ : ContinuousOn Zw (jointContinuation D k (· ≤ ·) ×ˢ univ))
    (hag : ∀ x ∈ jointContinuation D k (· < ·), x.1 (Fin.last k) < x.2 →
      ∀ G : JointTest (k+1) D.N,
      IgnoresMovingPair (D := D) G ((none,false) : JointName (k+1)) (none,true) →
      ∀ i l : ℕ, i ≠ l →
      A (x,G) = jointOff D ht.1 (CompactRow.ofTrial D hn0 ht hc) G (none,false) (none,true)
          (jointPast x.1) i x.2 ∧
      Zw (x,G) = jointSecond D ht.1 (CompactRow.ofTrial D hn0 ht hc) G (none,false) (none,true)
          (jointPast x.1) i l x.2)
    (hint : ∀ x ∈ jointContinuation D k (· ≤ ·), ∀ G : JointTest (k+1) D.N,
      IgnoresMovingPair (D := D) G ((none,false) : JointName (k+1)) (none,true) →
      IntervalIntegrable (fun y : ℝ => Zw ((x.1, (trialClockEquiv D hc).symm (kernelLevel y)), G))
        volume (varianceMap D (x.1 (Fin.last k)) : ℝ) (varianceMap D x.2 : ℝ) ∧
      (∫ y in (varianceMap D (x.1 (Fin.last k)) : ℝ)..(varianceMap D x.2 : ℝ),
          Zw ((x.1, (trialClockEquiv D hc).symm (kernelLevel y)), G)) =
        A (x,G) - A ((x.1, x.1 (Fin.last k)), G))
    (uu : Fin (k+1) → Level) (G : JointTest (k+1) D.N)
    (hG : IgnoresMovingPair (D := D) G ((none,false) : JointName (k+1)) (none,true))
    (m0 m1 : Level) (h0 : (uu,m0) ∈ jointDomain D (k+1) (· < ·))
    (h1 : (uu,m1) ∈ jointDomain D (k+1) (· < ·)) :
    sSlope D ht (CompactRow.ofTrial D hn0 ht hc) G uu (uu (Fin.last k)) =
        Zw ((uu, uu (Fin.last k)), G) ∧
    Tendsto (sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc G uu)
        (𝓝[>] (varianceMap D (uu (Fin.last k)) : ℝ))
        (𝓝 (sSlope D ht (CompactRow.ofTrial D hn0 ht hc) G uu (uu (Fin.last k)))) ∧
    (∀ y ∈ Ioo (varianceMap D (uu (Fin.last k)) : ℝ) (varianceMap D m1),
      HasDerivAt (sOff D ht (CompactRow.ofTrial D hn0 ht hc) hc G uu)
        (sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc G uu y) y) ∧
    IntervalIntegrable (fun y => sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc G uu y -
        sSlope D ht (CompactRow.ofTrial D hn0 ht hc) G uu (uu (Fin.last k)))
      volume (varianceMap D m0 : ℝ) (varianceMap D m1 : ℝ) ∧
    (∫ y in (varianceMap D m0 : ℝ)..(varianceMap D m1 : ℝ),
        sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc G uu y -
          sSlope D ht (CompactRow.ofTrial D hn0 ht hc) G uu (uu (Fin.last k))) =
      sSlot D ht (CompactRow.ofTrial D hn0 ht hc) G uu m1 -
        sSlot D ht (CompactRow.ofTrial D hn0 ht hc) G uu m0 -
        ((varianceMap D m1 : ℝ) - varianceMap D m0) *
          sSlope D ht (CompactRow.ofTrial D hn0 ht hc) G uu (uu (Fin.last k)) := by
  set Q := CompactRow.ofTrial D hn0 ht hc with hQ
  set ψ := (trialClockEquiv D hc).symm with hψ
  set t := uu (Fin.last k) with htdef
  have hvmono : StrictMono (varianceMap D) := (CompactRow.trialVarianceClock_properties D hc).2.1
  have hvm1 : varianceMap D 1 = 1 := (CompactRow.trialVarianceClock_properties D hc).2.2.2
  have hpw : (List.ofFn uu).Pairwise (· < ·) := (List.pairwise_append.mp h0.1).1
  have hmem : ∀ p ∈ List.ofFn uu, p ∈ Ioo (0:Level) 1 ∩ freeSupport D :=
    fun p hp => h0.2 p (List.mem_append_left _ hp)
  have htin : t ∈ List.ofFn uu := List.mem_ofFn.mpr ⟨Fin.last k, rfl⟩
  have htm0 : t < m0 := (List.pairwise_append.mp h0.1).2.2 t htin m0 (List.mem_singleton_self _)
  have htm1 : t < m1 := (List.pairwise_append.mp h1.1).2.2 t htin m1 (List.mem_singleton_self _)
  have hm0 : m0 < 1 := (h0.2 m0 (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  have hm1 : m1 < 1 := (h1.2 m1 (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  have ht1 : t < 1 := htm0.trans hm0
  have hV : ∀ q : Level, t ≤ q → q < 1 → (uu, q) ∈ jointContinuation D k (· ≤ ·) :=
    fun q hq hq1 => ⟨hpw.imp le_of_lt, hmem, hq, hq1⟩
  have hU : ∀ q : Level, t ≤ q → q < 1 → (uu, q) ∈ jointContinuation D k (· < ·) :=
    fun q hq hq1 => ⟨hpw, hmem, hq, hq1⟩
  have hagree : ∀ q : Level, t < q → q < 1 → ∀ i l : ℕ, i ≠ l →
      A ((uu,q),G) = jointOff D ht.1 Q G (none,false) (none,true) (jointPast uu) i q ∧
      Zw ((uu,q),G) = jointSecond D ht.1 Q G (none,false) (none,true) (jointPast uu) i l q :=
    fun q hq hq1 i l hil => hag (uu,q) (hU q hq.le hq1) hq G hG i l hil

  have hvt1 : (varianceMap D t : ℝ) < 1 := by
    have := hvmono ht1
    rw [hvm1] at this
    exact this
  have hkey : ∀ y ∈ Ioo (varianceMap D t : ℝ) 1,
      t < ψ (kernelLevel y) ∧ ψ (kernelLevel y) < 1 ∧
        (varianceMap D (ψ (kernelLevel y)) : ℝ) = y := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (varianceMap D t).property.1 hy.1.le
    have hk := kl_coe hy0 hy.2.le
    have hv : varianceMap D (ψ (kernelLevel y)) = kernelLevel y := vm_psi hc _
    refine ⟨?_, ?_, by rw [hv, hk]⟩
    · rw [← hvmono.lt_iff_lt, hv]
      change (varianceMap D t : ℝ) < ((kernelLevel y : Level) : ℝ)
      rw [hk]; exact hy.1
    · rw [← hvmono.lt_iff_lt, hv, hvm1]
      change ((kernelLevel y : Level) : ℝ) < 1
      rw [hk]; exact hy.2
  set f : ℝ → ℝ := fun y => Zw ((uu, ψ (kernelLevel y)), G) with hfdef
  have hfcont : ContinuousOn f (Ioo (varianceMap D t : ℝ) 1) := by
    have hc1 : Continuous (fun y : ℝ => ((uu, ψ (kernelLevel y)), G)) :=
      (continuous_const.prodMk (ψ.continuous.comp continuous_projIcc)).prodMk continuous_const
    refine hZ.comp hc1.continuousOn ?_
    intro y hy
    obtain ⟨h1', h2', _⟩ := hkey y hy
    exact ⟨hV _ h1'.le h2', trivial⟩
  have hfsec : ∀ y ∈ Ioo (varianceMap D t : ℝ) 1,
      f y = sSec D ht Q hc G uu y := by
    intro y hy
    obtain ⟨h1', h2', _⟩ := hkey y hy
    exact (hagree _ h1' h2' 0 1 (by norm_num)).2
  have hfoff : ∀ y ∈ Ioo (varianceMap D t : ℝ) 1,
      A ((uu, ψ (kernelLevel y)), G) = sOff D ht Q hc G uu y := by
    intro y hy
    obtain ⟨h1', h2', _⟩ := hkey y hy
    exact (hagree _ h1' h2' 0 1 (by norm_num)).1
  have hint' : ∀ q : Level, t ≤ q → q < 1 →
      IntervalIntegrable f volume (varianceMap D t : ℝ) (varianceMap D q : ℝ) ∧
      (∫ y in (varianceMap D t : ℝ)..(varianceMap D q : ℝ), f y) =
        A ((uu,q),G) - A ((uu,t),G) :=
    fun q hq hq1 => hint (uu,q) (hV q hq hq1) G hG

  have hP : Tendsto (fun y : ℝ => ψ (kernelLevel y)) (𝓝[>] (varianceMap D t : ℝ)) (𝓝[>] t) := by
    have hPt : ψ (kernelLevel (varianceMap D t : ℝ)) = t := by
      rw [show kernelLevel (varianceMap D t : ℝ) = varianceMap D t from projIcc_val _ _]
      exact psi_vm hc t
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ => ψ (kernelLevel y)) :=
        ψ.continuous.comp continuous_projIcc
      have := hcont.tendsto (varianceMap D t : ℝ)
      rw [hPt] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hvt1)] with y hy hy1
      exact (hkey y ⟨hy, hy1⟩).1
  have : (𝓝[>] t).NeBot := hP.neBot
  have hg : Tendsto (jointSecond D ht.1 Q G (none,false) (none,true) (jointPast uu) 0 1)
      (𝓝[>] t) (𝓝 (Zw ((uu,t),G))) := by
    have hcw : ContinuousWithinAt Zw (jointContinuation D k (· ≤ ·) ×ˢ univ) ((uu,t),G) :=
      hZ _ ⟨hV t le_rfl ht1, trivial⟩
    have hmap : Tendsto (fun q : Level => ((uu,q),G)) (𝓝[>] t)
        (𝓝[jointContinuation D k (· ≤ ·) ×ˢ univ] ((uu,t),G)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun q : Level => ((uu,q),G)) :=
          (continuous_const.prodMk continuous_id).prodMk continuous_const
        exact (hcont.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht1)] with q hq hq1
        exact ⟨hV q (le_of_lt hq) hq1, trivial⟩
    refine (hcw.tendsto.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht1)] with q hq hq1
    exact (hagree q hq hq1 0 1 (by norm_num)).2
  have hslope : sSlope D ht Q G uu t = Zw ((uu,t),G) := hg.limUnder_eq
  refine ⟨hslope, ?_, ?_, ?_⟩
  · rw [hslope]
    exact hg.comp hP
  · intro y hy
    have hvm1' : (varianceMap D m1 : ℝ) ≤ 1 := (varianceMap D m1).property.2
    have hy' : y ∈ Ioo (varianceMap D t : ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hvm1'⟩
    obtain ⟨hy1, hy2, hy3⟩ := hkey y hy'
    have hII : IntervalIntegrable f volume (varianceMap D t : ℝ) y := by
      have := (hint' _ hy1.le hy2).1
      rw [hy3] at this
      exact this
    have hD : HasDerivAt (fun z => A ((uu,t),G) + ∫ w in (varianceMap D t : ℝ)..z, f w)
        (f y) y :=
      (intervalIntegral.integral_hasDerivAt_right hII
        (hfcont.stronglyMeasurableAtFilter isOpen_Ioo y hy')
        (hfcont.continuousAt (isOpen_Ioo.mem_nhds hy'))).const_add _
    rw [← hfsec y hy']
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
    obtain ⟨hz1, hz2, hz3⟩ := hkey z hz
    have := (hint' _ hz1.le hz2).2
    rw [hz3] at this
    rw [this, ← hfoff z hz]
    ring
  ·
    have hlt0 : (varianceMap D t : ℝ) < varianceMap D m0 := hvmono htm0
    have hlt1 : (varianceMap D t : ℝ) < varianceMap D m1 := hvmono htm1
    have hm0' : (varianceMap D m0 : ℝ) < 1 := by
      have := hvmono hm0
      rw [hvm1] at this
      exact this
    have hm1' : (varianceMap D m1 : ℝ) < 1 := by
      have := hvmono hm1
      rw [hvm1] at this
      exact this
    have hsub : uIcc (varianceMap D m0 : ℝ) (varianceMap D m1 : ℝ) ⊆
        Ioo (varianceMap D t : ℝ) 1 := by
      intro y hy
      exact ⟨lt_of_lt_of_le (lt_inf_iff.mpr ⟨hlt0, hlt1⟩) hy.1,
        lt_of_le_of_lt hy.2 (sup_lt_iff.mpr ⟨hm0', hm1'⟩)⟩
    have hEq : EqOn (fun y => sSec D ht Q hc G uu y - sSlope D ht Q G uu t)
        (fun y => f y - sSlope D ht Q G uu t)
        (uIcc (varianceMap D m0 : ℝ) (varianceMap D m1 : ℝ)) := by
      intro y hy
      simp only
      rw [hfsec y (hsub hy)]
    have hI0 := hint' m0 htm0.le hm0
    have hI1 := hint' m1 htm1.le hm1
    have hIf : IntervalIntegrable f volume (varianceMap D m0 : ℝ) (varianceMap D m1 : ℝ) :=
      hI0.1.symm.trans hI1.1
    have hslot : ∀ m : Level, t < m → m < 1 → sSlot D ht Q G uu m = A ((uu,m),G) := by
      intro m htm hm
      have hall : ∀ i : ℕ, Q.alpha/2 * linearResponseOff D ht.1 Q G (none,false) (none,true)
          (jointTree (uu,m)) i m = A ((uu,m),G) :=
        fun i => ((hagree m htm hm i (i+1) (by omega)).1).symm
      unfold sSlot combLinear
      rw [pool_mul]
      rw [show (fun S => Q.alpha/2 * linearResponseOff D ht.1 Q G (none,false) (none,true)
          (jointTree (uu,m)) (combMark S) m) = fun _ => A ((uu,m),G) from
        funext fun S => hall (combMark S)]
      exact Cavity.poolAverage_const _ (by simp) _
    refine ⟨?_, ?_⟩
    · refine ContinuousOn.intervalIntegrable ?_
      have hc2 : ContinuousOn (fun y => f y - sSlope D ht Q G uu t)
          (uIcc (varianceMap D m0 : ℝ) (varianceMap D m1 : ℝ)) :=
        (hfcont.mono hsub).sub continuousOn_const
      exact hc2.congr hEq
    · rw [intervalIntegral.integral_congr hEq,
        intervalIntegral.integral_sub hIf intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul,
        ← intervalIntegral.integral_interval_sub_left hI1.1 hI0.1, hI0.2, hI1.2,
        hslot m0 htm0 hm0, hslot m1 htm1 hm1]
      ring

private theorem core (hW : WeakSplitIntegralStatement) {n0 : ℕ} (hn0 : 0 < n0)
    (hN : D.N = n0+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hm : VarianceClockMassTransport D)
    (n k : ℕ) (hnk : n = k+1) (l : Fin n) (hl : (l:ℕ) = k)
    (R : Set ℝ) (hR : MeasurableSet R)
    (G : ℝ → JointTest n D.N) (u : ℝ → Fin n → Level) (mk : Bool → ℝ → Level)
    (hdom : ∀ x ∈ R, ∀ e, (u x, mk e x) ∈ jointDomain D n (· < ·))
    (hign : ∀ x, IgnoresMovingPair (D := D) (G x) ((none,false) : JointName n) (none,true))
    (hGc : ∀ w, ContinuousOn (fun x => G x w) R)
    (huc : ∀ i, Continuous (fun x => u x i)) :
    AEStronglyMeasurable
        (fun x => sSlope D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (u x l))
        (volume.restrict R) ∧
    ∀ x ∈ R,
      Tendsto (sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc (G x) (u x))
        (𝓝[>] (varianceMap D (u x l) : ℝ))
        (𝓝 (sSlope D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (u x l))) ∧
      (∀ y ∈ Ioo (varianceMap D (u x l) : ℝ) (varianceMap D (mk true x)),
        HasDerivAt (sOff D ht (CompactRow.ofTrial D hn0 ht hc) hc (G x) (u x))
          (sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc (G x) (u x) y) y) ∧
      IntervalIntegrable (fun y => sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc (G x) (u x) y -
          sSlope D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (u x l))
        volume (varianceMap D (mk false x) : ℝ) (varianceMap D (mk true x) : ℝ) ∧
      (∫ y in (varianceMap D (mk false x) : ℝ)..(varianceMap D (mk true x) : ℝ),
          sSec D ht (CompactRow.ofTrial D hn0 ht hc) hc (G x) (u x) y -
            sSlope D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (u x l)) =
        sSlot D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (mk true x) -
          sSlot D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (mk false x) -
          ((varianceMap D (mk true x) : ℝ) - varianceMap D (mk false x)) *
            sSlope D ht (CompactRow.ofTrial D hn0 ht hc) (G x) (u x) (u x l) := by
  subst hnk
  obtain rfl : l = Fin.last k := Fin.ext (by simpa using hl)
  obtain ⟨A, Zw, _, hZ, hag, hint⟩ := hW D n0 hn0 hN ht hc hm k
  have hpt := fun x (hx : x ∈ R) =>
    point hn0 ht hc k A Zw hZ hag hint (u x) (G x) (hign x) (mk false x) (mk true x)
      (hdom x hx false) (hdom x hx true)
  refine ⟨?_, fun x hx => (hpt x hx).2⟩
  have hcont : ContinuousOn (fun x => Zw ((u x, u x (Fin.last k)), G x)) R := by
    refine hZ.comp ?_ ?_
    · refine ContinuousOn.prodMk ?_ (continuousOn_pi.mpr hGc)
      exact (continuous_pi huc).continuousOn.prodMk (huc _).continuousOn
    · intro x hx
      have h0 := hdom x hx false
      have htin : u x (Fin.last k) ∈ List.ofFn (u x) := List.mem_ofFn.mpr ⟨Fin.last k, rfl⟩
      have htm0 := (List.pairwise_append.mp h0.1).2.2 _ htin _ (List.mem_singleton_self _)
      have hm0 := (h0.2 _ (List.mem_append_right _ (List.mem_singleton_self _))).1.2
      exact ⟨⟨(List.pairwise_append.mp h0.1).1.imp le_of_lt,
        fun p hp => h0.2 p (List.mem_append_left _ hp), le_rfl, htm0.trans hm0⟩, trivial⟩
  refine (hcont.aestronglyMeasurable hR).congr ?_
  filter_upwards [ae_restrict_mem hR] with x hx
  exact ((hpt x hx).1).symm

private theorem proj_coe_eq {z : ℝ} (h : (Path.level z : Level) ∈ Ioo (0:Level) 1) :
    ((Path.level z : Level) : ℝ) = z := by
  have h0 : (0:ℝ) < (Path.level z : ℝ) := h.1
  have h1 : (Path.level z : ℝ) < 1 := h.2
  unfold Path.level at h0 h1 ⊢
  rcases le_or_gt z 0 with hz | hz
  · rw [projIcc_of_le_left _ hz] at h0
    exact absurd h0 (lt_irrefl _)
  rcases le_or_gt 1 z with hz' | hz'
  · rw [projIcc_of_right_le _ hz'] at h1
    exact absurd h1 (lt_irrefl _)
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hz.le, hz'.le⟩)

private theorem row_offset {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) :
    X.offset (SKSharp.Low.row s) e =
      if e then 2 * LowerFork.shift X.r s.length else LowerFork.shift X.r s.length := by
  cases s with
  | nil => rfl
  | cons a s => simp [SKSharp.Low.row, SKSharp.Low.Sample.offset]

private theorem Z_eq {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (x : ℝ) :
    X.Z s x = sSlope X.D X.ht X.Q (X.test (SKSharp.Low.row s) x)
      (X.past (SKSharp.Low.row s) x) (X.past (SKSharp.Low.row s) x (secRowLastIndex s)) := by
  rw [sec_row_last]
  cases s with
  | nil => rfl
  | cons e t => rfl

public theorem SecantTrace : SKSharp.Low.SecantTraceStatement := by
  intro norm move P G X hGeo hC s hs
  have hn0 : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  have hdepth : SKSharp.Low.depth (SKSharp.Low.row s) ≤ X.d := by
    unfold SKSharp.Low.depth SKSharp.Low.row
    simp only [List.length_append, List.length_singleton]
    omega
  have hlen : (SKSharp.Low.row s).length = s.length + 1 := by simp [SKSharp.Low.row]
  have hR : MeasurableSet X.region := LowerFork.retainedRegion_measurable _ _ _ _ _ _
  have huc : ∀ i, Continuous (fun x => X.past (SKSharp.Low.row s) x i) := by
    intro i
    change Continuous (fun x => Path.level (x + X.offsets (SKSharp.Low.row s) i))
    unfold Path.level
    exact continuous_projIcc.comp (continuous_id.add continuous_const)
  obtain ⟨hmeas, hpt⟩ := core move.2.2.2 hn0 hN X.ht X.hc X.mass
    (SKSharp.Low.row s).length s.length hlen (secRowLastIndex s) rfl X.region hR
    (X.test (SKSharp.Low.row s)) (X.past (SKSharp.Low.row s)) (X.mark (SKSharp.Low.row s))
    (fun x hx e => hC.strict (SKSharp.Low.row s) hdepth e x hx)
    (fun x => hC.ignore (SKSharp.Low.row s) x)
    (fun w => hC.continuous (SKSharp.Low.row s) hdepth w) huc
  have hZ : X.Z s = fun x => sSlope X.D X.ht X.Q (X.test (SKSharp.Low.row s) x)
      (X.past (SKSharp.Low.row s) x) (X.past (SKSharp.Low.row s) x (secRowLastIndex s)) :=
    funext (Z_eq X s)
  have hslot : ∀ e x, X.slot (SKSharp.Low.row s) 1 e x =
      sSlot X.D X.ht X.Q (X.test (SKSharp.Low.row s) x) (X.past (SKSharp.Low.row s) x)
        (X.mark (SKSharp.Low.row s) e x) := fun e x => rfl
  have hspacing : ∀ x ∈ X.region, LowerFork.spacing X.D X.r s.length x =
      (varianceMap X.D (X.mark (SKSharp.Low.row s) true x) : ℝ) -
        varianceMap X.D (X.mark (SKSharp.Low.row s) false x) := by
    intro x hx
    have phys := norm.1 X.D (X.n - 1) hn0 hN X.ht X.hc X.mass
    have hm : ∀ e, (varianceMap X.D (X.mark (SKSharp.Low.row s) e x) : ℝ) =
        clock X.D X.D.profile (x + X.offset (SKSharp.Low.row s) e) := by
      intro e
      have hdom := hC.strict (SKSharp.Low.row s) hdepth e x hx
      have hfree := hdom.2 (X.mark (SKSharp.Low.row s) e x)
        (List.mem_append_right _ (List.mem_singleton_self _))
      rw [(phys.2.2.2.2.2.2.2.2 _ hfree.2).1]
      congr 1
      exact proj_coe_eq hfree.1
    rw [hm true, hm false, row_offset, row_offset]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : X.secError s = fun x =>
        (X.slot (SKSharp.Low.row s) 1 true x - X.slot (SKSharp.Low.row s) 1 false x) -
          LowerFork.spacing X.D X.r s.length x * X.Z s x := rfl
    rw [hfun]
    have hsp : Continuous (LowerFork.spacing X.D X.r s.length) := by
      unfold LowerFork.spacing
      exact ((clockCont X.D X.D.profile).comp (continuous_id.add continuous_const)).sub
        ((clockCont X.D X.D.profile).comp (continuous_id.add continuous_const))
    have hZm : AEStronglyMeasurable (X.Z s) X.χ := by
      rw [hZ]
      exact hmeas
    exact (((hC.regular _ hdepth 1 true).aestronglyMeasurable.sub
      (hC.regular _ hdepth 1 false).aestronglyMeasurable)).sub
      (hsp.aestronglyMeasurable.mul hZm)
  · intro x hx
    rw [sec_cut_eq, hZ]
    exact (hpt x hx).1
  · intro x hx y hy
    have hy' : y ∈ Ioo (varianceMap X.D (X.past (SKSharp.Low.row s) x (secRowLastIndex s)) : ℝ)
        (varianceMap X.D (X.mark (SKSharp.Low.row s) true x)) := by
      have := hy
      unfold SKSharp.Low.Sample.secOpen at this
      rw [sec_cut_eq] at this
      exact this
    exact (hpt x hx).2.1 y hy'
  · intro x hx
    obtain ⟨_, _, hII, hint⟩ := hpt x hx
    have herr : X.secError s x =
        X.slot (SKSharp.Low.row s) 1 true x - X.slot (SKSharp.Low.row s) 1 false x -
          LowerFork.spacing X.D X.r s.length x * X.Z s x := rfl
    refine ⟨?_, ?_⟩
    · rw [hZ]
      exact hII
    · rw [herr, hspacing x hx, hslot, hslot, hZ]
      exact hint

end SKSharp.Lower.Proofs
