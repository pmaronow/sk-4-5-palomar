module
public import SX.Long.Statements.SpineReadout

namespace SKSharp.Long.Proofs

open Filter Topology MeasureTheory Set QuantitativePaper SKUpper
open scoped Classical
open SKSharp SKSharp.Long
open Heat Heat.Sites UpperFlank

noncomputable section

private theorem vm_continuous {D : Trial} (hc : WeakClock D) :
    Continuous (varianceMap D) := by
  obtain ⟨e, he⟩ := hc.2.2.2.1
  rw [show varianceMap D = e from funext fun q => (he q).symm]
  exact e.continuous

private theorem gamma_continuous {D : Trial} (hc : WeakClock D) :
    Continuous (fun q : Level => imageGamma D (varianceMap D q)) := by
  have hSpeed := hc.2.2.1
  have hcont : ContinuousOn
      (HexagonPaper.scalarVarianceGamma (scalarSpeed D) (imageProfile D)) (Icc (0:ℝ) 1) := by
    change ContinuousOn (FRSB.Gamma (Real.sqrt (scalarSpeed D)) (imageProfile D)) (Icc (0:ℝ) 1)
    exact FRSB.continuousOn_Gamma _ (Real.sqrt_pos.mpr hSpeed).ne' _
  have hG : Continuous (fun q : Level =>
      HexagonPaper.scalarVarianceGamma (scalarSpeed D) (imageProfile D) (q : ℝ)) :=
    hcont.comp_continuous continuous_subtype_val (fun q => q.property)
  exact hG.comp (vm_continuous hc)

private theorem mult_continuous {D : Trial} (hc : WeakClock D) :
    Continuous (fun q : Level => imageMultiplier D (varianceMap D q)) := by
  have hSpeed := hc.2.2.1
  have hEval : Continuous (fun q : Level =>
      HexagonPaper.scalarVarianceK (scalarSpeed D) (imageProfile D) (q : ℝ)) := by
    simp_rw [HexagonPaper.scalarVarianceK_eq_GammaPrime _ hSpeed]
    exact (FRSB.continuousOn_GammaPrime _ (Real.sqrt_pos.mpr hSpeed).ne' _).comp_continuous
      continuous_subtype_val (fun q => q.property)
  exact hEval.comp (vm_continuous hc)

private theorem continuousOn_of_lip {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} {C : ℝ}
    (hLip : ∀ p ∈ s, ∀ q ∈ s, |f q - f p| ≤ C * |g q - g p|) (hg : ContinuousOn g s) :
    ContinuousOn f s := by
  intro p hp
  have hgp : Tendsto g (𝓝[s] p) (𝓝 (g p)) := hg p hp
  have h1 : Tendsto (fun q => ‖g q - g p‖) (𝓝[s] p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hgp
  have h2 : Tendsto (fun q => C * ‖g q - g p‖) (𝓝[s] p) (𝓝 0) := by
    simpa using h1.const_mul C
  have h3 : Tendsto (fun q => ‖f q - f p‖) (𝓝[s] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with q hq
    show ‖‖f q - f p‖‖ ≤ C * ‖g q - g p‖
    rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hLip p hp q hq
  exact tendsto_iff_norm_sub_tendsto_zero.2 h3

private theorem snd_mem {D : Trial} {r : Level → Level → Prop} {x : JointTimes 1}
    (hx : x ∈ jointDomain D 1 r) : x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  obtain ⟨-, h⟩ := hx
  exact h x.2 (by simp)

private theorem fst_mem {D : Trial} {r : Level → Level → Prop} {x : JointTimes 1}
    (hx : x ∈ jointDomain D 1 r) : x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  obtain ⟨-, h⟩ := hx
  exact h (x.1 0) (by simp)

private theorem strict_sub {D : Trial} :
    jointDomain D 1 (· < ·) ⊆ jointDomain D 1 (· ≤ ·) := by
  intro x hx
  obtain ⟨hp, hm⟩ := hx
  exact ⟨hp.imp (fun {a b} h => le_of_lt h), hm⟩

private theorem cast_cast_symm {N n : ℕ} (h : N = n) (u : Fin N → Bool) :
    CompactRow.castConfiguration h.symm (CompactRow.castConfiguration h u) = u := by
  subst h
  rfl

private theorem invariant_cast {N n : ℕ} (h : N = n) (G0 : (JointName 1 → Fin N → Bool) → ℝ)
    (hG0 : Invariant G0) :
    Invariant (fun v : JointName 1 → Fin n → Bool =>
      G0 (fun o => CompactRow.castConfiguration h.symm (v o))) := by
  subst h
  exact hG0

set_option maxHeartbeats 1000000 in

private theorem point_identities {D : Trial} {m : ℕ} (hm : 0 < m) (hN : D.N = m + 1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (hmass : VarianceClockMassTransport D)
    (T : JointTimes 1 × JointTest 1 D.N → Fin 8 → ℝ)
    (hcont : ContinuousOn T (jointDomain D 1 (· ≤ ·) ×ˢ univ))
    (hstrict : ∀ x ∈ jointDomain D 1 (· < ·), ∀ G : JointTest 1 D.N,
      T (x, G) = jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc) pool 3 x G)
    (hS : StrictExpansionStatement) (hO : OrderedTraceStatement)
    (hpool : pool.card = 3 + 1) (G0 : JointTest 1 D.N) (hInv : Invariant G0)
    (hign : IgnoresMovingPair (D := D) G0 (none, false) (none, true))
    (x0 : JointTimes 1) (hx0 : x0 ∈ jointDomain D 1 (· ≤ ·)) :
    T (x0, G0) 0 = imageGamma D (varianceMap D x0.2) * jointExpect D ht.1 (jointTree x0) G0 ∧
    T (x0, G0) 2 = blend D * imageMultiplier D (varianceMap D x0.2) *
      (jointExpect D ht.1 (jointTree x0) (timesOverlap G0 (none, false) (none, true)) -
        expectedSelfOverlap D x0.2 * jointExpect D ht.1 (jointTree x0) G0) := by
  obtain ⟨hVU, hYc, -⟩ := hO D m hm hN ht hc hmass 1 3 pool (le_refl 3) hpool
  have hUV := @strict_sub D

  have hmap : ContinuousOn (fun x : JointTimes 1 => (x, G0)) (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.prodMk continuousOn_id continuousOn_const
  have hmapS : MapsTo (fun x : JointTimes 1 => (x, G0)) (jointDomain D 1 (· ≤ ·))
      (jointDomain D 1 (· ≤ ·) ×ˢ univ) := fun x hx => ⟨hx, mem_univ _⟩
  have hTp0 : ContinuousOn (fun p : JointTimes 1 × JointTest 1 D.N => T p 0)
      (jointDomain D 1 (· ≤ ·) ×ˢ univ) :=
    (continuous_apply (0 : Fin 8)).comp_continuousOn hcont
  have hTp2 : ContinuousOn (fun p : JointTimes 1 × JointTest 1 D.N => T p 2)
      (jointDomain D 1 (· ≤ ·) ×ˢ univ) :=
    (continuous_apply (2 : Fin 8)).comp_continuousOn hcont
  have hT0 : ContinuousOn (fun x : JointTimes 1 => T (x, G0) 0) (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.comp (g := fun p : JointTimes 1 × JointTest 1 D.N => T p 0)
      (f := fun x : JointTimes 1 => (x, G0)) hTp0 hmap hmapS
  have hT2 : ContinuousOn (fun x : JointTimes 1 => T (x, G0) 2) (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.comp (g := fun p : JointTimes 1 × JointTest 1 D.N => T p 2)
      (f := fun x : JointTimes 1 => (x, G0)) hTp2 hmap hmapS
  have hY : ContinuousOn (fun x : JointTimes 1 => jointExpect D ht.1 (jointTree x) G0)
      (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.comp
      (g := fun z : JointTimes 1 × JointTest 1 D.N => jointExpect D ht.1 (jointTree z.1) z.2)
      (f := fun x : JointTimes 1 => (x, G0)) hYc hmap hmapS
  have hmapX : ContinuousOn
      (fun x : JointTimes 1 => (x, timesOverlap G0 (none, false) (none, true)))
      (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.prodMk continuousOn_id continuousOn_const
  have hmapXS : MapsTo (fun x : JointTimes 1 => (x, timesOverlap G0 (none, false) (none, true)))
      (jointDomain D 1 (· ≤ ·)) (jointDomain D 1 (· ≤ ·) ×ˢ univ) :=
    fun x hx => ⟨hx, mem_univ _⟩
  have hX : ContinuousOn
      (fun x : JointTimes 1 => jointExpect D ht.1 (jointTree x)
        (timesOverlap G0 (none, false) (none, true)))
      (jointDomain D 1 (· ≤ ·)) :=
    ContinuousOn.comp
      (g := fun z : JointTimes 1 × JointTest 1 D.N => jointExpect D ht.1 (jointTree z.1) z.2)
      (f := fun x : JointTimes 1 => (x, timesOverlap G0 (none, false) (none, true)))
      hYc hmapX hmapXS
  have hGam : ContinuousOn (fun x : JointTimes 1 => imageGamma D (varianceMap D x.2))
      (jointDomain D 1 (· ≤ ·)) :=
    ((gamma_continuous hc).comp continuous_snd).continuousOn
  have hMul : ContinuousOn (fun x : JointTimes 1 => imageMultiplier D (varianceMap D x.2))
      (jointDomain D 1 (· ≤ ·)) :=
    ((mult_continuous hc).comp continuous_snd).continuousOn
  have hVm : ContinuousOn (fun x : JointTimes 1 => ((varianceMap D x.2 : Level) : ℝ))
      (jointDomain D 1 (· ≤ ·)) :=
    (continuous_subtype_val.comp ((vm_continuous hc).comp continuous_snd)).continuousOn
  have hLipW := hc.2.2.2.2.2.2.2.2.2.1
  have hE : ContinuousOn (fun x : JointTimes 1 => expectedSelfOverlap D x.2)
      (jointDomain D 1 (· ≤ ·)) :=
    continuousOn_of_lip (C := scalarSpeed D / incidentVariance D)
      (fun p hp q hq => hLipW p.2 (snd_mem hp).2 q.2 (snd_mem hq).2) hVm

  have hc0 : ContinuousOn (fun x : JointTimes 1 =>
      T (x, G0) 0 - imageGamma D (varianceMap D x.2) * jointExpect D ht.1 (jointTree x) G0)
      (jointDomain D 1 (· ≤ ·)) :=
    hT0.sub (hGam.mul hY)
  have hc2 : ContinuousOn (fun x : JointTimes 1 =>
      T (x, G0) 2 - blend D * imageMultiplier D (varianceMap D x.2) *
        (jointExpect D ht.1 (jointTree x) (timesOverlap G0 (none, false) (none, true)) -
          expectedSelfOverlap D x.2 * jointExpect D ht.1 (jointTree x) G0))
      (jointDomain D 1 (· ≤ ·)) :=
    hT2.sub ((continuousOn_const.mul hMul).mul (hX.sub (hE.mul hY)))

  let Gc : JointTest 1 (m + 1) := fun v => G0 (fun o => CompactRow.castConfiguration hN.symm (v o))
  have hcast : Casts D hN Gc G0 := fun w =>
    congrArg G0 (funext fun o => cast_cast_symm hN (w o))
  have hinvc : Invariant Gc := invariant_cast hN G0 hInv
  have hzero0 : EqOn (fun x : JointTimes 1 =>
      T (x, G0) 0 - imageGamma D (varianceMap D x.2) * jointExpect D ht.1 (jointTree x) G0)
      (fun _ => (0:ℝ)) (jointDomain D 1 (· < ·)) := by
    intro x hx
    obtain ⟨-, -, -, -, hR0, -, -, -, -⟩ :=
      hS D m hm hN ht hc hmass 1 3 pool (le_refl 3) hpool x hx (fun _ => (0:ℝ)) Gc G0 hcast
        hinvc hign
    have h := congrFun (hstrict x hx G0) 0
    dsimp only
    rw [h, hR0, sub_self]
  have hzero2 : EqOn (fun x : JointTimes 1 =>
      T (x, G0) 2 - blend D * imageMultiplier D (varianceMap D x.2) *
        (jointExpect D ht.1 (jointTree x) (timesOverlap G0 (none, false) (none, true)) -
          expectedSelfOverlap D x.2 * jointExpect D ht.1 (jointTree x) G0))
      (fun _ => (0:ℝ)) (jointDomain D 1 (· < ·)) := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, hR2, -, -⟩ :=
      hS D m hm hN ht hc hmass 1 3 pool (le_refl 3) hpool x hx (fun _ => (0:ℝ)) Gc G0 hcast
        hinvc hign
    have h := congrFun (hstrict x hx G0) 2
    dsimp only
    rw [h, hR2, sub_self]
  have hf0 := Set.EqOn.of_subset_closure hzero0 hc0 continuousOn_const hUV hVU
  have hf2 := Set.EqOn.of_subset_closure hzero2 hc2 continuousOn_const hUV hVU
  have e0 : T (x0, G0) 0 - imageGamma D (varianceMap D x0.2) * jointExpect D ht.1 (jointTree x0) G0
      = 0 := hf0 hx0
  have e2 : T (x0, G0) 2 - blend D * imageMultiplier D (varianceMap D x0.2) *
      (jointExpect D ht.1 (jointTree x0) (timesOverlap G0 (none, false) (none, true)) -
        expectedSelfOverlap D x0.2 * jointExpect D ht.1 (jointTree x0) G0) = 0 := hf2 hx0
  exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e2⟩

public theorem SpineTrace : SKSharp.Long.Spine.TraceStatement := by
  intro _hNorm hExp d hd z hz
  obtain ⟨-, hClip, -, hS, hO⟩ := hExp
  obtain ⟨hV, -, -, -⟩ := hz
  have hpos : 0 < d.H := hd.pos.1
  have hm := d.hm
  have hN := d.size
  have hmass := d.geo.mass
  have hq : z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := fst_mem hV
  have hInv : Invariant (args d.D d.H z).2 := by
    obtain ⟨hF, -⟩ := hClip d.D d.ht (by omega) d.hc hmass d.H hpos z.2 hq z.2 hq le_rfl
    intro π w
    exact hF π ![w (some 0, false), w (some 0, true), w (some 0, false), w (some 0, true)]
  have hign : IgnoresMovingPair (D := d.D) (args d.D d.H z).2 (none, false) (none, true) := by
    intro w w' h
    show centeredPairClipAt d.D d.H z.2 (w (some 0, false)) (w (some 0, true)) =
      centeredPairClipAt d.D d.H z.2 (w' (some 0, false)) (w' (some 0, true))
    rw [h (some 0, false) (by simp) (by simp), h (some 0, true) (by simp) (by simp)]
  obtain ⟨h0, h2⟩ := point_identities hm hN d.ht d.hc hmass d.T d.cont d.strict hS hO
    (by simp [pool]) (args d.D d.H z).2 hInv hign (args d.D d.H z).1 hV
  exact ⟨h0, h2⟩

end

end SKSharp.Long.Proofs
