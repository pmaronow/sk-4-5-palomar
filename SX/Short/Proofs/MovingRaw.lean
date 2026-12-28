module
public import SX.Short.Statements.MovingPrices

open MeasureTheory

namespace SKSharp.Short.Proofs

private theorem raw_bridge {α : Type} [m0 : MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ) :
    ∫ ω : NullMeasurableSpace α μ, f ω ∂μ.completion = ∫ p, f p ∂μ := by
  have hmeas : @Measurable (NullMeasurableSpace α μ) α NullMeasurableSpace.instMeasurableSpace m0
      (@id α) := fun s hs => (MeasurableSet.nullMeasurableSet (μ := μ) hs :
        @MeasurableSet (NullMeasurableSpace α μ) NullMeasurableSpace.instMeasurableSpace s)
  have htr : @Measure.map (NullMeasurableSpace α μ) α NullMeasurableSpace.instMeasurableSpace m0
      (@id α) μ.completion = μ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmeas hs]
    rfl
  have hg : StronglyMeasurable (hf.mk f) := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] hf.mk f := hf.ae_eq_mk
  symm
  calc ∫ p, f p ∂μ = ∫ p, hf.mk f p ∂μ := integral_congr_ae hfg
    _ = ∫ p, hf.mk f p ∂(@Measure.map (NullMeasurableSpace α μ) α
          NullMeasurableSpace.instMeasurableSpace m0 (@id α) μ.completion) := by
        rw [htr]
    _ = ∫ x, hf.mk f (id x) ∂μ.completion :=
        integral_map hmeas.aemeasurable hg.aestronglyMeasurable
    _ = ∫ x, f x ∂μ.completion := integral_congr_ae hfg.symm

private theorem raw_error_transfer {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A P Q : α → ℝ) (g : ℝ) (hg : 0 ≤ g) (hPQ : ∀ p, P p = Q p)
    (hle : ∫ ω : NullMeasurableSpace α μ, (A ω - Q ω) ^ 2 ∂μ.completion ≤ g) :
    ∫ p, (A p - P p) ^ 2 ∂μ ≤ g := by
  have hfun : (fun p => (A p - P p) ^ 2) = fun p => (A p - Q p) ^ 2 := by
    funext p
    rw [hPQ p]
  rw [hfun]
  by_cases hA : AEStronglyMeasurable (fun p => (A p - Q p) ^ 2) μ
  · exact (le_of_eq (raw_bridge μ (fun p => (A p - Q p) ^ 2) hA).symm).trans hle
  · rw [integral_undef (fun h => hA h.aestronglyMeasurable)]
    exact hg

private theorem raw_partition_mono {T : Type} [MeasurableSpace T] (D : SKUpper.Trial)
    (χ : Measure T) (F : T → SKUpper.Sample D → ℝ) (m seed k k' : ℕ) (clipped : Bool)
    (hk : k ≤ k') (hM : 0 ≤ SKUpper.clockMass D.N D.β D.ρ)
    (h : SKSharp.ShortGrowthPartitionAt D χ F m seed k clipped) :
    SKSharp.ShortGrowthPartitionAt D χ F m seed k' clipped := by
  obtain ⟨hF, hall⟩ := h
  refine ⟨hF, fun I _ η hfin hsum a ha1 ha2 => ?_⟩
  obtain ⟨i1, i2, i3⟩ := hall I η hfin hsum a ha1 ha2
  refine ⟨i1, i2, i3.trans ?_⟩
  have hp : SKSharp.Sides.price m k ≤ SKSharp.Sides.price m k' := by
    unfold SKSharp.Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hM

private theorem raw_price_mono (m k k' : ℕ) (hk : k ≤ k') :
    SKSharp.Sides.price m k ≤ SKSharp.Sides.price m k' := by
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem raw_price_one (m k : ℕ) : (1:ℝ) ≤ SKSharp.Sides.price m k := by
  unfold SKSharp.Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem raw_sqrt_bound {E R : ℝ} (hE : E ≤ R) (hR : 1 ≤ R) :
    Real.sqrt E ≤ R := by
  calc Real.sqrt E ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = R := Real.sqrt_sq (by linarith)

private theorem raw_cap_transfer {N n : ℕ} {ρ e : ℝ} {r : ℕ → ℝ} (hN : N = n)
    (h : ρ ≤ r n ^ e) : ρ ≤ r N ^ e := by
  subst hN
  exact h

private theorem raw_clock_nonneg (N : ℕ) (β ρ : ℝ) (hρ : 0 < ρ) :
    0 ≤ SKUpper.clockMass N β ρ := by
  unfold SKUpper.clockMass
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)

private theorem raw_seed_flag {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid) :
    u.seed = 1 ∨ (u.seed = 2 ∧ u.clip = true) := by
  by_cases hm : u.mixed = true
  · exact Or.inr ⟨by simp [SKSharp.ShortRun.seed, hm], hu.shape.1 hm⟩
  · exact Or.inl (by simp [SKSharp.ShortRun.seed, hm])

private theorem raw_seed_pos {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) : 0 < u.seed := by
  unfold SKSharp.ShortRun.seed
  split <;> norm_num

private theorem raw_offsets_zero {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (w : History.Word)
    (i : Fin (u.len w)) (hs : 0 < u.seed) (hi : i.val = 0) : u.offsets w i = none := by
  unfold SKSharp.ShortRun.offsets
  split_ifs with h1 h2
  · simp [hi] at h2
  · rfl
  · omega

private theorem raw_offsets_two {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (w : History.Word)
    (i : Fin (u.len w)) (h2 : u.seed = 2) (hi : i.val = 1) :
    u.offsets w i = none ∨ u.offsets w i = some 0 := by
  unfold SKSharp.ShortRun.offsets
  split_ifs with h1 h3
  · simp
  · simp
  · omega

set_option maxHeartbeats 1000000 in
public theorem MovingRaw : SKSharp.MovingRawStatement := by
  intro expand errs growth Z _ s j
  obtain ⟨k₀, hfam⟩ := growth expand errs Z s.beta s.K s.B 0 0 s.top s.C s.Cw s.Q s.Cv
    s.interior s.c s.cw s.q s.cv
  unfold SKSharp.ShortBandFamily at hfam
  refine (Filter.eventually_ge_atTop k₀).mono fun k hk => ?_
  filter_upwards [hfam] with n hn
  intro x _hxk u hu f w hw hcharts
  have hc : u.Marks w ∧ u.Stage w := hcharts
  obtain ⟨hmk, -⟩ := hc
  have h16 : (16:ℝ) ≤ x.A := by
    have hg := x.geometry
    unfold SKSharp.ShortBandGeometry at hg
    exact hg.1
  have hcap := raw_cap_transfer x.time.1 x.cap
  have hgeo := hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty x.controls x.delta h16
    hcap x.poly x.i x.high x.band x.near x.U x.coarse
  have hout := hgeo x.geometry
  obtain ⟨b, hb⟩ := hu.caps
  have := hu.finite
  have := hu.listFinite
  have hle : w.length ≤ x.d + 1 := Nat.le_trans hw (Nat.le_succ _)
  have hH := (hout u.ζ hb.sub u.χ u.o u.q hu.growth w.length hle).2
  unfold SKSharp.ShortGrowthHistoryAt at hH
  have hseed := raw_seed_flag u hu
  have hs := raw_seed_pos u
  have hu0 : ∀ i : Fin (w.length + u.seed), i.val = 0 → u.offsets w i = none :=
    fun i hi => raw_offsets_zero u w i hs hi
  have hu1 : ∀ i : Fin (w.length + u.seed), u.seed = 2 → i.val = 1 →
      u.offsets w i = none ∨ u.offsets w i = some 0 :=
    fun i h2 hi => raw_offsets_two u w i h2 hi
  have hdom := hmk.2.2.2.2.mono fun z hz => hz.1
  obtain ⟨hcut, hpart, hmaj, -⟩ := hH u.seed u.clip false hseed (u.offsets w) (u.last w)
    hmk.1 hmk.2.1 hu0 hu1 hdom f.m f.hm f.size f.ht f.hc
  have hign : ∀ᵐ z ∂u.χ, SKSharp.shortTieIgnores x.D (u.raw f w z) := by
    filter_upwards [hcut] with z hz
    unfold SKSharp.ShortGrowthCutAt at hz
    exact hz.2.2.1
  have hprice : ∀ᵐ z ∂u.χ, SKSharp.Motion.rms u f w z ≤ SKSharp.Sides.price w.length k := by
    filter_upwards [hcut, hdom] with z hz hdz
    unfold SKSharp.ShortGrowthCutAt at hz
    unfold SKSharp.Motion.rms
    simp only [hdz, ↓reduceIte]
    have hE := hz.2.2.2.1
    exact raw_sqrt_bound (hE.trans (raw_price_mono _ _ _ hk)) (raw_price_one _ _)
  have hpart' : SKSharp.ShortGrowthPartitionAt x.D u.χ (SKSharp.Motion.planted u f w)
      w.length u.seed k u.clip :=
    raw_partition_mono x.D u.χ _ w.length u.seed k₀ k u.clip hk
      (raw_clock_nonneg _ _ _ f.ht.1) hpart
  unfold SKSharp.Moving.Majorant at hmaj
  obtain ⟨g, hgi, hgint, hgae⟩ := hmaj
  show SKSharp.Motion.Raw u f w k
  refine ⟨hign, hprice, hpart', ?_⟩
  unfold SKSharp.Moving.Majorant
  refine ⟨g, hgi, hgint, ?_⟩
  filter_upwards [hgae, hdom] with z hz hdz
  refine ⟨hz.1, ?_⟩
  exact raw_error_transfer _ _ _ _ _ hz.1
    (fun p => by simp only [SKSharp.Motion.planted, hdz, ↓reduceIte]; rfl) hz.2

end SKSharp.Short.Proofs
