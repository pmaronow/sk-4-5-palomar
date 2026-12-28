module
public import SX.Short.Statements.OrderedHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open SKSharp.UpperFlank SKSharp.BudgetScale

private theorem mass_nonneg {D : Trial} (ht : D.ρ ∈ Ioo (0:ℝ) 1) :
    0 ≤ SKUpper.clockMass D.N D.β D.ρ := by
  unfold SKUpper.clockMass SKUpper.fieldSpeed
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) ht.1.le)

private theorem cut_mono {D : Trial} {n h : ℕ} {hn : 0 < n} {hN : D.N = n + 1}
    {ht : D.ρ ∈ Ioo (0:ℝ) 1} {hc : WeakClock D} {x : JointTimes h}
    {G : JointTest h D.N} {F : JointTest h n} {R₀ R : ℝ} (hR : R₀ ≤ R)
    (h0 : ShortGrowthCutAt D hn hN ht hc x G F R₀) :
    ShortGrowthCutAt D hn hN ht hc x G F R := by
  have hr : 0 ≤ radius D.N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 ≤ SKUpper.clockMass D.N D.β D.ρ := mass_nonneg ht
  unfold ShortGrowthCutAt at h0 ⊢
  dsimp only at h0 ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h0
  refine ⟨c1, c2, c3, c4.trans hR, ?_, ?_⟩
  · intro hx
    obtain ⟨h1, h2⟩ := c5 hx
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hR (pow_nonneg hr 4)), ?_⟩
    exact h2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hr _)) hM)
  · intro P hP hPU
    have h := c6 P hP hPU
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hR (pow_nonneg hr 4)))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hr _)) hM

private theorem view_clip {D : Trial} (ht : 0 < D.ρ) (x : JointTimes 1) (n : ℕ) (H W L : ℝ) :
    (shortGrowthViews D ht x n 1 true false H W L).1 =
      fun w => shortTieClip D H (x.1 0) w / H := by
  funext w
  simp [shortGrowthViews, shortGrowthSlot, shortTieClip, centeredPairClipAt, List.finRange]

private theorem cut_transport {D : Trial} {n : ℕ} {hn : 0 < n} {hN : D.N = n + 1}
    {ht : D.ρ ∈ Ioo (0:ℝ) 1} {hc : WeakClock D} {x x' : JointTimes 1}
    (V : JointTimes 1 → JointTest 1 D.N × JointTest 1 n × (Sample D → ℝ)) {R : ℝ}
    (hx : x = x') (h0 : ShortGrowthCutAt D hn hN ht hc x (V x).1 (V x).2.1 R) :
    ShortGrowthCutAt D hn hN ht hc x' (V x').1 (V x').2.1 R := by
  subst hx
  exact h0

private theorem cut_views {D : Trial} {n : ℕ} {hn : 0 < n} {hN : D.N = n + 1}
    {ht : D.ρ ∈ Ioo (0:ℝ) 1} {hc : WeakClock D} {x : JointTimes 1} {R H W L : ℝ}
    (h0 : ShortGrowthCutAt D hn hN ht hc x
      (shortGrowthViews D ht.1 x n 1 true false H W L).1
      (shortGrowthViews D ht.1 x n 1 true false H W L).2.1 R) :
    ShortGrowthCutAt D hn hN ht hc x
      (fun w => shortTieClip D H (x.1 0) w / H)
      (shortGrowthViews D ht.1 x n 1 true false H W L).2.1 R := by
  rw [view_clip ht.1 x n H W L] at h0
  exact h0

private theorem mem_joint_one {D : Trial} {p q : Level}
    (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hpq : p ≤ q) : ((fun _ : Fin 1 => p), q) ∈ jointDomain D 1 (· ≤ ·) := by
  unfold jointDomain
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · simp [List.ofFn_succ, hpq]
  · intro t ht
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact hp
    · exact hq

private theorem physInt_Ioo {q : Level} (hq : q ∈ physicalInterior) :
    q ∈ Ioo (0:Level) 1 := by
  obtain ⟨h0, h1⟩ := hq
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private theorem ae_level_good {ζ μ : Measure Level} [IsFiniteMeasure ζ] {T : Set Level}
    (hζ : ζ ≤ μ.restrict T) (hT : ∀ q ∈ T, q ∈ Ioo (0:Level) 1) :
    ∀ᵐ q ∂ζ, q ∈ Ioo (0:Level) 1 ∩ μ.support := by
  have hE : MeasurableSet (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) :=
    (Measure.isClosed_support (μ := μ)).measurableSet.compl.union measurableSet_Ioo.compl
  have h0 : ζ (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) = 0 := by
    refine le_antisymm ?_ zero_le
    calc ζ (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ)
        ≤ μ.restrict T (μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) := hζ _
      _ = μ ((μ.supportᶜ ∪ (Ioo (0:Level) 1)ᶜ) ∩ T) := Measure.restrict_apply hE
      _ ≤ μ μ.supportᶜ := by
          apply measure_mono
          rintro q ⟨hq | hq, hqT⟩
          · exact hq
          · exact absurd (hT q hqT) hq
      _ = 0 := Measure.measure_compl_support
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro q hq
  simp only [Set.mem_ofPred_eq, mem_inter_iff, not_and] at hq
  by_cases h1 : q ∈ Ioo (0:Level) 1
  · exact Or.inl (hq h1)
  · exact Or.inr h1

private theorem pair_finite {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    {π : Measure (Level × Level)} (hpair : x.Pair π) : IsFiniteMeasure (x.χ π) := by
  obtain ⟨_, hact, hhist⟩ := hpair
  have : IsFiniteMeasure π := hact.finite
  exact isFiniteMeasure_of_le π hhist.dominated

private theorem pair_good {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    {π χ : Measure (Level × Level)} (g : SelectedHistoryGeometry x.η π χ x.r x.A x.W x.d 0) :
    ∀ᵐ z ∂χ, pairRank x.η z ∈ Ioo 0 (x.η.real univ) := by
  have hA : 0 ≤ x.A := le_trans zero_le_one x.one
  have hr : 0 ≤ x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : 0 ≤ x.A ^ upperShiftExponent := pow_nonneg hA _
  have hs : 0 ≤ upperShift x.r x.A x.d := by
    unfold upperShift
    exact mul_nonneg (mul_nonneg hr hp) (by positivity)
  have hR : 0 ≤ upperRankShift x.r x.A x.d := mul_nonneg hA hs
  have hL : 0 ≤ 2 * upperRankShift x.r x.A x.d := by linarith
  filter_upwards [g.goodRanks] with z hz
  have hz' : pairRank x.η z ∈ goodRanks x.η (x.d+1) (fun i => 2*upperRankShift x.r x.A i)
      (upperGrowth x.A 0) (2*upperRankShift x.r x.A x.d) := hz
  have h := (goodRanks_shift hz').1 0 ⟨le_rfl, hL⟩
  simpa using h

private theorem pair_list {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    {π : Measure (Level × Level)} (hpair : x.Pair π) :
    ShortGrowthList x.η (x.χ π) (pairRank x.η) Prod.snd x.W := by
  obtain ⟨_, _, hhist⟩ := hpair
  exact
    { rankMeas := hhist.rankMeas
      markMeas := measurable_snd
      rankDom := hhist.rankMarginal.trans Measure.restrict_le_self
      markDom := hhist.earlierMarginal
      good := pair_good x hhist
      linked := hhist.sameBin }

private theorem pair_ae {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    {π : Measure (Level × Level)} (hpair : x.Pair π) :
    ∀ᵐ z ∂(x.χ π), z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport x.D ∧
      rankMark x.η 0 (pairRank x.η z) ∈ Ioo (0:Level) 1 ∩ freeSupport x.D ∧
      z.2 ≤ rankMark x.η 0 (pairRank x.η z) ∧
      rankMark x.η 0 (pairRank x.η z) = z.1 := by
  have hG := pair_list x hpair
  obtain ⟨_, hact, hhist⟩ := hpair
  have hdom : x.χ π ≤ π := hhist.dominated
  have hle : x.η ≤ earlyLongOriginal x.O x.D s.top x.i s.K.far x.U := Measure.restrict_le_self
  have hS : ∀ᵐ p ∂x.η, p ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_level_good (hle.trans x.geometry.2.2.2.2.2.1) (fun q hq => physInt_Ioo hq.2)
  have := x.finiteBand
  have hpos : ∀ᵐ z ∂(x.χ π), pairRank x.η z + 0 ∈ Ioo 0 (x.η.real univ) :=
    hG.good.mono fun z hz => by simpa using hz
  have hrank : ∀ᵐ z ∂(x.χ π),
      rankMark x.η 0 (pairRank x.η z) ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    rankMark_list_ae hG.rankMeas hG.rankDom hpos hS
  have hm : ∀ᵐ z ∂(x.χ π), z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
    ae_of_ae_map measurable_snd.aemeasurable (hS.filter_mono (ae_mono hG.markDom))
  have hspan : ∀ᵐ z ∂(x.χ π), z.2 < z.1 :=
    ((hact.pair).filter_mono (ae_mono hdom)).mono fun z hz => hz.1
  filter_upwards [hm, hrank, hhist.latest, hspan] with z h1 h2 h3 h4
  exact ⟨h1, h2, by rw [h3]; exact h4.le, h3⟩

private theorem sites_cut {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k0 : ℕ)
    (hH : ShortGrowthHistoryAt d.D d.x.η d.χ (pairRank d.x.η) Prod.snd 0 k0) (b : Bool) :
    ∀ᵐ z ∂d.χ, ShortGrowthCutAt d.D d.f.hm d.f.size d.f.ht d.f.hc (ShortOrderedData.time b z)
      (fun w => d.G z w / d.H)
      (shortGrowthViews d.D d.f.ht.1 (ShortOrderedData.time b z) d.f.m 1 true false d.H d.x.W
        ((ell d.D.N)^32)).2.1
      (Sides.price 0 k0) := by
  have hae := pair_ae d.x d.pair
  have hL : ∀ (f : Fin 1 → Level) (a : Level), (∀ i, f i = a) → f = ![a] := by
    intro f a h
    funext i
    rw [h i]
    fin_cases i
    rfl
  cases b with
  | false =>
    have hdom : ∀ᵐ z ∂d.χ, ((fun _ : Fin 1 => z.2), z.2) ∈ jointDomain d.D 1 (· ≤ ·) :=
      hae.mono fun z hz => mem_joint_one hz.1 hz.1 le_rfl
    have hc := (hH 1 true false (Or.inl rfl) (fun _ => none) none (fun _ => trivial) trivial
      (fun _ _ => rfl) (fun _ h _ => absurd h (by norm_num)) hdom d.f.m d.f.hm d.f.size
      d.f.ht d.f.hc).1
    filter_upwards [hc] with z hz
    have hy : ((fun _ : Fin 1 => z.2), z.2) = ShortOrderedData.time false z :=
      Prod.ext (hL _ _ (fun _ => rfl)) rfl
    have key := cut_transport
      (fun t => shortGrowthViews d.D d.f.ht.1 t d.f.m 1 true false d.H d.x.W ((ell d.D.N)^32))
      hy hz
    exact cut_views key
  | true =>
    have hact0 : ∀ᵐ z ∂d.χ, pairRank d.x.η z + 0 ∈ Ioo (0:ℝ) (d.x.η.real univ) :=
      (pair_list d.x d.pair).good.mono fun z hz => by simpa using hz
    have hdom : ∀ᵐ z ∂d.χ,
        ((fun _ : Fin 1 => z.2), rankMark d.x.η 0 (pairRank d.x.η z)) ∈
          jointDomain d.D 1 (· ≤ ·) :=
      hae.mono fun z hz => mem_joint_one hz.1 hz.2.1 hz.2.2.1
    have hc := (hH 1 true false (Or.inl rfl) (fun _ => none) (some 0) (fun _ => trivial)
      hact0 (fun _ _ => rfl) (fun _ h _ => absurd h (by norm_num)) hdom d.f.m d.f.hm
      d.f.size d.f.ht d.f.hc).1
    filter_upwards [hc, hae] with z hz hzz
    have hy : ((fun _ : Fin 1 => z.2), rankMark d.x.η 0 (pairRank d.x.η z)) =
        ShortOrderedData.time true z :=
      Prod.ext (hL _ _ (fun _ => rfl)) hzz.2.2.2
    have key := cut_transport
      (fun t => shortGrowthViews d.D d.f.ht.1 t d.f.m 1 true false d.H d.x.W ((ell d.D.N)^32))
      hy hz
    exact cut_views key

public theorem ShortOrderedSites : SKSharp.ShortOrderedSitesStatement := by
  intro growth expand errors s
  obtain ⟨k0, hfam⟩ := growth expand errors ShortOrderedZ s.beta s.K s.B 0 0 s.top s.C s.Cw
    s.Q s.Cv s.interior s.c s.cw s.q s.cv
  unfold ShortBandFamily at hfam
  refine (Filter.eventually_ge_atTop ⌈Sides.price 0 k0⌉₊).mono fun k hk => ?_
  filter_upwards [hfam] with n hn
  intro d _ _
  have hR : Sides.price 0 k0 ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hcap : d.x.D.ρ / hardStart d.x.D.N ≤ radius d.x.D.N ^ (-(7/20:ℝ)) := by
    show d.x.O.ρ / hardStart d.x.O.N ≤ radius d.x.O.N ^ (-(7/20:ℝ))
    conv_rhs => rw [d.x.time.1]
    exact d.x.cap
  have hout := hn d.x.ρ d.x.hρ d.x.ht d.x.O d.x.time d.x.ordinary d.x.μ d.x.penalty
    d.x.controls d.x.delta d.x.geometry.1 hcap d.x.poly d.x.i d.x.high d.x.band d.x.near
    d.x.U d.x.coarse d.x.geometry
  have hsub : d.x.η ≤ earlyLongOriginal d.x.O d.x.D s.top d.x.i s.K.far d.x.U :=
    Measure.restrict_le_self
  have := pair_finite d.x d.pair
  have hG := pair_list d.x d.pair
  have key := hout d.x.η hsub d.χ (pairRank d.x.η) Prod.snd hG 0 (Nat.zero_le _)
  have hH := key.2
  intro b
  filter_upwards [sites_cut d k0 hH b] with z hz
  exact cut_mono hR hz

end SKSharp.Short.Proofs
