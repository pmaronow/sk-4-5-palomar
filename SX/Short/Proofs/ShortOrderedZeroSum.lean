module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical ENNReal

private theorem shp_rq_mono (μ : Measure SKPortable.RankLevel) {b a : ℝ} (hba : b ≤ a)
    (ha : a ≤ μ.real univ) :
    SKPortable.restrictedQuantile μ b ≤ SKPortable.restrictedQuantile μ a := by
  unfold SKPortable.restrictedQuantile
  apply monotone_projIcc zero_le_one
  apply csInf_le_csInf
  · exact ⟨0, fun x hx => hx.1.1⟩
  · refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    have htop : μ.real {q : SKPortable.RankLevel | (q : ℝ) ≤ 1} = μ.real univ := by
      congr 1
      ext q
      simp [q.2.2]
    rw [htop]
    exact ha
  · intro x hx
    exact ⟨hx.1, hba.trans hx.2⟩

private theorem shp_prod_order (μ : Measure SKPortable.RankLevel) {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ ≤ μ.real univ) (hb₂ : b₂ ≤ μ.real univ)
    (hord : ∀ u ∈ Ioo a₁ b₁, ∀ v ∈ Ioo a₂ b₂, v ≤ u) :
    ∀ᵐ z ∂((volume.restrict (Ioo a₁ b₁)).map (SKPortable.restrictedQuantile μ)).prod
      ((volume.restrict (Ioo a₂ b₂)).map (SKPortable.restrictedQuantile μ)), z.2 ≤ z.1 := by
  let Qm : ℝ → SKPortable.RankLevel := fun w => SKPortable.restrictedQuantile μ (min w (μ.real univ))
  have hmono : Monotone Qm := fun w w' hww =>
    shp_rq_mono μ (min_le_min_right _ hww) (min_le_right _ _)
  have hmeas : Measurable Qm := hmono.measurable
  have e₁ : (volume.restrict (Ioo a₁ b₁)).map (SKPortable.restrictedQuantile μ)
      = (volume.restrict (Ioo a₁ b₁)).map Qm := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    show SKPortable.restrictedQuantile μ u = SKPortable.restrictedQuantile μ (min u (μ.real univ))
    rw [min_eq_left (hu.2.le.trans hb₁)]
  have e₂ : (volume.restrict (Ioo a₂ b₂)).map (SKPortable.restrictedQuantile μ)
      = (volume.restrict (Ioo a₂ b₂)).map Qm := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    show SKPortable.restrictedQuantile μ u = SKPortable.restrictedQuantile μ (min u (μ.real univ))
    rw [min_eq_left (hu.2.le.trans hb₂)]
  rw [e₁, e₂, Measure.map_prod_map _ _ hmeas hmeas,
    ae_map_iff (hmeas.prodMap hmeas).aemeasurable
      (measurableSet_le measurable_snd measurable_fst),
    Measure.prod_restrict]
  apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  exact hmono (hord u hu v hv)

private theorem shp_rect_order (μ : Measure SKPortable.RankLevel) (j : ℕ) :
    ∀ᵐ z ∂(SKPortable.rectangleLaw μ j), z.2 ≤ z.1 := by
  unfold SKPortable.rectangleLaw
  apply Measure.ae_smul_measure
  simp only [SKPortable.dyadicSlice, SKPortable.rankSlice]
  have hB : 0 ≤ μ.real univ := measureReal_nonneg
  have key : ∀ i : ℕ, 2 * SKPortable.sliceMass (μ.real univ) (i+1)
      = SKPortable.sliceMass (μ.real univ) i := by
    intro i
    unfold SKPortable.sliceMass
    rw [pow_succ]
    field_simp
  have hs : ∀ i : ℕ, 0 ≤ SKPortable.sliceMass (μ.real univ) i :=
    fun i => div_nonneg hB (by positivity)
  apply shp_prod_order μ
  · have := hs (j+1); linarith
  · have := hs j; linarith
  · intro u hu v hv
    have h1 := key j
    have h2 := hu.1
    have h3 := hv.2
    linarith

private theorem shp_gen_order {ι : Type} [Fintype ι] (η : Measure Level) (C : ι → Set Level)
    (j : ℕ) : ∀ᵐ z ∂(SKSharp.UpperFlank.orderedGeneration η C j), z.2 ≤ z.1 := by
  unfold SKSharp.UpperFlank.orderedGeneration
  rw [← Measure.sum_fintype, Measure.ae_sum_iff]
  intro i
  exact shp_rect_order _ _

private theorem shp_sel_order (π : Measure (Level × Level)) (hπ : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (x : Level × Level → ℝ) (ζ : Measure Level) (r A : ℝ) (d j : ℕ) :
    ∀ᵐ z ∂(SKSharp.UpperFlank.selectedPairList π x ζ r A d j), z.2 ≤ z.1 := by
  unfold SKSharp.UpperFlank.selectedPairList
  apply Measure.ae_smul_measure
  exact ae_restrict_of_ae hπ

private theorem shp_chi_order {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    ∀ᵐ z ∂d.χ, z.2 ≤ z.1 := by
  obtain ⟨j, -, hπ⟩ := d.pair.generated
  have hπ' : ∀ᵐ z ∂d.π, z.2 ≤ z.1 := by
    rw [hπ]
    exact shp_gen_order _ _ _
  exact shp_sel_order d.π hπ' _ _ _ _ _ _

private theorem shp_listAbs_add {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (hf : Integrable f χ) (hg : Integrable g χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => f z + g z) ≤
      SKSharp.UpperFlank.listAbs χ f + SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem shp_list_sum {T : Type*} [MeasurableSpace T] {χ : Measure T} {ι : Type*}
    (l : List ι) (f : ι → T → ℝ) (hf : ∀ i ∈ l, Integrable (f i) χ) :
    Integrable (fun z => (l.map fun i => f i z).sum) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => (l.map fun i => f i z).sum) ≤
        (l.map fun i => SKSharp.UpperFlank.listAbs χ (f i)).sum := by
  induction l with
  | nil =>
    refine ⟨by simp, ?_⟩
    simp [SKSharp.UpperFlank.listAbs]
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    have ha := hf a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨ha.add ih1, ?_⟩
    exact (shp_listAbs_add ha ih1).trans (add_le_add le_rfl ih2)

private theorem shp_finset_sum {T : Type*} [MeasurableSpace T] {χ : Measure T} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → T → ℝ) (hf : ∀ i ∈ s, Integrable (f i) χ) :
    Integrable (fun z => ∑ i ∈ s, f i z) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => ∑ i ∈ s, f i z) ≤
        ∑ i ∈ s, SKSharp.UpperFlank.listAbs χ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp [SKSharp.UpperFlank.listAbs]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    refine ⟨ha'.add ih1, ?_⟩
    exact (shp_listAbs_add ha' ih1).trans (add_le_add le_rfl ih2)

private theorem shp_combine {T : Type*} [MeasurableSpace T] {χ : Measure T} {Z S : T → ℝ}
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hZ : Z =ᵐ[χ] fun z => c0 * S z) (hS : Integrable S χ) :
    Integrable Z χ ∧ SKSharp.UpperFlank.listAbs χ Z ≤
      c0 * SKSharp.UpperFlank.listAbs χ S := by
  refine ⟨(hS.const_mul c0).congr hZ.symm, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  have h1 : ∫ z, |Z z| ∂χ = ∫ z, c0 * |S z| ∂χ := by
    apply integral_congr_ae
    filter_upwards [hZ] with z hz
    rw [hz, abs_mul, abs_of_nonneg hc0]
  rw [h1, integral_const_mul]

private theorem shp_panels_len (e : ShortOrderedFour) : e.c.panels.length ≤ 614656 := by
  have h := SKSharp.Heat.Placement.route_count 0 e.c.slots
    (SKSharp.jointTree (![e.c.q], e.c.p))
  have hs : (SKSharp.jointTree (![e.c.q], e.c.p)).size = 6 := by
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_size]
    simp [SKSharp.jointPast]
  have hl : e.c.slots.length = 4 := by
    have := congrArg List.length e.order
    simpa [SKSharp.Heat.MarkedNames.marks] using this
  rw [hs, hl] at h
  norm_num at h
  exact h

private theorem shp_final_arith (K L c0 B Y N : ℝ) (hK : 100000 ≤ K) (hL : 1 ≤ L)
    (_hc0 : 0 ≤ c0) (hc0K : c0 ≤ K^4) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hN : 0 ≤ N)
    (hNK : N ≤ K^8) :
    c0 * (N * B + 16 * (K * L^2 * Y)) ≤ (K * L)^12 * (B + Y) := by
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hK0 : (0:ℝ) ≤ K := by linarith
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hL12 : (1:ℝ) ≤ L^12 := one_le_pow₀ hL
  have hKL : K^12 ≤ (K*L)^12 := by
    rw [mul_pow]
    nlinarith [pow_nonneg hK0 12]
  have h1 : c0 * (N * B) ≤ (K*L)^12 * B := by
    have a1 : c0 * (N*B) ≤ K^4 * (K^8 * B) :=
      mul_le_mul hc0K (mul_le_mul_of_nonneg_right hNK hB) (mul_nonneg hN hB) (by positivity)
    have a2 : K^4 * (K^8 * B) = K^12 * B := by ring
    have a3 : K^12 * B ≤ (K*L)^12 * B := mul_le_mul_of_nonneg_right hKL hB
    linarith
  have h2 : c0 * (16 * (K * L^2 * Y)) ≤ (K*L)^12 * Y := by
    have hpos : 0 ≤ 16 * (K * L^2 * Y) := by
      have := mul_nonneg (mul_nonneg hK0 (sq_nonneg L)) hY
      linarith
    have a1 : c0 * (16 * (K * L^2 * Y)) ≤ K^4 * (16 * (K * L^2 * Y)) :=
      mul_le_mul_of_nonneg_right hc0K hpos
    have hK7 : (16:ℝ) ≤ K^7 := by
      have : K ≤ K^7 := le_self_pow₀ hK1 (by norm_num)
      linarith
    have hK12 : 16 * K^5 ≤ K^12 := by
      have e7 : K^12 = K^7 * K^5 := by ring
      rw [e7]
      exact mul_le_mul_of_nonneg_right hK7 (by positivity)
    have hL2 : L^2 ≤ L^12 := pow_le_pow_right₀ hL (by norm_num)
    have a2 : (16 * K^5) * L^2 ≤ K^12 * L^12 :=
      mul_le_mul hK12 hL2 (by positivity) (by positivity)
    have a3 : K^4 * (16 * (K * L^2 * Y)) = (16 * K^5) * L^2 * Y := by ring
    have a4 : (16 * K^5) * L^2 * Y ≤ K^12 * L^12 * Y :=
      mul_le_mul_of_nonneg_right a2 hY
    have a5 : K^12 * L^12 * Y = (K*L)^12 * Y := by ring
    linarith
  calc c0 * (N * B + 16 * (K * L^2 * Y))
      = c0 * (N * B) + c0 * (16 * (K * L^2 * Y)) := by ring
    _ ≤ (K*L)^12 * B + (K*L)^12 * Y := add_le_add h1 h2
    _ = (K*L)^12 * (B + Y) := by ring

private theorem shp_facts {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    0 ≤ d.x.r ∧ 0 ≤ d.H ∧ 0 ≤ d.x.M ∧ 0 ≤ d.D.s ∧ 1 ≤ d.L ∧ 0 ≤ d.D₂ := by
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hβ0 : 0 ≤ s.β := by linarith [s.beta]
  have hρ : d.D.ρ ∈ Ioo (0:ℝ) 1 := d.f.ht
  have hr : 0 ≤ d.x.r := by
    show 0 ≤ SKSharp.radius d.x.D.N
    unfold SKSharp.radius
    positivity
  have hH : 0 ≤ d.H := by
    show 0 ≤ SKSharp.rankWidth d.x.r d.x.A
    unfold SKSharp.rankWidth
    exact mul_nonneg hr (Real.rpow_nonneg (by linarith) _)
  have hM : 0 ≤ d.x.M := by
    show 0 ≤ SKUpper.clockMass d.x.D.N d.x.D.β d.x.D.ρ
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.1.le)
  have hs : 0 ≤ d.D.s := by
    obtain ⟨-, -, -, hsfl⟩ := d.x.time
    show 0 ≤ d.x.O.s
    rw [hsfl]
    unfold SKUpper.scheduledFloor SKUpper.scheduledTilt
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ0
  have hL : 1 ≤ d.L := by
    have := Real.log_nonneg hA1
    show 1 ≤ 1 + Real.log d.x.A
    linarith
  have hD2 : 0 ≤ d.D₂ :=
    integral_nonneg fun q => integral_nonneg fun z => by positivity
  exact ⟨hr, hH, hM, hs, hL, hD2⟩

private theorem shp_zero_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (hP : d.Panels k) (hR : d.AllRegular k) (e : ShortOrderedFour)
    (hZ : d.ZeroIdentity e) (hT : d.Twigs e k) :
    d.Cost d.zero ((d.W k)^12*(d.err k 2 + d.paid k + d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)) := by
  obtain ⟨hr, hH, hM, hs0, hL1, hD2⟩ := shp_facts d
  have hKr : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hG.geom.large
  have hβK : s.β ≤ (k:ℝ) := hG.geom.constants.1
  have hβ0 : 0 ≤ s.β := by linarith [s.beta]
  have hA0 : 0 ≤ d.x.A := by linarith [d.x.one]
  have hρ : d.D.ρ ∈ Ioo (0:ℝ) 1 := d.f.ht

  have hW0 : 0 ≤ d.W k := by
    show 0 ≤ (k:ℝ) * d.L
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hE : 0 ≤ d.err k 2 := by
    show 0 ≤ (d.W k)^5 * d.H^2 * (if (2:ℕ) = 1 then Real.sqrt d.D₂ else d.cut^(2-2) * d.D₂)
      + (d.W k)^5 * d.H * d.x.r^10
    have h21 : ((2:ℕ) = 1) = False := by norm_num
    simp only [h21, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hW0 _) (sq_nonneg _)) hD2)
      (mul_nonneg (mul_nonneg (pow_nonneg hW0 _) hH) (pow_nonneg hr _))
  have hPaid : 0 ≤ d.paid k := by
    unfold ShortOrderedData.paid
    apply mul_nonneg (pow_nonneg hW0 _)
    apply add_nonneg
    · exact mul_nonneg hH (add_nonneg (sq_nonneg _)
        (div_nonneg (pow_nonneg hW0 _) hM))
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (mul_nonneg hM hs0)
  have hY : 0 ≤ d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M :=
    add_nonneg (mul_nonneg (pow_nonneg hr _) (Real.rpow_nonneg hA0 _))
      (div_nonneg hH hM)
  have hB : 0 ≤ d.err k 2 + d.paid k := add_nonneg hE hPaid

  have hα : 0 ≤ d.Q.alpha ∧ d.Q.alpha ≤ s.β^2 := by
    obtain ⟨-, hβD, -, -⟩ := d.x.time
    have hβD' : d.D.β = s.β := hβD
    show 0 ≤ ((d.f.m:ℝ) * ((1 - d.D.ρ) * (d.D.β^2 / ((d.f.m:ℝ)+1)))) ∧
      ((d.f.m:ℝ) * ((1 - d.D.ρ) * (d.D.β^2 / ((d.f.m:ℝ)+1)))) ≤ s.β^2
    rw [hβD']
    have hn0 : (0:ℝ) ≤ (d.f.m:ℝ) := Nat.cast_nonneg _
    have ht0 : (0:ℝ) ≤ 1 - d.D.ρ := by linarith [hρ.2]
    have ht1 : 1 - d.D.ρ ≤ 1 := by linarith [hρ.1]
    have hq0 : 0 ≤ s.β^2 / ((d.f.m:ℝ)+1) := div_nonneg (sq_nonneg _) (by positivity)
    have hnq : (d.f.m:ℝ) * (s.β^2 / ((d.f.m:ℝ)+1)) ≤ s.β^2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg s.β]
    constructor
    · exact mul_nonneg hn0 (mul_nonneg ht0 hq0)
    · calc (d.f.m:ℝ) * ((1 - d.D.ρ) * (s.β^2 / ((d.f.m:ℝ)+1)))
          ≤ (d.f.m:ℝ) * (1 * (s.β^2 / ((d.f.m:ℝ)+1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 hq0) hn0
        _ = (d.f.m:ℝ) * (s.β^2 / ((d.f.m:ℝ)+1)) := by ring
        _ ≤ s.β^2 := hnq
  have hαK : d.Q.alpha ≤ (k:ℝ)^2 := by
    have : s.β^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ hβ0 hβK 2
    linarith [hα.2]
  have hc0K : d.Q.alpha^2/8 ≤ (k:ℝ)^4 := by
    have h1 : d.Q.alpha^2 ≤ ((k:ℝ)^2)^2 := pow_le_pow_left₀ hα.1 hαK 2
    have h2 : ((k:ℝ)^2)^2 = (k:ℝ)^4 := by ring
    have h3 : d.Q.alpha^2/8 ≤ d.Q.alpha^2 := div_le_self (sq_nonneg _) (by norm_num)
    linarith
  have hc0 : 0 ≤ d.Q.alpha^2/8 := by positivity

  have hlen0 : (0:ℝ) ≤ (e.c.panels.length : ℝ) := Nat.cast_nonneg _
  have hlenK : (e.c.panels.length : ℝ) ≤ (k:ℝ)^8 := by
    have h1 : (e.c.panels.length : ℝ) ≤ 614656 := by exact_mod_cast shp_panels_len e
    have h2 : (100000:ℝ)^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hKr 2
    have h3 : (k:ℝ)^2 ≤ (k:ℝ)^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

  have hchi : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 := shp_chi_order d
  have hbet : d.between Prod.fst := ⟨measurable_fst, hchi.mono fun z hz => ⟨hz, le_rfl⟩⟩
  have hroute : ∀ R ∈ e.c.panels,
      Integrable (fun z => if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0)
        d.χ ∧
      SKSharp.UpperFlank.listAbs d.χ
        (fun z => if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0)
        ≤ d.err k 2 + d.paid k := by
    intro R hRmem
    by_cases ho : e.ordinary R
    · have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R :=
        ⟨by simp, hRmem, Finset.Subset.refl _, ⟨0, by simp⟩, rfl, ho.2.1,
          fun h => by simp at h⟩
      obtain ⟨-, -, hom⟩ := hP e.c R (Finset.range 2) hiso Prod.fst hbet
      obtain ⟨hI1, hL1⟩ := hom
      rw [Finset.card_range] at hL1
      obtain ⟨hI2, hL2⟩ := hR e R ho
      have heq : (fun z => if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0)
          = fun z => d.omitted e.c R (Finset.range 2) Prod.fst z
              + d.change e.c R (Finset.range 2) Prod.fst z := by
        funext z
        simp only [ho, ↓reduceIte]
        unfold ShortOrderedData.omitted
        ring
      rw [heq]
      refine ⟨hI1.add hI2, ?_⟩
      exact (shp_listAbs_add hI1 hI2).trans (add_le_add hL1 hL2)
    · simp only [ho, ↓reduceIte]
      refine ⟨by simp, ?_⟩
      simp [SKSharp.UpperFlank.listAbs, hB]

  obtain ⟨hOI, hOB⟩ := shp_list_sum e.c.panels
    (fun R z => if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0)
    (fun R hR => (hroute R hR).1)
  have hOB' : SKSharp.UpperFlank.listAbs d.χ
      (fun z => (e.c.panels.map fun R =>
        if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0).sum)
      ≤ (e.c.panels.length : ℝ) * (d.err k 2 + d.paid k) := by
    refine hOB.trans ?_
    have key := List.sum_le_length_nsmul
      (e.c.panels.map fun R => SKSharp.UpperFlank.listAbs d.χ
        (fun z => if e.ordinary R then d.diff e.c R (Finset.range 2) Prod.fst z else 0))
      (d.err k 2 + d.paid k) (by
        intro x hx
        obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
        exact (hroute R hR).2)
    rw [List.length_map, nsmul_eq_mul] at key
    exact key

  have hTl : ∀ l : Bool × Bool × Bool × Bool,
      Integrable (shortOrderedDiff (d.twig e l)) d.χ := fun l => by
    obtain ⟨h1, -⟩ := hT l
    exact h1
  have hTb : ∀ l : Bool × Bool × Bool × Bool,
      SKSharp.UpperFlank.listAbs d.χ (shortOrderedDiff (d.twig e l))
        ≤ (k:ℝ) * d.L^2 * (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M) := fun l => by
    obtain ⟨-, h2⟩ := hT l
    exact h2
  obtain ⟨hTI, hTB⟩ := shp_finset_sum (Finset.univ : Finset (Bool × Bool × Bool × Bool))
    (fun l => shortOrderedDiff (d.twig e l)) (fun l _ => hTl l)
  have hTB' : SKSharp.UpperFlank.listAbs d.χ
      (fun z => ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z)
      ≤ 16 * ((k:ℝ) * d.L^2 * (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)) := by
    refine hTB.trans ?_
    have key := Finset.sum_le_card_nsmul (Finset.univ : Finset (Bool × Bool × Bool × Bool))
      (fun l => SKSharp.UpperFlank.listAbs d.χ (shortOrderedDiff (d.twig e l)))
      ((k:ℝ) * d.L^2 * (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M))
      (fun l _ => hTb l)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at key
    norm_num at key
    exact key

  have hSI : Integrable (fun z => d.ordinarySum e z
      + ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z) d.χ :=
    hOI.add hTI
  have hSB : SKSharp.UpperFlank.listAbs d.χ (fun z => d.ordinarySum e z
      + ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z)
      ≤ (e.c.panels.length : ℝ) * (d.err k 2 + d.paid k)
        + 16 * ((k:ℝ) * d.L^2 * (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)) :=
    (shp_listAbs_add hOI hTI).trans (add_le_add hOB' hTB')
  have hZ' : d.zero =ᵐ[d.χ] fun z => d.Q.alpha^2/8 * (d.ordinarySum e z
      + ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z) := hZ
  obtain ⟨hZI, hZB⟩ := shp_combine (S := fun z => d.ordinarySum e z
      + ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z) hc0 hZ' hSI
  unfold ShortOrderedData.Cost
  refine ⟨hZI, ?_⟩
  have hfin := shp_final_arith ((k:ℝ)) d.L (d.Q.alpha^2/8) (d.err k 2 + d.paid k)
    (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M) (e.c.panels.length : ℝ)
    hKr hL1 hc0 hc0K hB hY hlen0 hlenK
  calc SKSharp.UpperFlank.listAbs d.χ d.zero
      ≤ d.Q.alpha^2/8 * SKSharp.UpperFlank.listAbs d.χ (fun z => d.ordinarySum e z
          + ∑ l : Bool × Bool × Bool × Bool, shortOrderedDiff (d.twig e l) z) := hZB
    _ ≤ d.Q.alpha^2/8 * ((e.c.panels.length : ℝ) * (d.err k 2 + d.paid k)
          + 16 * ((k:ℝ) * d.L^2 * (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M))) :=
        mul_le_mul_of_nonneg_left hSB hc0
    _ ≤ ((k:ℝ) * d.L)^12 * (d.err k 2 + d.paid k + (d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M)) := hfin
    _ = (d.W k)^12 * (d.err k 2 + d.paid k + d.x.r^4*d.x.A^(-(3/100:ℝ))+d.H/d.x.M) := by
        rw [← add_assoc]

public theorem ShortOrderedZeroSum : SKSharp.ShortOrderedZeroSumStatement := by
  unfold SKSharp.ShortOrderedZeroSumStatement SKSharp.ShortOrderedAlong
  intro _ s
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n d _ => ?_
  intro hG hP hR e hZ hT
  exact shp_zero_bound d k hG hP hR e hZ hT

end SKSharp.Short.Proofs
