module
public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames SKSharp.Thermal

private abbrev ProdBody (C : ℕ) (K : ℝ) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (j : ℕ)
    (u v : Fin j → Y → ℝ) (ε : ℝ), ε ∈ Icc (0:ℝ) 1 →
    (∀ i, Measurable (u i) ∧ Measurable (v i) ∧ Integrable (fun x => |u i x|^(2*(j+1))) ν ∧
      (∫ x, |u i x|^(2*(j+1)) ∂ν) ≤ (K*((2*(j+1):ℕ):ℝ)^7)^(2*(j+1))) →
    (∀ᵐ x ∂ν, ∀ i, |u i x - v i x| ≤ ε) →
    (∫ x, ((∏ i, u i x) - (∏ i, v i x))^2 ∂ν) ≤ (2:ℝ)^(C*(j+1)^2) * ε^2

private theorem prod_body_of (hP : JointProductStatement) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℕ, ProdBody C K := by
  obtain ⟨C, hC⟩ := hP K hK 7
  exact ⟨C, fun Y _ ν _ j u v ε hε hm hpt => (hC Y ν j u v ε hε hm hpt).2.2.2⟩

private theorem prod_reindex {ι M : Type} [CommMonoid M] [DecidableEq ι] (S : Finset ι)
    (f : ι → M) : ∏ j ∈ S, f j = ∏ k : Fin S.card, f (S.equivFin.symm k) := by
  rw [← Finset.prod_coe_sort S f]
  exact (Equiv.prod_comp S.equivFin.symm (fun x : S => f x)).symm

private theorem num_pow_le (x : ℝ) (a : ℕ) : x^a ≤ |x|^a := by
  rw [← abs_pow]
  exact le_abs_self _

private theorem num_bound (M : ℝ) (a : ℕ) (ha : 1 ≤ a) :
    |4 + 2*M*(a:ℝ)^7| ≤ (4 + 2*abs M)*(a:ℝ)^7 := by
  have ha7 : (1:ℝ) ≤ (a:ℝ)^7 := one_le_pow₀ (by exact_mod_cast ha)
  have hpos : 0 ≤ (a:ℝ)^7 := by positivity
  have hK0 : 0 ≤ 4 + 2*abs M := by positivity
  calc |4 + 2*M*(a:ℝ)^7| ≤ |(4:ℝ)| + |2*M*(a:ℝ)^7| := abs_add_le _ _
    _ = 4 + 2*abs M*(a:ℝ)^7 := by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 4), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hpos]
    _ ≤ (4 + 2*abs M)*(a:ℝ)^7 := by
        nlinarith [mul_nonneg hK0 (sub_nonneg.2 ha7)]

private theorem numeric_bound (m s j C k : ℕ) (hs : s ≤ 2) (hk : 5 + 2*j + 9*C ≤ k) :
    ((m+s+1:ℕ):ℝ) * (2:ℝ)^(C*(m+s+1)^2) * ((2:ℝ)^(j*(m+1)^2))^2 * 4 ≤
      (2:ℝ)^(k*(m+1)^2) := by
  have hx1 : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hH : m+s+1 ≤ 3*(m+1) := by omega
  have hHx : m+s+1 ≤ 3*(m+1)^2 := by nlinarith
  have hH2 : (m+s+1)^2 ≤ 9*(m+1)^2 := by nlinarith
  have hA : ((m+s+1:ℕ):ℝ) ≤ (2:ℝ)^(3*(m+1)^2) := by
    have h1 : m+s+1 ≤ 2^(3*(m+1)^2) := le_of_lt (lt_of_le_of_lt hHx Nat.lt_two_pow_self)
    have h2 : ((m+s+1:ℕ):ℝ) ≤ ((2^(3*(m+1)^2) : ℕ):ℝ) := Nat.cast_le.mpr h1
    simpa using h2
  have hB : (2:ℝ)^(C*(m+s+1)^2) ≤ (2:ℝ)^(9*C*(m+1)^2) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := Nat.mul_le_mul_left C hH2
    nlinarith
  have hFour : (4:ℝ) ≤ (2:ℝ)^(2*(m+1)^2) := by
    have h1 : (2:ℝ)^2 ≤ (2:ℝ)^(2*(m+1)^2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h1
    linarith
  calc ((m+s+1:ℕ):ℝ) * (2:ℝ)^(C*(m+s+1)^2) * ((2:ℝ)^(j*(m+1)^2))^2 * 4
      ≤ (2:ℝ)^(3*(m+1)^2) * (2:ℝ)^(9*C*(m+1)^2) * ((2:ℝ)^(j*(m+1)^2))^2 * (2:ℝ)^(2*(m+1)^2) := by
        gcongr
    _ = (2:ℝ)^(3*(m+1)^2 + 9*C*(m+1)^2 + 2*(j*(m+1)^2) + 2*(m+1)^2) := by
        rw [← pow_mul]
        simp only [← pow_add]
        congr 1
        ring
    _ ≤ (2:ℝ)^(k*(m+1)^2) := by
        apply pow_le_pow_right₀ (by norm_num)
        have := Nat.mul_le_mul_right ((m+1)^2) hk
        nlinarith

private theorem radius_small : ∀ᶠ N : ℕ in atTop, 2 * (SKSharp.radius N)^4 ≤ 1 := by
  have ht : Tendsto (fun N : ℕ => SKSharp.radius N) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp
      tendsto_natCast_atTop_atTop
    unfold SKSharp.radius
    exact h1
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N hN
  have h0 : 0 ≤ SKSharp.radius N := by
    unfold SKSharp.radius
    positivity
  have h4 : (SKSharp.radius N)^4 ≤ (1/2)^4 := pow_le_pow_left₀ h0 hN.le 4
  nlinarith

private noncomputable def namedRead {N j : ℕ} (T : CompactTree (Name (JointName j)))
    (σ : Outcome (Configuration N) (shapeOf T).1) : JointName j → Configuration N :=
  fun o => readName (shapeOf T).1 σ (Sum.inl o)

private noncomputable def namedLaw (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (T : CompactTree (Name (JointName j))) :
    Measure (Outcome (Configuration D.N) (shapeOf T).1) :=
  spinLaw (trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2

private theorem namedLaw_prob (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (T : CompactTree (Name (JointName j))) : IsProbabilityMeasure (namedLaw D ht T) :=
  spinLaw_probability _ _ _ _ _

private theorem ev_integral (D : Trial) (ht : 0 < D.ρ) {j : ℕ}
    (T : CompactTree (Name (JointName j))) (G : JointTest j D.N) :
    jointExpect D ht T G = ∫ σ, G (namedRead T σ) ∂(namedLaw D ht T) := by
  unfold jointExpect CompactTree.namedEval namedRead namedLaw
  rfl

private theorem abstract_bound {Y : Type} [MeasurableSpace Y] [Finite Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsProbabilityMeasure ν] (C : ℕ) (K : ℝ)
    (hC : ProdBody C K) (h : ℕ) (c : Fin (h+1) → ℝ) (S : Fin (h+1) → Finset (Fin h))
    (u v : Fin h → Y → ℝ) (F : Y → ℝ) (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1)
    (hF : ∀ x, F x = (∑ i, c i * ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x)))^2)
    (hpt : ∀ x i, |u i x - v i x| ≤ ε)
    (hmom : ∀ (i : Fin h) (a : ℕ), 2 ≤ a → a ≤ 2*(h+1) →
      ∫ x, |u i x|^a ∂ν ≤ (K*(a:ℝ)^7)^a) :
    ∫ x, F x ∂ν ≤ ((h+1:ℕ):ℝ) * (2:ℝ)^(C*(h+1)^2) * ε^2 * (∑ i, |c i|)^2 := by
  have hD : ∀ i : Fin (h+1),
      ∫ x, ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν ≤ (2:ℝ)^(C*(h+1)^2) * ε^2 := by
    intro i
    have hcard : (S i).card ≤ h := by
      simpa using Finset.card_le_univ (S i)
    have key := hC Y ν (S i).card (fun k => u ((S i).equivFin.symm k))
      (fun k => v ((S i).equivFin.symm k)) ε hε
      (fun k => ⟨measurable_of_countable _, measurable_of_countable _, Integrable.of_finite,
        hmom _ _ (by omega) (by omega)⟩)
      (Filter.Eventually.of_forall fun x k => hpt x _)
    have e1 : ∀ x, (∏ k : Fin (S i).card, u ((S i).equivFin.symm k) x) = ∏ j ∈ S i, u j x :=
      fun x => (prod_reindex (S i) (fun j => u j x)).symm
    have e2 : ∀ x, (∏ k : Fin (S i).card, v ((S i).equivFin.symm k) x) = ∏ j ∈ S i, v j x :=
      fun x => (prod_reindex (S i) (fun j => v j x)).symm
    have key2 : ∫ x, ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν ≤
        (2:ℝ)^(C*((S i).card+1)^2) * ε^2 := by
      simpa only [e1, e2] using key
    have hmono : (2:ℝ)^(C*((S i).card+1)^2) ≤ (2:ℝ)^(C*(h+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) 2))
    exact key2.trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg ε))
  have hsum : ∀ x, F x ≤ ((h+1:ℕ):ℝ) *
      ∑ i, c i^2 * ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 := by
    intro x
    rw [hF x]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (h+1))))
      (f := fun i => c i * ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x)))
    simp only [Finset.card_univ, Fintype.card_fin, mul_pow] at hcs
    exact hcs
  have hint : ∫ x, F x ∂ν ≤ ((h+1:ℕ):ℝ) *
      ∑ i, c i^2 * ∫ x, ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν := by
    calc ∫ x, F x ∂ν ≤ ∫ x, ((h+1:ℕ):ℝ) *
          ∑ i, c i^2 * ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν :=
          integral_mono Integrable.of_finite Integrable.of_finite hsum
      _ = ((h+1:ℕ):ℝ) * ∑ i, c i^2 * ∫ x, ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν := by
          rw [integral_const_mul, integral_finsetSum _ (fun i _ => Integrable.of_finite.const_mul _)]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_const_mul]
  have hT : ∀ i, |c i| ≤ ∑ i, |c i| := fun i =>
    Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hc2 : ∑ i, c i^2 ≤ (∑ i, |c i|)^2 := by
    calc ∑ i, c i^2 ≤ ∑ i, |c i| * ∑ i, |c i| := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (c i), sq]
          exact mul_le_mul_of_nonneg_left (hT i) (abs_nonneg _)
      _ = (∑ i, |c i|)^2 := by rw [← Finset.sum_mul, sq]
  calc ∫ x, F x ∂ν ≤ ((h+1:ℕ):ℝ) * ∑ i, c i^2 * ∫ x, ((∏ j ∈ S i, u j x) - (∏ j ∈ S i, v j x))^2 ∂ν := hint
    _ ≤ ((h+1:ℕ):ℝ) * ∑ i, c i^2 * ((2:ℝ)^(C*(h+1)^2) * ε^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hD i) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = ((h+1:ℕ):ℝ) * (∑ i, c i^2) * ((2:ℝ)^(C*(h+1)^2) * ε^2) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ ((h+1:ℕ):ℝ) * (∑ i, |c i|)^2 * ((2:ℝ)^(C*(h+1)^2) * ε^2) := by
        gcongr
    _ = ((h+1:ℕ):ℝ) * (2:ℝ)^(C*(h+1)^2) * ε^2 * (∑ i, |c i|)^2 := by ring

private theorem poly_diff {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (hexp : ∀ t, w.full z t = w.poly z (fun i => w.oldSlot z i t))
    (t : JointName w.h → Configuration R.D.N) :
    w.full z t - w.unscreened z (w.rest t) =
      ∑ i : Fin (w.h+1), w.coeff z i *
        ((∏ j ∈ w.range i.val w.h, w.oldSlot z j t) -
          ∏ j ∈ w.range i.val w.h, w.cutSlot z j (w.rest t)) := by
  rw [hexp]
  simp only [GrowthInput.poly, GrowthInput.unscreened, mul_sub, Finset.sum_sub_distrib]

private theorem per_z {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (C : ℕ) (K : ℝ) (hC : ProdBody C K) (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1)
    (hexp : ∀ t, w.full z t = w.poly z (fun i => w.oldSlot z i t))
    (hinv : ∀ (i : Fin w.h) (t : JointName w.h → Configuration R.D.N),
      |w.oldSlot z i t - w.cutSlot z i (w.rest t)| ≤ ε)
    (hmom : ∀ (i : Fin w.h) (a : ℕ), 2 ≤ a → a ≤ 2*(w.h+1) →
      w.ev z (fun t => |w.oldSlot z i t|^a) ≤ (K*(a:ℝ)^7)^a) :
    w.ev z (fun t => (w.full z t - w.unscreened z (w.rest t))^2) ≤
      ((w.h+1:ℕ):ℝ) * (2:ℝ)^(C*(w.h+1)^2) * ε^2 * (∑ i, |w.coeff z i|)^2 := by
  have := namedLaw_prob R.D w.ht.1 (jointTree (w.times z))
  have : MeasurableSingletonClass (Outcome (Configuration R.D.N) (shapeOf (jointTree (w.times z))).1) :=
    outcomeSingleton (S := Configuration R.D.N) (shapeOf (jointTree (w.times z))).1
  have hEv : ∀ G : JointTest w.h R.D.N, w.ev z G =
      ∫ σ, G (namedRead (jointTree (w.times z)) σ) ∂(namedLaw R.D w.ht.1 (jointTree (w.times z))) :=
    fun G => ev_integral R.D w.ht.1 (jointTree (w.times z)) G
  have hm' : ∀ (i : Fin w.h) (a : ℕ), 2 ≤ a → a ≤ 2*(w.h+1) →
      ∫ σ, |w.oldSlot z i (namedRead (jointTree (w.times z)) σ)|^a ∂(namedLaw R.D w.ht.1 (jointTree (w.times z)))
        ≤ (K*(a:ℝ)^7)^a := by
    intro i a ha hab
    have := hmom i a ha hab
    rw [hEv] at this
    exact this
  rw [hEv]
  exact abstract_bound (namedLaw R.D w.ht.1 (jointTree (w.times z))) C K hC w.h
    (fun i => w.coeff z i) (fun i => w.range i.val w.h)
    (fun j σ => w.oldSlot z j (namedRead (jointTree (w.times z)) σ))
    (fun j σ => w.cutSlot z j (w.rest (namedRead (jointTree (w.times z)) σ)))
    (fun σ => (w.full z (namedRead (jointTree (w.times z)) σ) -
      w.unscreened z (w.rest (namedRead (jointTree (w.times z)) σ)))^2)
    ε hε (fun σ => by rw [poly_diff w z hexp]) (fun σ i => hinv i _) hm'

private theorem row_cut {p : GrowthSetup} {N : ℕ} (C : ℕ) (K : ℝ) (hC : ProdBody C K)
    (hKnum : ∀ a : ℕ, 1 ≤ a → |GrowthInput.num (p := p) a| ≤ K*(a:ℝ)^7)
    (j k : ℕ) (hk : 5 + 2*j + 9*C ≤ k) (hN : 2 * (SKSharp.radius N)^4 ≤ 1)
    (R : GrowthRow p N) (hR : growthData R j) : growthRawCut R k := by
  obtain ⟨⟨⟨hSc, -⟩, ⟨hOr, -⟩⟩, ⟨⟨hExp, -⟩, ⟨hInv, ⟨hSlot, hCoef⟩⟩⟩⟩ := hR
  have hDN : R.D.N = N := hSc.2.1
  have hr : R.r = SKSharp.radius N := by
    show SKSharp.radius R.D.N = SKSharp.radius N
    rw [hDN]
  have hr4 : 2 * R.r^4 ≤ 1 := by
    rw [hr]
    exact hN
  have hε : 2 * R.r^4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, hr4⟩
  have hOrLast := hOr.2.2.2.2.2.2
  have hord : R.m + 2 ≤ R.order := by
    show R.m + 2 ≤ 2*(p.e+1)*(R.m+2)
    nlinarith
  unfold growthRawCut
  intro w
  have hs2 : w.seed ≤ 2 := by
    rcases w.kind with h | ⟨h, _⟩ <;> omega
  have hh : w.h = R.m + w.seed := rfl
  filter_upwards [hSlot w, hCoef w] with z hsz hcz
  have hmomz : ∀ (i : Fin w.h) (a : ℕ), 2 ≤ a → a ≤ 2*(w.h+1) →
      w.ev z (fun t => |w.oldSlot z i t|^a) ≤ (K*(a:ℝ)^7)^a := by
    intro i a ha hab
    have hnat : 2*a ≤ 20*R.order + 2*R.tailOrder + 16384 := by omega
    have hroot : ((2*a:ℕ):ℝ) ≤ ((20*R.order+2*R.tailOrder+16384:ℕ):ℝ) := Nat.cast_le.mpr hnat
    have hs' := (hsz i a ha (hroot.trans hOrLast)).1
    exact hs'.trans ((num_pow_le _ a).trans
      (pow_le_pow_left₀ (abs_nonneg _) (hKnum a (by omega)) a))
  have hz := per_z w z C K hC (2*R.r^4) hε (fun t => (hExp w z).2.1 t)
    (fun i t => (hInv w z).2.2.2 i t) hmomz
  have hP0 : 0 ≤ ∑ i, |w.coeff z i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq : (∑ i, |w.coeff z i|)^2 ≤ (R.price j)^2 := pow_le_pow_left₀ hP0 hcz.1 2
  have hnum := numeric_bound R.m w.seed j C k hs2 hk
  calc w.ev z (fun t => (w.full z t - w.unscreened z (w.rest t))^2)
      ≤ ((w.h+1:ℕ):ℝ) * (2:ℝ)^(C*(w.h+1)^2) * (2*R.r^4)^2 * (∑ i, |w.coeff z i|)^2 := hz
    _ ≤ ((w.h+1:ℕ):ℝ) * (2:ℝ)^(C*(w.h+1)^2) * (2*R.r^4)^2 * (R.price j)^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (((R.m + w.seed + 1:ℕ):ℝ) * (2:ℝ)^(C*(R.m+w.seed+1)^2) *
          ((2:ℝ)^(j*(R.m+1)^2))^2 * 4) * R.r^8 := by
        simp only [GrowthRow.price, Sides.price]
        rw [hh]
        ring
    _ ≤ (2:ℝ)^(k*(R.m+1)^2) * R.r^8 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = R.price k * R.r^8 := by simp only [GrowthRow.price, Sides.price]

public theorem GrowthRawCut : SKSharp.GrowthRawCutStatement := by
  unfold SKSharp.GrowthRawCutStatement
  intro hP
  unfold SKSharp.GrowthNext
  intro p j
  obtain ⟨C, hC⟩ := prod_body_of hP (4 + 2*|UpperFlank.momentConstant p.top p.C|)
    (by have := abs_nonneg (UpperFlank.momentConstant p.top p.C); linarith)
  filter_upwards [Filter.eventually_ge_atTop (5 + 2*j + 9*C)] with k hk
  filter_upwards [radius_small] with N hN
  intro R hR
  exact row_cut C _ hC (fun a ha => num_bound _ a ha) j k hk hN R hR

end SKSharp.Short.Proofs
