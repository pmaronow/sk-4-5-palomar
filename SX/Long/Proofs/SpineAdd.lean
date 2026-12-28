module
public import SX.Long.Statements.Spine

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

private theorem pl_add {μ : Measure SKSharp.LongList} {f g : SKSharp.LongList → ℝ} {a b : ℝ}
    (hf : Paid μ f a) (hg : Paid μ g b) : Paid μ (fun z => f z + g z) (a + b) := by
  unfold Paid at hf hg ⊢
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨hf1.add hg1, ?_⟩
  calc ∫ z, |f z + g z| ∂μ ≤ ∫ z, (|f z| + |g z|) ∂μ :=
        integral_mono (hf1.add hg1).abs (hf1.abs.add hg1.abs) (fun z => abs_add_le _ _)
    _ = (∫ z, |f z| ∂μ) + ∫ z, |g z| ∂μ := integral_add hf1.abs hg1.abs
    _ ≤ a + b := add_le_add hf2 hg2

private theorem pl_zero (μ : Measure SKSharp.LongList) : Paid μ (fun _ => (0:ℝ)) 0 := by
  unfold Paid
  simp

private theorem pl_mono {μ : Measure SKSharp.LongList} {f : SKSharp.LongList → ℝ} {a b : ℝ}
    (hf : Paid μ f a) (hab : a ≤ b) : Paid μ f b := by
  unfold Paid at hf ⊢
  exact ⟨hf.1, hf.2.trans hab⟩

private theorem pl_congr {μ : Measure SKSharp.LongList} {f g : SKSharp.LongList → ℝ} {b : ℝ}
    (hae : ∀ᵐ z ∂μ, f z = g z) (hf : Paid μ f b) : Paid μ g b := by
  unfold Paid at hf ⊢
  obtain ⟨h1, h2⟩ := hf
  refine ⟨h1.congr hae, ?_⟩
  have hc : (fun z => |g z|) =ᵐ[μ] (fun z => |f z|) := hae.mono fun z hz => by simp [hz]
  rw [integral_congr_ae hc]
  exact h2

private theorem pl_bound_nonneg {μ : Measure SKSharp.LongList} {f : SKSharp.LongList → ℝ} {b : ℝ}
    (hf : Paid μ f b) : 0 ≤ b := by
  unfold Paid at hf
  exact (integral_nonneg fun z => abs_nonneg _).trans hf.2

private theorem pl_list {α : Type} (μ : Measure SKSharp.LongList) (L : List α)
    (f : α → SKSharp.LongList → ℝ) (c : α → ℝ) (h : ∀ r ∈ L, Paid μ (f r) (c r)) :
    Paid μ (fun z => (L.map fun r => f r z).sum) (L.map c).sum := by
  induction L with
  | nil => simpa using pl_zero μ
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun r hr => h r (by simp [hr])
    simpa [List.map_cons, List.sum_cons] using pl_add h1 h2

private theorem sum_split3 {α : Type} (L : List α) (a b c e : α → ℝ)
    (h : ∀ r ∈ L, a r = b r + c r + e r) :
    (L.map a).sum = (L.map b).sum + (L.map c).sum + (L.map e).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih fun r hr => h r (by simp [hr])]
    ring

private theorem sum_split2 {α : Type} (L : List α) (a b c : α → ℝ)
    (h : ∀ r ∈ L, a r = b r + c r) :
    (L.map a).sum = (L.map b).sum + (L.map c).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih fun r hr => h r (by simp [hr])]
    ring

private theorem list_bound {α : Type} (L : List α) (c : α → ℝ) (K T : ℝ) (hK : 0 ≤ K)
    (hT : (L.length : ℝ) ≤ T) (hc : ∀ r ∈ L, c r ≤ K) : (L.map c).sum ≤ T * K := by
  have h1 : (L.map c).sum ≤ (L.map c).length • K := by
    apply List.sum_le_length_nsmul
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hc r hr
  rw [List.length_map, nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hT hK)

private theorem free_univ_le (D : Trial) : freeMeasure D univ ≤ 1 := by
  unfold freeMeasure
  rw [QuantitativeFollowup.parisiFreeMeasure_univ]
  exact ENNReal.ofReal_le_one.2 (by linarith [D.floorRange.1])

private theorem aux_univ_le {ι : Type} [Fintype ι] (D : Trial) :
    (Measure.pi fun _ : ι => freeMeasure D) univ ≤ 1 := by
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  rw [Measure.pi_univ]
  exact Finset.prod_le_one fun _ _ => free_univ_le D

private theorem pl_integral {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (μ : Measure SKSharp.LongList) [IsFiniteMeasure μ] (g : X → SKSharp.LongList → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hν : ν univ ≤ 1)
    (hint : Integrable (fun w : X × SKSharp.LongList => g w.1 w.2) (ν.prod μ))
    (hae : ∀ᵐ x ∂ν, Paid μ (g x) K) :
    Paid μ (fun z => ∫ x, g x z ∂ν) K := by
  have hn : Integrable (fun w : X × SKSharp.LongList => ‖g w.1 w.2‖) (ν.prod μ) := hint.norm
  have hI : Integrable (fun z => ∫ x, g x z ∂ν) μ := hint.integral_prod_right
  have hJ : Integrable (fun z => ∫ x, ‖g x z‖ ∂ν) μ := hn.integral_prod_right
  have hswap : Integrable (fun w : SKSharp.LongList × X => ‖g w.2 w.1‖) (μ.prod ν) := hn.swap
  have hmass : ν.real univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hν)
  unfold Paid
  refine ⟨hI, ?_⟩
  show ∫ z, |∫ x, g x z ∂ν| ∂μ ≤ K
  have step1 : ∫ z, |∫ x, g x z ∂ν| ∂μ ≤ ∫ z, ∫ x, ‖g x z‖ ∂ν ∂μ := by
    refine integral_mono hI.abs hJ (fun z => ?_)
    have := norm_integral_le_integral_norm (μ := ν) (fun x => g x z)
    simpa [Real.norm_eq_abs] using this
  have e2 : ∫ z, ∫ x, ‖g x z‖ ∂ν ∂μ = ∫ x, ∫ z, ‖g x z‖ ∂μ ∂ν :=
    integral_integral_swap (f := fun z x => ‖g x z‖) hswap
  have step3 : ∫ x, ∫ z, ‖g x z‖ ∂μ ∂ν ≤ ∫ _x : X, K ∂ν := by
    refine integral_mono_ae hn.integral_prod_left (integrable_const K) ?_
    filter_upwards [hae] with x hx
    obtain ⟨-, hx2⟩ : Integrable (g x) μ ∧ ∫ z, |g x z| ∂μ ≤ K := hx
    simpa [Real.norm_eq_abs] using hx2
  have e4 : ∫ _x : X, K ∂ν = ν.real univ * K := by
    rw [integral_const, smul_eq_mul]
  have step5 : ν.real univ * K ≤ K := mul_le_of_le_one_left hK hmass
  linarith

private theorem integrand_split (d : Row) (b : Spine.Mode) (h : ℝ) (r : Spine.Rte)
    (u : Spine.Slots r) (z : SKSharp.LongList) (y : Level) :
    Spine.integrand d b h r u .actual z y
      = Spine.integrand d b h r u .currentError z y + Spine.integrand d b h r u .clipError z y
        + Spine.integrand d b h r u .reduced z y := by
  simp only [Spine.integrand, Spine.payoff]
  ring

private theorem slice_split (d : Row) (b : Spine.Mode) (h : ℝ) (r : Spine.Rte)
    (u : Spine.Slots r) (z : SKSharp.LongList)
    (hI : ∀ j : Spine.Stage, Integrable (Spine.integrand d b h r u j z) (freeMeasure d.D)) :
    Spine.slice d b h r u .actual z
      = Spine.slice d b h r u .currentError z + Spine.slice d b h r u .clipError z
        + Spine.slice d b h r u .reduced z := by
  unfold Spine.slice
  split_ifs with ho
  · exact integrand_split d b h r u z z.2
  · simp only [integrand_split d b h r u z]
    rw [integral_add, integral_add]
    all_goals first | exact hI _ | exact (hI _).add (hI _)

private theorem piece_split (d : Row) (b : Spine.Mode) (h : ℝ) (r : Spine.Rte)
    (z : SKSharp.LongList)
    (hI : ∀ (u : Spine.Slots r) (j : Spine.Stage),
      Integrable (Spine.integrand d b h r u j z) (freeMeasure d.D))
    (hS : ∀ j : Spine.Stage, Integrable (fun u => Spine.slice d b h r u j z) (Spine.auxLaw d r)) :
    Spine.piece d b h r .actual z
      = Spine.piece d b h r .currentError z + Spine.piece d b h r .clipError z
        + Spine.piece d b h r .reduced z := by
  unfold Spine.piece
  have e : (fun u => Spine.slice d b h r u .actual z)
      = fun u => Spine.slice d b h r u .currentError z + Spine.slice d b h r u .clipError z
        + Spine.slice d b h r u .reduced z :=
    funext fun u => slice_split d b h r u z (hI u)
  rw [e, integral_add, integral_add]
  all_goals first | exact hS _ | exact (hS _).add (hS _)

private theorem total_split (d : Row) (b : Spine.Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (hR : Spine.Regular d) (z : SKSharp.LongList) :
    Spine.total d b h .actual z
      = Spine.total d b h .currentError z + Spine.total d b h .clipError z
        + Spine.total d b h .reduced z := by
  obtain ⟨hR1, -⟩ := hR
  unfold Spine.total
  apply sum_split3
  intro r hr
  exact piece_split d b h r z (fun u j => (hR1 b h hh r hr j).1 u z)
    (fun j => (hR1 b h hh r hr j).2.1 z)

private theorem red_split (d : Row) (b : Spine.Mode) (h : ℝ) (z : SKSharp.LongList)
    (hz : (Spine.panels.map fun r => if Spine.old r then Spine.piece d b h r .reduced z else 0).sum
      = 0) :
    Spine.total d b h .reduced z
      = (Spine.panels.map fun r => if Spine.old r then 0 else Spine.piece d b h r .reduced z).sum := by
  unfold Spine.total
  have e : ∀ r ∈ Spine.panels, Spine.piece d b h r .reduced z
      = (if Spine.old r then Spine.piece d b h r .reduced z else 0)
        + (if Spine.old r then 0 else Spine.piece d b h r .reduced z) := by
    intro r _
    by_cases ho : Spine.old r <;> simp [ho]
  rw [sum_split2 Spine.panels _ _ _ e, hz, zero_add]

private theorem fresh_paid (d : Row) (t : ℝ) (hD : Spine.Data d) (hR : Spine.Regular d)
    (hRed : Spine.ReducedPrice d t) (b : Spine.Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (r : Spine.Rte) (hr : r ∈ Spine.panels) (hno : ¬ Spine.old r) (s : Bool) :
    Paid (Spine.law d s) (Spine.piece d b h r .reduced)
      (6 * t^2 * Spine.amplitude d b / d.M) := by
  obtain ⟨hR1, -⟩ := hR
  have : IsFiniteMeasure (Spine.law d s) := (hD.bounds s).1
  have hmass : Spine.auxLaw d r univ ≤ 1 := by
    unfold Spine.auxLaw
    exact aux_univ_le d.D
  have : IsFiniteMeasure (Spine.auxLaw d r) := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hK : 0 ≤ 6 * t^2 * Spine.amplitude d b / d.M := by
    have hamp : 0 ≤ Spine.amplitude d b := by
      unfold Spine.amplitude
      split_ifs
      · linarith [hD.pos.1, hD.pos.2.1]
      · norm_num
    have hM : 0 < d.M := hD.pos.2.2.2.1
    exact div_nonneg (mul_nonneg (by positivity) hamp) hM.le
  have hint : Integrable (fun w : Spine.Slots r × SKSharp.LongList =>
      Spine.slice d b h r w.1 .reduced w.2) ((Spine.auxLaw d r).prod (Spine.law d s)) :=
    (hR1 b h hh r hr .reduced).2.2.2 s
  have hae : ∀ᵐ u ∂(Spine.auxLaw d r), Paid (Spine.law d s)
      (fun z => Spine.slice d b h r u .reduced z) (6 * t^2 * Spine.amplitude d b / d.M) :=
    hRed b h hh r hr hno s
  exact pl_integral (Spine.auxLaw d r) (Spine.law d s) (fun u z => Spine.slice d b h r u .reduced z)
    _ hK hmass hint hae

private theorem whole_paid (d : Row) (t : ℝ) (hD : Spine.Data d) (ht : Spine.Band d t)
    (hR : Spine.Regular d) (hL : Spine.LossPrice d t)
    (hid : ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ z, Spine.Good d z →
      (Spine.panels.map fun r => if Spine.old r then Spine.piece d b h r .reduced z else 0).sum = 0)
    (hE : Spine.ErrorPrice d t) (hRed : Spine.ReducedPrice d t)
    (b : Spine.Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (s : Bool) :
    Paid (Spine.law d s) (Spine.total d b h .actual) (t^10 * Spine.scale d b) := by
  obtain ⟨hlen, h16, -⟩ := ht
  have ht0 : 0 < t := by linarith
  obtain ⟨hP, hA⟩ := hL s b
  have hscale : 0 ≤ Spine.scale d b :=
    (mul_nonneg_iff_of_pos_left (pow_pos ht0 5)).1 (pl_bound_nonneg hP)
  have hgood : ∀ᵐ z ∂(Spine.law d s), Spine.Good d z := (hD.bounds s).2.2.2.2.2
  have hK8 : 0 ≤ t^8 * Spine.scale d b := mul_nonneg (by positivity) hscale
  have hK1 : 0 ≤ 6 * t^3 * Spine.scale d b := mul_nonneg (by positivity) hscale

  have A1 : Paid (Spine.law d s) (fun z => Spine.total d b h .currentError z)
      (t * (t^8 * Spine.scale d b)) :=
    pl_mono (pl_list (Spine.law d s) Spine.panels
      (fun r z => Spine.piece d b h r .currentError z) (fun _ => t^8 * Spine.scale d b)
      (fun r hr => hE b h hh r hr .currentError (Or.inl rfl) s))
      (list_bound _ _ _ _ hK8 hlen (fun _ _ => le_refl _))
  have A2 : Paid (Spine.law d s) (fun z => Spine.total d b h .clipError z)
      (t * (t^8 * Spine.scale d b)) :=
    pl_mono (pl_list (Spine.law d s) Spine.panels
      (fun r z => Spine.piece d b h r .clipError z) (fun _ => t^8 * Spine.scale d b)
      (fun r hr => hE b h hh r hr .clipError (Or.inr rfl) s))
      (list_bound _ _ _ _ hK8 hlen (fun _ _ => le_refl _))

  have A3 : Paid (Spine.law d s)
      (fun z => (Spine.panels.map fun r => if Spine.old r then 0
        else Spine.piece d b h r .reduced z).sum) (t * (6 * t^3 * Spine.scale d b)) := by
    refine pl_mono (pl_list (Spine.law d s) Spine.panels
      (fun r z => if Spine.old r then 0 else Spine.piece d b h r .reduced z)
      (fun r => if Spine.old r then 0 else 6 * t^3 * Spine.scale d b) ?_)
      (list_bound _ _ _ _ hK1 hlen ?_)
    · intro r hr
      by_cases ho : Spine.old r
      · simp only [ho, ↓reduceIte]
        exact pl_zero _
      · simp only [ho, ↓reduceIte]
        have hamp2 : Spine.amplitude d b / d.M ≤ t * Spine.scale d b := by
          unfold Spine.amplitude
          exact hA
        have hle : 6 * t^2 * Spine.amplitude d b / d.M ≤ 6 * t^3 * Spine.scale d b := by
          calc 6 * t^2 * Spine.amplitude d b / d.M
              = 6 * t^2 * (Spine.amplitude d b / d.M) := by ring
            _ ≤ 6 * t^2 * (t * Spine.scale d b) :=
                mul_le_mul_of_nonneg_left hamp2 (by positivity)
            _ = 6 * t^3 * Spine.scale d b := by ring
        exact pl_mono (fresh_paid d t hD hR hRed b h hh r hr ho s) hle
    · intro r _
      by_cases ho : Spine.old r
      · simp only [ho, ↓reduceIte]; exact hK1
      · simp only [ho, ↓reduceIte]; exact le_refl _

  have hlin : ∀ᵐ z ∂(Spine.law d s), Spine.total d b h .actual z
      = Spine.total d b h .currentError z + Spine.total d b h .clipError z
        + (Spine.panels.map fun r => if Spine.old r then 0
          else Spine.piece d b h r .reduced z).sum := by
    filter_upwards [hgood] with z hz
    rw [total_split d b h hh hR z, red_split d b h z (hid b h hh z hz)]
  have hsum := pl_add (pl_add A1 A2) A3
  have hfin := pl_congr (hlin.mono fun z hz => hz.symm) hsum
  refine pl_mono hfin ?_
  have h9 : 0 ≤ t^9 := by positivity
  have h5 : 1 ≤ t^5 := one_le_pow₀ (by linarith)
  have h4 : t^4 ≤ t^9 := by
    have e : t^9 = t^4 * t^5 := by ring
    rw [e]
    nlinarith [pow_nonneg ht0.le 4]
  have hin : 0 ≤ t^10 - 2*t^9 - 6*t^4 := by
    have e : t^10 = t * t^9 := by ring
    nlinarith [mul_nonneg h9 (show (0:ℝ) ≤ t - 8 by linarith)]
  have key : 0 ≤ Spine.scale d b * (t^10 - 2*t^9 - 6*t^4) := mul_nonneg hscale hin
  have e : t^10 * Spine.scale d b - (t * (t^8 * Spine.scale d b) + t * (t^8 * Spine.scale d b)
      + t * (6 * t^3 * Spine.scale d b))
      = Spine.scale d b * (t^10 - 2*t^9 - 6*t^4) := by ring
  linarith

public theorem SpineAdd : SKSharp.Long.Spine.AddStatement := by
  intro d t hD ht hR hL hid hE hRed
  exact fun b h hh s => whole_paid d t hD ht hR hL hid hE hRed b h hh s

end SKSharp.Long.Proofs
