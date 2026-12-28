module
public import Iteration
public import Separation
public import Depth

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical
namespace SKSharp.LowerFork
noncomputable section

variable {β L r η : ℝ} {J : Core β} {D : Trial} {m : ℕ} {t : Fin m → ℝ}

def spacing (D : Trial) (r : ℝ) (j : ℕ) (x : ℝ) :=
  clock D D.profile (x+2*shift r j) - clock D D.profile (x+shift r j)

def difference (D : Trial) (r : ℝ) (Y : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  spacing D r j x * Y j x + blend D * width r j * Y (j+1) x

def initial (D : Trial) (r a : ℝ) (Y : ℕ → ℝ → ℝ) (x : ℝ) :=
  clockError D x - a - blend D * r * Y 0 x

structure Estimates (D : Trial) (t : Fin m → ℝ) (L r : ℝ) (S : Finset (Fin m))
    (a : Fin m → ℝ) (Y : ℕ → ℝ → ℝ) (C n : ℕ) : Prop where
  size : 1 ≤ C
  moments : ∀ j ≤ n, ∀ i ∈ S, IntegrableOn (Y j) (Ioc (t i) (t i+L))
  mean_int : ∀ i ∈ S, IntegrableOn (initial D r (a i) Y) (Ioc (t i) (t i+L))
  mean : (∑ i ∈ S, cellAbs (t i) L (initial D r (a i) Y)) ≤ 2^C*r^3
  row_int : ∀ j < n, ∀ i ∈ S, IntegrableOn (difference D r Y j) (Ioc (t i) (t i+L))
  row : ∀ j < n, (∑ i ∈ S, cellAbs (t i) L (difference D r Y j)) ≤
    r*(2^(C*(j+1)^2)*(r^2+slopeCost D t L S))
  last : (∑ i ∈ S, cellAbs (t i) L (Y n)) ≤ 2^(C*(n+1)^2)

private theorem splitCell {l a b : ℝ} {f g h : ℝ → ℝ} (hL : 0 < L)
    (hg : IntegrableOn g (Ioc l (l+L))) (hh : IntegrableOn h (Ioc l (l+L)))
    (he : ∀ x ∈ Icc l (l+L), |f x| ≤ a*|g x|+b*|h x|) :
    cellAbs l L f ≤ a*cellAbs l L g + b*cellAbs l L h := by
  have hle : l ≤ l+L := le_add_of_nonneg_right hL.le
  simp only [cellAbs,intervalIntegral.integral_of_le hle]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (hg.abs.const_mul a) (hh.abs.const_mul b)]
  refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    ((hg.abs.const_mul a).add (hh.abs.const_mul b)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact he x (Ioc_subset_Icc_self hx)

private theorem divideRow {u v w x c : ℝ} (hr : 0 < r) (hw : r ≤ w)
    (hb : |x/w| ≤ c) :
    |u| ≤ r⁻¹*|w*u+x*v|+c*|v| := by
  have hw' := hr.trans_le hw
  calc
    |u| = |w⁻¹*(w*u+x*v)-(x/w)*v| := by congr 1; field_simp; ring
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_inv,abs_of_pos hw']
      exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hr hw) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

private theorem shift_mono {i j : ℕ} (hr : 0 < r) (h : i ≤ j) : shift r i ≤ shift r j := by
  unfold shift
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2))) (by positivity)

theorem sumSecants (d : Tiling J t L) (hρ : 0 < D.ρ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hη : Real.sqrt (3*r) ≤ η)
    {C n : ℕ} (hshift : 2*shift r n ≤ η) {a : Fin m → ℝ} {Y : ℕ → ℝ → ℝ}
    (h : Estimates D t L r (retainedSet D J t L r η) a Y C n) :
    let S := retainedSet D J t L r η
    (∑ i ∈ S, cellAbs (t i) L (Y 0)) ≤
      2^((5*C+1)^3)*(2*(r^2+slopeCost D t L S)+1/2^(n^3)) := by
  let S := retainedSet D J t L r η
  have hw : 0 ≤ slopeCost D t L S :=
    Finset.sum_nonneg fun _ _ => cellAbs_nonneg d.length.le _
  refine finiteIteration C n _ (add_nonneg (sq_nonneg r) hw)
    (fun j => ∑ i ∈ S, cellAbs (t i) L (Y j)) ?_ h.last
  intro j hj
  let c : ℝ := 2^C/2^(16*(j+1)^2)
  have hc : 2/2^(16*(j+1)^2) ≤ c :=
    div_le_div_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.size) (by positivity)
  have hdist := (mul_le_mul_of_nonneg_left (shift_mono hr hj.le) (by norm_num : (0:ℝ) ≤ 2)).trans hshift
  have hcell (i : Fin m) (hi : i ∈ S) :
      cellAbs (t i) L (Y j) ≤ r⁻¹*cellAbs (t i) L (difference D r Y j) +
        c*cellAbs (t i) L (Y (j+1)) := by
    refine splitCell d.length (h.row_int j hj i hi) (h.moments (j+1) hj i hi) ?_
    intro x hx
    have hs := retained_separation d hρ hr hr₁ hη hi hx j hdist
    have hdel : r ≤ spacing D r j x := by
      have hlow : 1024*r ≤ shift r j :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      exact le_trans (by linarith only [hr,hlow] : r ≤ shift r j/2) hs.1
    exact divideRow hr hdel (hs.2.1.trans hc)
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  refine hsum.trans (add_le_add ?_ le_rfl)
  rw [inv_mul_le_iff₀ hr]
  exact h.row j hj

theorem cavityCost_of_secants (d : Tiling J t L) (hρ : 0 < D.ρ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hη : Real.sqrt (3*r) ≤ η)
    {C n : ℕ} (hshift : 2*shift r n ≤ η) (htail : 1/(2:ℝ)^(n^3) ≤ r^10)
    {a : Fin m → ℝ} {Y : ℕ → ℝ → ℝ}
    (h : Estimates D t L r (retainedSet D J t L r η) a Y C n) :
    let S := retainedSet D J t L r η
    cavityCost D t L S a ≤ (2^C+3*2^((5*C+1)^3))*(r^3+r*slopeCost D t L S) := by
  let S := retainedSet D J t L r η
  have hw : 0 ≤ slopeCost D t L S :=
    Finset.sum_nonneg fun _ _ => cellAbs_nonneg d.length.le _
  have hcell (i : Fin m) (hi : i ∈ S) :
      cellAbs (t i) L (fun x => clockError D x-a i) ≤
        1*cellAbs (t i) L (initial D r (a i) Y) + r*cellAbs (t i) L (Y 0) := by
    refine splitCell d.length (h.mean_int i hi) (h.moments 0 (Nat.zero_le _) i hi) ?_
    intro x _
    rw [one_mul]
    refine le_trans (b := |initial D r (a i) Y x + blend D * r * Y 0 x|) ?_ ?_
    · simp only [initial, sub_add_cancel, le_refl]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg (blendRange D hρ).1,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr.le
      (blendRange D hρ).2.le) (abs_nonneg _)
  have hs := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib,← Finset.mul_sum,one_mul,← Finset.mul_sum] at hs
  have hv := sumSecants d hρ hr hr₁ hη hshift h
  have ht := htail.trans (pow_le_pow_of_le_one hr.le hr₁ (by decide : 2 ≤ 10))
  let K : ℝ := 2^((5*C+1)^3)
  have hK : 0 ≤ K := by unfold K; positivity
  have hraw : (∑ i ∈ S, cellAbs (t i) L (Y 0)) ≤ 3*K*(r^2+slopeCost D t L S) := by
    refine hv.trans ?_
    change K * _ ≤ _
    rw [mul_comm (3:ℝ) K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht,hw]) hK
  refine hs.trans ((add_le_add h.mean (mul_le_mul_of_nonneg_left hraw hr.le)).trans ?_)
  change 2^C*r^3+r*(3*K*(r^2+slopeCost D t L S)) ≤ (2^C+3*K)*(r^3+r*slopeCost D t L S)
  linarith only [show 0 ≤ 2^C*r*slopeCost D t L S by positivity]

theorem cavity_of_comparisons (hβ : 1 < β)
    (h : ∀ (J : Core β) (A : ℝ), 0 < A →
      ∃ (η : ℝ) (C : ℕ), 0 < η ∧ 4096*η < J.c-J.a ∧
        ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
        let r := radius n
        let L := r*b^4
        let R := r/b^3
        let m := countTiles J L
        let f := tileLeft J L
        ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
          ∀ v : Fin m → Bool, Formula D.profile (J.spreadCDF D.s R) f L (1/b^11) v →
          defect D ≤ A*R^2 →
          ∀ j : ℕ, 1/(2:ℝ)^(j^3) ≤ r^10 → (∀ i < j, r^10 < 1/(2:ℝ)^(i^3)) →
            2*shift r j ≤ η →
            ∃ a Y, Estimates D f L r (retainedSet D J f L r η) a Y C j) :
    LowerCavity β := by
  intro J A hA
  obtain ⟨η,C,hη,hs,hc⟩ := h J A hA
  have hlim : Tendsto (fun n => Real.sqrt (3*radius n)) atTop (nhds 0) := by
    simpa using (smallRadius.const_mul 3).sqrt
  refine ⟨2^C+3*2^((5*C+1)^3),by positivity,?_⟩
  filter_upwards [hc,lowerCells hβ J hA hη hs] with b hc hgood
  filter_upwards [hc,hgood,lowerDepth hη,hlim.eventually_lt_const hη,
    eventually_gt_atTop (0:ℕ)] with n hc hgood hdep hlim hn
  dsimp only at hc hgood ⊢
  intro D hN hB hρ hs v hf hd _
  obtain ⟨hm,hsub,d,_⟩ := hgood D hN hB hρ hs v hf hd
  obtain ⟨j,hj,hmin,hj'⟩ := hdep
  have hshift : 2*shift (radius n) j ≤ η := by
    unfold shift
    linarith only [hj']
  obtain ⟨a,Y,hy⟩ := hc D hN hB hρ hs v hf hd j hj hmin hshift
  have hr := radius_pos hn
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  exact ⟨_,hsub,by omega,a,cavityCost_of_secants d hρ' hr (radius_le hn)
    hlim.le hshift hj hy⟩

end
end SKSharp.LowerFork
