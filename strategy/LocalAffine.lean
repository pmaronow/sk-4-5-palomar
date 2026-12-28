module
public import Oscillation

@[expose] public section

open MeasureTheory Set SKUpper HexagonPaper
namespace SKSharp.Scalar
noncomputable section

variable {β B M L δ R r l : ℝ} {D : Trial} {J : Core β} {n : ℕ} {t : Fin n → ℝ}

def halo (l L : ℝ) := Icc (l-L/2) (l+L+L/2)

theorem halo_inside (l : ℝ) (hL : 0 < L) :
    halo l L ⊆ Icc (l-L) (l+2*L) :=
  Icc_subset_Icc (by linarith) (by linarith)

theorem halo_central (l : ℝ) (hL : 0 < L) :
    Icc l (l+L) ⊆ halo l L :=
  Icc_subset_Icc (by linarith) (by linarith)

theorem imageAffine (d : Design D J t B M L δ R) (v : Fin n → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) t L δ v)
    (hρ : 0 < D.ρ) (hδ : 0 < δ) (hr : 0 < r)
    (hsmall : δ*L ≤ r) (hquad : L^2 ≤ r) (i : Fin n)
    (hinv : ∀ u ∈ halo (t i) L, ∃ y ∈ Icc (t i-L) (t i+2*L),
      clock D D.profile y = u ∧ |y-u| ≤ r) :
    ∃ a b : ℝ, ∀ u ∈ halo (t i) L,
      |Paper.parisiCDF (imageProfile D) u - (a+b*(u-t i))| ≤ (10*J.H+M)*r := by
  have hL := d.tiling.length
  have hJ := J.bound
  have hM := d.shape.pos
  let x := t i-L
  let b := density β J.q x
  have hx : x ∈ Icc (t i-L) (t i+2*L) := left_mem_Icc.mpr (by linarith)
  have hdom : VarianceMapDomain (atProfile D D.profile) := ⟨hρ,(d.law v hf).1⟩
  refine ⟨equilibrium β x+b*L,b,fun u hu => ?_⟩
  obtain ⟨y,hy,he,hd⟩ := hinv u hu
  have hy' := d.tiling.inside i hy
  have hu' := d.tiling.inside i (halo_inside _ hL hu)
  have hc : Paper.parisiCDF (imageProfile D) u = equilibrium β y +
      signVal (v i)*δ*L*cutShape ((y-t i)/L) := by
    rw [← he]
    refine (clockCDF D D.profile hdom y).trans ?_
    rw [hf _ (Ioo_subset_Icc_self (J.inside hy')),d.smoothEq _ hy', d.tiling.one v i hy]
    rfl
  have hp : |signVal (v i)*δ*L*cutShape ((y-t i)/L)| ≤ M*r := by
    rw [abs_mul,abs_mul,abs_mul,absSign,one_mul,abs_of_pos hδ,abs_of_pos hL,mul_comm M]
    exact mul_le_mul hsmall (d.shape.size _ ⟨le_max_left _ _,max_le zero_le_one
      (min_le_left _ _)⟩) (abs_nonneg _) hr.le
  have ht : |equilibrium β u - (equilibrium β x + b*(u-x))| ≤ J.H*(9*r) := by
    have h₁ : x ≤ u := (halo_inside _ hL hu).1
    have h₂ : u-x ≤ 3*L := by unfold x; linarith [(halo_inside _ hL hu).2]
    refine (J.taylor _ (d.tiling.inside i hx) _ hu' h₁).trans
      (mul_le_mul_of_nonneg_left ?_ hJ.le)
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h₁) h₂ 2,hquad]
  have hl := (J.lip _ hu' _ hy').trans (mul_le_mul_of_nonneg_left hd hJ.le)
  have ha : equilibrium β x+b*L+b*(u-t i) = equilibrium β x+b*(u-x) := by
    unfold x
    ring
  rw [hc,ha]
  rw [abs_le] at hl hp ht ⊢
  constructor <;> linarith only [hl,hp,ht]

theorem imageWidth (d : Design D J t B M L δ R) (v : Fin n → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) t L δ v)
    (hρ : 0 < D.ρ) (i : Fin n)
    (hinv : ∀ u ∈ halo (t i) L, ∃ y ∈ Icc (t i-L) (t i+2*L),
      clock D D.profile y = u ∧ |y-u| ≤ r) :
    Paper.parisiCDF (imageProfile D) (t i-L/2+2*L) -
      Paper.parisiCDF (imageProfile D) (t i-L/2) ≤ (2*J.H)*(2*L) := by
  have hL := d.tiling.length
  have hJ := J.bound
  have hdom : VarianceMapDomain (atProfile D D.profile) := ⟨hρ,(d.law v hf).1⟩
  obtain ⟨y,hy,ey,_⟩ := hinv (t i-L/2) ⟨le_rfl,by linarith⟩
  obtain ⟨z,hz,ez,_⟩ := hinv (t i-L/2+2*L) ⟨by linarith,by linarith⟩
  have hz' := d.tiling.inside i hz
  have hy' := d.tiling.inside i hy
  have hle : y ≤ z := (clockMono D D.profile hρ).le_iff_le.mp (by rw [ey,ez]; linarith)
  have hh := (d.increments v hf y (Ioo_subset_Icc_self (J.inside hy')) z
    (Ioo_subset_Icc_self (J.inside hz')) hle).2
  rw [d.smoothEq _ hz',d.smoothEq _ hy'] at hh
  have hl := (le_abs_self _).trans (J.lip _ hy' _ hz')
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hl
  have e₁ : Paper.parisiCDF (imageProfile D) (t i-L/2) = Paper.parisiCDF D.profile.val y :=
    ey ▸ clockCDF D D.profile hdom y
  have e₂ : Paper.parisiCDF (imageProfile D) (t i-L/2+2*L) = Paper.parisiCDF D.profile.val z :=
    ez ▸ clockCDF D D.profile hdom z
  rw [e₁,e₂]
  linarith only [hh,hl,mul_le_mul_of_nonneg_left
    (show z-y ≤ 3*L by linarith [hy.1,hz.2]) hJ.le,mul_pos hJ hL]

theorem cellChange (hL : 0 < L) (f : ℝ → ℝ) :
    (∫ x in l..l+L, |f x|) = L * (∫ x in (0:ℝ)..1, |f (l+L*x)|) := by
  have h := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
    (fun x => |f x|) hL.ne' l
  simp only [mul_zero,mul_one,add_zero,smul_eq_mul] at h
  rw [h,mul_inv_cancel_left₀ hL.ne']

theorem uniformAffine (hβ : 1 < β) (J : Core β) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Trial} {n : ℕ} {t : Fin n → ℝ} {B L δ R r : ℝ},
      Design D J t B M L δ R → ∀ v : Fin n → Bool,
      Formula D.profile (J.spreadCDF D.s R) t L δ v →
      2 ≤ D.N → 0 < D.ρ → 0 < δ → 0 < r → δ*L ≤ r → L^2 ≤ r →
      ∀ i : Fin n, (∀ u ∈ halo (t i) L, ∃ y ∈ Icc (t i-L) (t i+2*L),
        clock D D.profile y = u ∧ |y-u| ≤ r) →
      ∃ a b : ℝ, ∀ u ∈ halo (t i) L,
        |curvature (scalarSpeed D) (imageProfile D) u - (a+b*(u-t i))| ≤ K*r := by
  have hJ := J.bound
  obtain ⟨K,hK,hk⟩ := affine hβ (show 0 ≤ 2*J.H by positivity)
  obtain ⟨H,hH,hh⟩ := weightBound (zero_lt_one.trans hβ)
  refine ⟨1+4*K+H*(10*J.H+M),by positivity,?_⟩
  intro D n t B L δ R r d v hf hn hρ hδ hr hs hq i hinv
  have hL := d.tiling.length
  have hd := speedBounds D hn
  rw [d.beta] at hd
  let l := t i
  let μ := imageProfile D
  let s := scalarSpeed D
  let x := l-L/2
  have he : Icc x (x+2*L) = halo (t i) L := by
    unfold halo x l
    rw [show t i-L/2+2*L=t i+L+L/2 by ring]
  have hi : Icc x (x+2*L) ⊆ Icc (0:ℝ) 1 := by
    rw [he]
    exact (halo_inside _ hL).trans ((d.tiling.inside i).trans
      (J.inside.trans Ioo_subset_Icc_self))
  obtain ⟨a,b,h⟩ := hk s hd μ x (2*L) (by positivity) hi (imageWidth d v hf hρ i hinv)
  obtain ⟨c,e,hh'⟩ := imageAffine d v hf hρ hδ hr hs hq i hinv
  let w := weight s μ x
  have hw : |w| ≤ H := hh s hd μ x (hi (left_mem_Icc.mpr (by linarith)))
  refine ⟨a+b*(l-x)-w*c,b-w*e,fun u hu => ?_⟩
  have h₁ := h u (he.symm ▸ hu)
  have h₂ : |w*(Paper.parisiCDF μ u-(c+e*(u-l)))| ≤ H*((10*J.H+M)*r) := by
    rw [abs_mul]
    exact mul_le_mul hw (hh' u hu) (abs_nonneg _) hH
  change |curvature s μ u - (a+b*(u-x)-w*Paper.parisiCDF μ u)| ≤ _ at h₁
  change |curvature s μ u - (a+b*(l-x)-w*c+(b-w*e)*(u-l))| ≤ _
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hq hK,hr]

end
end SKSharp.Scalar
