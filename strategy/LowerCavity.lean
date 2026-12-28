module
public import CellRegularity

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped Classical
namespace SKSharp
noncomputable section

open Scalar

def eligible (D : Trial) {m : ℕ} (t : Fin m → ℝ) (L r : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => L*windowCost D (t i) L < r^3/8)

def cavityCost (D : Trial) {m : ℕ} (t : Fin m → ℝ) (L : ℝ)
    (S : Finset (Fin m)) (a : Fin m → ℝ) :=
  ∑ i ∈ S, cellAbs (t i) L (fun x => clockError D x-a i)

def slopeCost (D : Trial) {m : ℕ} (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m)) :=
  ∑ i ∈ S, cellAbs (t i) L (scalarSlope D ∘ clock D D.profile)

def LowerCavity (β : ℝ) : Prop :=
  ∀ (J : Core β) (A : ℝ), 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      let m := countTiles J L
      let t := tileLeft J L
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        ∀ v : Fin m → Bool, Formula D.profile (J.spreadCDF D.s R) t L (1/b^11) v →
        defect D ≤ A*R^2 → 7*m < 8*(eligible D t L r).card →
        ∃ S ⊆ eligible D t L r, 7*m < 8*S.card ∧ ∃ a : Fin m → ℝ,
          cavityCost D t L S a ≤ C*(r^3 + r*slopeCost D t L S)

variable {β K C H r L δ B M R : ℝ} {J : Core β} {D : Trial} {m : ℕ} {t : Fin m → ℝ}

theorem cells_of_cavity (hβ : 1 < β) (d : Design D J t B M L δ R)
    (v : Fin m → Bool) (hf : Formula D.profile (J.spreadCDF D.s R) t L δ v)
    (hn : 2 ≤ D.N) (hρ : D.ρ = r^2) (hr : 0 < r)
    (hk : 2 ≤ K) (hL : 24*K^2*r ≤ L)
    (hh : 0 < H) (hK : 300000*(1+H) ≤ K)
    (ha : ∀ i : Fin m, (∀ u ∈ halo (t i) L, ∃ y ∈ Icc (t i-L) (t i+2*L),
        clock D D.profile y = u ∧ |y-u| ≤ r) →
      ∃ a b : ℝ, ∀ u ∈ halo (t i) L,
        |curvature (scalarSpeed D) (imageProfile D) u - (a+b*(u-t i))| ≤ H*r)
    {S : Finset (Fin m)} (hsub : S ⊆ eligible D t L r) (hS : 7*m < 8*S.card)
    (a : Fin m → ℝ) (hC : C ≤ K)
    (hcav : cavityCost D t L S a ≤ C*(r^3+r*slopeCost D t L S)) :
    3*m < 4*(Finset.univ.filter (fun i => oscillates D (t i) L
      ((8*(8*K+108*K^3)/((J.c-J.a)/6))*r^3))).card := by
  have h0 : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hL0 := d.tiling.length
  have hk' : 0 < K := by linarith
  have hwidth : 4*r ≤ L := (mul_le_mul_of_nonneg_right
    (show 4 ≤ 24*K^2 by nlinarith) hr.le).trans hL
  obtain ⟨hint,hno⟩ := d.law v hf
  have hcdf := clockContinuousCDF D D.profile ⟨h0,hint⟩ hno
  have reg (i : Fin m) (hi : i ∈ S) :=
    let ih := (d.tiling.inside i).trans J.inside
    let he := (Finset.mem_filter.mp (hsub hi)).2
    let hv := retained_control D hwidth hr h0 (ih.trans Ioo_subset_Icc_self) he
    cellRegularity hβ d.beta hn hρ hr hk hh hK hL
      ((halo_inside _ hL0).trans ih) hcdf hv.1 (ha i hv.2) (a i)
  have hcover : (S.card:ℝ)*L ≤ 1 := by
    have h : S.card ≤ m := by simpa using Finset.card_le_univ S
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (S.card:ℝ) ≤ m)
      hL0.le).trans d.tiling.total
  have hw : 0 ≤ slopeCost D t L S := Finset.sum_nonneg fun _ _ => cellAbs_nonneg hL0.le _
  have hcost : cavityCost D t L S a ≤ K*r^3+K*r*slopeCost D t L S :=
    hcav.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring))
  have hZ := closeWholeCells S t a (f := scalarError D) (d := scalarSlope D)
    (E := clockError D) (by linarith : 1 ≤ K) hr hL hcover (clockCont D D.profile)
    (fun i hi => (reg i hi).1) (fun i hi => (reg i hi).2.1) (fun i hi => (reg i hi).2.2) hcost
  have hJ := div_pos (sub_pos.mpr J.width) (by norm_num : (0:ℝ)<6)
  let T := 8*(8*K+108*K^3)/((J.c-J.a)/6)*r^3
  have hT : 0 < T := by unfold T; positivity
  refine cellAbsMajority (f := scalarError D) S t a _ hL0 hT hS ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right d.tiling.cover hT.le)
    unfold T
    field_simp [(sub_pos.mpr J.width).ne']
    exact le_rfl
  intro i _ hi
  refine ⟨a i,?_⟩
  rw [cellAbs,cellChange hL0] at hi
  exact (mul_le_mul_iff_right₀ hL0).mp hi

theorem oscillation_of_cavity (hβ : 1 < β) (h : LowerCavity β) : LowerOscillation β := by
  intro J A hA
  obtain ⟨C,hC,hc⟩ := h J A hA
  obtain ⟨M,hm⟩ := shapeBound
  obtain ⟨B,_,hb⟩ := prepare hβ J hm hA
  obtain ⟨H,hH,ha⟩ := uniformAffine hβ J hm.pos
  let K := 2+C+300000*(1+H)
  have hk : 2 ≤ K := by unfold K; linarith
  have hk' : 0 < K := by linarith
  have hJ := sub_pos.mpr J.width
  refine ⟨8*(8*K+108*K^3)/((J.c-J.a)/6),by positivity,?_⟩
  filter_upwards [hc,hb,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (show 4 ≠ 0 by decide)).eventually_ge_atTop
      (24*K^2)] with b h₁ h₂ hb1 hb2
  filter_upwards [h₁,h₂,eventually_ge_atTop 2] with n h₃ h₄ hn
  dsimp only at h₃ h₄ ⊢
  intro D hN hD hρ hs v hf hd
  have hr := radius_pos (show 0 < n by omega)
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  obtain ⟨d,hsmall,hheight,hq,_⟩ := h₄ D hN hD hρ hs
  have hcost := retained_card d v hf hρ' hd hA hr hsmall
  obtain ⟨S,hsub,hS,a,hcav⟩ := h₃ D hN hD hρ hs v hf hd hcost
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hh : 24*K^2*radius n ≤ radius n*b^4 := by
    rw [mul_comm (24*K^2)]
    exact mul_le_mul_of_nonneg_left hb2 hr.le
  have hb' : 0 < b := by linarith
  exact cells_of_cavity hβ d v hf hN' hρ hr hk hh hH (by unfold K; linarith)
    (ha d v hf hN' hρ' (by positivity) hr hheight hq) hsub hS a
    (by unfold K; linarith) hcav

end
end SKSharp
