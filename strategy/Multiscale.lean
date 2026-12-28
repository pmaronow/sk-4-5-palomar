module
public import LocalEnergy
public import Interior
public import Failure
public import LowerCavity

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup FourPapersCommon
open scoped Classical
namespace SKSharp
noncomputable section
open Packing

variable {β B M L δ R r A η : ℝ} {J : Core β} {D : Trial} {m : ℕ} {t : Fin m → ℝ}

def energyAt (D : Trial) (J : Core β) (l L r : ℝ) :=
  ∫ y in Ioc J.a J.c, weight (l-L) (3*L) r y * splitError D y

def buffered (J : Core β) (η l L : ℝ) :=
  Icc l (l+L) ⊆ Icc (J.a+2*η) (J.c-2*η)

def retainedSet (D : Trial) (J : Core β) (t : Fin m → ℝ) (L r η : ℝ) :=
  Finset.univ.filter fun i => buffered J η (t i) L ∧ energyAt D J (t i) L r < r^3/8

private theorem energyInt (hρ : 0 < D.ρ) (hr : 0 < r) (l L a c : ℝ) :
    IntegrableOn (fun y => weight l L r y * splitError D y) (Ioc a c) := by
  have hc := weight_continuous l L r hr
  have h : IntegrableOn (splitError D) (Ioc a c) := splitError_int hρ
  refine h.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos hr l L y).le (splitError_nonneg D y))]
  apply mul_le_of_le_one_left (splitError_nonneg _ _)
  have h₁ : 1 ≤ 1 + distance l L y / r :=
    le_add_of_nonneg_right (div_nonneg (distance_nonneg _ _ _) hr.le)
  have h₂ := Real.one_le_sqrt.mpr h₁
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le h₁ h₂)

theorem retained_eligible (d : Tiling J t L) (hρ : 0 < D.ρ) (hr : 0 < r) :
    retainedSet D J t L r η ⊆ eligible D t L r := by
  intro i hi
  have he := (Finset.mem_filter.mp hi).2.2
  let l := t i
  let w := weight (l-L) (3*L) r
  have hL := d.length
  have hs : Ioc (l-L) (l+2*L) ⊆ Ioc J.a J.c :=
    Ioc_subset_Ioc (d.inside i (left_mem_Icc.mpr (by linarith))).1
      (d.inside i (right_mem_Icc.mpr (by linarith))).2
  have h₁ : (∫ y in Ioc (l-L) (l+2*L), w y * splitError D y) ≤ energyAt D J l L r :=
    setIntegral_mono_set (energyInt hρ hr _ _ _ _) (.of_forall fun y =>
      mul_nonneg (weight_pos hr _ _ y).le (splitError_nonneg D y)) (.of_forall hs)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_eq_of_lt ?_ (h₁.trans_lt he)⟩
  unfold windowCost
  rw [← windowIntegral _ hL (splitError_meas hρ)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have h0 : distance (l-L) (3*L) y = 0 :=
    max_eq_left (max_le (by linarith [hy.1]) (by linarith [hy.2]))
  simp only [w,weight,h0,zero_div,add_zero,Real.sqrt_one,mul_one,div_one,one_mul,splitError]

theorem retained_multiscale (d : Tiling J t L) (hρ : 0 < D.ρ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hη : Real.sqrt (3*r) ≤ η) {i : Fin m} (hi : i ∈ retainedSet D J t L r η)
    {z : ℝ} (hz : z ∈ Icc (J.a+η) (J.c-η)) :
    |realMean D D.profile z-z| ≤ 2*r*Real.sqrt (1+distance (t i) L z/r) := by
  have hL := d.length
  have he := (Finset.mem_filter.mp hi).2.2
  have hη₀ := (Real.sqrt_nonneg _).trans hη
  have hz' : z ∈ Icc J.a J.c := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  let l := t i-L
  have hl : l ∈ Icc J.a J.c := d.inside i (left_mem_Icc.mpr (by linarith))
  have hdist : distance l (3*L) z ≤ distance (t i) L z := by
    unfold distance l
    exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))
  have hroot := Real.sqrt_le_sqrt (add_le_add (le_refl (1:ℝ)) (div_le_div_of_nonneg_right hdist hr.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hroot (by positivity))
  by_contra! hb
  have hg : Continuous (realMean D D.profile) :=
    continuous_vectorMeanOverlapReal D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have h := failure_energy _ (realMeanMono D D.profile hρ) hg.continuousOn hr hr₁
    (show 0 < 3*L by positivity) (Ioo_subset_Icc_self (J.inside hl))
    (Ioo_subset_Icc_self (J.inside hz')) hz hη hb
  have hs : (∫ y in Ioc J.a J.c, weight l (3*L) r y * (realMean D D.profile y-y)^2) ≤
      energyAt D J (t i) L r := by
    have hc := ((weight_continuous l (3*L) r hr).mul ((hg.sub continuous_id).pow 2))
    apply integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (energyInt hρ hr _ _ _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_le_mul_of_nonneg_left
      (splitError_lower hρ (Ioo_subset_Icc_self (J.inside (Ioc_subset_Icc_self hy))))
      (weight_pos hr _ _ _).le
  linarith only [h.trans (hs.trans he.le),pow_pos hr 3]

theorem retainedSet_card (hρ : 0 < D.ρ) (hr : 0 < r) (hL : r ≤ L) (hη : 0 < η)
    (hsmall : 4096*η < J.c-J.a)
    (d : Design D J (tileLeft J L) B M L δ R) (v : Fin (countTiles J L) → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L δ v)
    (hd : defect D ≤ A*R^2)
    (hbudget : 32*8*13*L*A*R^2 < (J.c-J.a)/6*(J.k/2)*r^3) :
    15*countTiles J L < 16*(retainedSet D J (tileLeft J L) L r η).card := by
  let n := countTiles J L
  let f := tileLeft J L
  let E := fun i => energyAt D J (f i) L r
  let bad := Finset.univ.filter fun i => ¬ E i < r^3/8
  let edge := Finset.univ.filter fun i => ¬ buffered J η (f i) L
  let S := retainedSet D J f L r η
  have hE : J.k/2 * (∑ i, E i) ≤ 13*(A*R^2) :=
    (weightedErrors hρ d v hf (fun i => weight (f i-L) (3*L) r)
      (fun i => weight_continuous _ _ _ hr) (fun i y => (weight_pos hr _ _ _).le)
      (by norm_num : (0:ℝ) ≤ 13) (sum_padded_weight_le J hr hL)).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hb : (bad.card:ℝ)*(r^3/8) ≤ ∑ i, E i := by
    calc
      (bad.card:ℝ)*(r^3/8) = ∑ _i ∈ bad, r^3/8 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, E i :=
        Finset.sum_le_sum fun _ h => le_of_not_gt (Finset.mem_filter.mp h).2
      _ ≤ ∑ i, E i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => integral_nonneg fun y =>
          mul_nonneg (weight_pos hr _ _ y).le (splitError_nonneg D y))
  have hh := J.positive
  have hlen := d.tiling.length
  have hcut : 32*bad.card < n := by
    have h₁ := (mul_le_mul_of_nonneg_left hb (half_pos hh).le).trans hE
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 32*8*L by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d.tiling.cover
      (half_pos hh).le) (show 0 ≤ r^3 by positivity)
    have hlt : 32*(bad.card:ℝ)*(L*(J.k/2)*r^3) < (n:ℝ)*(L*(J.k/2)*r^3) := by
      unfold n
      linarith only [h₂,hbudget,h₃]
    exact_mod_cast lt_of_mul_lt_mul_right hlt (by positivity : 0 ≤ L*(J.k/2)*r^3)
  have he : 32*edge.card < n := interior_card d.tiling hη hsmall
  have hs : (Finset.univ : Finset (Fin n)) ⊆ S ∪ (bad ∪ edge) := by
    intro i _
    simp only [S, retainedSet, bad, edge, E, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le bad edge) _))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  change 15*n < 16*S.card
  omega

open Filter

theorem lowerCells (hβ : 1 < β) (J : Core β) (hA : 0 < A) (hη : 0 < η)
    (hsmall : 4096*η < J.c-J.a) :
    ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      let m := countTiles J L
      let f := tileLeft J L
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        ∀ v : Fin m → Bool, Formula D.profile (J.spreadCDF D.s R) f L (1/b^11) v →
        defect D ≤ A*R^2 →
        let S := retainedSet D J f L r η
        15*m < 16*S.card ∧ S ⊆ eligible D f L r ∧ Tiling J f L ∧
          ∀ i ∈ S, ∀ z ∈ Icc (J.a+η) (J.c-η),
            |realMean D D.profile z-z| ≤ 2*r*Real.sqrt (1+distance (f i) L z/r) := by
  obtain ⟨M,hm⟩ := shapeBound
  obtain ⟨B,_,hp⟩ := prepare hβ J hm hA
  have hj := sub_pos.mpr J.width
  have hk := J.positive
  have hdec : Tendsto (fun b : ℝ => 32*8*13*A/b^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hlim : Tendsto (fun n => Real.sqrt (3*radius n)) atTop (nhds 0) := by
    simpa using (smallRadius.const_mul 3).sqrt
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),
    hdec.eventually_lt_const (by positivity : 0 < (J.c-J.a)/6*(J.k/2))] with b hp hb hcut
  have hb' := zero_lt_one.trans_le hb
  filter_upwards [hp,hlim.eventually_lt_const hη,eventually_ge_atTop (2:ℕ)] with n hp hlim hn
  dsimp only
  intro D hN hB hρ hs v hf hd
  have hr := radius_pos (show 0 < n by omega)
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hdsg := (hp D hN hB hρ hs).1
  have hL : radius n ≤ radius n*b^4 := le_mul_of_one_le_right hr.le (one_le_pow₀ hb)
  have hbudget : 32*8*13*(radius n*b^4)*A*(radius n/b^3)^2 <
      (J.c-J.a)/6*(J.k/2)*radius n^3 := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hcut (pow_pos hr 3))
    field_simp
  refine ⟨retainedSet_card hρ' hr hL hη hsmall hdsg v hf hd hbudget,
    retained_eligible hdsg.tiling hρ' hr, hdsg.tiling, ?_⟩
  intro i hi z hz
  exact retained_multiscale hdsg.tiling hρ' hr (radius_le (by omega)) hlim.le hi hz

end
end SKSharp
