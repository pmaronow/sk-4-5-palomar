module
public import Profiles
public import Lower

@[expose] public section

open SKUpper Set Filter
open scoped Classical
namespace SKSharp
noncomputable section

def LowerOscillation (β : ℝ) : Prop :=
  ∀ (J : Core β) (A : ℝ), 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        ∀ v : Fin (countTiles J L) → Bool,
          Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) v →
          defect D ≤ A*R^2 →
          3*countTiles J L < 4*(Finset.univ.filter (fun i =>
            oscillates D (tileLeft J L i) L (C*r^3))).card

variable {β M B C b r K : ℝ} {J : Core β}

theorem designConstants (J : Core β) (M C : ℝ) :
    ∃ B : ℝ, C ≤ B ∧ 2*J.H+M ≤ B ∧ 2 ≤ B*equilibrium β J.a ∧
      1 ≤ (J.c-J.a)/6*B*(J.k/2) := by
  let B := max (max C (2*J.H+M)) (max (2/equilibrium β J.a) (1/((J.c-J.a)/6*(J.k/2))))
  have hh : max (max C (2*J.H+M)) (max (2/equilibrium β J.a)
    (1/((J.c-J.a)/6*(J.k/2)))) ≤ B := le_rfl
  simp only [max_le_iff] at hh
  have hw := sub_pos.mpr J.width
  have hk := J.positive
  refine ⟨B,hh.1.1,hh.1.2,(div_le_iff₀ J.mass).mp hh.2.1,?_⟩
  exact ((div_le_iff₀ (by positivity)).mp hh.2.2).trans_eq (by ring)

theorem designs (hβ : 1 < β) (hm : ShapeBound M)
    (hl : 2*J.H+M ≤ B) (hp : 2 ≤ B*equilibrium β J.a)
    (hw : 1 ≤ (J.c-J.a)/6*B*(J.k/2)) (hb : 1 ≤ b) (hd : 10*M*(1/b^11) ≤ J.k) :
    ∀ᶠ n : ℕ in atTop, ∃ O : Trial, O.N = n ∧ O.β = β ∧ O.ρ = radius n ^ 2 ∧
      O.s = (radius n^4/b^10)/β ∧
      Design O J (tileLeft J (radius n*b^4)) B M (radius n*b^4) (1/b^11) (radius n/b^3) := by
  have hb' := zero_lt_one.trans_le hb
  have ht := zero_lt_one.trans hβ
  have hL : Tendsto (fun n => radius n*b^4) atTop (nhds 0) := by
    simpa using smallRadius.mul_const (b^4)
  have hR : Tendsto (fun n => radius n/b^3) atTop (nhds 0) := by
    simpa using smallRadius.div_const (b^3)
  have hS : Tendsto (fun n => (radius n^4/b^10)/β) atTop (nhds 0) := by
    simpa using ((smallRadius.pow 4).div_const (b^10)).div_const β
  filter_upwards [eventually_ge_atTop 2,hS.eventually_lt_const J.mass,
    hS.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hL.eventually_lt_const (by positivity : 0 < 1/b^11),
    hL.eventually_lt_const (div_pos (sub_pos.mpr J.width) (by norm_num : (0:ℝ) < 6)),
    hR.eventually_lt_const (sub_pos.mpr J.interior)] with n hn h1 h2 h3 h4 h5
  have hr := radius_pos (show 0 < n by omega)
  have hρ : radius n^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ hr.le (radius_le (by omega))⟩
  have hs : (radius n^4/b^10)/β ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,h2.le⟩
  obtain ⟨O,hN,hβ',hr',hs',_⟩ := ordinaryAttainment_of_deps n β _ _ hn hβ hρ hs
  exact ⟨O,hN,hβ',hr',hs',hβ',tiles J (by positivity) (by linarith),hm,
    hs'.trans_le h1.le,by positivity,by linarith,h3.le,hd,hl,hp,hw⟩

theorem priceScale (hβ : 1 < β) (hb : 1 ≤ b) (hk : 0 ≤ K) (r : ℝ) :
    K*((r^4/b^10)/β+(1/b^11)^2*(r*b^4)^4) ≤ (2*K)*(r^2*(r/b^3)^2) := by
  have hb' := zero_lt_one.trans_le hb
  have hu : (r^4/b^10)/β ≤ r^4/b^6 := by
    refine (div_le_self (by positivity) hβ.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hb (by decide))
  refine (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hk).trans_eq ?_
  field_simp
  ring

theorem experiments_of_oscillation (hβ : 1 < β) (h : LowerOscillation β) :
    LowerExperiments β := by
  obtain ⟨J⟩ := hasCore hβ
  obtain ⟨M,hm⟩ := shapeBound
  obtain ⟨K,hk,hK⟩ := rawPrice hβ J hm
  have hA : 0 < allowance (2*K) := by unfold allowance; positivity
  obtain ⟨C,hc,hC⟩ := h J _ hA
  obtain ⟨B,hB,hl,hp,hw⟩ := designConstants J M C
  have hδ : Tendsto (fun b : ℝ => 10*M*(1/b^11)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      (tendsto_pow_atTop (by decide : 11 ≠ 0))).const_mul (10*M)
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 (hC.and (hδ.eventually_lt_const J.positive))
  refine ⟨b₀,2*K,B,by positivity,hc.trans_le hB,fun b h0 hb => ?_⟩
  obtain ⟨ht,hd⟩ := hb₀ b h0
  filter_upwards [ht,designs hβ hm hl hp hw hb hd.le,eventually_gt_atTop (0:ℕ)] with n ho he hn
  obtain ⟨O,hN,hβ',hρ,hs,d⟩ := he
  choose p hP using fun v => (d.both v).1
  choose m hQ using fun v => (d.both v).2
  refine ⟨O,hN,hβ',hρ,hs,⟨⟨_,p,d.cells m hQ,?_,?_,?_⟩⟩⟩
  · intro v
    rw [hβ',hρ]
    have hu := hK d v (p v) (hP v)
    refine hu.trans ?_
    rw [hs]
    exact priceScale hβ hb hk _
  · exact fun v => d.move v (hP v) (hQ v)
  · intro v hsmall
    have hu := ho (atProfile O (m v)) hN hβ' hρ hs v (hQ v) hsmall
    refine hu.trans_le (Nat.mul_le_mul_left 4 (Finset.card_le_card ?_))
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    obtain ⟨a,ha⟩ := hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,
      ha.trans (mul_le_mul_of_nonneg_right hB (pow_pos (radius_pos hn) _).le)⟩

end
end SKSharp
