module
public import LowerSignedBudgetEnergy
public import LowerBudgetLocal
public import LowerMarkGeometry

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped ENNReal Topology

namespace SKSharp.BudgetScale
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1700000 in
theorem signed_budget {T : Type*} [MeasurableSpace T] {β η C₀ D₀ A : ℝ}
    (hβ : 1 < β) (J : Core β) (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hD₀ : 0 ≤ D₀)
    (J₀ p : ℕ) :
    ∃ P : ℕ, ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, j+1 ≤ J₀*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level} {W F K : ℝ} {a c : Level},
          Measurable f → χ.real univ ≤ 1 → radius n ≤ W → Even (j+1) →
          0 ≤ F → F ≤ C₀*(ell n)^p → 0 ≤ K → K ≤ C₀*(ell n)^p →
          a ≤ c → J.a+η ≤ (a:ℝ) → (c:ℝ)+η ≤ J.c →
          χ.map (fun z => (f z:ℝ)) ≤ ENNReal.ofReal F • volume.restrict (Ioc (a:ℝ) (c:ℝ)) →
          χ.map f ≤ ENNReal.ofReal K • freeMeasure D →
          (∀ᵐ z ∂χ, ∃ (i : Fin ι) (x : ℝ), i ∈ retainedSet D J l L (radius n) η ∧
            x ∈ Icc (l i) (l i+L) ∧ |(f z:ℝ)-x|+2*W ≤ η ∧
            |(f z:ℝ)-x|+2*W ≤ 4096*(W^2/radius n)) →
          ∃ a : Budget, a.Valid D χ f ∧ a.h = Real.sqrt (radius n) ∧ a.w = W ∧
            a.j = j ∧ a.R = (H*((j:ℝ)+1)^7)^(j+1) ∧
            Moving.primary a (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
            Moving.secondary a (threshold n) ≤ (radius n)^(A*((d:ℝ)+1)) := by
  obtain ⟨H,hH,hLoc⟩ := LowerChain.signed_local_moments hβ J hη
  obtain ⟨κ,C,K₀,σ,C',hκ,_hC,_hK₀,hσ,_hC',hChain⟩ := LowerChain.signed_chain_inputs hβ J
  obtain ⟨Q,hQ,hEnergy⟩ := signed_compact_innovation (T:=T) hβ J hη
  let v := κ*J.a
  let C₁ := max (max C₀ (v⁻¹)) (Q*C₀*(6:ℝ)^5)
  have hv : 0 < v := mul_pos hκ J.start
  have hC : C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hV : v⁻¹ ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁ : 1 ≤ C₁ := hC₀.trans hC
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨P,hBudget⟩ := budget_of_local_moments (T:=T) (A:=A) hH hD₀ hC₁
    (sq_pos_of_pos hβ₀) J₀ (p+10)
  have ht : Tendsto (fun n : ℕ => Real.sqrt (radius n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp smallRadius
  have hTop := J.interior.trans J.top.2
  refine ⟨P,H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hLoc,hEnergy,hBudget,
    LowerChain.scheduled_floor_eventually hβ hσ J.start,
    ht.eventually_lt_const (sub_pos.mpr hTop)] with n hn hnLoc hnEnergy hnBudget hnFloor hnTop
  intro j d hj hd b hb D ι l B M L δ R hDesign s hSigned hN hρ hs χ hχ f W F K a c hf hMass
    hW hEven hF hF' hK hK' hac ha hc hDomL hDomF hAdmit
  have hn₀ : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos (radius_pos hn₀) 2
  have hFloor : D.s ≤ σ*J.a := hs.symm ▸ hnFloor b hb
  have hM := LowerTruncation.parameter_mass hn₀ hN hρ
  have hM' : (LowerTruncation.parameter n)^192 = radius n^3 := by
    rw [show (192:ℕ)=64*3 by decide,pow_mul,LowerTruncation.parameter_pow]
  rw [hDesign.beta,hM'] at hM
  have hf' : Measurable (fun z => (f z:ℝ)) := measurable_subtype_coe.comp hf
  have hMarginal : Delay.Marginal χ (fun z => (f z:ℝ)) F := by
    refine ⟨hf'.aemeasurable,hMass,hF,hDomL.trans ?_⟩
    have hSet : Ioc (a:ℝ) (c:ℝ) ⊆ Ioc (0:ℝ) 1 := fun z hz =>
      ⟨a.prop.1.trans_lt hz.1,hz.2.trans c.prop.2⟩
    exact smul_le_smul_left (ENNReal.ofReal F) (Measure.restrict_mono hSet le_rfl)
  have hSupp : ∀ᵐ z ∂χ, (f z:ℝ) ∈ Ioc (a:ℝ) (c:ℝ) :=
    ae_of_ae_map hf'.aemeasurable (ae_mono hDomL
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _))
  have hCDF := (hChain hDesign hSigned hN hn hρ hFloor).1
  have hvCDF : ∀ᵐ z ∂χ, v ≤ cdf D (f z) := by
    filter_upwards [hSupp] with z hz
    have hLo : J.a ≤ (f z:ℝ) := by linarith only [hz.1,ha,hη]
    exact (mul_le_mul_of_nonneg_left hLo hκ.le).trans (hCDF _ (f z).prop)
  have hHead : ∀ᵐ z ∂χ, (f z:ℝ)+Real.sqrt (radius n) ≤ 1 := by
    filter_upwards [hSupp] with z hz
    linarith only [hz.2,hc,hη,hnTop]
  let e := 2*order n+2
  have he : 2 ≤ e := by dsimp [e]; omega
  let E := Q*F*(e:ℝ)^5*radius n^3
  have hIE : MomentBound (law D) e (collect χ f (innovation D)) E :=
    hnEnergy b hb hDesign hSigned hN hρ hs χ f hf hF hac ha hc hDomL e he
  have hℓ := ell_ge_one hn₀
  have hℓ₀ := zero_le_one.trans hℓ
  have hE : E ≤ C₁*(ell n)^(p+10)*radius n^3 := by
    have he' : (e:ℝ) ≤ 6*(ell n)^2 := by
      have h := order_cast_bound hn₀
      change ((2*order n+2:ℕ):ℝ) ≤ 6*(ell n)^2
      push_cast at h ⊢
      have h₀ := one_le_pow₀ (n:=2) hℓ
      linarith only [h,h₀]
    calc
      _ ≤ Q*(C₀*(ell n)^p)*(6*(ell n)^2)^5*radius n^3 := by
        unfold E
        apply mul_le_mul_of_nonneg_right ?_ (pow_nonneg (radius_pos hn₀).le _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hF' (zero_le_one.trans hQ))
          (pow_le_pow_left₀ (Nat.cast_nonneg e) he' _) (by positivity)
          (mul_nonneg (zero_le_one.trans hQ) (mul_nonneg (zero_le_one.trans hC₀) (pow_nonneg hℓ₀ _)))
      _ = (Q*C₀*(6:ℝ)^5)*(ell n)^(p+10)*radius n^3 := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hℓ₀ _))
        (pow_nonneg (radius_pos hn₀).le _)
  have hLocal : ∀ᵐ z ∂χ, ∀ k : ℕ, 2 ≤ k →
      MomentBound (law D) k (fun ω => Y D (f z) ω/W) (H*(k:ℝ)^7) ∧
      replicaMoment D (f z) W k ≤ (H*(k:ℝ)^7)^k := by
    filter_upwards [hAdmit] with z hz
    obtain ⟨i,x,hi,hx,hu,hDist⟩ := hz
    exact hnLoc b hb hDesign hSigned hN hρ hs (f z) hi hx hW hu hDist
  have hPoly : C₀*(ell n)^p ≤ C₁*(ell n)^(p+10) :=
    mul_le_mul hC (pow_le_pow_right₀ hℓ (by omega)) (pow_nonneg hℓ₀ _) (zero_le_one.trans hC₁)
  have hClock : β^2/radius n^3 ≤ clockMass D.N D.β D.ρ := by rw [hDesign.beta,hM]
  exact hnBudget j d hj hd hN' hρ' hf hW hv hK hClock hHead hvCDF hEven hMarginal hDomF
    (hF'.trans hPoly) (hV.trans (le_mul_of_one_le_right (zero_le_one.trans hC₁) (one_le_pow₀ hℓ)))
    (hK'.trans hPoly) hE hIE hLocal

end
end SKSharp.BudgetScale
