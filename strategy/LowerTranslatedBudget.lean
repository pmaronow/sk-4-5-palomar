module
public import LowerMarkList
public import LowerDepthScale

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.LowerFork
noncomputable section
open SKSharp.Path SKSharp.BudgetScale

set_option maxHeartbeats 1500000 in
theorem retained_translated_budget {β η A : ℝ} (hβ : 1 < β) (J : Core β) (hη : 0 < η)
    (hbuf : 2*η ≤ J.c-J.a) (J₀ : ℕ) :
    ∃ P : ℕ, ∃ H : ℝ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, j+1 ≤ J₀*(d+1) → Even (j+1) →
        (∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) →
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
          (∀ᵐ x ∂χ, x ∈ retainedRegion D J l L (radius n) η) →
          let Good := fun u W => ∃ a : Budget,
            a.Valid D χ (translatedMark u) ∧ a.h = Real.sqrt (radius n) ∧ a.w = W ∧
            a.j = j ∧ a.R = (H*((j:ℝ)+1)^7)^(j+1) ∧
            Moving.primary a (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
            Moving.secondary a (threshold n) ≤ (radius n)^(A*((d:ℝ)+1))
          2*shift (radius n) d ≤ Real.sqrt (radius n) ∧
          Good 0 (radius n) ∧ ∀ i ≤ d, ∀ u ∈ Icc 0 (2*shift (radius n) i),
            Good u (width (radius n) i) := by
  obtain ⟨k,hk,hDensity⟩ := signed_free_lower_density hβ J
  let C := max 1 (k/2)⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨P,H,hH,hBudget⟩ := signed_budget (T:=ℝ) (A:=A) hβ J hη hC
    (by norm_num : (0:ℝ) ≤ 5) J₀ 0
  refine ⟨P,H,hH,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hBudget,depth_windows_eventually (D:=5) hη,
    LowerChain.scheduled_floor_eventually hβ hk J.start] with n hn hnB hnW hnF
  intro j d hj hEven hDepth b hb D ι l B M L δ R hDesign s hSigned hN hρ hs χ hχ hVol hS
  let r := radius n
  have hr := radius_pos hn
  have hd := degree_of_depth hn hDepth
  obtain ⟨hInitial,hWindow⟩ := hnW d hd
  obtain ⟨ha,hc,hac⟩ := compact_endpoints (J:=J) hη hbuf
  let a := compactLeft J η
  let c := compactRight J η
  have ha' : J.a+η ≤ (a:ℝ) := ha.ge
  have hc' : (c:ℝ)+η ≤ J.c := by
    dsimp [c]
    rw [hc]
    linarith
  have hFloor : D.s ≤ k*J.a := hs.symm ▸ hnF b hb
  have hDen := hDensity hDesign hSigned hFloor (show J.a ≤ (a:ℝ) by linarith only [ha',hη])
    (show (a:ℝ) ≤ c from hac)
    (show (c:ℝ) ≤ J.c by linarith only [hc',hη])
  have hMass := retainedMeasure_mass hη.le hVol hS
  have hPower {u W : ℝ} (hu : 0 ≤ u) (hW : r ≤ W)
      (hbW : u+2*W ≤ η) (hD : u+2*W ≤ 4096*(W^2/r)) :
      ∃ e : Budget, e.Valid D χ (translatedMark u) ∧ e.h = Real.sqrt r ∧ e.w = W ∧
        e.j = j ∧ e.R = (H*((j:ℝ)+1)^7)^(j+1) ∧
        Moving.primary e (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
        Moving.secondary e (threshold n) ≤ r^(A*((d:ℝ)+1)) := by
    have hSupp : ∀ᵐ x ∂χ, x+u ∈ Ioc (a:ℝ) (c:ℝ) := by
      dsimp [a,c]
      rw [ha,hc]
      exact hS.mono fun _ hx => translatedMark_support hη hx hu (hr.trans_le hW) hbW
    have hLen := translatedMark_length hVol a.prop.1 c.prop.2 hSupp
    have hLen' : (χ.map (translatedMark u)).map (Subtype.val : Level → ℝ) ≤
        volume.restrict (Ioc (a:ℝ) (c:ℝ)) := by
      rwa [Measure.map_map measurable_subtype_coe (translatedMark_measurable u)]
    have hFree := free_dom_of_lower_density (half_pos hk) hLen' hDen
    have hAdm := retainedTranslated_admissible hη (hr.trans_le hW) hu hbW hD hS
    have hLen'' : χ.map (fun x => (translatedMark u x:ℝ)) ≤
        ENNReal.ofReal 1 • volume.restrict (Ioc (a:ℝ) (c:ℝ)) := by
      simpa only [ENNReal.ofReal_one,one_smul] using hLen
    exact hnB j d hj hd b hb hDesign hSigned hN hρ hs
      (translatedMark_measurable u) hMass hW hEven zero_le_one
      (by simpa only [pow_zero,mul_one] using hC)
      (inv_nonneg.mpr (half_pos hk).le) (by simpa only [pow_zero,mul_one] using le_max_right 1 (k/2)⁻¹)
      hac ha' hc' hLen'' hFree hAdm
  refine ⟨(hWindow d le_rfl).2,?_⟩
  constructor
  · exact hPower le_rfl le_rfl (by simpa only [zero_add] using hInitial)
      (by simpa only [sub_self,abs_zero] using (LowerChain.initial_admissible (x:=0) hr hInitial).2.2)
  · intro i hi u hu
    have h₀ : u ∈ Icc (0:ℝ) (0+2*shift r i) := by simpa only [zero_add] using hu
    obtain ⟨hW,hbW,hD⟩ := LowerChain.stage_admissible hr i h₀ (hWindow i hi).1
    rw [sub_zero,abs_of_nonneg hu.1] at hbW hD
    exact hPower hu.1 hW hbW hD

end
end SKSharp.LowerFork
