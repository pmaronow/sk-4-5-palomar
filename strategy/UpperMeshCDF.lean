module
public import UpperMeshGeometry
public import UFineCDF

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerDensity LowerTruncation FRSB

theorem mesh_intervals {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ D : Trial,
    let t := parameter n
    scalarReferencePrimitiveEnergy β D.profile.val ≤ (t^20)^5 →
    (∀ a b : Level, (b:ℝ) ≤ J.q-t^2 → (b:ℝ)-a = t^2/2 →
      4*t^4 ≤ (freeMeasure D).real (Ioc a b)) ∧
    ∀ a b : Level, (b:ℝ) ≤ J.q-t^2 → (b:ℝ)-a = t^19 →
      (freeMeasure D).real (Ioc a b) ≤ t^18 := by
  obtain ⟨k,L,hk,_,hL,hs⟩ := uniform_secants hβ J
  have hβ₀ := zero_lt_one.trans hβ
  have hLip (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < J.q) :
      Paper.parisiCDF (scalarReference β) y - Paper.parisiCDF (scalarReference β) x ≤ L*(y-x) := by
    change equilibrium β y - equilibrium β x ≤ _
    rw [J.left hβ₀ ⟨hx.trans hxy,hy⟩,J.left hβ₀ ⟨hx,hxy.trans_lt hy⟩]
    exact (hs x ⟨hx,hxy.trans hy.le⟩ y ⟨hx.trans hxy,hy.le⟩ hxy).2
  have h0 : Paper.parisiCDF (scalarReference β) 0 = 0 := by
    change equilibrium β 0 = _
    rw [J.left hβ₀ ⟨le_rfl,J.top.1⟩]
    exact momentQuotient_initial_zero _ _
  filter_upwards [eventually_gt_atTop (0:ℕ), parameter_small_multiple (A := 2) (p := 18) (by decide),
    parameter_small_multiple (A := L+16) (p := 1) (by decide),
    parameter_small_multiple (A := 12/k) (p := 2) (by decide)] with n hn h₂ hL₁ hk₁
  intro D
  dsimp only
  intro hE
  let t := parameter n
  have ht : 0 < t := parameter_pos hn
  have ht₁ : t ≤ 1 := parameter_le hn
  have hsmall : 2*t^20 ≤ t^2 := by
    rw [show (20:ℕ) = 18+2 by decide,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) h₂
  have hL₂ : (L+16)*t ≤ 1 := by simpa only [pow_one] using hL₁
  have hCDF (z : Level) (hz : (z:ℝ) ≤ J.q-t^2) :
      |cdf D z-smoothPart β z| ≤ t^19 := by
    have hu : (z:ℝ) < J.q := by linarith only [hz,show 0 < t^2 by positivity]
    rw [← J.left hβ₀ ⟨z.prop.1,hu⟩]
    refine (scalarCDF_deviation_interior β D.profile.val (by positivity : 0 < t^20)
      J.top.2.le hL.le hLip h0 hE z.prop.1 (by linarith only [hz,hsmall])).trans ?_
    rw [show (20:ℕ) = 1+19 by decide,pow_add,pow_one,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hL₂
  have hFin : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hBoth (a b : Level) (hb : (b:ℝ) ≤ J.q-t^2) (hab : (a:ℝ) ≤ b) :
      k*((b:ℝ)-a)-2*t^19 ≤ (freeMeasure D).real (Ioc a b) ∧
      (freeMeasure D).real (Ioc a b) ≤ L*((b:ℝ)-a)+2*t^19 := by
    have hb' : (b:ℝ) ≤ J.q := hb.trans (sub_le_self _ (by positivity))
    have hI : (freeMeasure D).real (Ioc a b) = cdf D b-cdf D a :=
      nativeStreaming_free_real_Ioc D.profile.val D.s hFin D.profile.property a b hab
    have hp := hs a ⟨a.prop.1,hab.trans hb'⟩ b ⟨b.prop.1,hb'⟩ hab
    have ha := abs_le.mp (hCDF a (hab.trans hb))
    have hc := abs_le.mp (hCDF b hb)
    rw [hI]
    constructor <;> linarith only [hp.1,hp.2,ha.1,ha.2,hc.1,hc.2]
  constructor
  · intro a b hb hab
    have h₁ := (hBoth a b hb (by linarith only [hab,sq_nonneg t])).1
    rw [hab] at h₁
    refine le_trans ?_ h₁
    have h₃ : 12*t^2 ≤ k := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hk,one_mul] at hk₁
      exact hk₁
    have h₄ : t^19 ≤ t^4 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg t),h₄]
  · intro a b hb hab
    have h₁ := (hBoth a b hb (by linarith only [hab,show 0<t^19 by positivity])).2
    rw [hab] at h₁
    refine h₁.trans ?_
    have hh := mul_le_mul_of_nonneg_right hL₂ (pow_nonneg ht.le 18)
    linarith only [hh,show 0 ≤ t^19 by positivity]

end
end SKSharp.Path
