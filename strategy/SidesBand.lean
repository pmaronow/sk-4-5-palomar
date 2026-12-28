module
public import SidesChain

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

open LowerChain

structure Band (D : Trial) (I : Set Level) (n : ℕ) (B v : ℝ) : Prop where
  size : 2 ≤ D.N
  active : 0 < D.ρ
  density : ∀ a ∈ I, v ≤ cdf D a
  central : ∃ l r : Level, l ≤ r ∧ I ⊆ Icc l r ∧ MomentBound (law D) 2 (disp D l r) B
  sides : Window D I n (2*(2*charge n B))

variable {I : Set Level} {u Q ξ : ℝ}

def tube (u W : ℝ) := {q : Level | |(q:ℝ)-u| ≤ W}

theorem band_of_supply (h : Supply D u W Q ξ v)
    (hQ : 0 ≤ Q) (hξ : 0 < ξ) (hk : 2 ≤ k) :
    Band D (tube u W) (2*k) (windowPrice k (endpointCoefficient 264 Q ξ)*W) v := by
  obtain ⟨c,hl,hr,hv,_,hn,h₁,h₂,hc,hc',hp⟩ := h.chain
  obtain ⟨o,P,hP,ho,hπ⟩ := hp ((2*k)*2) (by omega)
  obtain ⟨hdisp,hw⟩ := chain_window hP (by norm_num) hQ hξ
    (hn 0).1 (hn 1).1 h₁ h₂ hc hc' hk ho hπ
  have he : tube u W = Icc (c.l 0) (c.r 0) := by
    ext a
    change |(a:ℝ)-u| ≤ W ↔ (c.l 0:ℝ) ≤ a ∧ (a:ℝ) ≤ c.r 0
    rw [abs_le,hl,hr]
    constructor <;> intro h₀ <;> constructor <;> linarith only [h₀.1,h₀.2]
  rw [he]
  exact ⟨(c.frame 0).size,(c.frame 0).active,fun _ ha =>
    hv.trans (Paper.parisiCDF_monotone _ ha.1),⟨_,_,(c.frame 0).ordered,Subset.rfl,hdisp⟩,hw⟩

def pairPrice (n : ℕ) (B : ℝ) := 2*(2*charge n B)

lemma charge_div (hw : 0 < W) (n : ℕ) (B : ℝ) :
    |W⁻¹|^n * (2*(2*charge n (B*W))) = pairPrice n B := by
  rw [abs_of_pos (inv_pos.mpr hw)]
  unfold pairPrice charge
  rw [mul_pow B W n,inv_pow]
  field_simp

omit [IsFiniteMeasure χ] in
theorem Band.dominate (h : Band D I n (B*W) v) (hw : 0 < W)
    (hf : ∀ᵐ z ∂χ, ∃ a ∈ I, projected D a W n (F z)) :
    Dominated D χ F (pairPrice n B) := by
  have hd := h.sides.consume h.size h.active hf
  rw [charge_div hw] at hd
  exact hd

theorem Band.trace (h : Band D I n C v)
    (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hp : ∀ᵐ z ∂χ, p z ∈ I) (hv : 0 < v) (hf : Dominated D χ F B)
    (hn : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z) :
    Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
      ((clockMass D.N D.β D.ρ*v^2)⁻¹ * (L*(B*(8*C)))) := by
  obtain ⟨l,r,hlr,hi,hd⟩ := h.central
  exact hf.trace h.size h.active hlr hm (hp.mono fun _ hz => hi hz) hv
    (hp.mono fun _ hz => h.density _ hz) hd hn

end
end SKSharp.Sides
