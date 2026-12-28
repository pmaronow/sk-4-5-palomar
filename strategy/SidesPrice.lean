module
public import SidesUniform

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open LowerFork BudgetScale LowerChain
variable {D : Trial} {ι d n j k : ℕ} {r u W v C η β L : ℝ} {J : Core β}
  {l : Fin ι → ℝ} {χ : Measure ℝ} [IsFiniteMeasure χ] {f : ℝ → Point D → ℝ}

open Moving Energy
variable {τ : Type*} {s : Finset τ} {B : ℝ} {a w : τ → ℝ}
  {Y : τ → ℝ → Point D → ℝ} {S : Set ℝ}

def cellPrice (β v C B r : ℝ) (d : ℕ) :=
  (16/(β^2*v^2) * B * C * price d 16)*r^3

lemma Family.trace_price (h : Family D S r d k C v)
    (hu : Stage r d u W) (hb : 0 ≤ B) :
    (2/r)*((clockMass D.N D.β D.ρ*v^2)⁻¹*(1*(B*(8*(C*W))))) ≤
      cellPrice D.β v C B r d := by
  have hr := h.positive
  have hv := h.cdf
  have hc := h.cost
  have hβ := D.positiveBeta
  rw [h.mass]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hu.top hr) hc.le) (by norm_num)) hb) zero_le_one) (by positivity)) (by positivity)).trans_eq ?_
  unfold cellPrice
  field_simp
  ring

lemma Family.trace (h : Family D S r d k C v) (hχ : χ ≤ volume)
    (hS : ∀ᵐ z ∂χ, z ∈ S) (hu : Stage r d u W)
    (ha : ∀ i ∈ s, Stage r d (a i) (w i))
    (hy : ∀ i ∈ s, ∀ᵐ z ∂χ, projected D (translatedMark (a i) z) (w i) (2*k) (Y i z))
    (hb : 0 ≤ B)
    (hn : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] f z)
    (hh : ∀ᵐ z ∂χ, ∀ᵐ ω ∂law D, f z ω ≤ B * (1 + ∑ i ∈ s, Y i z ω)) :
    Majorant χ (fun z => ∫ ω, f z ω * V D (translatedMark u z) ω ∂law D)
      (cellPrice D.β v C (B*(1+s.card*pairPrice (2*k) C)) r d) := by
  obtain ⟨hw,hl⟩ := h.valid u W hu
  have hC := h.cost
  have hh' : 0 ≤ pairPrice (2*k) C := by unfold pairPrice charge;positivity
  have hb' : 0 ≤ B*(1+s.card*pairPrice (2*k) C) := by positivity
  have he i hi := h.valid (a i) (w i) (ha i hi)
  refine Majorant.enlarge (hl.trace h.positive h.small measurable_id
    (hS.mono fun _ hz => ⟨hz,h.inside hz⟩) (h.marginal hχ hS u W hu)
    h.cdf (mul_nonneg hC.le (h.positive.le.trans hw)) hb' hn ?_)
    (h.trace_price hu hb')
  intro y hys μ _ hμ hs
  exact earlier (t := fun i => translatedMark (a i)) (σ₀ := w)
    (fun i hi => (he i hi).2) (fun i hi => h.positive.trans_le (he i hi).1)
    hy hb hh hys hμ hs

lemma uniform_price {H : ℝ} (hH : 0 < H) (β v : ℝ) (J K : ℕ) :
    ∃ P : ℕ, ∀ {d k m : ℕ} {r B : ℝ}, 2 ≤ k → 2*k ≤ J*(d+1) → m ≤ J*(d+1) →
      0 < r → Small d K B →
      cellPrice β v (windowPrice k H) (B*(1+m*pairPrice (2*k) (windowPrice k H))) r d ≤
        price d P * r^3 := by
  obtain ⟨A,ha⟩ := two_prices hH J
  refine ⟨⌈16/(β^2*v^2)⌉₊ + (K+(1+(0+(J+(⌈(84:ℝ)⌉₊+A))))) + A + 16,?_⟩
  intro d k m r B hk hj hm hr hb
  obtain ⟨hw,hp⟩ := ha k d hk hj
  have hP := Small.fixed d (by positivity : 0 ≤ 16/(β^2*v^2))
  have hB := hb.mul ((Small.unit d).add ((Small.of_nat hm).mul hp))
  exact mul_le_mul_of_nonneg_right (((hP.mul hB).mul hw).mul (Small.paid d 16)).2
    (pow_nonneg hr.le _)

end
end SKSharp.Sides
