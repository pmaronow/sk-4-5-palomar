module
public import LowerChainWindows

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

structure Geometry {D : Trial} {W G : ℝ} (d : Flank.Chain D W G) (u C K : ℝ) : Prop where
  left_eq : d.l = leftLevel u W
  right_eq : d.r = rightLevel u W
  costK : ∀ i, d.K i = (4*K/W)*2^i
  costH : ∀ i, d.H i = (4*C/W)*2^i
  left_gap : ∀ i q, q ∈ ((d.left i : ProbabilityMeasure Level) : Measure Level).support →
    (q:ℝ) ∈ Icc ((d.l (i+1):ℝ)+gap W i) ((d.l i:ℝ)-gap W i)
  right_gap : ∀ i q, q ∈ ((d.right i : ProbabilityMeasure Level) : Measure Level).support →
    (q:ℝ) ∈ Icc ((d.r i:ℝ)+gap W i) ((d.r (i+1):ℝ)-gap W i)

theorem chain_of_buffer {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    {u W G C K : ℝ} (hW : 0 < W) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (F : WindowSupply D (u-2*W) (u+2*W) C K)
    (hG : expectedSelfOverlap D (projIcc 0 1 zero_le_one (u+2*W)) -
      expectedSelfOverlap D (projIcc 0 1 zero_le_one (u-2*W)) ≤ G*W) :
    ∃ d : Flank.Chain D W G, Geometry d u C K := by
  let a := leftLevel u W
  let b := rightLevel u W
  have ha (i : ℕ) := (chain_interval hW hu₀ hu₁ i).1
  have hb (i : ℕ) := (chain_interval hW hu₀ hu₁ i).2.1
  have hh (i : ℕ) : 0 < width W i := width_pos hW i
  have hg (i : ℕ) : 0 < gap W i := gap_pos hW i
  have hOrder (i : ℕ) : a i ≤ b i := by
    change (a i:ℝ) ≤ b i
    linarith only [(ha i).2,(hb i).1,hW]
  let z₀ := projIcc 0 1 zero_le_one (u-2*W)
  let z₁ := projIcc 0 1 zero_le_one (u+2*W)
  have hz₀ : (z₀:ℝ) = u-2*W := congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨hu₀,by linarith only [hu₁,hW]⟩)
  have hz₁ : (z₁:ℝ) = u+2*W := congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨by linarith only [hu₀,hW],hu₁⟩)
  have hF (i : ℕ) := windowSupply_between hW hu₀ hu₁ F i
  choose π hπ using fun i => (hF i).1
  choose σ hσ using fun i => (hF i).2
  have hL (i : ℕ) (q : Level) (hq : q ∈ (π i : Measure Level).support) :
      q ≤ a i := by
    change (q:ℝ) ≤ a i
    linarith only [((hπ i).1 q hq).2,hg i]
  have hR (i : ℕ) (q : Level) (hq : q ∈ (σ i : Measure Level).support) :
      b i ≤ q := by
    change (b i:ℝ) ≤ q
    linarith only [((hσ i).1 q hq).1,hg i]
  have hWπ (i : ℕ) : expectedSelfOverlap D z₀ ≤ Flank.mainTerm D (π i) :=
    (Path.expectedSelf_window_order D hN hβ hρ (π i) z₀).1 (fun q hq => by
      change (z₀:ℝ) ≤ q
      rw [hz₀]
      linarith only [((hπ i).1 q hq).1,(ha (i+1)).1,hg i])
  have hWσ (i : ℕ) : Flank.mainTerm D (σ i) ≤ expectedSelfOverlap D z₁ :=
    (Path.expectedSelf_window_order D hN hβ hρ (σ i) z₁).2 (fun q hq => by
      change (q:ℝ) ≤ z₁
      rw [hz₁]
      linarith only [((hσ i).1 q hq).2,(hb (i+1)).2,hg i])
  let d : Flank.Chain D W G :=
    ⟨a,b,π,σ,fun i => K/width W i,fun i => C/width W i,hW,
      fun i => ⟨hN,hβ,hρ,hOrder i,hL i,hR i,by linarith only [hWπ i,hWσ i,hG]⟩,
      fun i => ⟨hOrder (i+1),div_nonneg hK (hh i).le,div_nonneg hC (hh i).le,
        (hπ i).2.1,(hπ i).2.2.2⟩,
      fun i => ⟨hOrder (i+1),div_nonneg hK (hh i).le,div_nonneg hC (hh i).le,
        (hσ i).2.1,(hσ i).2.2.2⟩⟩
  exact ⟨d,⟨rfl,rfl,width_cost W K,width_cost W C,fun i => (hπ i).1,fun i => (hσ i).1⟩⟩

theorem Geometry.clock_gap {D : Trial} {u W G C K κ v m : ℝ}
    {d : Flank.Chain D W G} (F : Geometry d u C K)
    (hv : 0 < v) (hκ : 0 < κ) (hu₀ : v ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (_hm : 0 ≤ m) (hM : m ≤ clockMass D.N D.β D.ρ*W^3)
    (hCDF : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z) (i : ℕ) :
    (m*κ^2*v^2/(4*W^2))/(2:ℝ)^i ≤ elapsedClock D (d.r (i+1)) (d.r (i+2)) := by
  have hW := d.active
  have hu₀' := hv.le.trans hu₀
  have hstep := rightLevel_gap hW hu₀' hu₁ i
  have hg := gap_pos hW i
  have hStep : (d.r (i+2):ℝ)-(d.r (i+1):ℝ) = 2*gap W i := by
    rw [F.right_eq]
    exact hstep
  have hR : d.r (i+1) ≤ d.r (i+2) := by
    change (d.r (i+1):ℝ) ≤ d.r (i+2)
    linarith only [hStep,hg]
  have hMean := SKSharp.Path.elapsedClock_linear_lower D (d.frame i).active.le hκ.le hCDF hR
  have hLow : v ≤ (d.r (i+1):ℝ) := by
    rw [F.right_eq]
    linarith only [(chain_interval hW hu₀' hu₁ (i+1)).2.1.1,hu₀,hW]
  have hβ := D.positiveBeta
  have hρ := (d.frame i).active
  have hn : 0 ≤ (D.N:ℝ) := Nat.cast_nonneg _
  have hMass : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity
  have hP : (κ*v)^2 ≤ (κ*(d.r (i+1):ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hLow hκ.le) 2
  have hgap : 2*gap W i = W/(4*(2:ℝ)^i) := by
    unfold gap
    rw [pow_add (2:ℝ) i 3]
    ring
  rw [hStep] at hMean
  calc
    _ ≤ ((clockMass D.N D.β D.ρ*W^3)*κ^2*v^2/(4*W^2))/(2:ℝ)^i := by gcongr
    _ = clockMass D.N D.β D.ρ*(κ*v)^2*(2*gap W i) := by
      rw [hgap]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hMass) (by positivity)).trans hMean

end
end SKSharp.LowerChain
