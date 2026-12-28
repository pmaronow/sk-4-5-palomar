module
public import MovingReadout
public import MovingPrice
public import LowerReplicaJoint

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup SKSharp.Path SKSharp.Moving

def localRedraw (D : Trial) (t u : Level) (w : ℝ) (j : ℕ) : Point D → ℝ :=
  read D u (fun z => oneLeaf D t w j (z.1.1,z.2))

theorem localRedraw_cond (D : Trial) (hN : 2≤D.N) (hρ : 0<D.ρ)
    {t u : Level} (htu : t≤u) (w : ℝ) (j : ℕ) :
    localRedraw D t u w j =ᵐ[law D] (law D)[oneLeaf D t w j | past D u] := by
  let F : Branch D → ℝ := fun z => oneLeaf D t w j (z.1.1,z.2)
  have hm (σ : Configuration D.N) : StronglyMeasurable[past D u] (fun ω => F (ω,σ)) := by
    change StronglyMeasurable[past D u] (Path.read D t
      (fun z => |(overlap D.N σ z.2-expectedSelfOverlap D t)/w|^j))
    apply read_known hN hρ htu
    intro τ
    change Measurable[past D u] (fun _ : Point D => |(overlap D.N σ τ-expectedSelfOverlap D t)/w|^j)
    exact measurable_const
  have hb (σ : Configuration D.N) : MemLp (fun ω => F (ω,σ)) ⊤ (law D) := by
    refine MemLp.of_bound ((hm σ).mono (pastLe hN hρ u)).aestronglyMeasurable ((2/|w|)^j)
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (oneLeaf_nonneg D t w j (ω.1,σ))]
    exact oneLeaf_bound D t w j (ω.1,σ)
  exact redraw hN hρ (F := F) hm hb

theorem localRedraw_readout (D : Trial) (hN : 2≤D.N) (hρ : 0<D.ρ) (b : Budget)
    {t u p : Level} (htu : t≤u) (he : eligible b t p u) :
    Readout D b t p (localRedraw D t u b.w (b.j+1)) :=
  Or.inr ⟨u,he,localRedraw_cond D hN hρ htu b.w (b.j+1)⟩

theorem sidePair_project_readout (D : Trial) (hN : 2≤D.N) (hρ : 0<D.ρ) (b : Budget)
    (hh : 0≤b.h) {t u p : Level} (he : eligible b t p u) :
    Readout D b t p ((law D)[sidePair D t b.w (b.j+1) | past D u]) :=
  (Readout.both hN hρ hh).project hN hρ he

abbrev fixedPairPower (D : Trial) (q : Level) (j : ℕ) : Point D → ℝ :=
  oneLeaf D q 1 j

theorem fixedPairPower_mark (D : Trial) (q : Level) (j : ℕ) :
    Delay.Mark (law D) (fixedPairPower D q j) ((2:ℝ)^j) := by
  have hm : Measurable (fun ω : Point D => (q,ω)) := measurable_const.prodMk measurable_id
  refine ⟨by positivity,((oneLeaf_meas D 1 j).comp hm).aestronglyMeasurable,.of_forall fun ω => ?_⟩
  refine ⟨oneLeaf_nonneg _ _ _ _ _,?_⟩
  simpa only [abs_one,div_one] using oneLeaf_bound D q 1 j ω

theorem fixedPairPower_integral (D : Trial) (hN : 2≤D.N) (hρ : 0<D.ρ) (q : Level) (j : ℕ) :
    (∫ ω, fixedPairPower D q j ω ∂law D) = ∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q := by
  let f := fun z : PairSpin D => |overlap D.N z.1 z.2-expectedSelfOverlap D q|^j
  have hi := (finiteObservable (P := branchLaw D q) (branch_pair D) f).integrable le_top
  have h := branch_replica hN hρ q f
  rw [Measure.integral_compProd hi] at h
  exact (by simpa only [fixedPairPower,oneLeaf,Path.read,X,div_one,f,centeredOverlap] using h)

variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]

theorem fixedPairPower_majorant {D : Trial} {t : T → Level} {b : Budget} (d : b.Valid D χ t)
    {u : ℝ} (hu : 0<u) (q p : Level) (j : ℕ) (G : T → Point D → ℝ)
    (hG : ∀ᵐ x ∂χ, Readout D b (t x) p (G x)) :
    Majorant χ (fun x => ∫ ω, G x ω*fixedPairPower D q j ω ∂law D)
      (primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j) := by
  have h := cost_cut d hu p (hG.mono fun _ h => h.atCut)
  simpa only [fixedPairPower_integral D d.localEstimates.hN d.localEstimates.ht q j] using
    h.fixed (fixedPairPower_mark D q j)

end
end SKSharp.Heat
