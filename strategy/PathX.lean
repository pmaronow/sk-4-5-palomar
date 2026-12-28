module
public import PathPartner
public import PathReplica

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def X (D : Trial) (a : Level) (z : Branch D) :=
  overlap D.N z.1.2 z.2 - expectedSelfOverlap D a

def Xat (D : Trial) (a b : Level) (z : Branch D) :=
  ⟪unitSpin D z.2,x D b z.1⟫_ℝ - expectedSelfOverlap D a

def oneLeaf (D : Trial) (a : Level) (w : ℝ) (j : ℕ) :=
  read D a (fun z => |X D a z / w|^j)

def replicaMoment (D : Trial) (a : Level) (w : ℝ) (k : ℕ) :=
  ∫ z, |(overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a) / w|^k ∂replicaLaw D a

lemma oneLeaf_meas (D : Trial) (w : ℝ) (j : ℕ) :
    Measurable (fun z : Level × Point D => oneLeaf D z.1 w j z.2) := by
  have hc : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  refine read_joint (D := D) (t := id) measurable_id
    (F := fun a z => |X D a z / w|^j) ?_
  intro σ
  have hm : Measurable (fun z : Level × Point D => overlap D.N z.2.2 σ) :=
    (measurable_of_finite (fun τ => overlap D.N τ σ)).comp
      ((measurable_sample D).snd.comp measurable_snd)
  exact ((hm.sub (hc.measurable.comp measurable_fst)).div_const w).abs.pow_const j

lemma X_bound (D : Trial) (a : Level) (z : Branch D) : |X D a z| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
    ((abs_of_nonneg (mean01 D a).1).trans_le (mean01 D a).2)).trans_eq (by norm_num))

lemma oneLeaf_nonneg (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    0 ≤ oneLeaf D a w j ω :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

lemma oneLeaf_bound (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    oneLeaf D a w j ω ≤ (2/|w|)^j := by
  refine (integral_mono (μ := draw D a ω) Integrable.of_finite (integrable_const ((2/|w|)^j))
    (fun σ => show |X D a (ω,σ)/w|^j ≤ _ from ?_)).trans_eq (by simp)
  rw [abs_div]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (X_bound _ _ _) (abs_nonneg _)) j

variable {D : Trial} {a b : Level} {k j n : ℕ} {w B δ : ℝ}

lemma Xmoment (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hb : 0 ≤ B) (hf : replicaMoment D a w k ≤ B^k) :
    MomentBound (branchLaw D a) k (fun z => X D a z / w) B :=
  branchBound (F := fun s => (overlap D.N s.1 s.2 - expectedSelfOverlap D a) / w) hN ht hb hf

lemma Xerror (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b) (hk : 2 ≤ k) (w : ℝ) :
    MomentBound (branchLaw D a) (2*k) ((fun z => X D a z / w) - (fun z => Xat D a b z / w))
      (|w⁻¹| * riskRadius D a b k) := by
  refine ((partnerMoment hN ht hab hk).scale w⁻¹).ae (.of_forall fun z => ?_)
  simp only [Pi.sub_apply,partner,X,Xat,residual,inner_sub_right]
  change w⁻¹ * (⟪unitSpin D z.2,unitSpin D z.1.2⟫_ℝ-_) = _
  rw [real_inner_comm,spin_overlap]
  ring

lemma oneLeafAt_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (w : ℝ) (j : ℕ) :
    StronglyMeasurable[past D b] (read D a fun z => |Xat D a b z/w|^j) := by
  refine read_known hN ht hab (fun σ => ?_)
  let _ : MeasurableSpace (Point D) := past D b
  exact ((((measurable_const (a := unitSpin D σ)).inner (𝕜 := ℝ)
    (Thermal.xAdapted hN ht b)).sub measurable_const).div_const w).abs.pow_const j

theorem nearX (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hb : 0 ≤ B) (hf : replicaMoment D a w (2*((j+1)*(n+2))) ≤ B^(2*((j+1)*(n+2))))
    (he : |w⁻¹| * riskRadius D a b ((j+1)*(n+2)) ≤ δ)
    {l : MeasurableSpace (Point D)} {H : Point D → ℝ}
    (hh : H =ᵐ[law D] (law D)[oneLeaf D a w (j+1)|l]) :
    Delay.Near (law D) n (oneLeaf D a w (j+1)) H ((B+δ)^(j+1))
      ((j+1:ℝ)*δ*(B+δ)^j) l (past D b) := by
  let _ : MeasurableSpace (Point D) := NullMeasurableSpace.instMeasurableSpace (μ := physicalLaw D)
  have hk : 2 ≤ (j+1)*(n+2) := by rw [add_mul,one_mul]; omega
  have hu := Xmoment hN ht hb hf
  obtain ⟨hm,hd⟩ := hu.approximate ((Xerror hN ht hab hk w).enlarge he) (by omega)
  let F := fun z => |X D a z / w|^(j+1)
  let G := fun z => |Xat D a b z / w|^(j+1)
  have herr : MomentBound (law D) (n+2) (read D a (F-G)) (((j:ℝ)+1)*δ*(B+δ)^j) := hd.kernel
  rw [read_sub] at herr
  exact ⟨MomentBound.boundedKernel (Power.boundedPow hu.bounded.abs (j+1)),hh,_,hm.kernel.bounded,
    oneLeafAt_known hN ht hab.le w (j+1),hm.kernel.bound,herr.bound⟩

end
end SKSharp.Path
