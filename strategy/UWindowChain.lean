module
public import UWindowLaw

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def trim (m : ℝ) (i : ℕ) : ℝ := m/(2:ℝ)^i

theorem trim_pos {m : ℝ} (hm : 0 < m) (i : ℕ) : 0 < trim m i :=
  div_pos hm (by positivity)

theorem trim_le {m : ℝ} (hm : 0 ≤ m) (i : ℕ) : trim m i ≤ m :=
  div_le_self hm (one_le_pow₀ (by norm_num))

theorem trim_step (m : ℝ) (i : ℕ) : trim m (i+1) = trim m i / 2 := by
  unfold trim
  rw [pow_succ,div_div]

structure ChainCell {D : Trial} {W G : ℝ} (d : Flank.Chain D W G) (ζ : Measure Level)
    (a b : Level) (m K : ℝ) : Prop where
  left : ∀ i, d.l i = restrictedQuantile ζ (trim m i)
  right : ∀ i, d.r i = restrictedQuantile ζ (ζ.real univ-trim m i)
  cell : ∀ i, d.l i ∈ Icc a b ∧ d.r i ∈ Icc a b
  leftNested : ∀ i, d.l (i+1) ≤ d.l i
  rightGap : ∀ i, trim m i/(2*K) ≤ (d.r (i+1):ℝ)-d.r i
  length : ∀ i, (d.r i:ℝ)-d.l i ≤ W
  densityFree : ∀ i, d.K i = 4/(trim m i)
  densityLength : ∀ i, d.H i = 4*K/(trim m i)

set_option maxHeartbeats 1600000 in
theorem trimmed_chain {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ]
    {a b : Level} {W G m K : ℝ} (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (hW : 0 < W) (hWid : (b:ℝ)-a ≤ W) (hG : expectedSelfOverlap D b -
      expectedSelfOverlap D a ≤ G*W)
    (hK : 0 < K) (hF : ζ ≤ freeMeasure D) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hCell : ∀ᵐ z ∂ζ, z ∈ Icc a b) (hm : 0 < m) (hMass : 2*m < ζ.real univ) :
    ∃ d : Flank.Chain D W G, ChainCell d ζ a b m K := by
  let M := ζ.real univ
  let l := fun i : ℕ => restrictedQuantile ζ (trim m i)
  let r := fun i : ℕ => restrictedQuantile ζ (M-trim m i)
  have hOrd (i : ℕ) : 2*trim m i < M := by linarith only [trim_le hm.le i,hMass]
  have hCut (i : ℕ) : trim m i ∈ Ioc 0 M :=
    ⟨trim_pos hm i,by linarith only [hOrd i,trim_pos hm i]⟩
  have hRCut (i : ℕ) : M-trim m i ∈ Ioc 0 M :=
    ⟨by linarith only [hOrd i,trim_pos hm i],sub_le_self _ (trim_pos hm i).le⟩
  have hL (i : ℕ) : l i ∈ Icc a b := quantile_in_cell hK.le hζ hCell (hCut i)
  have hR (i : ℕ) : r i ∈ Icc a b := quantile_in_cell hK.le hζ hCell (hRCut i)
  have hLR (i : ℕ) : l i ≤ r i := quantile_monoOn (hCut i).2 (hRCut i).2
    (by linarith only [hOrd i])
  have hLN (i : ℕ) : l (i+1) ≤ l i := quantile_monoOn (hCut (i+1)).2 (hCut i).2
    (by rw [trim_step]; linarith only [trim_pos hm i])
  have hRN (i : ℕ) : r i ≤ r (i+1) := quantile_monoOn (hRCut i).2 (hRCut (i+1)).2
    (by rw [trim_step]; linarith only [trim_pos hm i])
  let s (i : ℕ) := (3/4:ℝ)*trim m i
  have hs (i : ℕ) : trim m (i+1) ≤ s i ∧ s i < trim m i := by
    rw [trim_step]
    dsimp [s]
    constructor <;> linarith only [trim_pos hm i]
  have hLeft (i : ℕ) : ∃ π : ProbabilityMeasure Level,
      (π : Measure Level).support ⊆ Icc (l (i+1)) (l i) ∧
      Flank.DensityPair D (l (i+1)) (r (i+1)) π (4/trim m i) (4*K/trim m i) := by
    have hs₀ : 0 ≤ s i := (trim_pos hm (i+1)).le.trans (hs i).1
    have hsM : s i ≤ M := (hs i).2.le.trans (hCut i).2
    obtain ⟨π,hπ,hD⟩ := rank_window (D:=D) (hLR (i+1)) hK.le hF hζ hs₀ (hs i).2
      (hCut i).2 (quantile_monoOn (hCut (i+1)).2 hsM (hs i).1) ((hLR i).trans (hRN i))
    have hf : trim m i-s i = trim m i/4 := by dsimp [s]; ring
    rw [hf,div_div_eq_mul_div,one_mul,div_div_eq_mul_div,mul_comm K 4] at hD
    exact ⟨π,hπ.trans (Icc_subset_Icc (quantile_monoOn (hCut (i+1)).2 hsM (hs i).1) le_rfl),hD⟩
  have hRight (i : ℕ) : ∃ π : ProbabilityMeasure Level,
      (π : Measure Level).support ⊆ Icc (r i) (r (i+1)) ∧
      Flank.DensityPair D (l (i+1)) (r (i+1)) π (4/trim m i) (4*K/trim m i) := by
    have hs₀ : 0 ≤ s i := (trim_pos hm (i+1)).le.trans (hs i).1
    have hsM : M-s i ≤ M := sub_le_self _ hs₀
    have he : M-s i ≤ M-trim m (i+1) := sub_le_sub_left (hs i).1 _
    obtain ⟨π,hπ,hD⟩ := rank_window (D:=D) (hLR (i+1)) hK.le hF hζ (hRCut i).1.le
      (sub_lt_sub_left (hs i).2 _) hsM ((hLN i).trans (hLR i))
      (quantile_monoOn hsM (hRCut (i+1)).2 he)
    have hf : (M-s i)-(M-trim m i) = trim m i/4 := by dsimp [s]; ring
    rw [hf,div_div_eq_mul_div,one_mul,div_div_eq_mul_div,mul_comm K 4] at hD
    exact ⟨π,hπ.trans (Icc_subset_Icc le_rfl (quantile_monoOn hsM (hRCut (i+1)).2 he)),hD⟩
  choose π hπ hπD using hLeft
  choose σ hσ hσD using hRight
  have hFrame (i : ℕ) : Flank.Frame D (l i) (r i) (π i) (σ i) (G*W) := by
    have hπ' : ∀ z ∈ (π i : Measure Level).support, a ≤ z := fun z hz =>
      (hL (i+1)).1.trans (hπ i hz).1
    have hσ' : ∀ z ∈ (σ i : Measure Level).support, z ≤ b := fun z hz =>
      (hσ i hz).2.trans (hR (i+1)).2
    have hA := (Path.expectedSelf_window_order D hN hβ hρ (π i) a).1 hπ'
    have hB := (Path.expectedSelf_window_order D hN hβ hρ (σ i) b).2 hσ'
    refine ⟨hN,hβ,hρ,hLR i,fun z hz => (hπ i hz).2,fun z hz => (hσ i hz).1,?_⟩
    unfold Flank.mainTerm
    linarith only [hA,hB,hG]
  let d : Flank.Chain D W G := ⟨l,r,π,σ,fun i => 4/trim m i,fun i => 4*K/trim m i,hW,
    hFrame,hπD,hσD⟩
  refine ⟨d,⟨fun _ => rfl,fun _ => rfl,fun i => ⟨hL i,hR i⟩,hLN,?_,
    fun i => ?_,fun _ => rfl,fun _ => rfl⟩⟩
  · intro i
    change trim m i/(2*K) ≤ (r (i+1):ℝ)-r i
    have hg := quantile_gap hK.le hζ (hRCut i).1.le
      (show M-trim m i ≤ M-trim m (i+1) by rw [trim_step]; linarith only [trim_pos hm i])
      (hRCut (i+1)).2
    apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    change M-trim m (i+1)-(M-trim m i) ≤ K*((r (i+1):ℝ)-r i) at hg
    rw [trim_step] at hg
    linarith only [hg]
  · change (r i:ℝ)-l i ≤ W
    have ha' : (a:ℝ) ≤ l i := (hL i).1
    have hb' : (r i:ℝ) ≤ b := (hR i).2
    linarith only [ha',hb',hWid]

end
end SKSharp.UpperFlank
