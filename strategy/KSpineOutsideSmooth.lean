module
public import KSpineOutsideBound

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E]

def Spine.sizeCut (k : ℕ) (F : E → Spine X → ℝ) (e : E) (S : Spine X) : ℝ :=
  if S.size≤k then F e S else 0

theorem SpineTestMeasurable.sizeCut {F : E → Spine X → ℝ} (hF : SpineTestMeasurable F) (k : ℕ) :
    SpineTestMeasurable (Spine.sizeCut k F) := by
  intro S
  by_cases h : S.size≤k
  · simpa only [Spine.sizeCut,SpineShape.size_realize,h,ite_true] using hF S
  · simp only [Spine.sizeCut,SpineShape.size_realize,h,ite_false]
    exact measurable_const

theorem Spine.outside_hasDerivAt_bySize (w : CompactWeights) [IsFiniteMeasure w.free]
    (x : X) (a : ClockLevel) (S : Spine X) (F D : ℝ → Spine X → ℝ)
    (hF : SpineTestMeasurable F) (hD : SpineTestMeasurable D)
    {B C : ℝ} (hB₀ : 0≤B) (hC₀ : 0≤C)
    (hB : ∀ q P,P.size≤S.size+2→‖F q P‖≤B) (hC : ∀ q P,P.size≤S.size+2→‖D q P‖≤C)
    {U : Set ℝ} (hU : IsOpen U) {q : ℝ} (hq : q∈U)
    (hd : ∀ p∈U,∀ P,P.size≤S.size+2→HasDerivAt (fun r => F r P) (D p P) p) :
    HasDerivAt (fun r => S.outside w x a (F r)) (S.outside w x a (D q)) q := by
  let k := S.size+2
  let G := Spine.sizeCut k F
  let H := Spine.sizeCut k D
  have hGb (r : ℝ) (P : Spine X) : ‖G r P‖≤B := by
    unfold G Spine.sizeCut
    split_ifs with h
    · exact hB r P h
    · exact norm_zero.trans_le hB₀
  have hHb (r : ℝ) (P : Spine X) : ‖H r P‖≤C := by
    unfold H Spine.sizeCut
    split_ifs with h
    · exact hC r P h
    · exact norm_zero.trans_le hC₀
  have hGH (r : ℝ) (hr : r∈U) (P : Spine X) : HasDerivAt (fun z => G z P) (H r P) r := by
    by_cases h : P.size≤k
    · simpa only [G,H,Spine.sizeCut,h,ite_true] using hd r hr P h
    · simp only [G,H,Spine.sizeCut,h,ite_false]
      exact hasDerivAt_const r 0
  have he (r : ℝ) : S.outside w x a (G r)=S.outside w x a (F r) :=
    S.outside_congr_size w x a _ _ (fun P hP => ite_eq_left hP)
  have he' : S.outside w x a (H q)=S.outside w x a (D q) :=
    S.outside_congr_size w x a _ _ (fun P hP => ite_eq_left hP)
  simpa only [he,he'] using S.outside_hasDerivAt w x a G H (hF.sizeCut k) (hD.sizeCut k) hGb hHb hU hq hGH

set_option maxHeartbeats 900000 in
theorem Spine.outsideTwo_hasDerivAt (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x y : X) (a : ClockLevel) (S : Spine X) (F D : ℝ → Spine X → ℝ)
    (hF : SpineTestMeasurable F) (hD : SpineTestMeasurable D) (hB₀ : 0≤B) (hC₀ : 0≤C)
    (hB : ∀ q P,‖F q P‖≤B) (hC : ∀ q P,‖D q P‖≤C)
    {U : Set ℝ} (hU : IsOpen U) {q : ℝ} (hq : q∈U)
    (hd : ∀ p∈U,∀ P,HasDerivAt (fun r => F r P) (D p P) p) :
    HasDerivAt (fun r => S.outside w x a (fun P => P.outside w y a (F r)))
      (S.outside w x a (fun P => P.outside w y a (D q))) q := by
  let K := (1+2*b+m)*((S.size+2:ℕ):ℝ)^2
  have hK : 0≤K := by dsimp only [K]; positivity [hw.b_nonneg,hw.m_nonneg]
  have hb {M : ℝ} (hM : 0≤M) {H : ℝ → Spine X → ℝ} (h : ∀ r P,‖H r P‖≤M)
      (r : ℝ) (P : Spine X) (hp : P.size≤S.size+2) :
      ‖P.outside w y a (H r)‖≤K*M := by
    refine (P.outside_bound w hw hM y a _ (fun Q _ => h r Q)).trans ?_
    have hp' : (P.size:ℝ)≤((S.size+2:ℕ):ℝ) := by exact_mod_cast hp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' 2) (by positivity [hw.b_nonneg,hw.m_nonneg])) hM
  exact S.outside_hasDerivAt_bySize w x a _ _ (hF.outside_each w hL hR y a)
    (hD.outside_each w hL hR y a) (mul_nonneg hK hB₀) (mul_nonneg hK hC₀)
    (hb hB₀ hB) (hb hC₀ hC) hU hq
    (fun p hp P _ => P.outside_hasDerivAt w y a F D hF hD hB hC hU hp hd)

end
end SKSharp.Heat
