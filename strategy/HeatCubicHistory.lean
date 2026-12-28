module
public import HeatCubicRunActual
public import HeatCubicPrescribedPrice
public import HeatCombPrefix

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path FourPapersCommon CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O Z : Type} (D : Trial)

structure HistoryFactor (Z O : Type) where
  left : O
  right : O
  clock : Z → Level
  width : ℝ

def HistoryFactor.value (F : HistoryFactor Z O) (x : Z) (z : O → Configuration D.N) : ℝ :=
  (overlap D.N (z F.left) (z F.right)-expectedSelfOverlap D (F.clock x))/F.width

def ordinaryHistory {m : ℕ} (F : Fin m → HistoryFactor Z O) (x : Z) (z : O → Configuration D.N) : ℝ :=
  ∏ i,HistoryFactor.value D (F i) x z

def screenedHistory {m : ℕ} (F : Fin m → HistoryFactor Z O) (b : ℝ) (x : Z) (z : O → Configuration D.N) : ℝ :=
  ∏ i,SKUpper.clip b (HistoryFactor.value D (F i) x z)

theorem HistoryFactor.value_measurable [MeasurableSpace Z] (F : HistoryFactor Z O) (hF : Measurable F.clock)
    (z : O→ Configuration D.N) : Measurable (fun x => HistoryFactor.value D F x z) := by
  have hm : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact (measurable_const.sub (hm.measurable.comp hF)).div_const _

theorem screenedHistory_measurable [MeasurableSpace Z] {m : ℕ} (F : Fin m → HistoryFactor Z O)
    (hF : ∀ i,Measurable (F i).clock) (b : ℝ) (z : O → Configuration D.N) :
    Measurable (fun x => screenedHistory D F b x z) := by
  have hClip : Continuous (SKUpper.clip b) := continuous_const.max (continuous_const.min continuous_id)
  exact Finset.measurable_prod _ (fun i _ => hClip.measurable.comp ((F i).value_measurable D (hF i) z))

theorem HistoryFactor.value_abs_le (F : HistoryFactor Z O) {a : ℝ} (ha : 0<a) (hF : a≤F.width)
    (x : Z) (z : O→ Configuration D.N) : |HistoryFactor.value D F x z|≤2/a := by
  have h₁ := SpinGlass.Targets.abs_overlap_le_one D.positiveSize (z F.left) (z F.right)
  obtain ⟨h₀,h₂⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) (F.clock x)
  unfold HistoryFactor.value
  rw [abs_div,abs_of_nonneg (ha.le.trans hF)]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (ha.le.trans hF)).trans
    (div_le_div_of_nonneg_left zero_le_two ha hF)
  change 0≤expectedSelfOverlap D (F.clock x) at h₀
  change expectedSelfOverlap D (F.clock x)≤1 at h₂
  rw [abs_of_nonneg h₀]
  exact (add_le_add h₁ h₂).trans_eq (by norm_num)

theorem ordinaryHistory_abs_le {m : ℕ} (F : Fin m → HistoryFactor Z O) {a : ℝ}
    (ha : 0<a) (hF : ∀ i,a≤(F i).width) (x : Z) (z : O → Configuration D.N) :
    |ordinaryHistory D F x z|≤(2/a)^m := by
  unfold ordinaryHistory
  rw [Finset.abs_prod,←show (∏ _i : Fin m, (2/a:ℝ))=(2/a)^m by simp [div_pow]]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (F i).value_abs_le D ha (hF i) x z)

theorem screenedHistory_abs_le {m : ℕ} (F : Fin m → HistoryFactor Z O) {b : ℝ}
    (hb : 0≤b) (x : Z) (z : O → Configuration D.N) :
    |screenedHistory D F b x z|≤b^m := by
  unfold screenedHistory
  rw [Finset.abs_prod,←show (∏ _i : Fin m, b)=b^m by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => clip_abs_bound hb)

theorem screenedHistory_abs_le_original_cap {m : ℕ} (F : Fin m → HistoryFactor Z O)
    {a b : ℝ} (ha : 0<a) (hF : ∀ i,a≤(F i).width) (hb : 0≤b) (x : Z) (z : O → Configuration D.N) :
    |screenedHistory D F b x z|≤(2/a)^m := by
  unfold screenedHistory
  rw [Finset.abs_prod,←show (∏ _i : Fin m, (2/a:ℝ))=(2/a)^m by simp [div_pow]]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    (clip_abs_le_input hb).trans ((F i).value_abs_le D ha (hF i) x z))

theorem screenedHistory_exterior {m : ℕ} (F : Fin m → HistoryFactor Z O) (b : ℝ)
    (E : Finset (Name O)) (hL : ∀ i, (Sum.inl (F i).left : Name O)∈E)
    (hR : ∀ i, (Sum.inl (F i).right : Name O)∈E) :
    ∀ (x : Z) (u v : Name O → Configuration D.N), (∀ z∈E,u z=v z) →
      screenedHistory D F b x (old u)=screenedHistory D F b x (old v) := by
  intro x u v he
  unfold screenedHistory
  apply Finset.prod_congr rfl
  intro i _
  change SKUpper.clip b ((overlap D.N (u (Sum.inl (F i).left)) (u (Sum.inl (F i).right))-
    expectedSelfOverlap D ((F i).clock x))/(F i).width)=_
  rw [he _ (hL i),he _ (hR i)]
  rfl

end
end SKSharp.Heat.Sites
