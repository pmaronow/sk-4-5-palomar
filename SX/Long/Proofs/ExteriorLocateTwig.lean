module
public import SX.Long.Statements.Exterior
import KCompactRunLinear
import KCompactTwigIntegrate
import KCompactRunIntegrate
import KCompactChoiceSupport
import ShortMixedObservable
import SitesScalar
import SitesRestore

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Long.Proofs.LocateTwigAux
noncomputable section
open SKSharp.Heat

variable {X : Type}

mutual
  private def SF (a : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => a < r ∧ SFF r cs
  private def SFF (a : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => SF a t ∧ SFF a ts
end

private def RelT (y : X) (lower : ClockLevel) (T T' : CompactTree X) : Prop :=
  T'.labels = y ::ₘ T.labels ∧
  (∀ a b, a ≠ y → b ≠ y → a ∈ T.labels → b ∈ T.labels → T'.sharedLevel a b = T.sharedLevel a b) ∧
  (∀ a, a ≤ lower → SF a T → SF a T')

private def RelF (y : X) (lower : ClockLevel) (cs ds : CompactForest X) : Prop :=
  CompactTree.forestLabels ds = y ::ₘ CompactTree.forestLabels cs ∧
  (∀ a b z, a ≠ y → b ≠ y → CompactTree.sharedLevelForest a b z ds = CompactTree.sharedLevelForest a b z cs) ∧
  (∀ a, a ≤ lower → SFF a cs → SFF a ds)

private theorem labels_branch (r : ClockLevel) (y : X) (T : CompactTree X) :
    (CompactTree.branchAt r y T).labels = y ::ₘ T.labels := by
  simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,add_zero]
  rw [add_comm,cons_add,zero_add]

mutual
  private theorem cgT (w : CompactWeights) (y : X) (lower : ClockLevel) (T : CompactTree X)
      (f g : CompactTree X → ℝ) (h : ∀ T', RelT y lower T T' → f T' = g T') :
      T.choose w y lower f = T.choose w y lower g := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose]
      have h0 : f (.leaf (y ::ₘ A)) = g (.leaf (y ::ₘ A)) := by
        apply h
        refine ⟨rfl,fun a b _ _ _ _ => rfl,fun a _ _ => trivial⟩
      rw [h0]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      apply h
      refine ⟨labels_branch r y _,?_,?_⟩
      · intro a b _ _ ha hb
        simp only [CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
          CompactTree.labels] at ha hb ⊢
        simp [ha,hb]
      · intro a ha _
        exact ⟨lt_of_le_of_lt ha hr.1,trivial,trivial,trivial⟩
    | fork z cs =>
      rw [CompactTree.choose,CompactTree.choose]
      have hc : CompactTree.chooseChildren w y z cs (fun ds => f (.fork z ds)) =
          CompactTree.chooseChildren w y z cs (fun ds => g (.fork z ds)) := by
        apply cgF w y z cs
        intro ds ⟨h1,h2,h3⟩
        apply h
        refine ⟨h1,fun a b ha hb _ _ => h2 a b z ha hb,fun a _ ha => ⟨ha.1,h3 z le_rfl ha.2⟩⟩
      have hb : f (.fork z (.cons (.twig y) cs)) = g (.fork z (.cons (.twig y) cs)) := by
        apply h
        refine ⟨by simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.twig],?_,?_⟩
        · intro a b ha hb _ _
          simp [CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,
            CompactTree.labels,ha]
        · intro a _ ha
          exact ⟨ha.1,trivial,ha.2⟩
      rw [hc,hb]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      apply h
      refine ⟨labels_branch r y _,?_,?_⟩
      · intro a b _ _ ha hb
        simp only [CompactTree.branchAt,CompactTree.sharedLevel,CompactTree.sharedLevelForest] at ha hb ⊢
        simp only [CompactTree.labels] at ha hb
        simp [CompactTree.labels,ha,hb]
      · intro a ha hs
        exact ⟨lt_of_le_of_lt ha hr.1,⟨hr.2,hs.2⟩,trivial,trivial⟩
  termination_by structural T

  private theorem cgF (w : CompactWeights) (y : X) (lower : ClockLevel) (cs : CompactForest X)
      (f g : CompactForest X → ℝ) (h : ∀ ds, RelF y lower cs ds → f ds = g ds) :
      CompactTree.chooseChildren w y lower cs f = CompactTree.chooseChildren w y lower cs g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      rw [CompactTree.chooseChildren,CompactTree.chooseChildren]
      congr 1
      · apply cgT w y lower t
        intro t' ⟨h1,h2,h3⟩
        apply h
        refine ⟨by simp [CompactTree.forestLabels,h1],?_,fun a ha hs => ⟨h3 a ha hs.1,hs.2⟩⟩
        intro a b z ha hb
        have ea : a ∈ t'.labels ↔ a ∈ t.labels := by rw [h1,mem_cons]; simp [ha]
        have eb : b ∈ t'.labels ↔ b ∈ t.labels := by rw [h1,mem_cons]; simp [hb]
        simp only [CompactTree.sharedLevelForest,ea,eb]
        split_ifs with hab
        · exact h2 a b ha hb hab.1 hab.2
        · rfl
      · apply cgF w y lower ts
        intro ts' ⟨h1,h2,h3⟩
        apply h
        refine ⟨by simp [CompactTree.forestLabels,h1],?_,fun a ha hs => ⟨hs.1,h3 a ha hs.2⟩⟩
        intro a b z ha hb
        simp only [CompactTree.sharedLevelForest]
        split_ifs
        · rfl
        · exact h2 a b z ha hb
  termination_by structural cs
end

private theorem chooseKill (w : CompactWeights) (y : X) (l : ClockLevel) (T : CompactTree X)
    (f : CompactTree X → ℝ) (h : ∀ T', RelT y l T T' → f T' = 0) : T.choose w y l f = 0 := by
  rw [cgT w y l T f (fun _ => 0) h]
  have := T.choose_mulConst w y l 0 (fun _ => (0:ℝ))
  simpa using this

private def Dead (a b : X) (L : ClockLevel) (K : CompactTree X → ℝ) : Prop :=
  ∀ V : CompactTree X, a ∈ V.labels → b ∈ V.labels → V.sharedLevel a b ≤ L → K V = 0

private theorem dead_choose {a b y : X} {L : ClockLevel} {K : CompactTree X → ℝ}
    (hK : Dead a b L K) (hya : y ≠ a) (hyb : y ≠ b) (w : CompactWeights) (l : ClockLevel) :
    Dead a b L (fun V => V.choose w y l K) := by
  intro V ha hb hs
  apply chooseKill
  intro T' ⟨h1,h2,_⟩
  apply hK
  · rw [h1]; exact mem_cons_of_mem ha
  · rw [h1]; exact mem_cons_of_mem hb
  · rw [h2 a b (Ne.symm hya) (Ne.symm hyb) ha hb]; exact hs

private theorem dead_run {a b : X} {L : ClockLevel} {K : CompactTree X → ℝ}
    (hK : Dead a b L K) (w : CompactWeights) (l : ClockLevel) (xs : List X)
    (hx : ∀ z ∈ xs, z ≠ a ∧ z ≠ b) : Dead a b L (fun V => V.run w l xs K) := by
  induction xs with
  | nil => exact hK
  | cons x xs ih =>
    have h := dead_choose (ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)))
      (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2 w l
    exact h

mutual
  private theorem SF_le (x y : X) (a : ClockLevel) (T : CompactTree X) (h : SF a T) :
      a ≤ T.sharedLevel x y := by
    cases T with
    | leaf A =>
      change (a:ℝ) ≤ 1
      exact a.property.2
    | fork r cs =>
      exact le_of_lt (lt_of_lt_of_le h.1 (SFF_le x y r r cs h.2 le_rfl))
  termination_by structural T
  private theorem SFF_le (x y : X) (a z : ClockLevel) (cs : CompactForest X) (h : SFF a cs)
      (hz : a ≤ z) : a ≤ CompactTree.sharedLevelForest x y z cs := by
    cases cs with
    | nil => exact hz
    | cons t ts =>
      unfold CompactTree.sharedLevelForest
      split_ifs
      · exact SF_le x y a t h.1
      · exact SFF_le x y a z ts h.2 hz
  termination_by structural cs
end

private theorem SF_lt (x y : X) (a : ClockLevel) (T : CompactTree X) (h : SF a T) (h1 : (a:ℝ) < 1) :
    a < T.sharedLevel x y := by
  cases T with
  | leaf A =>
    change (a:ℝ) < 1
    exact h1
  | fork r cs =>
    exact lt_of_lt_of_le h.1 (SFF_le x y r r cs h.2 le_rfl)

mutual
  private theorem SF_fw (a : ClockLevel) (T : CompactTree X) (h : SF a T) : T.forward a := by
    cases T with
    | leaf A => trivial
    | fork r cs => exact ⟨h.1.le,SFF_fw r cs h.2⟩
  termination_by structural T
  private theorem SFF_fw (a : ClockLevel) (cs : CompactForest X) (h : SFF a cs) :
      CompactForest.forward a cs := by
    cases cs with
    | nil => trivial
    | cons t ts => exact ⟨SF_fw a t h.1,SFF_fw a ts h.2⟩
  termination_by structural cs
end

private theorem chooseFork (w : CompactWeights) (y : X) (lower z : ClockLevel) (cs : CompactForest X)
    (K : CompactTree X → ℝ) (ha : K (.fork z (.cons (.twig y) cs)) = 0)
    (hb : ∀ r ∈ Ioo lower z, K (CompactTree.branchAt r y (.fork z cs)) = 0) :
    (CompactTree.fork z cs).choose w y lower K =
      CompactTree.chooseChildren w y z cs (fun ds => K (.fork z ds)) := by
  rw [CompactTree.choose,ha,mul_zero,add_zero,setIntegral_eq_zero_of_forall_eq_zero hb,sub_zero]

private theorem swapRun (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ} (hw : w.Bounded b m)
    (hL : Measurable w.left) (hR : Measurable w.right) (x o : X) (lx ly : ClockLevel)
    (ys : List X) (A : CompactTree X) (H : CompactTree X → CompactTree X → ℝ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ a b, ‖H a b‖ ≤ C)
    (hm1 : TreeTestMeasurable (fun (r : ClockLevel) a => H a (CompactTree.branchAt r x (.twig o))))
    (hm0 : TreeTestMeasurable (fun (_ : Unit) a => H a (.leaf (x ::ₘ o ::ₘ 0)))) :
    (CompactTree.twig o).choose w x lx (fun B => A.run w ly ys (fun a => H a B)) =
      A.run w ly ys (fun a => (CompactTree.twig o).choose w x lx (fun B => H a B)) := by
  let ν := w.free.restrict (Ioc lx 1)
  let F (r : ClockLevel) (a : CompactTree X) := H a (CompactTree.branchAt r x (.twig o))
  have hI := A.run_integral_bounded ν w hw hC0 hL hR ly ys F hm1 (fun r a => hC _ _)
  have hg : TreeTestMeasurable (fun (_ : Unit) a => ∫ r, F r a ∂ν) := by
    intro S
    have h : Measurable (fun c : CompactShape.clocks S => ∫ r, F r (CompactShape.realize S c) ∂ν) :=
      ((hm1 S).stronglyMeasurable.integral_prod_left (μ := ν)).measurable
    exact h.comp measurable_snd
  have hgB (a : CompactTree X) : ‖∫ r, F r a ∂ν‖ ≤ C * ν.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun r => hC _ _)
  have hS := A.run_static_sub w hw hC0 hL hR ly ys (fun a => H a (.leaf (x ::ₘ o ::ₘ 0)))
    (fun a => ∫ r, F r a ∂ν) hm0 hg (fun a => hC _ _) hgB
  have e1 : (CompactTree.twig o).choose w x lx (fun B => A.run w ly ys (fun a => H a B)) =
      A.run w ly ys (fun a => H a (.leaf (x ::ₘ o ::ₘ 0))) - ∫ r, A.run w ly ys (F r) ∂ν := by
    rw [show CompactTree.twig o = .leaf (o ::ₘ 0) from rfl,CompactTree.choose]
    rfl
  have e2 : (fun a => (CompactTree.twig o).choose w x lx (fun B => H a B)) =
      (fun a => H a (.leaf (x ::ₘ o ::ₘ 0)) - ∫ r, F r a ∂ν) := by
    funext a
    rw [show CompactTree.twig o = .leaf (o ::ₘ 0) from rfl,CompactTree.choose]
    rfl
  rw [e1,e2,hS,← hI]

private def TriMeas (G : CompactTree X → CompactTree X → CompactTree X → ℝ) : Prop :=
  ∀ S1 S2 S3 : CompactShape X, Measurable (fun z : CompactShape.clocks S1 × CompactShape.clocks S2 ×
    CompactShape.clocks S3 => G (CompactShape.realize S1 z.1) (CompactShape.realize S2 z.2.1)
      (CompactShape.realize S3 z.2.2))

private abbrev BS (o x : X) : CompactShape X :=
  .fork (.cons (.leaf (o ::ₘ 0)) (.cons (.leaf (x ::ₘ 0)) .nil))

private theorem swapH1 (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ} (hw : w.Bounded b m)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (G : CompactTree X → CompactTree X → CompactTree X → ℝ) (hG : TriMeas G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a b c, ‖G a b c‖ ≤ C) (y o : X) (lp ly : ClockLevel) (ys : List X)
    (A B : CompactTree X) :
    (CompactTree.twig o).choose w y lp (fun Cc => A.run w ly ys (fun A2 => G A2 B Cc)) =
      A.run w ly ys (fun A2 => (CompactTree.twig o).choose w y lp (fun Cc => G A2 B Cc)) := by
  refine swapRun w hw hL hR y o lp ly ys A (fun A2 Cc => G A2 B Cc) hC0 (fun _ _ => hC _ _ _) ?_ ?_
  · intro S
    rw [← CompactShape.realize_shapeOf B]
    exact (hG S (CompactShape.shapeOf B).1 (BS o y)).comp
      (f := fun z : ClockLevel × CompactShape.clocks S =>
        (z.2,((CompactShape.shapeOf B).2,((z.1,((),((),()))) : CompactShape.clocks (BS o y)))))
      (measurable_snd.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_const)))
  · intro S
    rw [← CompactShape.realize_shapeOf B]
    exact (hG S (CompactShape.shapeOf B).1 (.leaf (y ::ₘ o ::ₘ 0))).comp
      (f := fun z : Unit × CompactShape.clocks S =>
        (z.2,((CompactShape.shapeOf B).2,(() : CompactShape.clocks (.leaf (y ::ₘ o ::ₘ 0))))))
      (measurable_snd.prodMk (measurable_const.prodMk measurable_const))

private theorem swapH2 (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ} (hw : w.Bounded b m)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (G : CompactTree X → CompactTree X → CompactTree X → ℝ) (hG : TriMeas G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a b c, ‖G a b c‖ ≤ C) (x oH y oK : X) (lp lk ly : ClockLevel) (ys : List X)
    (A : CompactTree X) :
    (CompactTree.twig oH).choose w x lp (fun B => A.run w ly ys (fun A2 =>
        (CompactTree.twig oK).choose w y lk (fun Cc => G A2 B Cc))) =
      A.run w ly ys (fun A2 => (CompactTree.twig oH).choose w x lp (fun B =>
        (CompactTree.twig oK).choose w y lk (fun Cc => G A2 B Cc))) := by
  have hK : 0 ≤ 1+b+m := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
  refine swapRun w hw hL hR x oH lp ly ys A
    (fun A2 B => (CompactTree.twig oK).choose w y lk (fun Cc => G A2 B Cc))
    (C := (1+b+m)*((CompactTree.twig oK).size:ℝ)^2*C) (by positivity)
    (fun a b' => (CompactTree.twig oK).choose_bound w hw hC0 y lk _ (fun _ _ => hC _ _ _)) ?_ ?_
  · intro S
    let F (e : ClockLevel × CompactShape.clocks S) (Cc : CompactTree X) :=
      G (CompactShape.realize S e.2) (CompactTree.branchAt e.1 x (.twig oH)) Cc
    have hF : TreeTestMeasurable F := by
      intro S3
      exact (hG S (BS oH x) S3).comp
        (f := fun z : (ClockLevel × CompactShape.clocks S) × CompactShape.clocks S3 =>
          (z.1.2,((z.1.1,((),((),()))) : CompactShape.clocks (BS oH x)),z.2))
        (measurable_fst.snd.prodMk ((measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd))
    exact hF.choose_fixed w hL hR y lk (.twig oK)
  · intro S
    let F (e : Unit × CompactShape.clocks S) (Cc : CompactTree X) :=
      G (CompactShape.realize S e.2) (.leaf (x ::ₘ oH ::ₘ 0)) Cc
    have hF : TreeTestMeasurable F := by
      intro S3
      exact (hG S (.leaf (x ::ₘ oH ::ₘ 0)) S3).comp
        (f := fun z : (Unit × CompactShape.clocks S) × CompactShape.clocks S3 =>
          (z.1.2,(() : CompactShape.clocks (.leaf (x ::ₘ oH ::ₘ 0))),z.2))
        (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd))
    exact hF.choose_fixed w hL hR y lk (.twig oK)

section Nests
variable (w : CompactWeights) (a b x y oC oH oK : X) (p q : ClockLevel)
  (G : CompactTree X → CompactTree X → CompactTree X → ℝ)

private def Grp : ℝ :=
  (CompactTree.twig oC).choose w a q (fun A1 => A1.choose w b q (fun A2 =>
    (CompactTree.twig oH).choose w x p (fun B => (CompactTree.twig oK).choose w y p (fun C => G A2 B C))))
private def LFF : ℝ :=
  (CompactTree.twig oC).choose w a q (fun A1 => (CompactTree.twig oH).choose w x p (fun B =>
    A1.choose w b q (fun A2 => (CompactTree.twig oK).choose w y p (fun C => G A2 B C))))
private def LFT : ℝ :=
  (CompactTree.twig oC).choose w a q (fun A1 => (CompactTree.twig oH).choose w x p (fun B =>
    (CompactTree.twig oK).choose w y p (fun C => A1.choose w b q (fun A2 => G A2 B C))))
private def LTF : ℝ :=
  (CompactTree.twig oH).choose w x p (fun B => (CompactTree.twig oC).choose w a q (fun A1 =>
    A1.choose w b q (fun A2 => (CompactTree.twig oK).choose w y p (fun C => G A2 B C))))
private def LTT : ℝ :=
  (CompactTree.twig oH).choose w x p (fun B => (CompactTree.twig oC).choose w a q (fun A1 =>
    (CompactTree.twig oK).choose w y p (fun C => A1.choose w b q (fun A2 => G A2 B C))))

variable [IsFiniteMeasure w.free] {bb mm : ℝ} (hw : w.Bounded bb mm)
  (hL : Measurable w.left) (hR : Measurable w.right) (hG : TriMeas G) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ a b c, ‖G a b c‖ ≤ C)
include hw hL hR hG hC0 hC

private theorem LFF_eq : LFF w a b x y oC oH oK p q G = Grp w a b x y oC oH oK p q G := by
  unfold LFF Grp
  congr 1
  funext A1
  have h := swapH2 w hw hL hR G hG hC0 hC x oH y oK p p q [b] A1
  simpa only [CompactTree.run] using h

private theorem LFT_eq : LFT w a b x y oC oH oK p q G = Grp w a b x y oC oH oK p q G := by
  unfold LFT Grp
  congr 1
  funext A1
  have h1 (B : CompactTree X) := swapH1 w hw hL hR G hG hC0 hC y oK p q [b] A1 B
  simp only [CompactTree.run] at h1
  simp only [h1]
  have h := swapH2 w hw hL hR G hG hC0 hC x oH y oK p p q [b] A1
  simpa only [CompactTree.run] using h

private theorem LTF_eq : LTF w a b x y oC oH oK p q G = Grp w a b x y oC oH oK p q G := by
  unfold LTF Grp
  have h := swapH2 w hw hL hR G hG hC0 hC x oH y oK p p q [a,b] (.twig oC)
  simpa only [CompactTree.run] using h

private theorem LTT_eq : LTT w a b x y oC oH oK p q G = Grp w a b x y oC oH oK p q G := by
  unfold LTT Grp
  have h1 (A1 B : CompactTree X) := swapH1 w hw hL hR G hG hC0 hC y oK p q [b] A1 B
  simp only [CompactTree.run] at h1
  simp only [h1]
  have h := swapH2 w hw hL hR G hG hC0 hC x oH y oK p p q [a,b] (.twig oC)
  simpa only [CompactTree.run] using h

end Nests

private theorem GR1 (w : CompactWeights) (lower q : ClockLevel) (o y : X) (a1 a2 a3 : CompactTree X)
    (K : CompactTree X → ℝ) (hK : Dead o y q K) (ho1 : o ∈ a1.labels) (ho2 : o ∉ a2.labels)
    (ho3 : o ∉ a3.labels) (hy1 : y ∉ a1.labels) (hy2 : y ∉ a2.labels) (hy3 : y ∉ a3.labels)
    (hoy : o ≠ y) :
    (CompactTree.fork q (.cons a1 (.cons a2 (.cons a3 .nil)))).choose w y lower K =
      a1.choose w y q (fun A => K (.fork q (.cons A (.cons a2 (.cons a3 .nil))))) := by
  rw [chooseFork]
  · simp only [CompactTree.chooseChildren]
    rw [chooseKill w y q a2,chooseKill w y q a3]
    · simp only [add_zero]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hoy]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hoy]
  · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
      CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,hoy]
  · intro r hr
    apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
      CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
      hoy,hr.2.le]

private theorem GR2 (w : CompactWeights) (lower q : ClockLevel) (o y : X) (a1 a2 a3 : CompactTree X)
    (K : CompactTree X → ℝ) (hK : Dead o y q K) (ho1 : o ∉ a1.labels) (ho2 : o ∈ a2.labels)
    (ho3 : o ∉ a3.labels) (hy1 : y ∉ a1.labels) (hy2 : y ∉ a2.labels) (hy3 : y ∉ a3.labels)
    (hoy : o ≠ y) :
    (CompactTree.fork q (.cons a1 (.cons a2 (.cons a3 .nil)))).choose w y lower K =
      a2.choose w y q (fun A => K (.fork q (.cons a1 (.cons A (.cons a3 .nil))))) := by
  rw [chooseFork]
  · simp only [CompactTree.chooseChildren]
    rw [chooseKill w y q a1,chooseKill w y q a3]
    · simp only [add_zero,zero_add]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,hoy]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,hoy]
  · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
      CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,hoy]
  · intro r hr
    apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
      CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
      hoy,hr.2.le]

private theorem GRP1 (w : CompactWeights) (lower q p : ClockLevel) (hqp : q ≤ p) (o y : X)
    (a1 a2 b1 b2 : CompactTree X)
    (K : CompactTree X → ℝ) (hK : Dead o y p K) (ho1 : o ∉ a1.labels) (ho2 : o ∉ a2.labels)
    (ho3 : o ∈ b1.labels) (ho4 : o ∉ b2.labels) (hy1 : y ∉ a1.labels) (hy2 : y ∉ a2.labels)
    (hy3 : y ∉ b1.labels) (hy4 : y ∉ b2.labels) (hoy : o ≠ y) :
    (CompactTree.fork q (.cons a1 (.cons a2 (.cons (.fork p (.cons b1 (.cons b2 .nil))) .nil)))).choose
      w y lower K =
      b1.choose w y p (fun B =>
        K (.fork q (.cons a1 (.cons a2 (.cons (.fork p (.cons B (.cons b2 .nil))) .nil))))) := by
  rw [chooseFork]
  · simp only [CompactTree.chooseChildren]
    rw [chooseKill w y q a1,chooseKill w y q a2,chooseFork]
    · simp only [CompactTree.chooseChildren]
      rw [chooseKill w y p b2]
      · simp only [add_zero,zero_add]
      · intro T' ⟨h1,_,_⟩
        apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
          CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy]
    · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy]
    · intro r hr
      apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
        CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
        ho4,hy4,hoy,hr.2.le]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
  · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
      CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
  · intro r hr
    apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
      CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
      ho4,hy4,hoy,hr.2.le.trans hqp]

private theorem GRP2 (w : CompactWeights) (lower q p : ClockLevel) (hqp : q ≤ p) (o y : X)
    (a1 a2 b1 b2 : CompactTree X)
    (K : CompactTree X → ℝ) (hK : Dead o y p K) (ho1 : o ∉ a1.labels) (ho2 : o ∉ a2.labels)
    (ho3 : o ∉ b1.labels) (ho4 : o ∈ b2.labels) (hy1 : y ∉ a1.labels) (hy2 : y ∉ a2.labels)
    (hy3 : y ∉ b1.labels) (hy4 : y ∉ b2.labels) (hoy : o ≠ y) :
    (CompactTree.fork q (.cons a1 (.cons a2 (.cons (.fork p (.cons b1 (.cons b2 .nil))) .nil)))).choose
      w y lower K =
      b2.choose w y p (fun B =>
        K (.fork q (.cons a1 (.cons a2 (.cons (.fork p (.cons b1 (.cons B .nil))) .nil))))) := by
  rw [chooseFork]
  · simp only [CompactTree.chooseChildren]
    rw [chooseKill w y q a1,chooseKill w y q a2,chooseFork]
    · simp only [CompactTree.chooseChildren]
      rw [chooseKill w y p b1]
      · simp only [add_zero,zero_add]
      · intro T' ⟨h1,_,_⟩
        apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
          CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy]
    · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy]
    · intro r hr
      apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
        CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
        ho4,hy4,hoy,hr.2.le]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
    · intro T' ⟨h1,_,_⟩
      apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
        CompactTree.sharedLevelForest,h1,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
  · apply hK <;> simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.sharedLevel,
      CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,ho4,hy4,hoy,hqp]
  · intro r hr
    apply hK <;> simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,
      CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.twig,ho1,hy1,ho2,hy2,ho3,hy3,
      ho4,hy4,hoy,hr.2.le.trans hqp]

end

noncomputable section
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.LongTwig

private abbrev tw (o : LongTwig.O) : LongTwig.Tree := CompactTree.twig (.inl o)

private theorem joint_eq (p q : ClockLevel) (u : Choice) :
    jointTree (j := 1) (fun _ => q, p) =
      pack p q u (tw (side u.1)) (tw (current u.2.1)) (tw (current (!u.2.1))) := by
  obtain ⟨c,h,e,f⟩ := u
  cases c <;> cases h <;> rfl

private theorem LocU (w : CompactWeights) (lower p q : ClockLevel) (u : Choice) (U V W : LongTwig.Tree)
    (k : ℕ) (b : Bool) (K : LongTwig.Tree → ℝ)
    (hK : Dead (.inl (side u.1)) (mark k b) q K)
    (hU : (.inl (side u.1) : LongTwig.X) ∈ U.labels) (hV : (.inl (side u.1) : LongTwig.X) ∉ V.labels)
    (hW : (.inl (side u.1) : LongTwig.X) ∉ W.labels)
    (yU : (mark k b : LongTwig.X) ∉ U.labels) (yV : (mark k b : LongTwig.X) ∉ V.labels)
    (yW : (mark k b : LongTwig.X) ∉ W.labels) :
    (pack p q u U V W).choose w (mark k b) lower K =
      U.choose w (mark k b) q (fun U' => K (pack p q u U' V W)) := by
  obtain ⟨c,h,e,f⟩ := u
  have hP : (.inl (side c) : LongTwig.X) ∉
      (CompactTree.fork p (.cons (if h then W else V) (.cons (if h then V else W) .nil))).labels := by
    cases h <;> simp [CompactTree.labels,CompactTree.forestLabels,hV,hW]
  have yP : (mark k b : LongTwig.X) ∉
      (CompactTree.fork p (.cons (if h then W else V) (.cons (if h then V else W) .nil))).labels := by
    cases h <;> simp [CompactTree.labels,CompactTree.forestLabels,yV,yW]
  cases c
  · exact GR1 w lower q _ _ U _ _ K hK hU (by simp [CompactTree.twig,CompactTree.labels,side]) hP yU
      (by simp [CompactTree.twig,CompactTree.labels,mark]) yP (by simp [mark])
  · exact GR2 w lower q _ _ _ U _ K hK (by simp [CompactTree.twig,CompactTree.labels,side]) hU hP
      (by simp [CompactTree.twig,CompactTree.labels,mark]) yU yP (by simp [mark])

private theorem LocV (w : CompactWeights) (lower p q : ClockLevel) (hqp : q ≤ p) (u : Choice)
    (U V W : LongTwig.Tree) (k : ℕ) (b : Bool) (K : LongTwig.Tree → ℝ)
    (hK : Dead (.inl (current u.2.1)) (mark k b) p K)
    (hU : (.inl (current u.2.1) : LongTwig.X) ∉ U.labels) (hV : (.inl (current u.2.1) : LongTwig.X) ∈ V.labels)
    (hW : (.inl (current u.2.1) : LongTwig.X) ∉ W.labels)
    (yU : (mark k b : LongTwig.X) ∉ U.labels) (yV : (mark k b : LongTwig.X) ∉ V.labels)
    (yW : (mark k b : LongTwig.X) ∉ W.labels) :
    (pack p q u U V W).choose w (mark k b) lower K =
      V.choose w (mark k b) p (fun V' => K (pack p q u U V' W)) := by
  obtain ⟨c,h,e,f⟩ := u
  dsimp only at hU hV hW hK
  have hcs : ∀ a b : Bool, (Sum.inl (current a) : LongTwig.X) ≠ Sum.inl (side b) := by
    simp [current,side]
  have hmk : ∀ o : LongTwig.O, (mark k b : LongTwig.X) ≠ Sum.inl o := by simp [mark]
  have h1 : (.inl (current h) : LongTwig.X) ∉
      (if c then CompactTree.twig (.inl (side false)) else U).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hcs,hU]
  have h2 : (.inl (current h) : LongTwig.X) ∉
      (if c then U else CompactTree.twig (.inl (side true))).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hcs,hU]
  have y1 : (mark k b : LongTwig.X) ∉
      (if c then CompactTree.twig (.inl (side false)) else U).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hmk,yU]
  have y2 : (mark k b : LongTwig.X) ∉
      (if c then U else CompactTree.twig (.inl (side true))).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hmk,yU]
  cases h
  · exact GRP1 w lower q p hqp _ _ _ _ V W K hK h1 h2 hV hW y1 y2 yV yW (by simp [mark])
  · exact GRP2 w lower q p hqp _ _ _ _ W V K hK h1 h2 hW hV y1 y2 yW yV (by simp [mark])

private theorem LocW (w : CompactWeights) (lower p q : ClockLevel) (hqp : q ≤ p) (u : Choice)
    (U V W : LongTwig.Tree) (k : ℕ) (b : Bool) (K : LongTwig.Tree → ℝ)
    (hK : Dead (.inl (current (!u.2.1))) (mark k b) p K)
    (hU : (.inl (current (!u.2.1)) : LongTwig.X) ∉ U.labels)
    (hV : (.inl (current (!u.2.1)) : LongTwig.X) ∉ V.labels)
    (hW : (.inl (current (!u.2.1)) : LongTwig.X) ∈ W.labels)
    (yU : (mark k b : LongTwig.X) ∉ U.labels) (yV : (mark k b : LongTwig.X) ∉ V.labels)
    (yW : (mark k b : LongTwig.X) ∉ W.labels) :
    (pack p q u U V W).choose w (mark k b) lower K =
      W.choose w (mark k b) p (fun W' => K (pack p q u U V W')) := by
  obtain ⟨c,h,e,f⟩ := u
  dsimp only at hU hV hW hK
  have hcs : ∀ a b : Bool, (Sum.inl (current a) : LongTwig.X) ≠ Sum.inl (side b) := by
    simp [current,side]
  have hmk : ∀ o : LongTwig.O, (mark k b : LongTwig.X) ≠ Sum.inl o := by simp [mark]
  have h1 : (.inl (current (!h)) : LongTwig.X) ∉
      (if c then CompactTree.twig (.inl (side false)) else U).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hcs,hU]
  have h2 : (.inl (current (!h)) : LongTwig.X) ∉
      (if c then U else CompactTree.twig (.inl (side true))).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hcs,hU]
  have y1 : (mark k b : LongTwig.X) ∉
      (if c then CompactTree.twig (.inl (side false)) else U).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hmk,yU]
  have y2 : (mark k b : LongTwig.X) ∉
      (if c then U else CompactTree.twig (.inl (side true))).labels := by
    cases c <;> simp [CompactTree.twig,CompactTree.labels,hmk,yU]
  cases h
  · exact GRP2 w lower q p hqp _ _ _ _ V W K hK h1 h2 hV hW y1 y2 yV yW (by simp [mark])
  · exact GRP1 w lower q p hqp _ _ _ _ W V K hK h1 h2 hW hV y1 y2 yW yV (by simp [mark])

open SKSharp.Heat.Sites SKSharp.Heat.CompactRow Cavity UpperFlank SKUpper

private def Good (i j : ℕ) (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) : Prop :=
  SF q U ∧ SF p V ∧ SF p W ∧
  (∀ x, x ∈ U.labels ↔ x = .inl (side u.1) ∨ x = mark i u.2.2.1 ∨ x = mark j u.2.2.2) ∧
  (∀ x, x ∈ V.labels ↔ x = .inl (current u.2.1) ∨ x = mark i (!u.2.2.1)) ∧
  (∀ x, x ∈ W.labels ↔ x = .inl (current (!u.2.1)) ∨ x = mark j (!u.2.2.2))

private def P0 (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ) (q : Level)
    (i j : ℕ) (T : LongTwig.Tree) : ℝ :=
  scalarFactor Q D.profile.val (pair (current false) (current true)) {i,j} T *
    clippedProductMoment D ht D.profile.val (LongTwig.seed D H q) {i,j} T

private theorem SF_pack (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (hq0 : 0 < q)
    (hqp : q < p) (hU : SF q U) (hV : SF p V) (hW : SF p W) : SF 0 (pack p q u U V W) := by
  obtain ⟨c,h,e,f⟩ := u
  cases c <;> cases h
  · exact ⟨hq0,hU,trivial,⟨hqp,hV,hW,trivial⟩,trivial⟩
  · exact ⟨hq0,hU,trivial,⟨hqp,hW,hV,trivial⟩,trivial⟩
  · exact ⟨hq0,trivial,hU,⟨hqp,hV,hW,trivial⟩,trivial⟩
  · exact ⟨hq0,trivial,hU,⟨hqp,hW,hV,trivial⟩,trivial⟩

private theorem payoff_eq (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (hq0 : 0 < q)
    (hqp : q < p) (hU : SF q U) (hV : SF p V) (hW : SF p W) :
    payoff D ht Q H q i j (pack p q u U V W) = P0 D ht Q H q i j (pack p q u U V W) := by
  unfold payoff P0
  rw [clippedProductMoment_eq D ht (LongTwig.seed D H q) {i,j} _
    (SF_fw 0 _ (SF_pack u p q U V W hq0 hqp hU hV hW))]

private theorem SLU (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (k : ℕ) (b : Bool)
    (ha : (.inl (side u.1) : LongTwig.X) ∈ U.labels) (hb : (mark k b : LongTwig.X) ∈ U.labels) :
    (pack p q u U V W).sharedLevel (.inl (side u.1)) (mark k b) =
      U.sharedLevel (.inl (side u.1)) (mark k b) := by
  obtain ⟨c,h,e,f⟩ := u
  dsimp only at ha hb ⊢
  have hsd : ∀ a b' : Bool, (Sum.inl (side a) : LongTwig.X) = Sum.inl (side b') ↔ a = b' := by
    simp [side]
  cases c <;> simp [pack,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,
    CompactTree.twig,ha,hb,hsd]

private theorem SLV (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (k : ℕ) (b : Bool)
    (a : Bool) (hU : (.inl (current a) : LongTwig.X) ∉ U.labels)
    (hV : (.inl (current a) : LongTwig.X) ∈ V.labels) (hb : (mark k b : LongTwig.X) ∈ V.labels)
    (hW : (.inl (current a) : LongTwig.X) ∉ W.labels) :
    (pack p q u U V W).sharedLevel (.inl (current a)) (mark k b) =
      V.sharedLevel (.inl (current a)) (mark k b) := by
  obtain ⟨c,h,e,f⟩ := u
  have hcs : ∀ a' b' : Bool, (Sum.inl (current a') : LongTwig.X) ≠ Sum.inl (side b') := by
    simp [current,side]
  cases c <;> cases h <;> simp [pack,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,hU,hV,hW,hb,hcs]

private theorem SLW (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (k : ℕ) (b : Bool)
    (a : Bool) (hU : (.inl (current a) : LongTwig.X) ∉ U.labels)
    (hV : (.inl (current a) : LongTwig.X) ∉ V.labels) (hb : (mark k b : LongTwig.X) ∈ W.labels)
    (hW : (.inl (current a) : LongTwig.X) ∈ W.labels) :
    (pack p q u U V W).sharedLevel (.inl (current a)) (mark k b) =
      W.sharedLevel (.inl (current a)) (mark k b) := by
  obtain ⟨c,h,e,f⟩ := u
  have hcs : ∀ a' b' : Bool, (Sum.inl (current a') : LongTwig.X) ≠ Sum.inl (side b') := by
    simp [current,side]
  cases c <;> cases h <;> simp [pack,CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,hU,hV,hW,hb,hcs]

private theorem SLsplit (u : Choice) (p q : ClockLevel) (U V W : LongTwig.Tree) (k : ℕ)
    (h1 : ¬((mark k false : LongTwig.X) ∈ U.labels ∧ (mark k true : LongTwig.X) ∈ U.labels))
    (h2 : ¬((mark k false : LongTwig.X) ∈ V.labels ∧ (mark k true : LongTwig.X) ∈ V.labels))
    (h3 : ¬((mark k false : LongTwig.X) ∈ W.labels ∧ (mark k true : LongTwig.X) ∈ W.labels))
    (h4 : ¬((mark k false : LongTwig.X) ∈ V.labels ∧ (mark k true : LongTwig.X) ∈ W.labels))
    (h5 : ¬((mark k false : LongTwig.X) ∈ W.labels ∧ (mark k true : LongTwig.X) ∈ V.labels)) :
    (pack p q u U V W).sharedLevel (mark k false) (mark k true) = q := by
  obtain ⟨c,h,e,f⟩ := u
  have hmk : ∀ (b : Bool) (o : LongTwig.O), (mark k b : LongTwig.X) ≠ Sum.inl o := by simp [mark]
  have e1 : ¬((mark k false : LongTwig.X) ∈ CompactTree.forestLabels (.cons (if h then W else V)
      (.cons (if h then V else W) .nil)) ∧ (mark k true : LongTwig.X) ∈
      CompactTree.forestLabels (.cons (if h then W else V) (.cons (if h then V else W) .nil))) := by
    cases h <;> simp only [CompactTree.forestLabels,add_zero,Multiset.mem_add] <;>
      tauto
  cases c <;> simp only [pack] <;> simp [CompactTree.sharedLevel,CompactTree.sharedLevelForest,
    CompactTree.labels,CompactTree.twig,hmk,h1,e1]

private theorem final_eq (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (hij : i ≠ j) (u : Choice) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p)
    (hp1 : (p:ℝ) < 1) (U V W : LongTwig.Tree) (hg : Good i j u p q U V W) :
    (if assigned i j u p q (pack p q u U V W) then
      clockGateProduct (hardClockGate p) (offGates LongTwig.O i j) (pack p q u U V W) *
        payoff D ht Q H q i j (pack p q u U V W) else 0) = P0 D ht Q H q i j (pack p q u U V W) := by
  obtain ⟨hU,hV,hW,lU,lV,lW⟩ := hg
  have hq1 : (q:ℝ) < 1 := lt_trans (show (q:ℝ) < p from hqp) hp1
  have hji : j ≠ i := Ne.symm hij
  rw [← payoff_eq D ht Q H i j u p q U V W hq0 hqp hU hV hW]
  obtain ⟨c,h,e,f⟩ := u
  dsimp only at lU lV lW
  have hA : assigned i j (c,h,e,f) p q (pack p q (c,h,e,f) U V W) := by
    dsimp only [assigned]
    refine ⟨?_,?_,?_,?_⟩
    · rw [SLU (c,h,e,f) p q U V W i e (by simp [lU]) (by simp [lU])]
      exact SF_lt _ _ q U hU hq1
    · rw [SLU (c,h,e,f) p q U V W j f (by simp [lU]) (by simp [lU])]
      exact SF_lt _ _ q U hU hq1
    · rw [SLV (c,h,e,f) p q U V W i (!e) h (by simp [lU,side,current,mark]) (by simp [lV])
        (by simp [lV]) (by simp [lW,current,mark])]
      exact SF_lt _ _ p V hV hp1
    · rw [SLW (c,h,e,f) p q U V W j (!f) (!h) (by simp [lU,side,current,mark])
        (by simp [lV,current,mark]) (by simp [lW]) (by simp [lW])]
      exact SF_lt _ _ p W hW hp1
  have gi : (pack p q (c,h,e,f) U V W).sharedLevel (mark i false) (mark i true) = q := by
    apply SLsplit <;> cases e <;> simp [lU,lV,lW,mark,hij,side,current]
  have gj : (pack p q (c,h,e,f) U V W).sharedLevel (mark j false) (mark j true) = q := by
    apply SLsplit <;> cases f <;> simp [lU,lV,lW,mark,hji,side,current]
  have hpq : q ≠ p := ne_of_lt hqp
  have hG : clockGateProduct (hardClockGate p) (offGates LongTwig.O i j) (pack p q (c,h,e,f) U V W) = 1 := by
    simp [clockGateProduct,offGates,clockGateFactor,pairClockGate,gi,gj,hardClockGate,hpq]
  simp only [hA,↓reduceIte,hG,one_mul]

private theorem seed_bound (D : Trial) (H : ℝ) (q : Level) :
    ∀ w, ‖LongTwig.seed D H q w‖ ≤ |H| + |clipMeanAt D H q| := by
  intro w
  rw [Real.norm_eq_abs]
  unfold LongTwig.seed centeredPairClipAt
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  unfold SKUpper.clip
  exact abs_le.mpr ⟨le_max_of_le_left (neg_le_neg (le_abs_self H)),
    max_le (neg_le_abs H) ((min_le_left _ _).trans (le_abs_self H))⟩

private theorem P0_adm (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ) (q : Level)
    (i j : ℕ) : Admissible (P0 D ht Q H q i j) :=
  (scalar_admissible Q D.profile.val (pair (current false) (current true))
    (fun w => (pair_abs _ _ w).le) {i,j}).mul
  (clippedProductMoment_admissible D ht D.profile.val (LongTwig.seed D H q)
    (add_nonneg (abs_nonneg H) (abs_nonneg (clipMeanAt D H q))) (seed_bound D H q) {i,j})

private abbrev lf (o : LongTwig.O) : CompactShape LongTwig.X := .leaf ((Sum.inl o : LongTwig.X) ::ₘ 0)

private theorem pay_meas (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (u : Choice) (p q : ClockLevel) :
    TriMeas (fun U V W => P0 D ht Q H q i j (pack p q u U V W)) := by
  have hP := (P0_adm D ht Q H q i j).meas
  intro S1 S2 S3
  obtain ⟨c,h,e,f⟩ := u
  cases c <;> cases h
  · let S : CompactShape LongTwig.X :=
      .fork (.cons S1 (.cons (lf (side true)) (.cons (.fork (.cons S2 (.cons S3 .nil))) .nil)))
    let g : CompactShape.clocks S1 × CompactShape.clocks S2 × CompactShape.clocks S3 →
        CompactShape.clocks S := fun z => (q,(z.1,((),((p,(z.2.1,(z.2.2,()))),()))))
    have hg : Measurable g :=
      measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk ((measurable_const.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))).prodMk measurable_const)))
    have e : ∀ z, pack p q (false,false,e,f) (CompactShape.realize S1 z.1) (CompactShape.realize S2 z.2.1)
        (CompactShape.realize S3 z.2.2) = CompactShape.realize S (g z) := fun z => rfl
    simp only [e]
    exact (hP S).comp hg
  · let S : CompactShape LongTwig.X :=
      .fork (.cons S1 (.cons (lf (side true)) (.cons (.fork (.cons S3 (.cons S2 .nil))) .nil)))
    let g : CompactShape.clocks S1 × CompactShape.clocks S2 × CompactShape.clocks S3 →
        CompactShape.clocks S := fun z => (q,(z.1,((),((p,(z.2.2,(z.2.1,()))),()))))
    have hg : Measurable g :=
      measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk ((measurable_const.prodMk
        (measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_const))).prodMk measurable_const)))
    have e : ∀ z, pack p q (false,true,e,f) (CompactShape.realize S1 z.1) (CompactShape.realize S2 z.2.1)
        (CompactShape.realize S3 z.2.2) = CompactShape.realize S (g z) := fun z => rfl
    simp only [e]
    exact (hP S).comp hg
  · let S : CompactShape LongTwig.X :=
      .fork (.cons (lf (side false)) (.cons S1 (.cons (.fork (.cons S2 (.cons S3 .nil))) .nil)))
    let g : CompactShape.clocks S1 × CompactShape.clocks S2 × CompactShape.clocks S3 →
        CompactShape.clocks S := fun z => (q,((),(z.1,((p,(z.2.1,(z.2.2,()))),()))))
    have hg : Measurable g :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk ((measurable_const.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))).prodMk measurable_const)))
    have e : ∀ z, pack p q (true,false,e,f) (CompactShape.realize S1 z.1) (CompactShape.realize S2 z.2.1)
        (CompactShape.realize S3 z.2.2) = CompactShape.realize S (g z) := fun z => rfl
    simp only [e]
    exact (hP S).comp hg
  · let S : CompactShape LongTwig.X :=
      .fork (.cons (lf (side false)) (.cons S1 (.cons (.fork (.cons S3 (.cons S2 .nil))) .nil)))
    let g : CompactShape.clocks S1 × CompactShape.clocks S2 × CompactShape.clocks S3 →
        CompactShape.clocks S := fun z => (q,((),(z.1,((p,(z.2.2,(z.2.1,()))),()))))
    have hg : Measurable g :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk ((measurable_const.prodMk
        (measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_const))).prodMk measurable_const)))
    have e : ∀ z, pack p q (true,true,e,f) (CompactShape.realize S1 z.1) (CompactShape.realize S2 z.2.1)
        (CompactShape.realize S3 z.2.2) = CompactShape.realize S (g z) := fun z => rfl
    simp only [e]
    exact (hP S).comp hg

private theorem deadA1 (i j : ℕ) (u : Choice) (p q : ClockLevel) (G : LongTwig.Tree → ℝ) :
    Dead (.inl (side u.1)) (mark i u.2.2.1) q (fun V => if assigned i j u p q V then G V else 0) := by
  intro V _ _ hs
  simp only [ite_eq_right_iff]
  intro hA
  exact absurd hA.1 (not_lt.mpr hs)

private theorem deadA2 (i j : ℕ) (u : Choice) (p q : ClockLevel) (G : LongTwig.Tree → ℝ) :
    Dead (.inl (side u.1)) (mark j u.2.2.2) q (fun V => if assigned i j u p q V then G V else 0) := by
  intro V _ _ hs
  simp only [ite_eq_right_iff]
  intro hA
  exact absurd hA.2.1 (not_lt.mpr hs)

private theorem deadA3 (i j : ℕ) (u : Choice) (p q : ClockLevel) (G : LongTwig.Tree → ℝ) :
    Dead (.inl (current u.2.1)) (mark i (!u.2.2.1)) p
      (fun V => if assigned i j u p q V then G V else 0) := by
  intro V _ _ hs
  simp only [ite_eq_right_iff]
  intro hA
  exact absurd hA.2.2.1 (not_lt.mpr hs)

private theorem deadA4 (i j : ℕ) (u : Choice) (p q : ClockLevel) (G : LongTwig.Tree → ℝ) :
    Dead (.inl (current (!u.2.1))) (mark j (!u.2.2.2)) p
      (fun V => if assigned i j u p q V then G V else 0) := by
  intro V _ _ hs
  simp only [ite_eq_right_iff]
  intro hA
  exact absurd hA.2.2.2 (not_lt.mpr hs)

private theorem grouped_eq (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (u : Choice) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p) :
    grouped D ht Q H i j u p q =
      Grp (CompactWeights.ofFree D.s (freeMeasure D)) (mark i u.2.2.1) (mark j u.2.2.2)
        (mark i (!u.2.2.1)) (mark j (!u.2.2.2)) (.inl (side u.1)) (.inl (current u.2.1))
        (.inl (current (!u.2.1))) p q (fun U V W => P0 D ht Q H q i j (pack p q u U V W)) := by
  unfold grouped Grp
  simp only [CompactTree.run]
  apply cgT
  rintro A1 ⟨-,-,s1⟩
  apply cgT
  rintro A2 ⟨-,-,s2⟩
  apply cgT
  rintro B ⟨-,-,s3⟩
  apply cgT
  rintro C ⟨-,-,s4⟩
  exact payoff_eq D ht Q H i j u p q A2 B C hq0 hqp (s2 q le_rfl (s1 q le_rfl trivial))
    (s3 p le_rfl trivial) (s4 p le_rfl trivial)

private theorem lit_FF (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (hij : i ≠ j) (c h : Bool) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p)
    (hp1 : (p:ℝ) < 1) :
    literal D ht Q H i j (c,h,false,false) p q =
      LFF (CompactWeights.ofFree D.s (freeMeasure D)) (mark i false) (mark j false)
        (mark i true) (mark j true) (.inl (side c)) (.inl (current h)) (.inl (current (!h))) p q
        (fun U V W => P0 D ht Q H q i j (pack p q (c,h,false,false) U V W)) := by
  have hji : j ≠ i := Ne.symm hij
  unfold literal LFF
  rw [joint_eq p q (c,h,false,false)]
  simp only [marks,List.cons_append,List.nil_append,CompactTree.run]
  rw [LocU _ 0 p q _ _ _ _ i false]
  apply cgT
  rintro A1 ⟨lA1,-,sA1⟩
  rw [LocV _ 0 p q hqp.le _ _ _ _ i true]
  apply cgT
  rintro B ⟨lB,-,sB⟩
  rw [LocU _ 0 p q _ _ _ _ j false]
  apply cgT
  rintro A2 ⟨lA2,-,sA2⟩
  rw [LocW _ 0 p q hqp.le _ _ _ _ j true]
  apply cgT
  rintro C ⟨lC,-,sC⟩
  · refine final_eq D ht Q H i j hij _ p q hq0 hqp hp1 A2 B C
      ⟨sA2 q le_rfl (sA1 q le_rfl trivial),sB p le_rfl trivial,sC p le_rfl trivial,?_,?_,?_⟩ <;>
    intro x <;> simp [lA1,lA2,lB,lC,CompactTree.twig,CompactTree.labels] <;> tauto
  all_goals repeat' apply dead_choose
  all_goals first
    | exact deadA1 i j _ p q _
    | exact deadA2 i j _ p q _
    | exact deadA3 i j _ p q _
    | exact deadA4 i j _ p q _
    | simp [*,CompactTree.twig,CompactTree.labels,side,current,mark]

private theorem lit_FT (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (hij : i ≠ j) (c h : Bool) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p)
    (hp1 : (p:ℝ) < 1) :
    literal D ht Q H i j (c,h,false,true) p q =
      LFT (CompactWeights.ofFree D.s (freeMeasure D)) (mark i false) (mark j true)
        (mark i true) (mark j false) (.inl (side c)) (.inl (current h)) (.inl (current (!h))) p q
        (fun U V W => P0 D ht Q H q i j (pack p q (c,h,false,true) U V W)) := by
  have hji : j ≠ i := Ne.symm hij
  unfold literal LFT
  rw [joint_eq p q (c,h,false,true)]
  simp only [marks,List.cons_append,List.nil_append,CompactTree.run]
  rw [LocU _ 0 p q _ _ _ _ i false]
  apply cgT
  rintro A1 ⟨lA1,-,sA1⟩
  rw [LocV _ 0 p q hqp.le _ _ _ _ i true]
  apply cgT
  rintro B ⟨lB,-,sB⟩
  rw [LocW _ 0 p q hqp.le _ _ _ _ j false]
  apply cgT
  rintro C ⟨lC,-,sC⟩
  rw [LocU _ 0 p q _ _ _ _ j true]
  apply cgT
  rintro A2 ⟨lA2,-,sA2⟩
  · refine final_eq D ht Q H i j hij _ p q hq0 hqp hp1 A2 B C
      ⟨sA2 q le_rfl (sA1 q le_rfl trivial),sB p le_rfl trivial,sC p le_rfl trivial,?_,?_,?_⟩ <;>
    intro x <;> simp [lA1,lA2,lB,lC,CompactTree.twig,CompactTree.labels] <;> tauto
  all_goals repeat' apply dead_choose
  all_goals first
    | exact deadA1 i j _ p q _
    | exact deadA2 i j _ p q _
    | exact deadA3 i j _ p q _
    | exact deadA4 i j _ p q _
    | simp [*,CompactTree.twig,CompactTree.labels,side,current,mark]

private theorem lit_TF (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (hij : i ≠ j) (c h : Bool) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p)
    (hp1 : (p:ℝ) < 1) :
    literal D ht Q H i j (c,h,true,false) p q =
      LTF (CompactWeights.ofFree D.s (freeMeasure D)) (mark i true) (mark j false)
        (mark i false) (mark j true) (.inl (side c)) (.inl (current h)) (.inl (current (!h))) p q
        (fun U V W => P0 D ht Q H q i j (pack p q (c,h,true,false) U V W)) := by
  have hji : j ≠ i := Ne.symm hij
  unfold literal LTF
  rw [joint_eq p q (c,h,true,false)]
  simp only [marks,List.cons_append,List.nil_append,CompactTree.run]
  rw [LocV _ 0 p q hqp.le _ _ _ _ i false]
  apply cgT
  rintro B ⟨lB,-,sB⟩
  rw [LocU _ 0 p q _ _ _ _ i true]
  apply cgT
  rintro A1 ⟨lA1,-,sA1⟩
  rw [LocU _ 0 p q _ _ _ _ j false]
  apply cgT
  rintro A2 ⟨lA2,-,sA2⟩
  rw [LocW _ 0 p q hqp.le _ _ _ _ j true]
  apply cgT
  rintro C ⟨lC,-,sC⟩
  · refine final_eq D ht Q H i j hij _ p q hq0 hqp hp1 A2 B C
      ⟨sA2 q le_rfl (sA1 q le_rfl trivial),sB p le_rfl trivial,sC p le_rfl trivial,?_,?_,?_⟩ <;>
    intro x <;> simp [lA1,lA2,lB,lC,CompactTree.twig,CompactTree.labels] <;> tauto
  all_goals repeat' apply dead_choose
  all_goals first
    | exact deadA1 i j _ p q _
    | exact deadA2 i j _ p q _
    | exact deadA3 i j _ p q _
    | exact deadA4 i j _ p q _
    | simp [*,CompactTree.twig,CompactTree.labels,side,current,mark]

private theorem lit_TT (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m) (H : ℝ)
    (i j : ℕ) (hij : i ≠ j) (c h : Bool) (p q : ClockLevel) (hq0 : 0 < q) (hqp : q < p)
    (hp1 : (p:ℝ) < 1) :
    literal D ht Q H i j (c,h,true,true) p q =
      LTT (CompactWeights.ofFree D.s (freeMeasure D)) (mark i true) (mark j true)
        (mark i false) (mark j false) (.inl (side c)) (.inl (current h)) (.inl (current (!h))) p q
        (fun U V W => P0 D ht Q H q i j (pack p q (c,h,true,true) U V W)) := by
  have hji : j ≠ i := Ne.symm hij
  unfold literal LTT
  rw [joint_eq p q (c,h,true,true)]
  simp only [marks,List.cons_append,List.nil_append,CompactTree.run]
  rw [LocV _ 0 p q hqp.le _ _ _ _ i false]
  apply cgT
  rintro B ⟨lB,-,sB⟩
  rw [LocU _ 0 p q _ _ _ _ i true]
  apply cgT
  rintro A1 ⟨lA1,-,sA1⟩
  rw [LocW _ 0 p q hqp.le _ _ _ _ j false]
  apply cgT
  rintro C ⟨lC,-,sC⟩
  rw [LocU _ 0 p q _ _ _ _ j true]
  apply cgT
  rintro A2 ⟨lA2,-,sA2⟩
  · refine final_eq D ht Q H i j hij _ p q hq0 hqp hp1 A2 B C
      ⟨sA2 q le_rfl (sA1 q le_rfl trivial),sB p le_rfl trivial,sC p le_rfl trivial,?_,?_,?_⟩ <;>
    intro x <;> simp [lA1,lA2,lB,lC,CompactTree.twig,CompactTree.labels] <;> tauto
  all_goals repeat' apply dead_choose
  all_goals first
    | exact deadA1 i j _ p q _
    | exact deadA2 i j _ p q _
    | exact deadA3 i j _ p q _
    | exact deadA4 i j _ p q _
    | simp [*,CompactTree.twig,CompactTree.labels,side,current,mark]

theorem main : LongTwig.TwigLocalizationStatement := by
  intro D ht _ _ m Q H i j hij u p q hq0 hqp hp1
  have hp1' : (p:ℝ) < 1 := hp1
  obtain ⟨c,h,e,f⟩ := u
  let _ : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure (CompactWeights.ofFree D.s (freeMeasure D)).free :=
    inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  obtain ⟨C,hC0,hCb⟩ := (P0_adm D ht Q H q i j).bdd
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  have hL := CompactWeights.ofFree_left_measurable D.s (freeMeasure D)
  have hR := CompactWeights.ofFree_right_measurable D.s (freeMeasure D)
  have hG := pay_meas D ht Q H i j (c,h,e,f) p q
  rw [grouped_eq D ht Q H i j _ p q hq0 hqp]
  cases e <;> cases f
  · rw [lit_FF D ht Q H i j hij c h p q hq0 hqp hp1']
    exact LFF_eq _ _ _ _ _ _ _ _ p q _ hw hL hR hG hC0 (fun _ _ _ => hCb _)
  · rw [lit_FT D ht Q H i j hij c h p q hq0 hqp hp1']
    exact LFT_eq _ _ _ _ _ _ _ _ p q _ hw hL hR hG hC0 (fun _ _ _ => hCb _)
  · rw [lit_TF D ht Q H i j hij c h p q hq0 hqp hp1']
    exact LTF_eq _ _ _ _ _ _ _ _ p q _ hw hL hR hG hC0 (fun _ _ _ => hCb _)
  · rw [lit_TT D ht Q H i j hij c h p q hq0 hqp hp1']
    exact LTT_eq _ _ _ _ _ _ _ _ p q _ hw hL hR hG hC0 (fun _ _ _ => hCb _)

end
end SKSharp.Long.Proofs.LocateTwigAux

namespace SKSharp.Long.Proofs

public theorem ExteriorLocateTwig : SKSharp.Long.Exterior.LocateTwigStatement :=
  LocateTwigAux.main

end SKSharp.Long.Proofs
