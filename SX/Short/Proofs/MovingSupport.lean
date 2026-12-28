module
public import SX.Short.Statements.MovingPlacement
import KSpineOutsideSupport
import KSpineOutsideTrim
import SitesSupport
import KSitesSpineProjection
import KCompactRetimingTrim
import KCompactTrialClock
import KSpineShapePlug
import KChoiceFrameMeas
import KCompactClockGate
import KSitesImageClock
import SpineSupport
import KCompactWindowFrame

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Short.Proofs
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Scalar SKSharp.MovingPlacement

private theorem atomless {s n} (x : ShortCase s n) (q : ClockLevel) :
    (nativeScalarWeights (imageProfile x.D) x.D.s).free {q} = 0 := by
  have mass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  change parisiFreeMeasure (imageProfile x.D) x.D.s {q} = 0
  rw [← mass.2.2.1]
  exact mass.2.2.2.2.2.1 q

section Generic
variable {X : Type}

mutual
  private def fk : CompactTree X → Multiset ClockLevel
    | .leaf _ => 0
    | .fork q cs => q ::ₘ fkF cs
  private def fkF : CompactForest X → Multiset ClockLevel
    | .nil => 0
    | .cons t ts => fk t + fkF ts
end

private def New (E : Finset ClockLevel) (A B : Multiset ClockLevel) : Prop :=
  A = B ∨ ∃ z ∉ E, A = z ::ₘ B

private theorem New.refl (E : Finset ClockLevel) (A : Multiset ClockLevel) : New E A A := .inl rfl

private theorem New.add_left {E : Finset ClockLevel} {A B : Multiset ClockLevel} (h : New E A B)
    (C : Multiset ClockLevel) : New E (C + A) (C + B) := by
  rcases h with rfl|⟨z,hz,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨z,hz,by rw [Multiset.add_cons]⟩

private theorem New.add_right {E : Finset ClockLevel} {A B : Multiset ClockLevel} (h : New E A B)
    (C : Multiset ClockLevel) : New E (A + C) (B + C) := by
  rw [add_comm A,add_comm B]; exact h.add_left C

private theorem New.cons {E : Finset ClockLevel} {A B : Multiset ClockLevel} (h : New E A B)
    (q : ClockLevel) : New E (q ::ₘ A) (q ::ₘ B) := by
  rcases h with rfl|⟨z,hz,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨z,hz,Multiset.cons_swap _ _ _⟩

private theorem ae_notMem (w : CompactWeights) (hw : ∀ q, w.free {q} = 0) (E : Finset ClockLevel) :
    ∀ᵐ z ∂w.free, z ∉ E := by
  apply (measure_eq_zero_iff_ae_notMem).mp
  rw [← Set.biUnion_of_singleton (E : Set ClockLevel)]
  exact (measure_biUnion_null_iff E.countable_toSet).2 (fun q _ => hw q)

private theorem labels_branch (z : ClockLevel) (x : X) (T : CompactTree X) :
    (CompactTree.branchAt z x T).labels = x ::ₘ T.labels := by
  simp only [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,
    add_zero,Multiset.add_cons]

private theorem fk_branch (z : ClockLevel) (x : X) (T : CompactTree X) :
    fk (CompactTree.branchAt z x T) = z ::ₘ fk T := by
  simp only [CompactTree.branchAt,fk,fkF,CompactTree.twig,add_zero]

variable (keep : X → Prop) (x : X) (E : Finset ClockLevel)

private def SupT (a : ClockLevel) (T U : CompactTree X) : Prop :=
  U.orderedForks ∧ (Sites.Before a T → Sites.Before a U) ∧ U.trimKeep keep = T.trimKeep keep ∧
    U.labels = x ::ₘ T.labels ∧ New E (fk U) (fk T)

private def SupF (a : ClockLevel) (L U : CompactForest X) : Prop :=
  CompactTree.orderedForest a U ∧ U.trimKeep keep = L.trimKeep keep ∧
    CompactTree.forestLabels U = x ::ₘ CompactTree.forestLabels L ∧ New E (fkF U) (fkF L)

mutual
  private theorem choose_ae (w : CompactWeights) (hw : ∀ q, w.free {q} = 0)
      (hx : ¬keep x) (a : ClockLevel) (T : CompactTree X)
      (ho : T.orderedForks) (f g : CompactTree X → ℝ)
      (e : ∀ U, SupT keep x E a T U → f U = g U) :
      T.choose w x a f = T.choose w x a g := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,e (.leaf (x ::ₘ A)) ⟨trivial,by rintro _ _ _ ⟨⟩,
        by simp [CompactTree.trimKeep,hx],rfl,New.refl _ _⟩]
      congr 1
      apply setIntegral_congr_ae measurableSet_Ioc
      filter_upwards [ae_notMem w hw E] with z hz hzI
      exact e _ ⟨⟨by rintro _ _ ⟨⟩,trivial,by rintro _ _ ⟨⟩,trivial,trivial⟩,
        fun _ => (by rintro _ _ ⟨⟩; exact hzI.1),no_branch hx _ _,labels_branch _ _ _,
        .inr ⟨z,hz,fk_branch _ _ _⟩⟩
    | fork p l =>
      rw [CompactTree.choose,CompactTree.choose,e (.fork p (.cons (.twig x) l))
        ⟨⟨by rintro _ _ ⟨⟩,trivial,ho⟩,(by rintro h _ _ ⟨⟩; exact h _ _ rfl),
        (by rw [Deletion.trim_fork,Deletion.trim_fork,CompactForest.trimKeep,no_twig hx]),
        (by simp [CompactTree.labels,CompactTree.forestLabels,CompactTree.twig]),
        .inl (by simp [fk,fkF,CompactTree.twig])⟩]
      apply congrArg₂ (· - ·)
      · exact congrArg (· + _) (chooseChildren_ae w hw hx p l ho (fun r => f (.fork p r))
          (fun r => g (.fork p r)) (fun r ⟨hr,he,hl,hn⟩ => e (.fork p r) ⟨hr,
            (by rintro h _ _ ⟨⟩; exact h _ _ rfl),(by rw [Deletion.trim_fork,Deletion.trim_fork,he]),
            hl,by simpa only [fk] using hn.cons p⟩))
      · apply setIntegral_congr_ae measurableSet_Ioo
        filter_upwards [ae_notMem w hw E] with z hz hzI
        exact e _ ⟨⟨by rintro _ _ ⟨⟩; exact hzI.2,ho,by rintro _ _ ⟨⟩,trivial,trivial⟩,
          fun _ => (by rintro _ _ ⟨⟩; exact hzI.1),no_branch hx _ _,labels_branch _ _ _,
          .inr ⟨z,hz,fk_branch _ _ _⟩⟩
  termination_by structural T

  private theorem chooseChildren_ae (w : CompactWeights) (hw : ∀ q, w.free {q} = 0)
      (hx : ¬keep x) (a : ClockLevel) (L : CompactForest X)
      (ho : CompactTree.orderedForest a L) (f g : CompactForest X → ℝ)
      (e : ∀ U, SupF keep x E a L U → f U = g U) :
      CompactTree.chooseChildren w x a L f = CompactTree.chooseChildren w x a L g := by
    cases L with
    | nil => rfl
    | cons t ts =>
      rw [CompactTree.chooseChildren,CompactTree.chooseChildren]
      exact congrArg₂ (· + ·)
        (choose_ae w hw hx a t ho.2.1 _ _ (fun u ⟨hu,hb,he,hl,hn⟩ => e _ ⟨⟨hb ho.1,hu,ho.2.2⟩,
          (by rw [CompactForest.trimKeep,CompactForest.trimKeep,he]),
          (by simp only [CompactTree.forestLabels,hl,Multiset.cons_add]),
          by simpa only [fkF] using hn.add_right (fkF ts)⟩))
        (chooseChildren_ae w hw hx a ts ho.2.2 _ _ (fun r ⟨hr,he,hl,hn⟩ => e _ ⟨⟨ho.1,ho.2.1,hr⟩,
          (by rw [CompactForest.trimKeep,CompactForest.trimKeep,he]),
          (by simp only [CompactTree.forestLabels,hl,Multiset.add_cons]),
          by simpa only [fkF] using hn.add_left (fk t)⟩))
  termination_by structural L
end

private def spF : Spine X → Multiset ClockLevel
  | .hole => 0
  | .fork q L S R => q ::ₘ (fkF L + spF S + fkF R)

private theorem fkF_append (L R : CompactForest X) : fkF (L.append R) = fkF L + fkF R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,fkF]
  | cons t ts _ ih => simp [CompactForest.append,fkF,ih,add_assoc]

private theorem fk_plug (S : Spine X) (T : CompactTree X) : fk (S.plug T) = spF S + fk T := by
  induction S with
  | hole => simp [Spine.plug,spF]
  | fork q L S R ih =>
    simp only [Spine.plug,fk,fkF_append,fkF,ih,spF,Multiset.cons_add]
    congr 1
    abel

private def SupS (a : ClockLevel) (S : Spine X) (T : CompactTree X) (P : Spine X) : Prop :=
  (P.plug T).orderedForks ∧ Sites.Before a (P.plug T) ∧
    (P.plug T).trimKeep keep = (S.plug T).trimKeep keep ∧ P.labels = x ::ₘ S.labels ∧
    New E (spF P) (spF S)

private theorem outside_ae (w : CompactWeights) (hw : ∀ q, w.free {q} = 0)
    (hx : ¬keep x) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (ho : (S.plug T).orderedForks) (hb : Sites.Before a (S.plug T))
    (f g : Spine X → ℝ) (e : ∀ P, SupS keep x E a S T P → f P = g P) :
    S.outside w x a f = S.outside w x a g := by
  induction S generalizing a f g with
  | hole => rfl
  | fork q L S R ih =>
    let S₀ : Spine X := .fork q L S R
    have hq : a < q := hb _ _ rfl
    have hOrd : CompactTree.orderedForest q (L.append (.cons (S.plug T) R)) := ho
    obtain ⟨hL,hSbefore,hSo,hR⟩ := (orderedForest_append_iff q L (.cons (S.plug T) R)).mp hOrd
    have hBefore (L' : CompactForest X) (S' : Spine X) (R' : CompactForest X) :
        Sites.Before a ((Spine.fork q L' S' R').plug T) := by
      intro p cs h
      have h' : q = p := (CompactTree.fork.inj h).1
      exact h' ▸ hq
    have hMid (P : Spine X) (hP : SupS keep x E q S T P) :
        SupS keep x E a S₀ T (.fork q L P R) := by
      obtain ⟨h1,h2,h3,h4,h5⟩ := hP
      refine ⟨(orderedForest_append_iff q L (.cons (P.plug T) R)).mpr ⟨hL,h2,h1,hR⟩,
        hBefore L P R,?_,?_,?_⟩
      · exact Spine.trim_plug_congr (Spine.fork q L .hole R) keep _ _ h3
      · simp only [S₀,Spine.labels,h4,Multiset.cons_add,Multiset.add_cons]
      · simpa only [S₀,spF] using ((h5.add_left (fkF L)).add_right (fkF R)).cons q
    have hLeft (L' : CompactForest X) (hP : SupF keep x E q L L') :
        SupS keep x E a S₀ T (.fork q L' S R) := by
      obtain ⟨h1,h2,h3,h4⟩ := hP
      refine ⟨(orderedForest_append_iff q L' (.cons (S.plug T) R)).mpr ⟨h1,hSbefore,hSo,hR⟩,
        hBefore L' S R,?_,?_,?_⟩
      · simp only [S₀,Spine.plug,Deletion.trim_fork,Spine.trim_append,h2]
      · simp only [S₀,Spine.labels,h3,Multiset.cons_add]
      · simpa only [S₀,spF] using ((h4.add_right (spF S)).add_right (fkF R)).cons q
    have hRight (R' : CompactForest X) (hP : SupF keep x E q R R') :
        SupS keep x E a S₀ T (.fork q L S R') := by
      obtain ⟨h1,h2,h3,h4⟩ := hP
      refine ⟨(orderedForest_append_iff q L (.cons (S.plug T) R')).mpr ⟨hL,hSbefore,hSo,h1⟩,
        hBefore L S R',?_,?_,?_⟩
      · simp only [S₀,Spine.plug,Deletion.trim_fork,Spine.trim_append,CompactForest.trimKeep,h2]
      · simp only [S₀,Spine.labels,h3,Multiset.add_cons]
      · simpa only [S₀,spF] using (h4.add_left (fkF L + spF S)).cons q
    have hTwig (t : ClockLevel) : Sites.Before t (CompactTree.twig x) := by
      intro p ds h
      cases h
    have hJoin : SupS keep x E a S₀ T (.fork q (.cons (.twig x) L) S R) := by
      apply hLeft
      refine ⟨⟨hTwig q,trivial,hL⟩,?_,?_,?_⟩
      · rw [CompactForest.trimKeep,no_twig hx]
      · simp only [CompactTree.forestLabels,CompactTree.twig,CompactTree.labels,
          Multiset.cons_add,zero_add]
      · exact .inl (by simp [fkF,fk,CompactTree.twig])
    have hBorn (z : ClockLevel) (hz : z ∈ Ioo a q) (hzE : z ∉ E) :
        SupS keep x E a S₀ T (S₀.lb x z) := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · change CompactTree.orderedForest z (.cons (S₀.plug T) (.cons (.twig x) .nil))
        refine ⟨?_,ho,⟨hTwig z,trivial,trivial⟩⟩
        intro p cs h
        have hp : q = p := (CompactTree.fork.inj h).1
        exact hp ▸ hz.2
      · intro p cs h
        have hp : z = p := (CompactTree.fork.inj h).1
        exact hp ▸ hz.1
      · rw [Spine.lb_plug]; exact no_branch hx _ _
      · simp only [Spine.lb,Spine.labels,CompactTree.forestLabels,CompactTree.twig,
          CompactTree.labels,zero_add,add_zero,Multiset.add_cons]
      · exact .inr ⟨z,hzE,by simp [Spine.lb,spF,fkF,fk,CompactTree.twig]⟩
    simp only [Spine.outside]
    rw [ih q hSo hSbefore _ _ (fun P hP => e _ (hMid P hP)),
      chooseChildren_ae keep x E w hw hx q L hL _ _ (fun P hP => e _ (hLeft P hP)),
      chooseChildren_ae keep x E w hw hx q R hR _ _ (fun P hP => e _ (hRight P hP)),
      e _ hJoin]
    congr 1
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [ae_notMem w hw E] with z hz hzI
    exact e _ (hBorn z hzI hz)

mutual
  private theorem fk_retime (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      fk (T.retimeClocks g) = (fk T).map g := by
    cases T with
    | leaf A => rfl
    | fork q cs => simp only [CompactTree.retimeClocks,fk,fkF_retime g cs,Multiset.map_cons]
  termination_by structural T
  private theorem fkF_retime (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      fkF (cs.retimeClocks g) = (fkF cs).map g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks,fkF,fk_retime g t,fkF_retime g ts,Multiset.map_add]
  termination_by structural cs
end

private theorem new_good {E : Finset ClockLevel} {A B : Multiset ClockLevel}
    (hE : ∀ q ∈ B, q ∈ E) (h0 : (0:ClockLevel) ∈ E) (h1 : (1:ClockLevel) ∈ E)
    (hB : B.Nodup) (hBi : ∀ q ∈ B, q ∈ Ioo (0:ClockLevel) 1) (h : New E A B) :
    A.Nodup ∧ ∀ q ∈ A, q ∈ Ioo (0:ClockLevel) 1 := by
  rcases h with rfl|⟨z,hz,rfl⟩
  · exact ⟨hB,hBi⟩
  · refine ⟨Multiset.nodup_cons.mpr ⟨fun hzB => hz (hE z hzB),hB⟩,?_⟩
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl|hq
    · refine ⟨lt_of_le_of_ne unitInterval.nonneg' ?_,lt_of_le_of_ne unitInterval.le_one' ?_⟩
      · rintro rfl; exact hz h0
      · rintro rfl; exact hz h1
    · exact hBi q hq

private theorem comb_labels' (b : Observations X) :
    (comb b).labels = (↑(b.flatMap fun z => [z.2.1, z.2.2]) : Multiset X) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp [comb, Spine.labels, ih, CompactTree.forestLabels, CompactTree.labels,
      CompactTree.twig, List.flatMap_cons]

private theorem comb_spF (b : Observations X) :
    spF (comb b) = (↑(b.map Prod.fst) : Multiset ClockLevel) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp [comb, spF, ih, fkF, fk, CompactTree.twig]

private theorem comb_retime' (g : ClockLevel → ClockLevel) (b : Observations X) :
    (comb b).retimeClocks g = comb (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [comb, Spine.retimeClocks, CompactForest.retimeClocks, ih, List.map_cons]
    rfl

private theorem comb_ordered (A : Multiset X) (b : Observations X) : ∀ a : ClockLevel,
    (a :: b.map Prod.fst).Pairwise (· < ·) →
    ((comb b).plug (.leaf A)).orderedForks ∧ Sites.Before a ((comb b).plug (.leaf A)) := by
  induction b with
  | nil => intro a _; exact ⟨trivial,by rintro _ _ ⟨⟩⟩
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    intro a h
    rw [List.map_cons,List.pairwise_cons] at h
    obtain ⟨h1,h2⟩ := ih q h.2
    refine ⟨?_,?_⟩
    · change CompactTree.orderedForest q (.cons (.twig c) (.cons (.twig d)
        (.cons ((comb b).plug (.leaf A)) .nil)))
      exact ⟨by rintro _ _ ⟨⟩,trivial,by rintro _ _ ⟨⟩,trivial,h2,h1,trivial⟩
    · rintro p cs hpc
      have hp : q = p := (CompactTree.fork.inj hpc).1
      subst hp
      exact h.1 q (by simp)

section Shapes
open CompactShape

private theorem mset_const {α : Type} [MeasurableSpace α] (P : α → Prop)
    (h : ∀ a b, P a → P b) : MeasurableSet {a | P a} := by
  by_cases hx : ∃ a, P a
  · obtain ⟨a,ha⟩ := hx
    have he : {a | P a} = univ := by ext b; simp only [mem_ofPred_eq,mem_univ,iff_true]; exact h a b ha
    rw [he]; exact MeasurableSet.univ
  · have he : {a | P a} = ∅ := by
      ext b; simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]; exact fun hb => hx ⟨b,hb⟩
    rw [he]; exact MeasurableSet.empty

mutual
  private theorem realize_labels (a b : X) (t : CompactShape X) (k k' : clocks t) :
      (CompactShape.realize t k).labels = (CompactShape.realize t k').labels ∧
        ((CompactShape.realize t k).shareLeaf a b ↔ (CompactShape.realize t k').shareLeaf a b) := by
    cases t with
    | leaf A => exact ⟨rfl,Iff.rfl⟩
    | fork cs =>
      have h := realizeF_labels a b cs k.2 k'.2
      exact h
  termination_by structural t
  private theorem realizeF_labels (a b : X) (cs : CompactForestShape X) (k k' : forestClocks cs) :
      CompactTree.forestLabels (realizeForest cs k) = CompactTree.forestLabels (realizeForest cs k') ∧
        (CompactTree.shareLeafForest a b (realizeForest cs k) ↔
          CompactTree.shareLeafForest a b (realizeForest cs k')) := by
    cases cs with
    | nil => exact ⟨rfl,Iff.rfl⟩
    | cons t ts =>
      have h1 := realize_labels a b t k.1 k'.1
      have h2 := realizeF_labels a b ts k.2 k'.2
      constructor
      · simp only [realizeForest,CompactTree.forestLabels,h1.1,h2.1]
      · simp only [realizeForest,CompactTree.shareLeafForest,h1.2,h2.2]
  termination_by structural cs
end

mutual
  private theorem mset_ordered (t : CompactShape X) :
      MeasurableSet {k : clocks t | (CompactShape.realize t k).orderedForks} := by
    cases t with
    | leaf A => exact MeasurableSet.const True
    | fork cs => exact msetF_ordered cs
  termination_by structural t
  private theorem msetF_ordered (cs : CompactForestShape X) :
      MeasurableSet {p : ClockLevel × forestClocks cs |
        CompactTree.orderedForest p.1 (realizeForest cs p.2)} := by
    cases cs with
    | nil => exact MeasurableSet.const True
    | cons t ts =>
      have h2 : MeasurableSet {p : ClockLevel × (clocks t × forestClocks ts) |
          CompactTree.orderedForest p.1 (realizeForest ts p.2.2)} :=
        (msetF_ordered ts).preimage (measurable_fst.prodMk measurable_snd.snd)
      have h1 : MeasurableSet {p : ClockLevel × (clocks t × forestClocks ts) |
          (CompactShape.realize t p.2.1).orderedForks} :=
        (mset_ordered t).preimage measurable_snd.fst
      have h0 : MeasurableSet {p : ClockLevel × (clocks t × forestClocks ts) |
          ∀ q cs', CompactShape.realize t p.2.1 = .fork q cs' → p.1 < q} := by
        cases t with
        | leaf A =>
          have he : {p : ClockLevel × (clocks (.leaf A) × forestClocks ts) |
              ∀ q cs', CompactShape.realize (.leaf A) p.2.1 = .fork q cs' → p.1 < q} = univ := by
            ext p; simp [CompactShape.realize]
          rw [he]; exact MeasurableSet.univ
        | fork c =>
          have he : {p : ClockLevel × (clocks (.fork c) × forestClocks ts) |
              ∀ q cs', CompactShape.realize (.fork c) p.2.1 = .fork q cs' → p.1 < q} =
              {p | p.1 < p.2.1.1} := by
            ext p
            simp only [CompactShape.realize,mem_ofPred_eq,CompactTree.fork.injEq]
            constructor
            · intro hp; exact hp _ _ ⟨rfl,rfl⟩
            · rintro hp q cs' ⟨rfl,rfl⟩; exact hp
          rw [he]
          exact measurableSet_lt measurable_fst measurable_snd.fst.fst
      exact h0.inter (h1.inter h2)
  termination_by structural cs
end

mutual
  private theorem fk_list (t : CompactShape X) :
      ∃ L : List (clocks t → ClockLevel), (∀ g ∈ L, Measurable g) ∧
        ∀ k, fk (CompactShape.realize t k) = ↑(L.map (fun g => g k)) := by
    cases t with
    | leaf A => exact ⟨[],by simp,fun k => rfl⟩
    | fork cs =>
      obtain ⟨L,hL,he⟩ := fkF_list cs
      refine ⟨(fun k => k.1) :: L.map (fun g => fun k => g k.2),?_,?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact measurable_fst
        · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
          exact (hL g' hg').comp measurable_snd
      · intro k
        simp only [CompactShape.realize,fk,he,List.map_cons,List.map_map,Function.comp_def,Multiset.cons_coe]
  termination_by structural t
  private theorem fkF_list (cs : CompactForestShape X) :
      ∃ L : List (forestClocks cs → ClockLevel), (∀ g ∈ L, Measurable g) ∧
        ∀ k, fkF (realizeForest cs k) = ↑(L.map (fun g => g k)) := by
    cases cs with
    | nil => exact ⟨[],by simp,fun k => rfl⟩
    | cons t ts =>
      obtain ⟨L1,hL1,he1⟩ := fk_list t
      obtain ⟨L2,hL2,he2⟩ := fkF_list ts
      refine ⟨L1.map (fun g => fun k => g k.1) ++ L2.map (fun g => fun k => g k.2),?_,?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg|hg
        · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
          exact (hL1 g' hg').comp measurable_fst
        · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
          exact (hL2 g' hg').comp measurable_snd
      · intro k
        simp only [realizeForest,fkF,he1,he2,List.map_append,List.map_map,Function.comp_def,
          Multiset.coe_add]
  termination_by structural cs
end

private theorem mset_list {α : Type} [MeasurableSpace α] (L : List (α → ClockLevel))
    (hL : ∀ g ∈ L, Measurable g) (A : Set ClockLevel) (hA : MeasurableSet A) :
    MeasurableSet {k | (L.map (fun g => g k)).Nodup ∧ ∀ q ∈ L.map (fun g => g k), q ∈ A} := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hg : Measurable g := hL g (List.mem_cons_self ..)
    have ih' := ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
    have hne : MeasurableSet {k | ∀ g' ∈ L, g k ≠ g' k} := by
      have he : {k | ∀ g' ∈ L, g k ≠ g' k} = ⋂ g' ∈ {g' | g' ∈ L}, {k | g k ≠ g' k} := by
        ext k; simp
      rw [he]
      refine MeasurableSet.biInter (L.finite_toSet.countable) (fun g' hg' => ?_)
      exact (measurableSet_eq_fun hg (hL g' (List.mem_cons_of_mem _ hg'))).compl
    have he : {k | ((g :: L).map (fun g => g k)).Nodup ∧ ∀ q ∈ (g :: L).map (fun g => g k), q ∈ A} =
        ({k | ∀ g' ∈ L, g k ≠ g' k} ∩ (g ⁻¹' A)) ∩
          {k | (L.map (fun g => g k)).Nodup ∧ ∀ q ∈ L.map (fun g => g k), q ∈ A} := by
      ext k
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,mem_ofPred_eq,
        mem_inter_iff,mem_preimage,forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨fun g' hg' he => h1 ⟨g',hg',he.symm⟩,h3⟩,h2,h4⟩
      · rintro ⟨⟨h1,h3⟩,h2,h4⟩
        exact ⟨⟨fun ⟨g',hg',he⟩ => h1 g' hg' he.symm,h2⟩,h3,h4⟩
    rw [he]
    exact (hne.inter (hA.preimage hg)).inter ih'

mutual
  private theorem mset_trim (keep : X → Prop) (t : CompactShape X) (o : Option (CompactTree X)) :
      MeasurableSet {k : clocks t | (CompactShape.realize t k).trimKeep keep = o} := by
    cases t with
    | leaf A => exact MeasurableSet.const ((CompactTree.leaf A).trimKeep keep = o)
    | fork cs =>
      have key : ∀ ds, MeasurableSet {k : ClockLevel × forestClocks cs |
          (realizeForest cs k.2).trimKeep keep = ds} :=
        fun ds => (msetF_trim keep cs ds).preimage measurable_snd
      cases o with
      | none =>
        have he : {k : clocks (.fork cs) | (CompactShape.realize (.fork cs) k).trimKeep keep = none} =
            {k : ClockLevel × forestClocks cs | (realizeForest cs k.2).trimKeep keep = .nil} := by
          ext k
          simp only [CompactShape.realize,mem_ofPred_eq,CompactTree.trimKeep]
          cases (realizeForest cs k.2).trimKeep keep with
          | nil => simp
          | cons u us => cases us <;> simp
        rw [he]; exact key _
      | some V =>
        have he : {k : clocks (.fork cs) | (CompactShape.realize (.fork cs) k).trimKeep keep = some V} =
            {k : ClockLevel × forestClocks cs |
              (realizeForest cs k.2).trimKeep keep = .cons V .nil} ∪
            {k : ClockLevel × forestClocks cs |
              2 ≤ ((realizeForest cs k.2).trimKeep keep).length ∧
                CompactTree.fork k.1 ((realizeForest cs k.2).trimKeep keep) = V} := by
          ext k
          simp only [CompactShape.realize,mem_ofPred_eq,mem_union,CompactTree.trimKeep]
          cases (realizeForest cs k.2).trimKeep keep with
          | nil => simp [CompactForest.length]
          | cons u us =>
            cases us with
            | nil => simp [CompactForest.length]
            | cons u' us' => simp [CompactForest.length]; omega
        rw [he]
        refine (key _).union ?_
        cases V with
        | leaf A =>
          have he' : {k : ClockLevel × forestClocks cs |
              2 ≤ ((realizeForest cs k.2).trimKeep keep).length ∧
                CompactTree.fork k.1 ((realizeForest cs k.2).trimKeep keep) = .leaf A} = ∅ := by
            ext k; simp
          rw [he']; exact MeasurableSet.empty
        | fork q ds =>
          have he' : {k : ClockLevel × forestClocks cs |
              2 ≤ ((realizeForest cs k.2).trimKeep keep).length ∧
                CompactTree.fork k.1 ((realizeForest cs k.2).trimKeep keep) = .fork q ds} =
              ({_k | 2 ≤ ds.length} ∩ (Prod.fst ⁻¹' {q})) ∩
                {k : ClockLevel × forestClocks cs | (realizeForest cs k.2).trimKeep keep = ds} := by
            ext k
            simp only [mem_ofPred_eq,CompactTree.fork.injEq,mem_inter_iff,mem_preimage,
              mem_singleton_iff]
            constructor
            · rintro ⟨h1,rfl,rfl⟩; exact ⟨⟨h1,rfl⟩,rfl⟩
            · rintro ⟨⟨h1,rfl⟩,rfl⟩; exact ⟨h1,rfl,rfl⟩
          rw [he']
          exact ((MeasurableSet.const _).inter (measurableSet_singleton q |>.preimage
            measurable_fst)).inter (key ds)
  termination_by structural t
  private theorem msetF_trim (keep : X → Prop) (cs : CompactForestShape X) (ds : CompactForest X) :
      MeasurableSet {k : forestClocks cs | (realizeForest cs k).trimKeep keep = ds} := by
    cases cs with
    | nil => exact MeasurableSet.const ((CompactForest.nil : CompactForest X).trimKeep keep = ds)
    | cons t ts =>
      have hT : ∀ o, MeasurableSet {k : clocks t × forestClocks ts |
          (CompactShape.realize t k.1).trimKeep keep = o} :=
        fun o => (mset_trim keep t o).preimage measurable_fst
      have hR : ∀ es, MeasurableSet {k : clocks t × forestClocks ts |
          (realizeForest ts k.2).trimKeep keep = es} :=
        fun es => (msetF_trim keep ts es).preimage measurable_snd
      cases ds with
      | nil =>
        have he : {k : forestClocks (.cons t ts) | (realizeForest (.cons t ts) k).trimKeep keep = .nil} =
            {k : clocks t × forestClocks ts | (CompactShape.realize t k.1).trimKeep keep = none} ∩
              {k | (realizeForest ts k.2).trimKeep keep = .nil} := by
          ext k
          simp only [realizeForest,mem_ofPred_eq,mem_inter_iff,CompactForest.trimKeep]
          cases (CompactShape.realize t k.1).trimKeep keep <;> simp
        rw [he]; exact (hT _).inter (hR _)
      | cons u es =>
        have he : {k : forestClocks (.cons t ts) |
            (realizeForest (.cons t ts) k).trimKeep keep = .cons u es} =
            ({k : clocks t × forestClocks ts | (CompactShape.realize t k.1).trimKeep keep = none} ∩
              {k | (realizeForest ts k.2).trimKeep keep = .cons u es}) ∪
            ({k : clocks t × forestClocks ts | (CompactShape.realize t k.1).trimKeep keep = some u} ∩
              {k | (realizeForest ts k.2).trimKeep keep = es}) := by
          ext k
          simp only [realizeForest,mem_ofPred_eq,mem_inter_iff,mem_union,CompactForest.trimKeep]
          cases (CompactShape.realize t k.1).trimKeep keep <;> simp
        rw [he]; exact ((hT _).inter (hR _)).union ((hT _).inter (hR _))
  termination_by structural cs
end

end Shapes

end Generic

section Probe

mutual
  private theorem forks_fk {h : ℕ} (T : Tree h) : MovingPlacement.forks T = fk T := by
    cases T with
    | leaf A => rfl
    | fork q cs => simp only [MovingPlacement.forks,fk,forest_fkF cs]
  termination_by structural T
  private theorem forest_fkF {h : ℕ} (cs : CompactForest (N h)) :
      MovingPlacement.forest cs = fkF cs := by
    cases cs with
    | nil => rfl
    | cons t ts => simp only [MovingPlacement.forest,fkF,forks_fk t,forest_fkF ts]
  termination_by structural cs
end

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}
  (d : MovingProbe f h)

private theorem old_mark (i : ℕ) (b : Bool) : ¬ old (mark i b : N h) := fun h => h

private theorem mem_spine_labels (z : N h) : z ∈ d.spine.labels ↔ old z := by
  rw [MovingProbe.spine,comb_labels',Multiset.mem_coe,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,hz⟩
    simp only [jointPast,List.mem_ofFn] at he
    obtain ⟨i,rfl⟩ := he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> trivial
  · intro hz
    match z, hz with
    | .inl (some i, b), _ =>
      refine ⟨(varianceMap x.D (d.v i), .inl (some i,false), .inl (some i,true)),?_,?_⟩
      · simp only [jointPast,List.mem_ofFn]; exact ⟨i,rfl⟩
      · cases b <;> simp

private theorem spine_labels_nodup : d.spine.labels.Nodup := by
  rw [MovingProbe.spine,comb_labels',Multiset.coe_nodup,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro e he
    simp only [jointPast,List.mem_ofFn] at he
    obtain ⟨i,rfl⟩ := he
    simp
  · simp only [jointPast,List.pairwise_ofFn]
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    simp [Function.onFun]
    exact fun h' => hne h'.symm

private noncomputable abbrev σ (x : ShortCase s n) (f : ShortFrame x) : ClockLevel → ClockLevel :=
  (trialClockEquiv x.D f.hc).symm

omit d in
private theorem σ_var (q : ClockLevel) : σ x f (varianceMap x.D q) = q := by
  rw [← trialClockEquiv_eq x.D f.hc]
  exact (trialClockEquiv x.D f.hc).symm_apply_apply q

omit d in
private theorem σ_Ioo (q : ClockLevel) (hq : q ∈ Ioo (0:ClockLevel) 1) :
    σ x f q ∈ Ioo (0:ClockLevel) 1 := by
  have hm := trialClockEquiv_symm_strictMono x.D f.hc
  have h0 : σ x f 0 = 0 := by
    have := σ_var (x := x) (f := f) 0
    rwa [f.hc.2.2.2.2.2.1] at this
  have h1 : σ x f 1 = 1 := by
    have := σ_var (x := x) (f := f) 1
    rwa [f.hc.2.2.2.2.2.2.1] at this
  exact ⟨h0 ▸ hm hq.1,h1 ▸ hm hq.2⟩

private theorem v_Ioo (i : Fin h) : d.v i ∈ Ioo (0:ClockLevel) 1 :=
  (d.chart.2 (d.v i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))).1

private theorem u_Ioo (i : Fin h) : varianceMap x.D (d.v i) ∈ Ioo (0:ClockLevel) 1 := by
  have hm : StrictMono (varianceMap x.D) := f.hc.2.2.2.2.1
  have hv := v_Ioo d i
  have a := hm hv.1
  have b := hm hv.2
  rw [f.hc.2.2.2.2.2.1] at a
  rw [f.hc.2.2.2.2.2.2.1] at b
  exact ⟨a,b⟩

private theorem past_fst :
    (jointPast (fun i => varianceMap x.D (d.v i))).map Prod.fst =
      (List.ofFn d.v).map (varianceMap x.D) := by
  simp only [jointPast,List.map_ofFn]
  rfl

private theorem base_pairwise (hst : d.strict) :
    (0 :: (jointPast (fun i => varianceMap x.D (d.v i))).map Prod.fst).Pairwise (· < ·) := by
  have hm : StrictMono (varianceMap x.D) := f.hc.2.2.2.2.1
  rw [past_fst,List.pairwise_cons]
  refine ⟨?_,List.pairwise_map.mpr (hst.imp (fun h => hm h))⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact (u_Ioo d i).1

private theorem spine_spF :
    spF d.spine = (↑((List.ofFn d.v).map (varianceMap x.D)) : Multiset ClockLevel) := by
  rw [MovingProbe.spine,comb_spF,past_fst]

private theorem spine_spF_good (hst : d.strict) :
    (spF d.spine).Nodup ∧ ∀ q ∈ spF d.spine, q ∈ Ioo (0:ClockLevel) 1 := by
  have hm : StrictMono (varianceMap x.D) := f.hc.2.2.2.2.1
  rw [spine_spF d,Multiset.coe_nodup]
  refine ⟨(List.pairwise_map.mpr (hst.imp (fun h => hm h))).imp ne_of_lt,?_⟩
  intro q hq
  rw [Multiset.mem_coe] at hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact u_Ioo d i

omit d in
private theorem ext_trim (e : Option Bool) :
    (exteriorLeaf 0 e : Tree h).trimKeep old = none := by
  cases e with
  | none => simp [exteriorLeaf,CompactTree.trimKeep]
  | some b =>
    simp only [exteriorLeaf,CompactTree.twig,CompactTree.trimKeep]
    rw [Multiset.filter_cons_of_neg _ (old_mark 0 b)]
    simp

omit d in
private theorem ext_fk (e : Option Bool) : fk (exteriorLeaf 0 e : Tree h) = 0 := by
  cases e <;> rfl

omit d in
private theorem ext_retime (g : ClockLevel → ClockLevel) (e : Option Bool) :
    (exteriorLeaf 0 e : Tree h).retimeClocks g = exteriorLeaf 0 e := by
  cases e <;> rfl

private theorem spine_retime : d.spine.retimeClocks (σ x f) = comb (jointPast d.v) := by
  rw [MovingProbe.spine,comb_retime']
  unfold jointPast
  rw [List.map_ofFn]
  simp only [Function.comp_def,σ_var]

private theorem pair_trim :
    (scalarPairTree (.inl ((none,false) : JointName h)) (.inl ((none,true) : JointName h))
      d.t : Tree h).trimKeep old = none := by
  apply CompactTree.trimKeep_eq_none_of_none_kept
  intro z hz
  simp only [scalarPairTree,CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,
    Multiset.mem_add,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hz
  rcases hz with rfl|rfl <;> simp [MovingPlacement.old]

private theorem regular_of (e : Option Bool) (P : Spine (N h))
    (ho : (P.plug (exteriorLeaf 0 e)).orderedForks)
    (hl : (P.plug (exteriorLeaf 0 e)).labels = mark 0 false ::ₘ mark 0 true ::ₘ d.spine.labels)
    (ht : (P.plug (exteriorLeaf 0 e)).trimKeep old = (d.spine.plug (exteriorLeaf 0 e)).trimKeep old)
    (hn : (spF P).Nodup) (hi : ∀ q ∈ spF P, q ∈ Ioo (0:ClockLevel) 1)
    (hs : ¬ (view d e P).shareLeaf (mark 0 false) (mark 0 true)) : Regular d (view d e P) := by
  have hv : view d e P = (P.plug (exteriorLeaf 0 e)).retimeClocks (σ x f) := rfl
  have hfk : MovingPlacement.forks (view d e P) = (spF P).map (σ x f) := by
    rw [forks_fk,hv,fk_retime,fk_plug,ext_fk,add_zero]
  have hmf : (mark 0 false : N h) ≠ mark 0 true := by simp [mark]
  refine ⟨?_,?_,?_,?_,hs,?_,?_⟩
  · rw [hv]; exact CompactTree.ordered_retime (trialClockEquiv_symm_strictMono x.D f.hc) _ ho
  · rw [hv,CompactTree.retime_labels,hl]
    refine Multiset.nodup_cons.mpr ⟨?_,Multiset.nodup_cons.mpr ⟨?_,spine_labels_nodup d⟩⟩
    · rw [Multiset.mem_cons,not_or]
      exact ⟨hmf,fun hm => old_mark 0 false ((mem_spine_labels d _).mp hm)⟩
    · exact fun hm => old_mark 0 true ((mem_spine_labels d _).mp hm)
  · intro z
    rw [hv,CompactTree.retime_labels,hl]
    simp only [Multiset.mem_cons,mem_spine_labels]
    tauto
  · rw [hv,CompactTree.retime_trim,ht,← CompactTree.retime_trim,Spine.retime_plug,spine_retime,
      ext_retime]
    exact Spine.trim_plug_congr _ old _ _ ((ext_trim e).trans (pair_trim d).symm)
  · rw [hfk]
    exact hn.map (trialClockEquiv x.D f.hc).symm.injective
  · intro q hq
    rw [hfk] at hq
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hq
    exact σ_Ioo p (hi p hp)

private theorem outside_eq (hst : d.strict) (F : Pay h)
    (hF : ∀ e P, (view d e P).shareLeaf (mark 0 false) (mark 0 true) → F e P = 0) :
    outside d F = outside d (gate d F) := by
  have hw := atomless x
  have agree : ∀ e P, (P.plug (exteriorLeaf 0 e)).orderedForks →
      (P.plug (exteriorLeaf 0 e)).labels = mark 0 false ::ₘ mark 0 true ::ₘ d.spine.labels →
      (P.plug (exteriorLeaf 0 e)).trimKeep old = (d.spine.plug (exteriorLeaf 0 e)).trimKeep old →
      (spF P).Nodup → (∀ q ∈ spF P, q ∈ Ioo (0:ClockLevel) 1) → F e P = gate d F e P := by
    intro e P ho hl ht hn hi
    unfold gate
    by_cases hs : (view d e P).shareLeaf (mark 0 false) (mark 0 true)
    · rw [hF e P hs]; simp
    · rw [ite_eq_left (regular_of d e P ho hl ht hn hi hs)]
  obtain ⟨hBn,hBi⟩ := spine_spF_good d hst
  have hbase : ∀ e, (d.spine.plug (exteriorLeaf 0 e)).orderedForks ∧
      Sites.Before 0 (d.spine.plug (exteriorLeaf 0 e)) := by
    intro e; cases e <;> exact comb_ordered _ _ 0 (base_pairwise d hst)
  let E1 : Finset ClockLevel := insert 0 (insert 1 (spF d.spine).toFinset)
  have good1 : ∀ A, New E1 A (spF d.spine) → A.Nodup ∧ ∀ q ∈ A, q ∈ Ioo (0:ClockLevel) 1 :=
    fun A hA => new_good (by intro q hq; simp [E1,hq]) (by simp [E1]) (by simp [E1]) hBn hBi hA
  have hN : d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0
      (fun P => P.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0 (F none)) =
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0
      (fun P => P.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0
        (gate d F none)) := by
    apply outside_ae old (mark 0 false) E1 _ hw (old_mark 0 false) 0 d.spine (.leaf 0)
      (hbase none).1 (hbase none).2
    rintro P ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨hPn,hPi⟩ := good1 _ h5
    let E2 : Finset ClockLevel := insert 0 (insert 1 (spF P).toFinset)
    apply outside_ae old (mark 0 true) E2 _ hw (old_mark 0 true) 0 P (.leaf 0) h1 h2
    rintro P' ⟨g1,g2,g3,g4,g5⟩
    obtain ⟨hn,hi⟩ := new_good (E := E2) (by intro q hq; simp [E2,hq]) (by simp [E2])
      (by simp [E2]) hPn hPi g5
    refine agree none P' g1 ?_ (g3.trans h3) hn hi
    rw [Spine.plug_labels,g4,h4]
    simp only [exteriorLeaf,CompactTree.labels,add_zero]
    exact Multiset.cons_swap _ _ _
  have hT : d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0
      (F (some true)) =
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0
      (gate d F (some true)) := by
    apply outside_ae old (mark 0 false) E1 _ hw (old_mark 0 false) 0 d.spine
      (exteriorLeaf 0 (some true)) (hbase (some true)).1 (hbase (some true)).2
    rintro P ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨hn,hi⟩ := good1 _ h5
    refine agree (some true) P h1 ?_ h3 hn hi
    rw [Spine.plug_labels,h4]
    simp only [exteriorLeaf,CompactTree.twig,CompactTree.labels,Multiset.add_cons,add_zero]
    exact Multiset.cons_swap _ _ _
  have hFl : d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0
      (F (some false)) =
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0
      (gate d F (some false)) := by
    apply outside_ae old (mark 0 true) E1 _ hw (old_mark 0 true) 0 d.spine
      (exteriorLeaf 0 (some false)) (hbase (some false)).1 (hbase (some false)).2
    rintro P ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨hn,hi⟩ := good1 _ h5
    refine agree (some false) P h1 ?_ h3 hn hi
    rw [Spine.plug_labels,h4]
    simp only [exteriorLeaf,CompactTree.twig,CompactTree.labels,Multiset.add_cons,add_zero]
  simp only [MovingPlacement.outside]
  rw [hN,hT,hFl]

private theorem retime_trim_iff (R : Tree h) (J : Option (Tree h)) :
    (R.retimeClocks (σ x f)).trimKeep old = J ↔
      R.trimKeep old = J.map (CompactTree.retimeClocks (varianceMap x.D)) := by
  rw [CompactTree.retime_trim]
  constructor
  · rintro rfl
    cases R.trimKeep old with
    | none => rfl
    | some V => simp [CompactTree.retime_warp]
  · intro hJ
    rw [hJ]
    cases J with
    | none => rfl
    | some V => simp [CompactTree.retime_unwarp]

private theorem regular_iff (R : Tree h) :
    Regular d (R.retimeClocks (σ x f)) ↔
      R.orderedForks ∧
      (R.labels.Nodup ∧ (∀ z, z ∈ R.labels ↔ old z ∨ z = mark 0 false ∨ z = mark 0 true) ∧
        ¬R.shareLeaf (mark 0 false) (mark 0 true)) ∧
      R.trimKeep old = ((jointTree (d.v,d.t)).trimKeep old).map
        (CompactTree.retimeClocks (varianceMap x.D)) ∧
      ((fk R).Nodup ∧ ∀ q ∈ fk R, σ x f q ∈ Ioo (0:ClockLevel) 1) := by
  have hfk : MovingPlacement.forks (R.retimeClocks (σ x f)) = (fk R).map (σ x f) := by
    rw [forks_fk,fk_retime]
  have hinj : Function.Injective (σ x f) := (trialClockEquiv x.D f.hc).symm.injective
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    refine ⟨?_,⟨?_,?_,?_⟩,(retime_trim_iff R _).mp h4,?_,?_⟩
    · have := CompactTree.ordered_retime (f.hc.2.2.2.2.1) _ h1
      rwa [CompactTree.retime_warp] at this
    · rwa [CompactTree.retime_labels] at h2
    · simpa only [CompactTree.retime_labels] using h3
    · rwa [CompactTree.retime_shareLeaf] at h5
    · rw [hfk] at h6; exact (Multiset.nodup_map_iff_of_injective hinj).mp h6
    · intro q hq; rw [hfk] at h7; exact h7 _ (Multiset.mem_map_of_mem _ hq)
  · rintro ⟨h1,⟨h2,h3,h5⟩,h4,h6,h7⟩
    refine ⟨CompactTree.ordered_retime (trialClockEquiv_symm_strictMono x.D f.hc) _ h1,?_,?_,
      (retime_trim_iff R _).mpr h4,?_,?_,?_⟩
    · rwa [CompactTree.retime_labels]
    · simpa only [CompactTree.retime_labels] using h3
    · rwa [CompactTree.retime_shareLeaf]
    · rw [hfk]; exact h6.map hinj
    · intro q hq
      rw [hfk] at hq
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hq
      exact h7 p hp

private theorem gate_meas (F : Pay h) (e : Option Bool) (hF : ok (F e)) :
    SpineTestMeasurable (fun _ : Unit => gate d F e) := by
  intro S
  obtain ⟨T',q,hq,hU⟩ := SpineShape.plug_clockMeasurable S (fun p : Unit × SpineShape.clocks S => p.2)
    measurable_snd (CompactTree.ClockMeasurable.const (exteriorLeaf 0 e : Tree h))
  have hσ : Measurable (σ x f) := (trialClockEquiv x.D f.hc).symm.continuous.measurable
  have hset : MeasurableSet {p : Unit × SpineShape.clocks S | Regular d (view d e (S.realize p.2))} := by
    have he : {p : Unit × SpineShape.clocks S | Regular d (view d e (S.realize p.2))} =
        q ⁻¹' {k | Regular d ((CompactShape.realize T' k).retimeClocks (σ x f))} := by
      ext p
      simp only [mem_ofPred_eq,mem_preimage]
      rw [← hU p]
      rfl
    rw [he]
    refine MeasurableSet.preimage ?_ hq
    have he2 : {k | Regular d ((CompactShape.realize T' k).retimeClocks (σ x f))} =
        (({k | (CompactShape.realize T' k).orderedForks} ∩
          {k | (CompactShape.realize T' k).labels.Nodup ∧
            (∀ z, z ∈ (CompactShape.realize T' k).labels ↔ old z ∨ z = mark 0 false ∨ z = mark 0 true) ∧
            ¬(CompactShape.realize T' k).shareLeaf (mark 0 false) (mark 0 true)}) ∩
          {k | (CompactShape.realize T' k).trimKeep old = ((jointTree (d.v,d.t)).trimKeep old).map
            (CompactTree.retimeClocks (varianceMap x.D))}) ∩
          {k | (fk (CompactShape.realize T' k)).Nodup ∧
            ∀ q ∈ fk (CompactShape.realize T' k), σ x f q ∈ Ioo (0:ClockLevel) 1} := by
      ext k
      simp only [mem_inter_iff,mem_ofPred_eq]
      rw [regular_iff]
      tauto
    rw [he2]
    refine (((mset_ordered T').inter ?_).inter (mset_trim old T' _)).inter ?_
    · apply mset_const
      rintro a b ⟨p1,p2,p3⟩
      obtain ⟨l1,l2⟩ := realize_labels (mark 0 false : N h) (mark 0 true) T' a b
      rw [l1] at p1 p2
      exact ⟨p1,p2,fun hs => p3 (l2.mpr hs)⟩
    · obtain ⟨L,hL,hfk⟩ := fk_list T'
      have he3 : {k | (fk (CompactShape.realize T' k)).Nodup ∧
            ∀ q ∈ fk (CompactShape.realize T' k), σ x f q ∈ Ioo (0:ClockLevel) 1} =
          {k | (L.map (fun g => g k)).Nodup ∧
            ∀ q ∈ L.map (fun g => g k), q ∈ σ x f ⁻¹' Ioo (0:ClockLevel) 1} := by
        ext k
        simp only [mem_ofPred_eq,hfk k,Multiset.coe_nodup,Multiset.mem_coe,mem_preimage]
      rw [he3]
      exact mset_list L hL _ (measurableSet_Ioo.preimage hσ)
  show Measurable (fun p : Unit × SpineShape.clocks S =>
    if Regular d (view d e (S.realize p.2)) then F e (S.realize p.2) else 0)
  exact Measurable.ite hset (hF.1 S) measurable_const

private theorem live_gate (F : Pay h) (hF : live d F) : live d (gate d F) := by
  refine ⟨fun e => ⟨gate_meas d F e (hF.1 e),?_⟩,?_⟩
  · obtain ⟨B,hB⟩ := (hF.1 e).2
    refine ⟨B,fun P => ?_⟩
    unfold gate
    split_ifs
    · exact hB P
    · simpa using (abs_nonneg _).trans (hB P)
  · intro e P hs
    unfold gate
    split_ifs
    · exact hF.2 e P hs
    · rfl

end Probe

public theorem MovingSupport : SKSharp.MovingPlacement.MovingSupportStatement := by
  intro s
  refine Filter.Eventually.of_forall (fun k => Filter.Eventually.of_forall (fun n => ?_))
  intro x f h d hst F hF
  exact ⟨live_gate d F hF,outside_eq d hst F hF.2⟩

end SKSharp.Short.Proofs
