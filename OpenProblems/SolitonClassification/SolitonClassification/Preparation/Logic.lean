import SolitonClassification.Preparation.Adapted

/-! # Boolean operations and analytic pullback -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

variable {D G : E → Prop} {g : E → ℝ} {L : Filter E}

theorem Decides.and (h : Decides o D) (b : Decides o G) :
    Decides o (fun y => D y ∧ G y) := by
  refine After.mono (After.and h b) ?_
  rintro x L _ ⟨a,k⟩
  filter_upwards [a,k] with y e r using and_congr e r

theorem Decides.or (h : Decides o D) (b : Decides o G) :
    Decides o (fun y => D y ∨ G y) := by
  refine After.mono (After.and h b) ?_
  rintro x L _ ⟨a,k⟩
  filter_upwards [a,k] with y e r using or_congr e r

theorem Decides.imp (h : Decides o D) (b : Decides o G) :
    Decides o (fun y => D y → G y) := by
  refine After.mono (After.and h b) ?_
  rintro x L _ ⟨a,k⟩
  filter_upwards [a,k] with y e r using imp_congr e r

theorem Decides.neg (h : Decides o D) : Decides o (fun y => ¬D y) :=
  After.mono h fun _ _ _ k => k.mono fun _ i => not_congr i

theorem Decides.congr (h : Decides o D) (i : ∀ y,D y ↔ G y) : Decides o G :=
  (funext fun y => propext (i y)) ▸ h

theorem Decides.all {I : Type} {S : Set I} (i : S.Finite)
    {D : I → E → Prop} (h : ∀ j∈S,Decides o (D j)) :
    Decides o (fun x => ∀ j∈S,D j x) := by
  refine (after_finite (D:=fun j => Agrees (D j)) i h).mono ?_
  intro x L _ k
  have e : ∀ᶠ y in L,∀ j∈S,D j x ↔ D j y := (eventually_all_finite i).mpr k
  exact e.mono fun _ a => ⟨fun b j l => (a j l).mp (b _ l),fun b j l => (a j l).mpr (b _ l)⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o v : E} {f : E → ℝ} {F : Set (E → ℝ)} {V : Set E} {r : ℝ}

variable {D G : E → Prop} {g : E → ℝ} {L : Filter E}

theorem Decides.equation (h : ContDiff ℝ ω f) : Decides o (fun x => f x=0) :=
  after_test h.contDiffAt.analyticAt

theorem Decides.equal (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Decides o (fun x => f x=g x) :=
  (Decides.equation (o:=o) (h.sub k)).congr fun _ => sub_eq_zero

theorem Decides.lt (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Decides o (fun x => f x<g x) := by
  refine After.mono (Decides.equal (o:=o) h k) ?_
  intro x L l e
  rcases lt_trichotomy (f x) (g x) with t|t|t
  · exact ((h.continuous.continuousAt.eventually_lt k.continuous.continuousAt t).filter_mono l).mono
      fun _ a => iff_of_true t a
  · exact e.mono fun _ a => iff_of_false t.not_lt (a.mp t).not_lt
  · exact ((k.continuous.continuousAt.eventually_lt h.continuous.continuousAt t).filter_mono l).mono
      fun _ a => iff_of_false t.not_gt a.not_gt

theorem Decides.le (h : ContDiff ℝ ω f) (k : ContDiff ℝ ω g) :
    Decides o (fun x => f x≤g x) :=
  (Decides.lt (o:=o) k h).neg.congr fun _ => not_lt

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {B : E → Filter E → Prop} {D : E → Prop} {x : V} {f : V → E}

theorem After.pull (h : After (f x) B) (a : ContDiff ℝ ω f) :
    After x (fun y L => B (f y) (Filter.map f L)) := by
  obtain ⟨S,i,b,k⟩ := h
  refine ⟨(fun g => g ∘ f) '' S,i.image _,?_,?_⟩
  · rintro _ ⟨g,e,rfl⟩;exact (b _ e).comp a.contDiffAt.analyticAt
  · filter_upwards [a.continuous.continuousAt.eventually k] with y t L l w
    exact t _ ((Filter.map_mono l).trans (a.continuous.tendsto y))
      (fun g e => w _ ⟨g,e,rfl⟩)

theorem Decides.precomp (h : Decides (f x) D) (a : ContDiff ℝ ω f) :
    Decides x (fun y => D (f y)) := After.pull (B:=Agrees D) (f:=f) (x:=x) h a

theorem After.at_map {o : E} (h : After o B) (a : ContDiff ℝ ω f) (e : f x=o) :
    After x (fun y L => B (f y) (Filter.map f L)) := by
  subst o;exact h.pull a

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Decides.and
#print axioms ClosedSimilarity.Preparation.Decides.or
#print axioms ClosedSimilarity.Preparation.Decides.imp
#print axioms ClosedSimilarity.Preparation.Decides.all
#print axioms ClosedSimilarity.Preparation.Decides.equal
#print axioms ClosedSimilarity.Preparation.Decides.lt
#print axioms ClosedSimilarity.Preparation.Decides.le
#print axioms ClosedSimilarity.Preparation.After.pull
#print axioms ClosedSimilarity.Preparation.Decides.precomp
