import SolitonClassification.Preparation.Tiling

/-! # Analytic extension on non-open sets -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

/-- Local real analytic extension at each point of a set. -/
def LocalMap (f : E → V) (A : Set E) :=
  ∀ x∈A,∃ u : E → V,AnalyticAt ℝ u x ∧ u =ᶠ[𝓝[A] x] f

theorem local_of_analytic (h : AnalyticOnNhd ℝ f A) : LocalMap f A :=
  fun x e => ⟨f,h x e,EventuallyEq.rfl⟩

theorem local_of_smooth (h : ContDiff ℝ ω f) : LocalMap f A :=
  local_of_analytic (fun _ _ => h.contDiffAt.analyticAt)

theorem LocalMap.cont (h : LocalMap f A) : ContinuousOn f A := by
  intro x u
  obtain ⟨v,a,b⟩ := h x u
  exact a.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem b.symm u

theorem LocalMap.restrict (h : LocalMap f A) (i : B ⊆ A) : LocalMap f B := by
  intro x u
  obtain ⟨v,a,b⟩ := h x (i u)
  exact ⟨v,a,b.filter_mono (nhdsWithin_mono x i)⟩

theorem LocalMap.opened (h : LocalMap f A) (i : IsOpen A) : AnalyticOnNhd ℝ f A := by
  intro x u
  obtain ⟨v,a,b⟩ := h x u
  rw [i.nhdsWithin_eq u] at b
  exact a.congr b

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

theorem LocalMap.comp (k : LocalMap g D) (h : LocalMap f A) (m : MapsTo f A D) :
    LocalMap (g ∘ f) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨p,q,b⟩ := k (f x) (m e)
  have a : AnalyticAt ℝ p (u x) := by rw [d.eq_of_nhdsWithin e];exact q
  refine ⟨p ∘ u,a.comp v,?_⟩
  exact (d.fun_comp p).trans (b.comp_tendsto ((h.cont x e).tendsto_nhdsWithin m))

theorem LocalMap.pair {p : E → W} (h : LocalMap f A) (k : LocalMap p A) :
    LocalMap (fun x => (f x,p x)) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨l,a,b⟩ := k x e
  refine ⟨fun y => (u y,l y),v.prod a,?_⟩
  filter_upwards [d,b] with y i j using Prod.ext i j

theorem LocalMap.id (A : Set E) : LocalMap (fun x => x) A :=
  local_of_smooth contDiff_id

theorem LocalMap.const (A : Set E) (v : V) : LocalMap (fun _ => v) A :=
  local_of_smooth contDiff_const

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

theorem LocalMap.add (h : LocalMap r A) (k : LocalMap s A) :
    LocalMap (fun x => r x+s x) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨p,a,b⟩ := k x e
  refine ⟨fun y => u y+p y,v.add a,?_⟩
  filter_upwards [d,b] with y i j using congrArg₂ (·+·) i j

theorem LocalMap.sub (h : LocalMap r A) (k : LocalMap s A) :
    LocalMap (fun x => r x-s x) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨p,a,b⟩ := k x e
  refine ⟨fun y => u y-p y,v.sub a,?_⟩
  filter_upwards [d,b] with y i j using congrArg₂ (·-·) i j

theorem LocalMap.mul (h : LocalMap r A) (k : LocalMap s A) :
    LocalMap (fun x => r x*s x) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨p,a,b⟩ := k x e
  refine ⟨fun y => u y*p y,v.mul a,?_⟩
  filter_upwards [d,b] with y i j using congrArg₂ (·*·) i j

theorem LocalMap.div (h : LocalMap r A) (k : LocalMap s A) (w : ∀ x∈A,s x≠0) :
    LocalMap (fun x => r x/s x) A := by
  intro x e
  obtain ⟨u,v,d⟩ := h x e
  obtain ⟨p,a,b⟩ := k x e
  refine ⟨fun y => u y/p y,v.div a (by rw [b.eq_of_nhdsWithin e];exact w x e),?_⟩
  filter_upwards [d,b] with y i j using congrArg₂ (·/·) i j

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.LocalMap.cont
#print axioms ClosedSimilarity.Preparation.LocalMap.restrict
#print axioms ClosedSimilarity.Preparation.LocalMap.opened
#print axioms ClosedSimilarity.Preparation.LocalMap.comp
#print axioms ClosedSimilarity.Preparation.LocalMap.pair
#print axioms ClosedSimilarity.Preparation.LocalMap.add
#print axioms ClosedSimilarity.Preparation.LocalMap.sub
#print axioms ClosedSimilarity.Preparation.LocalMap.mul
#print axioms ClosedSimilarity.Preparation.LocalMap.div
