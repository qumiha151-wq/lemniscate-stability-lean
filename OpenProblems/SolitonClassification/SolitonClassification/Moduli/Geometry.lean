import SolitonClassification.Preparation.Theorem

/-! # Regular deformations and finite representative sets -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open Families (cube glide glide_an glide_mem glide_start glide_injective glide_ratio)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RegularThrough (A : Set E) (p : E) :=
  ∃ g : ℝ → E,ContDiff ℝ ω g ∧ Function.Injective g ∧ g 0=p ∧
    (∀ t,g t∈A) ∧ ∀ t,deriv g t≠0

/-- A local readout suffices to detect a nonzero velocity along a curve. -/
theorem regular_readout {A : Set E} {g : ℝ → E} {D : E → ℝ} {a : ℝ}
    (ag : ContDiff ℝ ω g) (m : ∀ t,g t∈A) (d : LocalMap D A)
    (v : a∈Ioo (0:ℝ) 1) (w : ∀ t,D (g t)=glide a t) :
    ∀ t,deriv g t≠0 := by
  intro t e
  obtain ⟨u,h,z⟩ := d _ (m t)
  have q : Tendsto g (𝓝 t) (𝓝[A] (g t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ag.continuous.continuousAt,Eventually.of_forall m⟩
  have i : glide a =ᶠ[𝓝 t] u ∘ g := by
    filter_upwards [q.eventually z] with s b
    exact ((b.trans (w s))).symm
  have b := (h.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (ag.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq i
  rw [e,map_zero] at b
  have l := mul_pos (glide_ratio v) (Real.exp_pos t)
  have y := (((Real.hasDerivAt_exp t).const_mul ((1-a)/a)).const_add 1).inv
    (add_pos zero_lt_one l).ne'
  exact (div_ne_zero (neg_ne_zero.mpr l.ne') (pow_ne_zero 2 (add_pos zero_lt_one l).ne'))
    (y.unique b)

/-- Each point of a nonsingleton box lies on an injective regular
real analytic curve parametrized by the whole real line. -/
theorem Box.regular {A : Set E} {n : ℕ} [CompleteSpace E]
    (b : Box n A) (h : ¬A.Subsingleton) (p : E) (k : p∈A) :
    RegularThrough A p := by
  obtain ⟨d,_,u,v,a,b,e,r⟩ := b
  have pos : 0<d := by
    by_contra j
    have t : d=0 := by omega
    subst d
    apply h
    rw [←e]
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact congrArg u (Subsingleton.elim _ _)
  obtain ⟨x,l,rfl⟩ := e.ge k
  let i : Fin d := ⟨0,pos⟩
  let f (t : ℝ) (j : Fin d) := glide (x j) t
  have m (t : ℝ) : f t∈cube d := fun j => glide_mem (l j) t
  have z : ContDiff ℝ ω f := contDiff_pi.mpr fun j => glide_an (l j)
  have ag : ContDiff ℝ ω (u ∘ f) := contDiff_iff_contDiffAt.mpr fun t =>
    ((a.opened (cube_open _) _ (m t)).comp z.contDiffAt.analyticAt).contDiffAt
  have g (t : ℝ) : (u ∘ f) t∈A := e.le ⟨_,m t,rfl⟩
  have w (t : ℝ) : v ((u ∘ f) t) i=glide (x i) t := congrFun (r _ (m t)) i
  have read : LocalMap (fun y => v y i) A :=
    (local_of_smooth (A:=univ) (contDiff_apply ℝ ℝ i)).comp b (fun _ _ => mem_univ _)
  refine ⟨_,ag,?_,?_,g,regular_readout ag g read (l i) w⟩
  · intro s t j
    exact glide_injective (l i) ((w s).symm.trans
      ((congrArg (fun y => v y i) j).trans (w t)))
  · exact congrArg u (funext fun j => glide_start (l j))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

theorem Tiles.marks {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : Set E} (h : Tiles (Box n) A) :
    ∃ D : Set E,D.Finite ∧ D ⊆ A ∧ ∀ p∈A,∃ q∈D,joinIn A p q := by
  obtain ⟨ι,c,a,b,k,_⟩ := h
  let _ := c
  have pick : ∀ i,∃ q,q∈a i := fun i => (b i).nonempty
  choose q u using pick
  have sub (i : ι) : a i ⊆ A := fun _ e => (k _).mpr ⟨i,e⟩
  refine ⟨range q,finite_range q,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact sub i (u i)
  · intro p hp
    obtain ⟨i,e⟩ := (k p).mp hp
    refine ⟨q i,mem_range_self i,?_⟩
    rcases (b i).join p (q i) e (u i) with l|⟨f,w,t,s,m,j⟩
    · exact Or.inl l
    · exact Or.inr ⟨f,w,t,s,fun _ r => sub i (m r),j⟩

/-- On a bounded length band finitely many images suffice up to
analytic deformation. Each nonconstant arc stays in the band,
preserves signed turning number and never repeats an image. -/
theorem finite_representatives (M : ℝ) :
    ∃ D : Set Signature,D.Finite ∧ D ⊆ band portraits M ∧
    ∀ S,(∃ p∈band portraits M,Related (drawing p) S) →
      ∃ p∈band portraits M,Related (drawing p) S ∧
      ∃ q∈D,p=q ∨
      ∃ (f : ℝ → Signature) (m : ℤ),AnalyticOnNhd ℝ f (Icc (0:ℝ) 1) ∧
        f 0=p ∧ f 1=q ∧
        (∀ t∈Icc (0:ℝ) 1,f t∈band portraits M ∧ total (f t)=m*(2*Real.pi)) ∧
        (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) 1,Related (drawing (f t)) (drawing (f u)) ↔ t=u) := by
  obtain ⟨D,c,d,w⟩ := (finite_classification M).2.2.marks
  refine ⟨D,c,d,?_⟩
  rintro S ⟨p,b,e⟩
  obtain ⟨q,k,l⟩ := w p b
  refine ⟨p,b,e,q,k,?_⟩
  rcases l with j|⟨f,a,b₀,b₁,g,i⟩
  · exact Or.inl j
  obtain ⟨m,h,_⟩ := constant_winding isPreconnected_Icc (nonempty_Icc.mpr zero_le_one)
    a.continuousOn (fun _ u => prime_canonical (g u).1.1)
  exact Or.inr ⟨f,m,a,b₀,b₁,fun t u => ⟨g u,h t u⟩,fun _ j _ k =>
    (separate (g j).1 (g k).1).trans ⟨i j k,congrArg f⟩⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.regular_readout
#print axioms ClosedSimilarity.Preparation.Box.regular
#print axioms ClosedSimilarity.Preparation.Tiles.marks
#print axioms ClosedSimilarity.Preparation.finite_representatives
