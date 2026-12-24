import SolitonClassification.Spiral.UnitRotations
import SolitonClassification.MomentSimilarFlow

/-! # Rotating closed expanders in physical time with prescribed inflections and sharp limits -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section

open ShapeMoments
open ShapeMoments.Images (Position Flow position Placement factor)

/-- A physical pure normal evolution, with no tangential velocity. Its
similarity formula retains the center and both generator coefficients. -/
def Evolves (p : Profile) :=
  ∃ X Y : Position, Flow p.c X Y ∧
    ∀ t ≥ (0:ℝ), ∃ φ : ℝ → ℝ, Function.Bijective φ ∧
      (∀ s, φ (s+p.c.period)=φ s+p.c.period) ∧ (∀ s, 0<deriv φ s) ∧
      ∀ s, position X Y t s = factor p.a p.b t*p.X (φ s)

theorem evolves (p : Profile) : Evolves p := by
  let m : ShapeMoments.Marked := ⟨p.c,p.a,p.b,0,0,fun s => by simpa using p.law s⟩
  obtain ⟨d,h,i⟩ := m.scale_exists
  let l : Placement m := ⟨d,0,0,h,i,by simp [m],by simp [m]⟩
  have z : l.center=0 := by simp [ShapeMoments.Images.Placement.center,l,ShapeMoments.Images.plane]
  refine ⟨l.flowX,l.flowY,l.evolution,fun t _ =>
    ⟨l.label t,l.label_bijective t,l.label_shift t,l.label_deriv t,fun s => ?_⟩⟩
  rw [l.formula,z,zero_add,sub_zero]
  rfl

end

/-! ## Using the full shifted curve to select a parameter at a self-intersection -/

section

open Branch Selected.Family Selected.Family.Mirror Reflection SlowStress ShapeMoments.Shooting
variable {p q : Profile} {x y u v r s : ℝ} {j : Bool} {z b : ℂ}


/-- Shift the entire map. This distinguishes parameters even at a
self-intersection where the positions alone agree. -/
def trace (p : Profile) (s t : ℝ) := p.X (s+t)

theorem relabel (p : Profile) (s : ℝ) :
    ∃ t ∈ Ico 0 p.c.period, p.c.k s=p.c.k t ∧ trace p s = trace p t := by
  have m : Function.Periodic (fun u => (p.c.k u, trace p u)) p.c.period := by
    intro u
    refine Prod.ext (p.c.periodic_k u) (funext (fun t => ?_))
    change p.X (u+p.c.period+t)=p.X (u+t)
    rw [add_right_comm]
    exact Images.periodic p _
  obtain ⟨t,i,e⟩ := m.exists_mem_Ico p.c.period_pos s 0
  rw [zero_add] at i
  exact ⟨t,i,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem trace_unique (h : PrimitiveZero p)
    (i : x ∈ Ico (0:ℝ) p.c.period) (k : y ∈ Ico (0:ℝ) p.c.period)
    (f : trace p x=trace p y) : x=y := by
  have ord {a b : ℝ} (j : a ∈ Ico (0:ℝ) p.c.period)
      (l : b ∈ Ico (0:ℝ) p.c.period) (g : trace p a=trace p b) : b≤a := by
    by_contra! e
    have u : Function.Periodic p.X (b-a) := by
      intro t
      have q := congrFun g (t-a)
      unfold trace at q
      rw [show t+(b-a)=b+(t-a) by ring,← q,add_sub_cancel]
    have r := h.2.2.2.1 _ (sub_pos.mpr e) u
    linarith only [r,j.1,l.2]
  exact le_antisymm (ord k i f.symm) (ord i k f)

end

/-! ## Infinite overlap identifies the roots and the shifted maps -/

section

open Branch Selected.Family Selected.Family.Mirror Reflection SlowStress ShapeMoments.Shooting
variable {p q : Profile} {x y u v r s : ℝ} {j : Bool} {z b : ℂ}

theorem similarity_inj (n : z ≠ 0) :
    Function.Injective (sim j z b) := by
  intro x y e
  unfold sim at e
  have v := mul_left_cancel₀ n (add_right_cancel e)
  cases j
  · exact v
  · exact (starRingEnd ℂ).injective v

structure MatchImage (p q : Profile) (s r : ℝ) : Prop where
  nz : r≠0
  zero : ∀ x, q.c.k x=0 ↔ p.c.k (s+r*x)=0
  shift : ∀ x y, trace q x=trace q y ↔ trace p (s+r*x)=trace p (s+r*y)

theorem match_image (n : z≠0) (m : r≠0)
    (e : q.X=(sim j z b ∘ p.X) ∘ label s r) : MatchImage p q s r := by
  refine ⟨m,fun x => ?_,fun x y => ?_⟩
  · have i : sign j ≠ 0 := by cases j <;> norm_num [sign]
    rw [induced n e,mul_eq_zero,or_iff_right m,mul_eq_zero,or_iff_right i]
  have f (x u : ℝ) :
      trace q x u = sim j z b (trace p (s+r*x) (r*u)) := by
    simp only [trace,e,Function.comp_apply,label,mul_add,add_assoc]
  constructor
  · intro l
    funext t
    have v := congrFun l (t/r)
    rw [f,f,mul_div_cancel₀ _ m] at v
    exact similarity_inj n v
  · intro l
    funext t
    rw [f,f,l]

theorem infinite_match (n : z≠0) (w : (sim j z b '' range p.X ∩ range q.X).Infinite) :
    ∃ s r, MatchImage p q s r := by
  have v : ShapeMoments.Shooting.Regular p.X 1 := ShapeMoments.Shooting.regular (Images.marked p)
  have u : ShapeMoments.Shooting.Regular q.X 1 := ShapeMoments.Shooting.regular (Images.marked q)
  rw [← range_comp] at w
  obtain ⟨s,r,h,e⟩ := infinite_overlap (v.transformed j n b) u ((Images.periodic p).comp _)
    (Images.periodic q) p.c.period_pos q.c.period_pos w
  rw [mul_one] at h
  have f : 0 < |r| := h.symm ▸ one_div_pos.mpr (norm_pos_iff.mpr n)
  exact ⟨s,r,match_image n (abs_pos.mp f) e⟩

end

/-! ## Different counts on primitive periods imply finite overlap under every similarity -/

section

open Branch Selected.Family Selected.Family.Mirror Reflection SlowStress ShapeMoments.Shooting
variable {p q : Profile} {x y u v r s : ℝ} {j : Bool} {z b : ℂ}

theorem MatchImage.equal_counts (h : MatchImage p q s r)
    (a : PrimitiveZero p) (c : PrimitiveZero q) : (roots q).ncard=(roots p).ncard := by
  choose f l k m using (fun t : ℝ => relabel p (s+r*t))
  suffices g : BijOn f (roots q) (roots p) from g.ncard_eq
  refine ⟨?_,?_,?_⟩
  · intro t i
    exact ⟨l t,(k t).symm.trans ((h.zero t).mp i.2)⟩
  · intro t g u i e
    apply trace_unique c g.1 i.1
    rw [h.shift,m t,m u,e]
  · intro t i
    let u := (t-s)/r
    have e : s+r*u=t := by unfold u; rw [mul_div_cancel₀ _ h.nz,add_sub_cancel]
    obtain ⟨w,b,j,g⟩ := relabel q u
    have o := (h.shift _ _).mp g
    rw [e] at o
    refine ⟨w,⟨b,j.symm.trans ((h.zero u).mpr ?_)⟩,
      trace_unique a (l w) i.1 ((o.trans (m w)).symm)⟩
    rw [e]
    exact i.2

theorem Count.separate {m n : ℕ} (i : Count p m) (k : Count q n)
    (a : PrimitiveZero p) (c : PrimitiveZero q) (u : m≠n) : Separate p q := by
  intro j z b
  by_cases v : z=0
  · refine (finite_singleton b).subset ?_
    rintro _ ⟨⟨x,_,rfl⟩,_⟩
    simp [sim,v]
  by_contra e
  obtain ⟨s,r,g⟩ := infinite_match v e
  exact u (i.exact_count.symm.trans ((g.equal_counts a c).symm.trans k.exact_count))

end

/-! ## Exact-count rotating expanders in physical time and all similarity classes in this family -/

section

/-- The unit generator, either orientation of rotation, physical-time flow,
an exact count for the least period, separation by count and sharp limits. -/
theorem rotating_expanders :
    ∃ (C : ℝ) (N : ℕ) (g : ℕ → Profile), C ≤ -1/100 ∧
      (∀ σ : ℝ, ∀ e : σ^2=1,
        (∀ i, Canonical (units g e i) σ ∧ Count (units g e i) (2*(i+N+1)) ∧
          Evolves (units g e i)) ∧ UnitLimits C σ (units g e)) ∧
      (∀ s i, (units g (σ:=-1) (by norm_num) i).X s =
        conj ((units g (σ:=1) (by norm_num) i).X s)) ∧
      ∀ (σ τ : ℝ) (e : σ^2=1) (h : τ^2=1) (i j : ℕ), i≠j →
        Separate (units g e i) (units g h j) := by
  obtain ⟨C,N,g,q,f⟩ := canonical_counts
  refine ⟨C,N,g,q,fun σ e =>
    ⟨fun i => ⟨((f σ e).1 i).1,((f σ e).1 i).2,evolves _⟩,(f σ e).2⟩,
    fun s i => opposite (g i) s,?_⟩
  intro σ τ e h i j u
  obtain ⟨v,c⟩ := (f σ e).1 i
  obtain ⟨w,d⟩ := (f τ h).1 j
  exact c.separate d v.primitive w.primitive (by omega)

theorem for_every_even :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ p q : Profile, Canonical p 1 ∧ Canonical q (-1) ∧ Count p n ∧ Count q n ∧
        Evolves p ∧ Evolves q ∧ ∀ s, q.X s=conj (p.X s) := by
  filter_upwards [canonical_even] with n h e
  obtain ⟨p,q,a,b,c,d,j⟩ := h e
  exact ⟨p,q,a,b,c,d,evolves p,evolves q,j⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.evolves
#print axioms ClosedSimilarity.Limits.Spiral.relabel
#print axioms ClosedSimilarity.Limits.Spiral.trace_unique
#print axioms ClosedSimilarity.Limits.Spiral.match_image
#print axioms ClosedSimilarity.Limits.Spiral.infinite_match
#print axioms ClosedSimilarity.Limits.Spiral.MatchImage.equal_counts
#print axioms ClosedSimilarity.Limits.Spiral.Count.separate
#print axioms ClosedSimilarity.Limits.Spiral.rotating_expanders
#print axioms ClosedSimilarity.Limits.Spiral.for_every_even
