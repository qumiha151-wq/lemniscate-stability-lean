import SolitonClassification.NearMinimum.BoundaryPair

/-! # Uniform two-point estimates for perturbed cyclic triples -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

/-- The logarithmic derivative of a positive comparison weight need only
be bounded locally, with no prescribed shape of the two tails. -/
structure Weight (h : ℝ → ℝ) (l r : ℝ) : Prop where
  pos : ∀ t∈Icc l r, 0<h t
  slow : ∀ t∈Icc l r, ∃ d, HasDerivAt h d t ∧ |d|≤h t/16

structure Forced (f : Leg) (h : ℝ → ℝ) (l r B : ℝ) : Prop where
  nn : 0≤B
  ode : ∀ t∈Icc l r, ∃ u v w,
    HasDerivAt f.k (f.v t+u) t ∧ HasDerivAt f.v (f.F t+v) t ∧
    HasDerivAt f.F (f.k t+w) t ∧
    |u|≤B*h t ∧ |v|≤B*h t ∧ |w|≤B*h t

namespace Forced
variable (a : Forced f h l r B)
include a

theorem total (j : t∈Icc l r) :
    ∃ u, HasDerivAt f.total (f.total t+u) t ∧ |u|≤3*B*h t := by
  obtain ⟨u,v,w,x,y,z,b,c,d⟩ := a.ode t j
  refine ⟨u+v+w,((x.add y).add z).congr_deriv ?_,?_⟩
  · unfold Leg.total;ring
  exact (abs_add_le _ _).trans (by linarith only [abs_add_le u v,b,c,d])

theorem size (j : t∈Icc l r) :
    ∃ d, HasDerivAt f.size d t ∧
      d≤f.total t^2-f.size t/2+6*(B*h t)^2 := by
  obtain ⟨u,v,w,x,y,z,b,c,k⟩ := a.ode t j
  refine ⟨_,(((x.pow 2).add (y.pow 2)).add (z.pow 2)),?_⟩
  have bound {x y : ℝ} (j : |y|≤B*h t) : 2*x*y≤x^2/2+2*(B*h t)^2 := by
    have m := pow_le_pow_left₀ (abs_nonneg _) j 2
    rw [sq_abs] at m
    nlinarith only [m,sq_nonneg (x-2*y)]
  simp only [Leg.size,Leg.total]
  norm_num
  linarith only [bound (x:=f.k t) b,bound (x:=f.v t) c,bound (x:=f.F t) k]

end Forced
end Passage

end

/-! ## A scalar differential comparison in each direction -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

/-- Comparison for a scalar differential inequality on a finite interval.
The exponential is only used to prove the order and does not enter the
bounds. -/
theorem compare_scalar {z : ℝ → ℝ} (m : ℝ) (j : s≤t)
    (d : ∀ x ∈ Icc s t, ∃ u, HasDerivAt z u x ∧ 0≤u+m*z x) :
    Real.exp (m*s)*z s≤Real.exp (m*t)*z t := by
  apply Ray.rises (f:=fun x => Real.exp (m*x)*z x) j
  intro x k
  obtain ⟨u,a,b⟩ := d x k
  refine ⟨_,((hasDerivAt_const_mul m).exp.mul a),?_⟩
  change 0≤Real.exp (m*x)*m*z x+Real.exp (m*x)*u
  linarith only [mul_nonneg (Real.exp_pos (m*x)).le b]

theorem backward {z : ℝ → ℝ} (j : s≤t) (b : z t≤0)
    (d : ∀ x ∈ Icc s t, ∃ u, HasDerivAt z u x ∧ z x≤u) : z s≤0 := by
  have h := compare_scalar (z:=z) (-1) j (by
    intro x k
    obtain ⟨u,l,m⟩ := d x k
    exact ⟨u,l,by linarith only [m]⟩)
  exact nonpos_of_mul_nonpos_right
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le b)) (Real.exp_pos _)

theorem forward {z : ℝ → ℝ} (j : s≤t) (b : 0≤z s)
    (d : ∀ x ∈ Icc s t, ∃ u, HasDerivAt z u x ∧ 0≤u+z x/2) : 0≤z t := by
  have h := compare_scalar (z:=z) (1/2) j (by
    intro x k
    obtain ⟨u,l,m⟩ := d x k
    exact ⟨u,l,by linarith only [m]⟩)
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le b).trans h) (Real.exp_pos _)

end Passage

end

/-! ## A length-independent inverse estimate with explicit constants -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

namespace Forced
variable (a : Forced f h l r B) (w : Weight h l r)
include a w

theorem signed (k : |f.total r|≤B*h r) (j : t∈Icc l r) (i : |e|=1) :
    e*f.total t≤4*B*h t := by
  apply sub_nonpos.mp
  refine backward (z:=fun x => e*f.total x-4*B*h x) j.2 ?_ ?_
  · have m := (le_abs_self (e*f.total r)).trans (by rw [abs_mul,i,one_mul])
    exact sub_nonpos.mpr (by linarith only [m,abs_nonneg (f.total r),k])
  intro x b
  have g : x∈Icc l r := ⟨j.1.trans b.1,b.2⟩
  obtain ⟨u,m,p⟩ := a.total g
  obtain ⟨v,d,n⟩ := w.slow _ g
  have y : -(3*B*h x) ≤ e*u := (abs_le.mp (show |e*u|≤3*B*h x by
    rw [abs_mul,i,one_mul];exact p)).1
  have c := mul_le_mul_of_nonneg_left (abs_le.mp n).2 a.nn
  refine ⟨_,(m.const_mul e).sub (d.const_mul (4*B)),?_⟩
  linarith only [y,c,mul_nonneg a.nn (w.pos x g).le]

theorem total_bound (k : |f.total r|≤B*h r) (j : t∈Icc l r) :
    |f.total t|≤4*B*h t := by
  have b := a.signed w k j (e:= -1) (by norm_num)
  have c := a.signed w k j (e:= 1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [b,c]

theorem energy (s : f.size l≤(10*B*h l)^2) (k : |f.total r|≤B*h r) (j : t∈Icc l r) :
    f.size t≤(10*B*h t)^2 := by
  apply sub_nonneg.mp
  refine forward (z:=fun x => (10*B*h x)^2-f.size x) j.1 (sub_nonneg.mpr s) ?_
  intro x b
  have g : x∈Icc l r := ⟨b.1,b.2.trans j.2⟩
  obtain ⟨u,m,p⟩ := a.size g
  obtain ⟨v,d,n⟩ := w.slow _ g
  have y := pow_le_pow_left₀ (abs_nonneg _) (a.total_bound w k g) 2
  rw [sq_abs] at y
  have c := mul_le_mul_of_nonneg_left (abs_le.mp n).1
    (mul_nonneg (sq_nonneg B) (w.pos x g).le)
  refine ⟨_,(((d.const_mul (10*B)).pow 2).sub m),?_⟩
  norm_num
  linarith only [p,y,c,sq_nonneg (B*h x)]

end Forced
end Passage

end

/-! ## Absorbing a small nonlinear perturbation on an arbitrary finite segment -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

def Capped (f : Leg) (h : ℝ → ℝ) (l r B : ℝ) :=
  ∀ t ∈ Icc l r, √(f.size t)≤B*h t

theorem Capped.components (a : Capped f h l r B) (j : t∈Icc l r) :
    |f.k t|≤B*h t ∧ |f.v t|≤B*h t ∧ |f.F t|≤B*h t := by
  have m := a t j
  have e (x : ℝ) (g : x^2≤f.size t) : |x|≤B*h t := by
    rw [←Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt g).trans m
  refine ⟨e _ ?_,e _ ?_,e _ ?_⟩ <;> unfold Leg.size <;>
    linarith only [sq_nonneg (f.k t),sq_nonneg (f.v t),sq_nonneg (f.F t)]

theorem Weight.cont (w : Weight h l r) : ContinuousOn h (Icc l r) := by
  intro t j
  obtain ⟨_,a,_⟩ := w.slow t j
  exact a.continuousAt.continuousWithinAt

theorem Weight.maximum (w : Weight h l r) (i : l≤r) (c : ContinuousOn f.size (Icc l r)) :
    ∃ C≥0, Capped f h l r C ∧ ∃ t∈Icc l r, √(f.size t)=C*h t := by
  have d := c.sqrt.div w.cont (fun x j => (w.pos x j).ne')
  obtain ⟨t,j,p⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr i) d
  exact ⟨_,div_nonneg (Real.sqrt_nonneg _) (w.pos t j).le,
    fun x k => (div_le_iff₀ (w.pos x k)).mp (p k),
    t,j,(div_mul_cancel₀ _ (w.pos t j).ne').symm⟩

theorem absorb (w : Weight h l r) (i : l≤r) (c : ContinuousOn f.size (Icc l r))
    (b : 0≤B) (u : √(f.size l)≤B*h l) (v : |f.total r|≤B*h r)
    (k : ∀ C≥0, Capped f h l r C → Forced f h l r (B+C/20)) :
    Capped f h l r (20*B) := by
  obtain ⟨C,p,a,t,j,m⟩ := w.maximum i c
  have z := k C p a
  have g : f.size l≤(10*(B+C/20)*h l)^2 := by
    have d := u.trans (mul_le_mul_of_nonneg_right
      (show B≤10*(B+C/20) by linarith) (w.pos l (left_mem_Icc.mpr i)).le)
    simpa only [Real.sq_sqrt (f.size_nn l)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) d 2
  have d := z.energy w g (v.trans (mul_le_mul_of_nonneg_right
    (by linarith) (w.pos r (right_mem_Icc.mpr i)).le)) j
  have x := Real.sqrt_le_sqrt d
  rw [m,Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) z.nn) (w.pos t j).le)] at x
  have y := (mul_le_mul_iff_left₀ (w.pos t j)).mp x
  exact fun t j => (a t j).trans (mul_le_mul_of_nonneg_right (by linarith only [y]) (w.pos t j).le)

end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Forced.size
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.backward
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.forward
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Forced.energy
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.absorb
