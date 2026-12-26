import LengthGrowth.LongChords.PhaseEvolution

/-! # Classification of the inverse-coordinate equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

structure Clock (v : ℝ → ℝ) (L : ℝ) where
  e : ℝ ≃o ℝ
  start : e 0=0
  d : ∀ x, HasDerivAt (fun u => e u) (v (e x)) x
  T : ℝ
  pos : 0<T
  period : ∀ x,e (x+T)=e x+L

theorem clock {v : ℝ → ℝ} (p : 0<r) (g : Continuous v)
    (h : ∀ s,0<v s) (per : Function.Periodic v r) :
    Nonempty (Clock v r) := by
  let f (s) := (v s)⁻¹
  have c : Continuous f := g.inv₀ (fun s => (h s).ne')
  have a : ∀ s,0<f s := fun s => inv_pos.mpr (h s)
  have b : Function.Periodic f r := fun s => by simp only [f,per s]
  let F (x) := ∫ s in 0..x,f s
  have d (x) : HasDerivAt F (f x) x := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 x) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have j : Continuous F := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  let i := c.intervalIntegrable (μ:=volume) 0 r
  let e := (strictMono_of_hasDerivAt_pos d a).orderIsoOfSurjective F (j.surjective
    (b.tendsto_atTop_intervalIntegral_of_pos' i a p)
    (b.tendsto_atBot_intervalIntegral_of_pos' i a p))
  have inv (x : ℝ) : F (e.symm x)=x := e.apply_symm_apply x
  have start : F 0=0 := by simp [F]
  refine ⟨⟨e.symm,?_,?_,F r,start ▸ strictMono_of_hasDerivAt_pos d a p,?_⟩⟩
  · apply e.injective
    exact (inv _).trans start.symm
  · intro x
    have ds := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (d (e.symm x))
      (a _).ne' (Eventually.of_forall inv)
    simpa only [f,inv_inv] using ds
  intro s
  apply e.injective
  rw [e.apply_symm_apply]
  change s+F r=F (e.symm s+r)
  have eq := b.intervalIntegral_add_eq (e.symm s) 0
  rw [zero_add] at eq
  exact Eq.symm ((intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 (e.symm s)) (c.intervalIntegrable _ _)).symm.trans
      (congrArg₂ (·+·) (inv s) eq))

end Similarity

end

/-! ## The two components of the profile acceleration -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Evolution
variable {Y : Shape} (E : Evolution Y)

theorem acceleration (h : t∈E.J) (s : ℝ) :
    let ν := den E.q t
    let H := speed E.q t 0/E.rate t
    let x := Y.U s*ν s
    let y := Y.V s*ν s
    (Y.U s*deriv ν s - Y.κ s*Y.V s*ν s)*ν s =
      -E.A t*Y.x s+E.B t*Y.y s+H*x/(x^2+y^2) ∧
    (Y.V s*deriv ν s + Y.κ s*Y.U s*ν s)*ν s =
      -E.A t*Y.y s-E.B t*Y.x s+H*y/(x^2+y^2) := by
  let n := den E.q t s
  have np : 0<n := E.pos t h s
  have q : (Y.U s*n)^2+(Y.V s*n)^2=n^2 := by
    linear_combination n^2*Y.unit s
  have j (z : ℝ) : speed E.q t 0/E.rate t*(z*n)/((Y.U s*n)^2+(Y.V s*n)^2) =
      (n*deriv (den E.q t) s+Y.along (E.A t) (E.B t) s)*z := by
    rw [q,←E.flux h s]
    change n*(n*deriv (den E.q t) s+_)*(z*n)/n^2=_
    field_simp
  have i : Y.κ s*n^2+Y.support (E.A t) (E.B t) s=0 := E.normal t h s
  dsimp only
  rw [j,j]
  unfold Shape.support Shape.h Shape.g at i
  unfold Shape.along Shape.h Shape.g
  unfold n at *
  constructor
  · linear_combination -Y.V s*i-(E.A t*Y.x s-E.B t*Y.y s)*Y.unit s
  · linear_combination Y.U s*i-(E.A t*Y.y s+E.B t*Y.x s)*Y.unit s
end Evolution
end Similarity

end

/-! ## Reduction to the previously verified harmonic profile system -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate PhaseLimit
namespace Evolution
variable {Y : Shape} (E : Evolution Y)

def profile (h : t∈E.J) (c : Clock (den E.q t) Y.L) :
    RelativeProfile (E.A t) (E.B t) (speed E.q t 0/E.rate t) where
  L := c.T
  lp := c.pos
  x s := Y.x (c.e s)
  y s := Y.y (c.e s)
  p s := Y.U (c.e s)*den E.q t (c.e s)
  q s := Y.V (c.e s)*den E.q t (c.e s)
  px s := by simp only [c.period,Y.px (c.e s)]
  py s := by simp only [c.period,Y.py (c.e s)]
  pp s := by simp only [c.period,Y.pu (c.e s),period (E.smooth t h) (E.lift t h) (c.e s)]
  pq s := by simp only [c.period,Y.pv (c.e s),period (E.smooth t h) (E.lift t h) (c.e s)]
  nv s := by
    simp only [mul_pow,←add_mul,Y.unit,one_mul]
    exact sq_pos_of_pos (E.pos t h _)
  dx s := (Y.dx (c.e s)).comp s (c.d s)
  dy s := (Y.dy (c.e s)).comp s (c.d s)
  dp s := by
    apply (((Y.du (c.e s)).mul (E.diff h (c.e s)).hasDerivAt).comp s (c.d s)).congr_deriv
    exact Eq.trans (by ring) (E.acceleration h (c.e s)).1
  dq s := by
    apply (((Y.dv (c.e s)).mul (E.diff h (c.e s)).hasDerivAt).comp s (c.d s)).congr_deriv
    exact Eq.trans (by ring) (E.acceleration h (c.e s)).2

theorem harmonics (h : t∈E.J) :
    ∃ c : Clock (den E.q t) Y.L, ∃ w : ℝ,
      0<w ∧ w^2=E.A t ∧ Y.x 0*Y.V 0-Y.y 0*Y.U 0≠0 ∧
      (∀ s, Y.x (c.e s) = Y.x 0*cos (w*s)+Y.U 0*den E.q t 0/w*sin (w*s) ∧
            Y.y (c.e s) = Y.y 0*cos (w*s)+Y.V 0*den E.q t 0/w*sin (w*s)) ∧
      (E.B t≠0 → ∀ s, Y.x s^2+Y.y s^2=Y.x 0^2+Y.y 0^2) ∧
      (E.B t=0 → ∀ s, speed E.q t s=0) := by
  obtain ⟨c⟩ := clock Y.lp (E.diff h).continuous (E.pos t h) (period (E.smooth t h) (E.lift t h))
  obtain ⟨w,p,d,k,z,rot,n⟩ := (E.profile h c).ellipse
  simp only [profile,c.start] at k z rot
  refine ⟨c,w,p,d,?_,z,?_,?_⟩
  · intro f
    exact k (by linear_combination den E.q t 0*f)
  · intro b s
    simpa only [c.e.apply_symm_apply] using rot b (c.e.symm s)
  intro b s
  rw [E.drift h s]
  exact (div_eq_zero_iff.mp (n b)).resolve_right (E.rp t h).ne'
end Evolution
end Similarity

end

/-! ## Dilation is fixed and noncircular profiles have no phase drift -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Shape

theorem radial_point (Y : Shape) : ∃ s,Y.g s=0 := by
  let R (s : ℝ) := Y.x s^2+Y.y s^2
  have d (s : ℝ) : HasDerivAt R (2*Y.g s) s := by
    apply (((Y.dx s).pow 2).add ((Y.dy s).pow 2)).congr_deriv
    norm_num [g];ring
  have eq : R 0=R Y.L := by
    simpa only [zero_add] using (show R 0=R (0+Y.L) by simp only [R,Y.px 0,Y.py 0])
  obtain ⟨s,_,u⟩ := exists_hasDerivAt_eq_zero Y.lp
    (show Continuous R from continuous_iff_continuousAt.mpr (fun s => (d s).continuousAt)).continuousOn
    eq (fun x _ => d x)
  exact ⟨s,by linarith only [u]⟩
end Shape
namespace Evolution
variable {Y : Shape} (E : Evolution Y)

theorem same_dilation (x : a∈E.J) (y : b∈E.J) : E.A a=E.A b := by
  obtain ⟨s,j⟩ := Y.radial_point
  have p := E.normal a x s
  have q := E.normal b y s
  simp only [Shape.support,j,mul_zero,add_zero] at p q
  have nz : Y.h s≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at p
    exact mul_ne_zero (E.curved x _) (sq_pos_of_pos (E.pos a x _)).ne' p
  rw [E.freeze x y] at p
  exact mul_right_cancel₀ nz (by linarith only [p,q])

theorem expands (x : a∈E.J) : 0<E.A a := by
  obtain ⟨_,w,p,d,_⟩ := E.harmonics x
  rw [←d]
  exact sq_pos_of_pos p

theorem noncircle (n : ¬∀ s,Y.x s^2+Y.y s^2=Y.x 0^2+Y.y 0^2) (h : t∈E.J) :
    E.B t=0 ∧ ∀ s,speed E.q t s=0 := by
  obtain ⟨_,_,_,_,_,_,rot,drift⟩ := E.harmonics h
  have z : E.B t=0 := by by_contra b;exact n (rot b)
  exact ⟨z,drift z⟩
end Evolution
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.clock
#print axioms LengthGrowth.LongChords.Similarity.Evolution.acceleration
#print axioms LengthGrowth.LongChords.Similarity.Evolution.harmonics
#print axioms LengthGrowth.LongChords.Similarity.Evolution.same_dilation
#print axioms LengthGrowth.LongChords.Similarity.Evolution.noncircle
