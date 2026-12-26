import LengthGrowth.LongChords.PhaseSimilarity

/-! # Every centered similarity in phase variables is an expanding ellipse -/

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

open Coordinate
namespace Motion
variable {Y : Shape} (M : Motion Y)

theorem diff_den (h : t∈M.J) (s : ℝ) : DifferentiableAt ℝ (den M.q t) s :=
  (dx (pq (M.smooth t h s))).differentiableAt

theorem dual_chain (h : t∈M.J) {D : ℂ}
    (d : HasDerivAt (fun x => dual (velocity M.X t x)) D (M.q (t,s))) :
    (den M.q t s:ℂ)*D=M.m t/(M.l t:ℂ)^2 *
      (Y.T s*(((deriv (den M.q t) s:ℝ):ℂ)+Y.κ s*I*den M.q t s)) := by
  have i := d.scomp s (h:=fun x => M.q (t,x)) (g₁:=fun a => dual (velocity M.X t a))
    (dx ((M.smooth t h s).differentiableAt (by norm_num)))
  have j := ((Y.direction_deriv s).mul (M.diff_den h s).hasDerivAt.ofReal_comp).const_mul
    (M.m t/(M.l t:ℂ)^2)
  have b := i.unique (j.congr_of_eventuallyEq (Eventually.of_forall (M.dual_space h)))
  rw [Complex.real_smul] at b
  change (den M.q t s:ℂ)*D=_ at b
  rw [b];ring

theorem material (h : t∈M.J) (s : ℝ) :
    partialTime M.X (t,M.q (t,s)) =
    -M.m t*(M.rate t:ℂ)*(den M.q t s:ℂ)*Y.T s*
      (((deriv (den M.q t) s:ℝ):ℂ)+Y.κ s*I*den M.q t s) := by
  obtain ⟨_,_,D,d,f⟩ := M.solves t h (M.q (t,s))
  have j := (dt (M.diff t h (M.q (t,s)))).unique f
  rw [j,M.size h s,Complex.ofReal_div]
  have p : (M.l t:ℂ)≠0 := by exact_mod_cast (M.lp t h).ne'
  have q : (den M.q t s:ℂ)≠0 := by exact_mod_cast (M.pos t h s).ne'
  have v := M.dual_chain h d
  unfold rate
  push_cast
  field_simp at v ⊢
  linear_combination -(M.γ:ℂ)*v

theorem moving (h : t∈M.J) (s : ℝ) :
    partialTime M.X (t,M.q (t,s))+(speed M.q t s:ℂ)*velocity M.X t (M.q (t,s)) =
      M.m t*(M.rate t:ℂ)*((M.A t:ℂ)+M.B t*I)*Y.point s := by
  have i := Coordinate.along (b:=fun r => M.q (r,s)) (M.diff t h _)
    (dt ((M.smooth t h s).differentiableAt (by norm_num)))
  have z := i.unique (((M.dm h).mul_const (Y.point s)).congr_of_eventuallyEq (by
    filter_upwards [M.op.mem_nhds h] with x hx
    exact M.trace x hx s))
  rw [Complex.real_smul] at z
  rw [velocity,deriv_space_eq_partialSpace (M.diff t h (M.q (t,s)))]
  exact z
end Motion
end Similarity

end

/-! ## The two component equations with all changes of parameter justified -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Motion
variable {Y : Shape} (M : Motion Y)

theorem components (h : t∈M.J) (s : ℝ) :
    let n := den M.q t s
    let w := deriv (den M.q t) s
    let d := Y.support (M.A t) (M.B t) s
    let g := Y.along (M.A t) (M.B t) s
    Y.κ s*n^2+d=0 ∧ n*w+g=current M.q (M.rate t) t s := by
  have j := M.moving h s
  rw [M.material h s,M.space h s,mul_assoc (M.m t*(M.rate t:ℂ)),Y.local_components] at j
  have n : (den M.q t s:ℂ)≠0 := by exact_mod_cast (M.pos t h s).ne'
  have z : (M.rate t:ℂ)≠0 := by exact_mod_cast (M.rate_pos h).ne'
  have p : Y.T s ≠ 0 := norm_ne_zero_iff.mp (by rw [Y.direction_norm];norm_num)
  have c : (current M.q (M.rate t) t s:ℂ)=
      ((den M.q t s*deriv (den M.q t) s + Y.along (M.A t) (M.B t) s:ℝ):ℂ)+
      ((Y.κ s*(den M.q t s)^2+Y.support (M.A t) (M.B t) s:ℝ):ℂ)*I := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (M.nz h) z) p)
    unfold current
    push_cast
    field_simp at j ⊢
    linear_combination j
  exact ⟨by simpa [pow_two] using (congrArg Complex.im c).symm, by simpa [pow_two] using (congrArg Complex.re c).symm⟩

theorem d_deriv {f : ℝ → ℝ} (d : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t :=
  ((d.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1:ℝ))

def evolution : Evolution Y where
  J := M.J
  op := M.op
  con := M.con
  P := M.P
  q := M.q
  smooth := M.smooth
  lift := M.lift
  pos := M.pos
  A := M.A
  B := M.B
  rate := M.rate
  dA t h := ((((M.cl t h).differentiableAt (by norm_num)).pow 3).mul
    (d_deriv (M.cl t h))).div_const _
  dB t h := ((((M.cl t h).differentiableAt (by norm_num)).pow 4).mul
    (d_deriv (M.cr t h))).div_const _
  rp t h := M.rate_pos h
  normal t h s := (M.components h s).1
  tangent t h s := (M.components h s).2
end Motion
end Similarity

end

/-! ## The ellipse theorem for the effective equation in phase labels -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Motion
variable {Y : Shape} (M : Motion Y)

theorem affine_scale (x : a∈M.J) (y : b∈M.J) :
    M.l b^4=M.l a^4+12*M.γ*M.A a*(b-a) := by
  let f (t) := M.l t^4-12*M.γ*M.A a*t
  have h (t) (u : t∈M.J) : HasDerivAt f 0 t := by
    have a0 : M.A a=M.A t := M.evolution.same_dilation x u
    apply (((M.cl t u).differentiableAt (by norm_num)).hasDerivAt.pow 4 |>.sub
      ((hasDerivAt_id' t).const_mul (12*M.γ*M.A a))).congr_deriv
    rw [a0,A]
    have := M.γp
    norm_num
    field_simp
    ring
  have z := M.op.is_const_of_deriv_eq_zero M.con
    (show DifferentiableOn ℝ f M.J from fun t u => (h t u).differentiableAt.differentiableWithinAt)
    (fun t u => (h t u).deriv) x y
  unfold f at z
  linarith only [z]

theorem no_drift (n : ¬∀ s,Y.x s^2+Y.y s^2=Y.x 0^2+Y.y 0^2) (x : a∈M.J) (y : b∈M.J) :
    M.θ a=M.θ b ∧ ∀ s,M.q (a,s)=M.q (b,s) := by
  have w (t) (z : t∈M.J) : deriv M.θ t=0 := by
    have j : M.B t=0 := (M.evolution.noncircle n z).1
    have p := M.lp t z
    have := M.γp
    unfold B at j
    field_simp at j
    rw [mul_zero] at j
    exact (mul_eq_zero.mp j).resolve_left (pow_ne_zero 4 p.ne')
  constructor
  · exact M.op.is_const_of_deriv_eq_zero M.con
      (fun t z => ((M.cr t z).differentiableAt (by norm_num)).differentiableWithinAt)
      (fun t z => w t z) x y
  intro s
  have v (t) (z : t∈M.J) := dt ((M.smooth t z s).differentiableAt (by norm_num))
  exact M.op.is_const_of_deriv_eq_zero M.con
    (show DifferentiableOn ℝ (fun t => M.q (t,s)) M.J from fun t z =>
      (v t z).differentiableAt.differentiableWithinAt)
    (fun t z => (v t z).deriv.trans ((M.evolution.noncircle n z).2 s)) x y

/-- A smooth centered similarity, allowing arbitrary changing phase labels and angular speed. -/
theorem ellipse (x : a∈M.J) :
    ∃ (c : Clock (den M.q a) Y.L) (w : ℝ),
      0<w ∧ Y.x 0*Y.V 0-Y.y 0*Y.U 0 ≠ 0 ∧
      (∀ s, Y.x (c.e s) = Y.x 0*cos (w*s)+Y.U 0*den M.q a 0/w*sin (w*s) ∧
            Y.y (c.e s) = Y.y 0*cos (w*s)+Y.V 0*den M.q a 0/w*sin (w*s)) ∧
      (∀ b∈M.J, M.l b^4=M.l a^4+12*M.γ*w^2*(b-a)) ∧
      ((¬∀ s,Y.x s^2+Y.y s^2=Y.x 0^2+Y.y 0^2) →
        ∀ b∈M.J, M.θ a=M.θ b ∧ ∀ s,M.q (a,s)=M.q (b,s)) := by
  obtain ⟨c,w,p,d,k,z,_⟩ := M.evolution.harmonics x
  exact ⟨c,w,p,k,z,fun b y => by rw [d];exact M.affine_scale x y,fun n _ y => M.no_drift n x y⟩
end Motion
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Motion.material
#print axioms LengthGrowth.LongChords.Similarity.Motion.moving
#print axioms LengthGrowth.LongChords.Similarity.Motion.components
#print axioms LengthGrowth.LongChords.Similarity.Motion.evolution
#print axioms LengthGrowth.LongChords.Similarity.Motion.ellipse
