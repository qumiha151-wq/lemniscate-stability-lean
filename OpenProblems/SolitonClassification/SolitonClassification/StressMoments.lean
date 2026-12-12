import SolitonClassification.StressAngular

noncomputable section
namespace ClosedSimilarity.SlowStress

/-- Moment recursion in slow time. No divisions by curvature, velocity
or stress occur. The force is allowed to be nonzero. -/
theorem forced_moment {K V : ℝ → ℝ} {t ε f w : ℝ} (j : ℕ)
    (dk : HasDerivAt K (deriv K t) t) (dv : HasDerivAt V (deriv V t) t)
    (first : ε*deriv K t=V t) (second : ε*deriv V t= -(K t)^3/2 + ε*f)
    (stress : w^2=(K t)^4/4+(V t)^2) :
    HasDerivAt (fun s=> ε*(K s^(4*j+1)*V s))
      (K t^(4*j)*((4*(j:ℝ)+1)*w^2-(4*(j:ℝ)+3)*K t^4/4+ε*K t*f)) t := by
  apply ((((dk.pow (4*j+1)).mul dv)).const_mul ε).congr_deriv
  simp only [Pi.pow_apply, Nat.add_one_sub_one, Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,pow_succ,stress]
  linear_combination (4*(j:ℝ)+1)*K t^(4*j)*V t*first + K t^(4*j)*K t*second

theorem mixed_moment {K : ℝ→ℝ} {t ε v : ℝ}
    (dk : HasDerivAt K (deriv K t) t) (first : ε*deriv K t=v) :
    HasDerivAt (fun s=>ε*K s^3/6) (K t^2*v/2) t := by
  apply (((dk.pow 3).const_mul ε).div_const 6).congr_deriv
  norm_num
  linear_combination K t^2/2*first

/-- Mean normal projection in the stress frame. The error consists
only of the two fast functions u²-1/3 and uv. -/
theorem normal_projection (u v p q : ℝ) (unit : u^2+v^2=1) :
    -(p*v+q*u)*v = -2*p/3+p*(u^2-1/3)-q*(u*v) ∧
    -(p*v+q*u)*u = -q/3-q*(u^2-1/3)-p*(u*v) := by
  constructor
  · linear_combination -p*unit
  · ring

/-- The change of stress W ↦ W/√|W| removes the anisotropy
of the averaged normal projection. Here h denotes √|W|. -/
theorem transformed_velocity {W h : ℝ → ℝ} {t p q e : ℝ}
    (hp : 0<h t) (value : W t = h t ^ 2*e)
    (dw : HasDerivAt W (-(q+e*p)/3) t)
    (dh : HasDerivAt h (-p/(3*h t)) t) :
    HasDerivAt (fun s => W s/h s) (-q/(3*h t)) t := by
  apply (dw.div dh hp.ne').congr_deriv
  rw [value]
  field_simp
  ring

/-- After rescaling time, diagonal algebra of the isotropic oscillator. -/
theorem oscillator_energy {x y p q : ℝ → ℝ} {t c r : ℝ}
    (dx : HasDerivAt x (r*c*p t) t)
    (dy : HasDerivAt y (r*c*q t) t)
    (dp : HasDerivAt p (-r*x t/3) t)
    (dq : HasDerivAt q (-r*y t/3) t) :
    HasDerivAt (fun s=>x s^2+y s^2+3*c*(p s^2+q s^2)) 0 t := by
  apply (((dx.pow 2).add (dy.pow 2)).add
    (((dp.pow 2).add (dq.pow 2)).const_mul (3*c))).congr_deriv
  norm_num
  ring

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.forced_moment
#print axioms ClosedSimilarity.SlowStress.transformed_velocity
