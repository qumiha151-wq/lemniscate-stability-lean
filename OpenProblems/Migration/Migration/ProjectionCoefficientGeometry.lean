import Migration.ProjectionCoefficients

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.Flow.ClosureProjection

/-- Components of the reference tangent and normal against the normal
of the closed primitive. The projected normal is i(T-g)/|T-g|. -/
theorem projected_components (g T : ℂ) (hu : ‖T‖=1) :
    let N := (e g T:ℂ)*(Complex.I*(T-g))
    inner ℝ T N = -S g T*e g T ∧ inner ℝ (Complex.I*T) N = d g T := by
  have sq := Complex.normSq_eq_norm_sq T
  rw [hu,one_pow,Complex.normSq_apply] at sq
  dsimp only
  constructor <;> rw [Complex.inner] <;>
    simp only [S,d,R,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
      Complex.conj_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,add_zero,zero_add,sub_zero,zero_sub] <;>
    ring_nf
  linear_combination e g T * sq

private theorem norm_sq_sub_unit (g T : ℂ) (hu : ‖T‖=1) :
    ‖T-g‖^2=1-2*R g T+‖g‖^2 := by
  have sq:=Complex.normSq_eq_norm_sq T
  rw [hu,one_pow,Complex.normSq_apply] at sq
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,R,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  linear_combination sq

/-- Along an arbitrary unit tangent of angular speed v, the closed-metric
factors have these actual spatial derivatives. Only local regularity at x
and the unit length of the reference tangent are used. -/
theorem spatial_jets (T : ℝ→ℂ) (g : ℂ) (x v : ℝ) (hu : ∀y,‖T y‖=1)
    (dt : HasDerivAt T ((v:ℂ)*Complex.I*T x) x) (reg : T x-g≠0) :
    HasDerivAt (fun y=>e g (T y)) (eθ g (T x)*v) x ∧
    HasDerivAt (fun y=>c g (T y)) (cθ g (T x)*v) x ∧
    HasDerivAt (fun y=>cθ g (T y)) (cθθ g (T x)*v) x := by
  have dz:=dt.const_mul (conj g)
  have dr : HasDerivAt (fun y=>R g (T y)) (-S g (T x)*v) x := by
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x dz).congr_deriv
    change (conj g*((v:ℂ)*Complex.I*T x)).re=_
    simp only [S,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have ds : HasDerivAt (fun y=>S g (T y)) (R g (T x)*v) x := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x dz).congr_deriv
    change (conj g*((v:ℂ)*Complex.I*T x)).im=_
    simp only [R,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  let a:=fun y=>‖T y-g‖
  have ad : HasDerivAt a (deriv a x) x := ((dt.sub_const g).differentiableAt.norm ℝ reg).hasDerivAt
  have a2 : (fun y=>a y^2)=fun y=>1-2*R g (T y)+‖g‖^2 := funext fun y=>norm_sq_sub_unit g (T y) (hu y)
  have equ:=ad.pow 2
  change HasDerivAt (fun y=>a y^2) _ x at equ
  rw [a2] at equ
  have right:=((dr.const_mul 2).const_sub 1).add_const (‖g‖^2)
  have rate:=equ.unique right
  simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] at rate
  have nz : a x ≠ 0 := norm_ne_zero_iff.mpr reg
  have aform : deriv a x=S g (T x)*v/a x := by
    apply (eq_div_iff nz).mpr
    linarith only [rate]
  have de : HasDerivAt (fun y=>e g (T y)) (eθ g (T x)*v) x := by
    apply (ad.inv nz).congr_deriv
    rw [aform]
    change -(S g (T x)*v/a x)/(a x)^2 = -S g (T x)*((a x)⁻¹)^3*v
    field_simp
  have da:=(dr.const_sub 1)
  have dc : HasDerivAt (fun y=>c g (T y)) (cθ g (T x)*v) x := by
    apply (da.mul (de.pow 3)).congr_deriv
    simp only [cθ,eθ,Pi.pow_apply]
    ring
  refine ⟨de,dc,?_⟩
  apply ((ds.mul (de.pow 3)).sub ((((da.const_mul 3).mul ds).mul (de.pow 5)))).congr_deriv
  simp only [cθθ,eθ,Pi.pow_apply,Pi.mul_apply]
  ring

end MigrationGeometry.Flow.ClosureProjection
#print axioms MigrationGeometry.Flow.ClosureProjection.spatial_jets
#print axioms MigrationGeometry.Flow.ClosureProjection.projected_components
