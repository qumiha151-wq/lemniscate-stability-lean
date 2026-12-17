import Migration.Density.Riccati

/-! The original Fourier equations and two scalar reductions including all forcing. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

def si (q : ℝ) : ℂ := (Real.sin q:ℂ)
def co (q : ℝ) : ℂ := (Real.cos q:ℂ)
def mass (d q : ℝ) : ℝ := (1-d^2)*(Real.sin q)^2+d^2
def wm (d q : ℝ) : ℂ := (1-(d:ℂ)^2)*(si q)^2+(d:ℂ)^2
def wd (d q : ℝ) : ℂ := 2*(1-(d:ℂ)^2)*si q*co q

theorem cast_mass (d q : ℝ) : (mass d q:ℂ) = wm d q := by
  simp [mass,wm,si]

theorem si_sq (q : ℝ) : si q^2+co q^2 = 1 := by
  unfold si co
  exact_mod_cast Real.sin_sq_add_cos_sq q

theorem dsi (q : ℝ) : HasDerivAt si (co q) q :=
  (Real.hasDerivAt_sin q).ofReal_comp

theorem dco (q : ℝ) : HasDerivAt co (-si q) q := by
  simpa only [Complex.ofReal_neg] using! (Real.hasDerivAt_cos q).ofReal_comp

theorem dwm (d q : ℝ) : HasDerivAt (wm d) (wd d q) q := by
  convert (((dsi q).pow 2).const_mul (1-(d:ℂ)^2)).add_const ((d:ℂ)^2) using 1 <;> try rfl
  unfold wd
  ring

/-- The original shifted Fourier equations with the removable quotient
represented by r. The constant A solves (ω+4)A = 2a. -/
structure Phase where
  d : ℝ
  om : ℂ
  a : ℂ
  A : ℂ
  y : ℝ → ℂ
  z : ℝ → ℂ
  b : ℝ → ℂ
  r : ℝ → ℂ
  I : ℝ → ℂ
  G : ℝ → ℂ
  J : ℝ → ℂ
  P : ℝ → ℂ
  pos : 0<d
  small : d≤1/2
  freq : om ≠ 0
  shift : (om+4)*A = 2*a
  trace : ∀ q, b q=a+si q*r q
  dy : ∀ q, HasDerivAt y (z q) q
  dz : ∀ q, HasDerivAt z (2*d*r q+G q-(om+1)*y q) q
  db : ∀ q, HasDerivAt b ((I q+J q)/wm d q-2*co q*r q) q
  di : ∀ q, HasDerivAt I
    (om*(wm d q*b q+2*d*co q*z q+P q)) q

namespace Phase
variable (o : Phase)
theorem pos_m (q : ℝ) : 0<mass o.d q := by
  have h := o.pos
  have j := o.small
  unfold mass
  have : 0 < 1-o.d^2 := by nlinarith
  positivity

theorem nz (q : ℝ) : wm o.d q ≠ 0 :=
  cast_mass o.d q ▸ Complex.ofReal_ne_zero.mpr (o.pos_m q).ne'

theorem geom (q : ℝ) :
    HasDerivAt (fun t => wm o.d t*o.b t)
      (o.I q+o.J q+wd o.d q*o.a-2*(o.d:ℂ)^2*co q*o.r q) q := by
  convert (dwm o.d q).mul (o.db q) using 1 <;> try rfl
  rw [mul_sub (wm o.d q),mul_div_cancel₀ _ (o.nz q),o.trace]
  unfold wd wm
  ring

def p (q : ℝ) : ℂ := o.d*co q*o.y q-o.I q/o.om-(1-(o.d:ℂ)^2)*si q*co q*o.A

def R (q : ℝ) : ℂ := - (o.d:ℂ)*(si q*o.y q+co q*o.z q)-wm o.d q*o.b q -
    (1-(o.d:ℂ)^2)*(co q^2-si q^2)*o.A

def u (q : ℝ) : ℂ := si q*o.y q+o.d*o.A
def v (q : ℝ) : ℂ := co q*o.y q+si q*o.z q
def F (q : ℝ) : ℂ := si q*o.G q-2*o.d*o.R q/wm o.d q

end Phase

end

section

namespace Phase
variable (o : Phase)

theorem dp (q : ℝ) : HasDerivAt o.p (o.R q-o.P q) q := by
  have h1 := (((dco q).const_mul (o.d:ℂ)).mul (o.dy q)).sub ((o.di q).div_const o.om)
  have h2 := ((((dsi q).const_mul (1-(o.d:ℂ)^2)).mul (dco q))).mul_const o.A
  convert h1.sub h2 using 1 <;> try rfl
  simp only [R]
  have := o.freq
  field_simp
  ring

theorem dR (q : ℝ) : HasDerivAt o.R
    (o.om*o.p q-(o.d:ℂ)*co q*o.G q-o.J q) q := by
  have h := ((((dsi q).mul (o.dy q)).add ((dco q).mul (o.dz q))).const_mul
    (-(o.d:ℂ))).sub (o.geom q)
  have h2 := ((((dco q).pow 2).sub ((dsi q).pow 2)).const_mul
    (1-(o.d:ℂ)^2)).mul_const o.A
  convert h.sub h2 using 1 <;> try rfl
  simp only [p,wd]
  rw [mul_sub o.om,mul_sub o.om,mul_div_cancel₀ _ o.freq]
  linear_combination -(1-(o.d:ℂ)^2)*si q*co q*o.shift
end Phase

end

section

namespace Phase
variable (o : Phase)

theorem du (q : ℝ) : HasDerivAt o.u (o.v q) q := by
  convert ((dsi q).mul (o.dy q)).add_const ((o.d:ℂ)*o.A) using 1 <;> rfl

def force (q : ℝ) := o.F q+wd o.d q/wm o.d q*o.v q -
    (o.om+2*(1+(o.d:ℂ)^2)/wm o.d q)*o.u q

/-- No division by the sine or its derivative occurs in this reduction.
The forcing involves only G and the regular Dirichlet flux R. -/
theorem dv (q : ℝ) : HasDerivAt o.v (o.force q) q := by
  convert ((dco q).mul (o.dy q)).add ((dsi q).mul (o.dz q)) using 1 <;> try rfl
  simp only [force,F,R,o.trace,u,v,wd]
  have h := o.nz q
  field_simp
  unfold wm
  linear_combination -(o.d:ℂ)*((1-(o.d:ℂ)^2)*si q^2+(o.d:ℂ)^2)*o.shift +
    2*(1-(o.d:ℂ)^2)*(si q*o.y q+o.d*o.A)*si_sq q

theorem periodic_u {P : ℝ} (ps : Function.Periodic si P) (py : Function.Periodic o.y P) :
    Function.Periodic o.u P := fun x => by simp only [u,ps x,py x]

theorem periodic_v {P : ℝ} (ps : Function.Periodic si P) (pc : Function.Periodic co P)
    (py : Function.Periodic o.y P) (pz : Function.Periodic o.z P) :
    Function.Periodic o.v P := fun x => by simp only [v,pc x,ps x,py x,pz x]
end Phase

end

end MigrationGeometry.Density
