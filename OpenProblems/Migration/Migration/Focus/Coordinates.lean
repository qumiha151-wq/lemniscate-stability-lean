import Migration.Focus.Geometry
import Migration.Focus.Averages
import Migration.WaveComponents
import Migration.Focus.Heat
import Migration.Focus.Inverse

/-! Passage to the plane linearization and construction of pure normal responses. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real MigrationGeometry.Wave.Plane

def vec (u v : ℝ) : ℂ := ⟨u,v⟩
@[simp] theorem vec_re (u v : ℝ) : (vec u v).re=u := rfl
@[simp] theorem vec_im (u v : ℝ) : (vec u v).im=v := rfl

theorem vec_d {u v : ℝ → ℝ} {x s t : ℝ} (a : HasDerivAt u s x) (b : HasDerivAt v t x) :
    HasDerivAt (fun z => vec (u z) (v z)) (vec s t) x := by
  have h (m n : ℝ) : vec m n=(m:ℂ)+(n:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  simp only [h]
  exact a.ofReal_comp.add (b.ofReal_comp.mul_const _)

namespace Oval
variable (E : Oval)
def base : Base where
  X x := vec (-E.U x) (-E.V x)
  G x := vec (E.X x) (E.Y x)
  δ := E.d
  pos := E.positive
  wr x := by simp only [MigrationGeometry.Wave.Plane.area,vec_re,vec_im];linarith [E.area x]
  dx x := by
    simpa only [Pi.neg_apply,neg_neg] using vec_d (E.du x).neg (E.dv x).neg
  dg x := by
    apply (vec_d (E.dx x) (E.dy x)).congr_deriv
    apply Complex.ext <;> simp

theorem base_M (x : ℝ) : E.base.M x=E.D x^2 := by
  rw [E.square]
  simp only [base,Base.M,scal,vec_re,vec_im,pow_two]
theorem base_δ : E.base.δ=E.d := rfl
theorem base_G (x : ℝ) : E.base.G x=vec (E.X x) (E.Y x) := rfl
theorem base_X (x : ℝ) : E.base.X x=vec (-E.U x) (-E.V x) := rfl
theorem base_per : Function.Periodic E.base.G T := by
  intro x
  simp only [base_G,X,Y,T,cos_add_two_pi,sin_add_two_pi]

def tangent (x : ℝ) := vec (E.X₀ x) (E.Y₀ x)
def normal (x : ℝ) := vec (-E.Y₀ x) (E.X₀ x)
theorem tangent_d (x : ℝ) : HasDerivAt E.tangent (E.r x • E.normal x) x := by
  apply (vec_d (E.diffX x) (E.diffY x)).congr_deriv
  apply Complex.ext <;> simp [normal]
theorem normal_d (x : ℝ) : HasDerivAt E.normal ((-E.r x) • E.tangent x) x := by
  apply (vec_d (E.diffY x).neg (E.diffX x)).congr_deriv
  apply Complex.ext <;> simp [tangent]

theorem base_tangent (x : ℝ) : E.base.G x=E.D x • E.tangent x := by
  rw [E.base_G]
  apply Complex.ext <;> simp [tangent,X₀,Y₀,mul_div_cancel₀ _ (E.nz x)]

theorem base_split (x : ℝ) :
    E.base.X x=(-E.D₁ x) • E.tangent x + (-E.D x*E.r x) • E.normal x := by
  have d := (E.dD x).smul (E.tangent_d x)
  have h : E.base.G=fun y => E.D y • E.tangent y := funext E.base_tangent
  have b := E.base.dg x
  rw [h] at b
  have j := b.unique d
  rw [←mul_smul,add_comm] at j
  rw [neg_mul,neg_smul,neg_smul,←neg_add,←j,neg_neg]

theorem per_normal : Function.Periodic E.normal T :=
  fun x => by simp only [normal,E.perX x,E.perY x]
theorem normal_dot (x : ℝ) : scal (E.base.G x) (E.normal x)=0 := by
  rw [E.base_tangent]
  simp [scal,normal,tangent];ring
theorem normal_wedge (x : ℝ) : MigrationGeometry.Wave.Plane.area (E.base.G x) (E.normal x)=E.D x := by
  rw [E.base_tangent]
  simp only [MigrationGeometry.Wave.Plane.area,normal,tangent,Complex.smul_re,Complex.smul_im,smul_eq_mul,vec_re,vec_im]
  linear_combination E.D x*E.unit x
end Oval

end

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable {E : Oval}

def component (f : Response E.base) (x : ℝ) := E.D x*f.B x
def velocity (f : Response E.base) (x : ℝ) :=
  MigrationGeometry.Wave.Plane.area (E.base.G x) (f.V x)/E.D x
def gradient (f : Response E.base) (x : ℝ) := E.D₁ x*f.B x+f.L x/E.D x
def forcing (f : Response E.base) (x : ℝ) := 2*E.d*f.Q x/E.D x^3-velocity f x

variable (f : Response E.base)

theorem component_value (x : ℝ) : component f x=f.F x/E.D x := by
  rw [component,Response.B,E.base_M]
  have z := E.nz x
  field_simp

theorem component_d (x : ℝ) : HasDerivAt (component f) (gradient f x) x := by
  apply ((E.dD x).mul (f.dB x)).congr_deriv
  rw [E.base_M,gradient]
  have z := E.nz x
  field_simp

theorem gradient_d (x : ℝ) :
    HasDerivAt (gradient f) (forcing f x-E.Q x*component f x) x := by
  have h : HasDerivAt f.L (deriv f.L x) x := by rw [(f.dL x).deriv]; exact f.dL x
  apply (((E.ddD x).mul (f.dB x)).add (h.div (E.dD x) (E.nz x))).congr_deriv
  rw [E.base_M,component,forcing,velocity,Q,r]
  have z := E.nz x
  have k := f.conservation x
  rw [E.base_M,E.base_δ] at k
  field_simp
  linear_combination k

theorem per_component (p : Function.Periodic f.U T) :
    Function.Periodic (component f) T := by
  intro t
  simp only [component_value,Response.F,E.base_per t,p t,E.perD t]

theorem per_P (p : Function.Periodic f.U T) : Function.Periodic f.P T := by
  intro t
  simp only [Response.P,E.base_per t,p t]

theorem system (p : Function.Periodic f.U T) (q : Function.Periodic f.V T)
    (c : Continuous f.V) : E.Solution (component f) (gradient f) (forcing f) := by
  have h := per_component f p
  have d := per_derivative f.dP (per_P f p)
  refine ⟨component_d f,gradient_d f,?_,h,per_derivative (component_d f) h,?_⟩
  · have b : Continuous f.Q := continuous_iff_continuousAt.mpr fun _ => (f.dQ _).continuousAt
    have a : Continuous E.base.G :=
      continuous_iff_continuousAt.mpr fun _ => (E.base.dg _).continuousAt
    have w : Continuous (fun t => MigrationGeometry.Wave.Plane.area (E.base.G t) (f.V t)) :=
      ((Complex.continuous_re.comp a).mul (Complex.continuous_im.comp c)).sub
        ((Complex.continuous_im.comp a).mul (Complex.continuous_re.comp c))
    exact ((continuous_const.mul b).div (E.contD.pow 3) (fun x => pow_ne_zero 3 (E.nz x))).sub
      (w.div E.contD E.nz)
  · intro t
    simp only [forcing,velocity,E.base_per t,q t,E.perD t,d t]
end Oval

end

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable (E : Oval) (h y : ℝ → ℝ)
def lift (x : ℝ) := h x • E.normal x
def flux (x : ℝ) := (E.r x*h x) • E.tangent x+y x • E.normal x
def density (x : ℝ) := 2*E.r x*h x/E.D x

theorem lift_per (p : Function.Periodic h T) : Function.Periodic (E.lift h) T :=
  fun x => by simp only [lift,p x,E.per_normal x]
theorem lift_dot (x : ℝ) : scal (E.base.G x) (E.lift h x)=0 := by
  have q := E.normal_dot x
  simp only [lift,scal,Complex.smul_re,Complex.smul_im,smul_eq_mul] at q ⊢
  linear_combination h x * q
theorem lift_area (x : ℝ) :
    MigrationGeometry.Wave.Plane.area (E.base.G x) (E.lift h x)=E.D x*h x := by
  have q := E.normal_wedge x
  simp only [lift,MigrationGeometry.Wave.Plane.area,Complex.smul_re,
    Complex.smul_im,smul_eq_mul] at q ⊢
  linear_combination h x * q
theorem flux_constraint (x : ℝ) :
    2*scal (E.base.G x) (E.flux h y x)=E.density h x*E.base.M x := by
  rw [E.base_M,density,E.base_tangent]
  have k := E.nz x
  simp only [flux,scal,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.add_re,
    Complex.add_im,normal,tangent,vec_re,vec_im]
  field_simp
  linear_combination E.r x*h x*E.unit x

variable {E h y} {f : ℝ → ℝ}
namespace Solution
variable (s : E.Solution h y f)
include s

theorem lift_d (x : ℝ) :
    HasDerivAt (E.lift h) (E.flux h y x-E.density h x • E.base.G x) x := by
  apply ((s.dh x).smul (E.normal_d x)).congr_deriv
  rw [E.base_tangent,flux,density]
  have k := E.nz x
  apply Complex.ext <;>
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] <;> field_simp <;> ring

theorem flux_d (x : ℝ) : HasDerivAt (E.flux h y)
    (-E.lift h x - (-E.lift f x)+E.density h x • E.base.X x) x := by
  apply ((((E.dr x).mul (s.dh x)).smul (E.tangent_d x)).add
    ((s.dy x).smul (E.normal_d x))).congr_deriv
  rw [E.base_split,lift,lift,density,Q]
  have k := E.nz x
  apply Complex.ext <;>
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Pi.mul_apply] <;>
    field_simp <;> ring

def response : Response E.base where
  U := E.lift h
  V x := -E.lift f x
  W := E.flux h y
  d := E.density h
  dx := s.lift_d
  dw := s.flux_d
  proj := E.flux_constraint h y
end Solution
end Oval

end

end MigrationGeometry.Focus
