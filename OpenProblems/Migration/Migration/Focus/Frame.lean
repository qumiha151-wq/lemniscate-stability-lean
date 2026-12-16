import Migration.Focus.Trigonometry
import Migration.Focus.Inverse
import Migration.Focus.Oscillator

/-! Arbitrary antipodal unit frames and directional second moments. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

/-- A continuous moving direction on the circle reversing at a half-turn.
The final condition chooses principal axes for its second moments. -/
structure Frame where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  cx : Continuous X
  cy : Continuous Y
  px : Function.Antiperiodic X π
  py : Function.Antiperiodic Y π
  unit : ∀ x, X x^2+Y x^2=1
  orth : prod X Y = 0

namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

def H (f : ℝ → ℝ) (x : ℝ) :=
  F.X x*roll (fun t => F.X t*f t) x+F.Y x*roll (fun t => F.Y t*f t) x

def μ := max (mass F.X) (mass F.Y)

theorem total : mass F.X + mass F.Y=1 := by
  have a : Continuous (fun t => F.X t^2) := F.cx.pow 2
  have b : Continuous (fun t => F.Y t^2) := F.cy.pow 2
  unfold mass
  rw [←mean_add a b]
  simp only [F.unit,mean_const]

theorem μ_half : 1/2 ≤ F.μ := by
  unfold μ
  linarith [F.total,le_max_left (mass F.X) (mass F.Y),le_max_right (mass F.X) (mass F.Y)]

theorem μ_pos : 0 < F.μ := by linarith [F.μ_half]

theorem μ_one : F.μ ≤ 1 := by
  unfold μ
  apply max_le <;> linarith [F.total,mass_nn F.X,mass_nn F.Y]

theorem cont (c : Continuous f) : Continuous (F.H f) :=
  (F.cx.mul (cont_roll (F.cx.mul c))).add (F.cy.mul (cont_roll (F.cy.mul c)))

theorem split_mass (c : Continuous f) :
    mass (fun x => F.X x*f x)+mass (fun x => F.Y x*f x) = mass f := by
  have a : Continuous (fun x => (F.X x*f x)^2) := (F.cx.mul c).pow 2
  have b : Continuous (fun x => (F.Y x*f x)^2) := (F.cy.mul c).pow 2
  unfold mass
  rw [←mean_add a b]
  simp only [mul_pow,←add_mul,F.unit,one_mul]

theorem split_prod (c : Continuous f) (d : Continuous g) :
    prod f (F.H g) =
      prod (fun t => F.X t*f t) (roll (fun t => F.X t*g t))+
      prod (fun t => F.Y t*f t) (roll (fun t => F.Y t*g t)) := by
  have a : Continuous (fun t => F.X t*f t*roll (fun z => F.X z*g z) t) :=
    (F.cx.mul c).mul (cont_roll (F.cx.mul d))
  have b : Continuous (fun t => F.Y t*f t*roll (fun z => F.Y z*g z) t) :=
    (F.cy.mul c).mul (cont_roll (F.cy.mul d))
  unfold prod
  rw [←mean_add a b]
  apply congrArg mean
  funext t
  unfold H
  ring

theorem symmetry (c : Continuous f) (d : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T) :
    prod f (F.H g)=prod g (F.H f) := by
  rw [F.split_prod c d,F.split_prod d c]
  congr 1
  · exact roll_selfadjoint (F.cx.mul c) (F.cx.mul d)
      (fun x => by simp [anti_period F.px x,p x]) (fun x => by simp [anti_period F.px x,q x])
  · exact roll_selfadjoint (F.cy.mul c) (F.cy.mul d)
      (fun x => by simp [anti_period F.py x,p x]) (fun x => by simp [anti_period F.py x,q x])

end Frame

namespace Oval
variable (E : Oval) {f : ℝ → ℝ}
def frame : Frame := ⟨E.X₀,E.Y₀,E.contX,E.contY,E.antiX,E.antiY,E.unit,E.orth⟩
theorem frame_inv (c : Continuous f) : E.inv f=E.frame.H f := by
  funext x
  change _ = E.X₀ x*roll (fun t => E.X₀ t*f t) x + E.Y₀ x*roll (fun t => E.Y₀ t*f t) x
  have a := E.contX
  have b := E.contY
  have w := contW
  have s : Continuous (fun t => E.X₀ x*(weight t*(E.X₀ (x+t)*f (x+t)))) := by fun_prop
  have r : Continuous (fun t => E.Y₀ x*(weight t*(E.Y₀ (x+t)*f (x+t)))) := by fun_prop
  unfold inv roll
  rw [←mean_scale,←mean_scale,←mean_add s r]
  apply congrArg mean
  funext t
  unfold dot
  ring

theorem frame_μ : E.frame.μ=max E.a E.b/(E.a+E.b) := by
  change max (mass E.X₀) (mass E.Y₀)=_
  rw [E.masses.1,E.masses.2]
  have z := add_pos E.ha E.hb
  rcases le_total E.a E.b with a|a
  · rw [max_eq_right a,max_eq_right (div_le_div_of_nonneg_right a z.le)]
  · rw [max_eq_left a,max_eq_left (div_le_div_of_nonneg_right a z.le)]
end Oval

end

section

open Real
namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

theorem moment_bound (c : Continuous f) :
    prod F.X f^2+prod F.Y f^2 ≤ F.μ*mass f := by
  let u := prod F.X f
  let v := prod F.Y f
  let w := fun t => u*F.X t+v*F.Y t
  have a : Continuous (fun t => u*F.X t) := continuous_const.mul F.cx
  have b : Continuous (fun t => v*F.Y t) := continuous_const.mul F.cy
  have x : mass F.X ≤ F.μ := le_max_left _ _
  have y : mass F.Y ≤ F.μ := le_max_right _ _
  have pw : prod w f=u^2+v^2 := by
    unfold w
    rw [prod_add a b c,prod_scale,prod_scale]
    unfold u v; ring
  have mw : mass w ≤ (u^2+v^2)*F.μ := by
    unfold w
    rw [mass_add a b,mass_scale,mass_scale,prod_scale,prod_comm,prod_scale,prod_comm F.Y,F.orth]
    linarith [mul_le_mul_of_nonneg_left x (sq_nonneg u),mul_le_mul_of_nonneg_left y (sq_nonneg v)]
  have h : prod w f^2 ≤ (u^2+v^2)*F.μ*mass f :=
    (cs (f:=w) (a.add b) c).trans (mul_le_mul_of_nonneg_right mw (mass_nn f))
  rw [pw,sq (u^2+v^2),mul_assoc (u^2+v^2)] at h
  rcases (add_nonneg (sq_nonneg u) (sq_nonneg v)).eq_or_lt with z|p
  · change u^2+v^2 ≤ _
    rw [←z];exact mul_nonneg F.μ_pos.le (mass_nn _)
  exact le_of_mul_le_mul_left h p

theorem per_quad (c : Continuous f) (p : Function.Periodic f π) :
    -mass f/2 ≤ prod f (F.H f) ∧ prod f (F.H f) ≤ mass f/2 := by
  have x := anti_bound (f:=fun t => F.X t*f t) (F.cx.mul c)
    (fun t => by simp [F.px t,p t])
  have y := anti_bound (f:=fun t => F.Y t*f t) (F.cy.mul c)
    (fun t => by simp [F.py t,p t])
  rw [F.split_prod c c,← F.split_mass c]
  constructor <;> linarith [x.1,x.2,y.1,y.2]

theorem anti_quad (c : Continuous f) (p : Function.Antiperiodic f π) :
    -mass f/2 ≤ prod f (F.H f) ∧
    prod f (F.H f) ≤ prod F.X f^2+prod F.Y f^2 := by
  have x := periodic_bound (f:=fun t => F.X t*f t) (F.cx.mul c)
    (fun t => by simp [F.px t,p t])
  have y := periodic_bound (f:=fun t => F.Y t*f t) (F.cy.mul c)
    (fun t => by simp [F.py t,p t])
  rw [F.split_prod c c,← F.split_mass c]
  exact ⟨by linarith [x.1,y.1],add_le_add x.2 y.2⟩

theorem anti_estimate (c : Continuous f) (p : Function.Antiperiodic f π) :
    -F.μ*mass f ≤ prod f (F.H f) ∧ prod f (F.H f) ≤ F.μ*mass f := by
  have h := F.anti_quad c p
  exact ⟨by linarith [h.1,mul_le_mul_of_nonneg_right F.μ_half (mass_nn f)],
    h.2.trans (F.moment_bound c)⟩

theorem anti_perp (c : Continuous f) (p : Function.Antiperiodic f π) (z : prod F.X f=0) :
    prod f (F.H f) ≤ mass F.Y*mass f := by
  have h := (F.anti_quad c p).2
  rw [z,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  exact h.trans (cs F.cy c)
end Frame

end

section

open Real

theorem roll_neg {f : ℝ → ℝ} (p : Function.Antiperiodic f π) :
    Function.Antiperiodic (roll f) π := by
  intro x
  have a (t : ℝ) : f (x+π+t) = -f (x+t) := by rw [add_right_comm,p]
  unfold roll mean
  simp only [a,mul_neg,intervalIntegral.integral_neg,neg_div]

theorem roll_comb {f g : ℝ → ℝ} (c : Continuous f) (d : Continuous g) (b : ℝ) (x : ℝ) :
    roll (fun t => b*f t+g t) x=b*roll f x+roll g x := by
  have w := contW
  have i : Continuous (fun t => b*(weight t*f (x+t))) := by fun_prop
  have j : Continuous (fun t => weight t*g (x+t)) := by fun_prop
  unfold roll
  rw [←mean_scale,←mean_add i j]
  apply congrArg mean; funext t; ring

theorem roll_scale (f : ℝ → ℝ) (b : ℝ) (x : ℝ) :
    roll (fun t => b*f t) x=b*roll f x := by
  unfold roll
  rw [←mean_scale]
  apply congrArg mean;funext t;ring

namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

theorem per (p : Function.Periodic f π) : Function.Periodic (F.H f) π := by
  have x := roll_neg (f:=fun t => F.X t*f t) (fun t => by simp [F.px t,p t])
  have y := roll_neg (f:=fun t => F.Y t*f t) (fun t => by simp [F.py t,p t])
  intro t
  simp [H,F.px t,F.py t,x t,y t]

theorem anti (p : Function.Antiperiodic f π) : Function.Antiperiodic (F.H f) π := by
  have x := per_roll (f:=fun t => F.X t*f t) (fun t => by simp [F.px t,p t])
  have y := per_roll (f:=fun t => F.Y t*f t) (fun t => by simp [F.py t,p t])
  intro t
  simp only [H,F.px t,F.py t,x t,y t];ring

theorem scale (b : ℝ) (f : ℝ → ℝ) :
    F.H (fun x => b*f x)=fun x => b*F.H f x := by
  funext x
  unfold H
  simp only [mul_left_comm (F.X _) b,mul_left_comm (F.Y _) b,roll_scale]
  ring

theorem comb (c : Continuous f) (d : Continuous g) (b : ℝ) :
    F.H (fun t => b*f t+g t)=fun t => b*F.H f t+F.H g t := by
  funext t
  have a : (fun x => F.X x*(b*f x+g x)) = fun x => b*(F.X x*f x)+F.X x*g x := by
    funext x; ring
  have h : (fun x => F.Y x*(b*f x+g x)) = fun x => b*(F.Y x*f x)+F.Y x*g x := by
    funext x; ring
  unfold H
  rw [a,h,roll_comb (f:=fun x => F.X x*f x) (g:=fun x => F.X x*g x) (F.cx.mul c) (F.cx.mul d),
    roll_comb (f:=fun x => F.Y x*f x) (g:=fun x => F.Y x*g x) (F.cy.mul c) (F.cy.mul d)]
  ring

theorem add (c : Continuous f) (d : Continuous g) :
    F.H (fun t => f t+g t)=fun t => F.H f t+F.H g t := by
  simpa only [one_mul] using F.comb c d 1

end Frame

end

end MigrationGeometry.Focus
