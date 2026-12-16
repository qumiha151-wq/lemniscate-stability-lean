import Migration.Focus.Geometry
import Migration.Focus.Averages

/-! Compatibility, reconstruction and the two-dimensional nullspace. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Oval
variable (E : Oval)

/-- A complete periodic solution of h''+Qh=f with the derivative named. -/
structure Solution (h y f : ℝ → ℝ) : Prop where
  dh : ∀ x, HasDerivAt h (y x) x
  dy : ∀ x, HasDerivAt y (f x-E.Q x*h x) x
  cf : Continuous f
  ph : Function.Periodic h T
  py : Function.Periodic y T
  pf : Function.Periodic f T

def wa (h y : ℝ → ℝ) (x : ℝ) := E.A x*y x-E.A₁ x*h x
def wb (h y : ℝ → ℝ) (x : ℝ) := E.B x*y x-E.B₁ x*h x

def proj (h y : ℝ → ℝ) (x : ℝ) :=
  (E.B x*mean (E.wa h y)-E.A x*mean (E.wb h y))/(2*E.d)

def inv (f : ℝ → ℝ) (x : ℝ) :=
  mean (fun t => weight t*E.dot x (x+t)*f (x+t))

def Compatible (f : ℝ → ℝ) : Prop :=
  mean (fun x => E.A x*f x)=0 ∧ mean (fun x => E.B x*f x)=0

variable {E} {h y f : ℝ → ℝ}
namespace Solution
variable (s : E.Solution h y f)
include s
theorem ch : Continuous h := continuous_iff_continuousAt.mpr fun _ => (s.dh _).continuousAt
theorem cy : Continuous y := continuous_iff_continuousAt.mpr fun _ => (s.dy _).continuousAt

theorem dwa (x : ℝ) : HasDerivAt (E.wa h y) (E.A x*f x) x := by
  apply (((E.dA x).mul (s.dy x)).sub ((E.dA₁ x).mul (s.dh x))).congr_deriv
  ring
theorem dwb (x : ℝ) : HasDerivAt (E.wb h y) (E.B x*f x) x := by
  apply (((E.dB x).mul (s.dy x)).sub ((E.dB₁ x).mul (s.dh x))).congr_deriv
  ring
theorem pwa : Function.Periodic (E.wa h y) T := by
  intro x
  rw [wa,wa,E.perA x,E.perA₁ x,s.ph x,s.py x]
theorem pwb : Function.Periodic (E.wb h y) T := by
  intro x
  rw [wb,wb,E.perB x,E.perB₁ x,s.ph x,s.py x]
theorem compatible : E.Compatible f := by
  constructor
  · unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => s.dwa t)
      ((E.contA.mul s.cf).intervalIntegrable 0 T), show E.wa h y T = E.wa h y 0 by
          simpa only [zero_add] using s.pwa 0,sub_self,zero_div]
  · unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => s.dwb t)
      ((E.contB.mul s.cf).intervalIntegrable 0 T), show E.wb h y T = E.wb h y 0 by
          simpa only [zero_add] using s.pwb 0,sub_self,zero_div]

theorem momentA (x : ℝ) :
    mean (fun t => (t-π)*(E.A (x+t)*f (x+t))) = E.wa h y x-mean (E.wa h y) := by
  unfold mean
  rw [centered s.pwa s.dwa (E.contA.mul s.cf) x,mul_div_cancel_left₀ _ tpos.ne']
  rfl

theorem momentB (x : ℝ) :
    mean (fun t => (t-π)*(E.B (x+t)*f (x+t))) = E.wb h y x-mean (E.wb h y) := by
  unfold mean
  rw [centered s.pwb s.dwb (E.contB.mul s.cf) x,mul_div_cancel_left₀ _ tpos.ne']
  rfl

end Solution

theorem identity (E : Oval) (h y : ℝ → ℝ) (x : ℝ) :
    E.B x*E.wa h y x - E.A x*E.wb h y x = (2*E.d)*h x := by
  unfold wa wb
  linear_combination h x * E.wr x

end Oval

end

section

open Real
namespace Oval
variable {E : Oval} {h y f : ℝ → ℝ}
namespace Solution
variable (s : E.Solution h y f)
include s

/-- The rank-two part depends only on the solution. The operator on
the forcing has a positive scalar majorant of integral one. -/
theorem representation (x : ℝ) : h x - E.proj h y x = E.inv f x := by
  have ca := E.contA
  have cb := E.contB
  have cf := s.cf
  let L := fun t => (t-π)*(E.A (x+t)*f (x+t))
  let R := fun t => (t-π)*(E.B (x+t)*f (x+t))
  have p : mean L = E.wa h y x-mean (E.wa h y) := s.momentA x
  have q : mean R = E.wb h y x-mean (E.wb h y) := s.momentB x
  have d : 2*E.d ≠ 0 := mul_ne_zero two_ne_zero E.positive.ne'
  have k : (2*E.d)*E.inv f x = E.B x*mean L-E.A x*mean R := by
    have a : Continuous (fun t => E.B x*L t) := by unfold L; fun_prop
    have b : Continuous (fun t => E.A x*R t) := by unfold R; fun_prop
    rw [inv,← mean_scale,← mean_scale (E.B x),← mean_scale (E.A x),← mean_sub a b]
    apply congrArg mean
    funext t
    have m := E.formula x (x+t)
    rw [G,add_sub_cancel_left,div_eq_iff d] at m
    unfold weight L R
    linear_combination (t-π)*f (x+t)*m
  apply mul_left_cancel₀ d
  rw [k,p,q,proj,mul_sub,mul_div_cancel₀ _ d]
  linear_combination -(E.identity h y x)

theorem representation' (x : ℝ) :
    h x = E.inv f x + E.proj h y x := (sub_eq_iff_eq_add).mp (s.representation x)

end Solution

def Lin (E : Oval) (c d : ℝ) (x : ℝ) := c*E.A x+d*E.B x
def Lin₁ (E : Oval) (c d : ℝ) (x : ℝ) := c*E.A₁ x+d*E.B₁ x

theorem lin_solution (E : Oval) (c d : ℝ) :
    E.Solution (E.Lin c d) (E.Lin₁ c d) (fun _ => 0) := by
  constructor
  · exact fun x => ((E.dA x).const_mul c).add ((E.dB x).const_mul d)
  · intro x
    apply (((E.dA₁ x).const_mul c).add ((E.dB₁ x).const_mul d)).congr_deriv
    unfold Lin; ring
  · exact continuous_const
  · intro x; rw [Lin,Lin,E.perA x,E.perB x]
  · intro x; rw [Lin₁,Lin₁,E.perA₁ x,E.perB₁ x]
  · exact fun _ => rfl

theorem proj_lin (E : Oval) (h y : ℝ → ℝ) :
    ∃ c d, E.proj h y=E.Lin c d := by
  refine ⟨-mean (E.wb h y)/(2*E.d),mean (E.wa h y)/(2*E.d),?_⟩
  funext x; unfold proj Lin; ring

theorem kernel (E : Oval) (h : ℝ → ℝ) :
    (∃ y, E.Solution h y (fun _ => 0)) ↔ ∃ c d, h=E.Lin c d := by
  constructor
  · rintro ⟨y,s⟩
    obtain ⟨c,d,hc⟩ := E.proj_lin h y
    refine ⟨c,d,?_⟩
    rw [←hc]; funext x
    have w := s.representation x
    simpa [inv,mean,sub_eq_zero] using w
  · rintro ⟨c,d,rfl⟩
    exact ⟨_,E.lin_solution c d⟩

theorem independent (E : Oval) (c d : ℝ) (z : ∀ x, E.Lin c d x=0) : c=0 ∧ d=0 := by
  have h := E.lin_solution c d
  have g : E.Lin₁ c d 0=0 := (h.dh 0).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall z))
  have l := z 0
  unfold Lin at l
  unfold Lin₁ at g
  have u : 2*E.d ≠ 0 := mul_ne_zero two_ne_zero E.positive.ne'
  constructor
  · apply mul_right_cancel₀ u
    linear_combination E.B₁ 0*l-E.B 0*g-c*E.wr 0
  · apply mul_right_cancel₀ u
    linear_combination E.A 0*g-E.A₁ 0*l-d*E.wr 0

end Oval

end

section

open Real

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
theorem prim_d {f : ℝ → ℝ} (c : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurable.stronglyMeasurableAtFilter) c.continuousAt

theorem prim_per {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T)
    (m : mean f = 0) : Function.Periodic (primitive f) T := by
  intro x
  have k : (∫ t in (0:ℝ)..T, f t)=0 := (div_eq_zero_iff.mp m).resolve_right tpos.ne'
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 x)
    (c.intervalIntegrable x (x+T)),p.intervalIntegral_add_eq x 0,zero_add,k,add_zero]

namespace Oval
variable (E : Oval) {f : ℝ → ℝ}
theorem solve (c : Continuous f) (p : Function.Periodic f T) (m : E.Compatible f) :
    ∃ h y, E.Solution h y f := by
  let a := primitive (fun t => E.A t*f t)
  let b := primitive (fun t => E.B t*f t)
  have da (x : ℝ) : HasDerivAt a (E.A x*f x) x := prim_d (E.contA.mul c) x
  have db (x : ℝ) : HasDerivAt b (E.B x*f x) x := prim_d (E.contB.mul c) x
  have pa : Function.Periodic a T :=
    prim_per (E.contA.mul c) (fun t => by simp [E.perA t,p t]) m.1
  have pb : Function.Periodic b T :=
    prim_per (E.contB.mul c) (fun t => by simp [E.perB t,p t]) m.2
  let h := fun x => (E.B x*a x-E.A x*b x)/(2*E.d)
  let y := fun x => (E.B₁ x*a x-E.A₁ x*b x)/(2*E.d)
  refine ⟨h,y,?_,?_,c,?_,?_,p⟩
  · intro x
    apply ((((E.dB x).mul (da x)).sub ((E.dA x).mul (db x))).div_const (2*E.d)).congr_deriv
    unfold y; ring
  · intro x
    apply ((((E.dB₁ x).mul (da x)).sub ((E.dA₁ x).mul (db x))).div_const (2*E.d)).congr_deriv
    have u := E.positive.ne'
    unfold h
    field_simp
    linear_combination f x * E.wr x
  · intro x
    dsimp only [h]
    rw [E.perB x,E.perA x,pa x,pb x]
  · intro x
    dsimp only [y]
    rw [E.perB₁ x,E.perA₁ x,pa x,pb x]

theorem solvable (c : Continuous f) (p : Function.Periodic f T) :
    (∃ h y, E.Solution h y f) ↔ E.Compatible f :=
  ⟨fun ⟨_,_,s⟩ => s.compatible,E.solve c p⟩

variable {E} {h y : ℝ → ℝ}
theorem Solution.remove (s : E.Solution h y f) (c d : ℝ) :
    E.Solution (fun x => h x-E.Lin c d x) (fun x => y x-E.Lin₁ c d x) f := by
  have r := E.lin_solution c d
  refine ⟨fun x => (s.dh x).sub (r.dh x),?_,s.cf,?_,?_,s.pf⟩
  · intro x
    apply ((s.dy x).sub (r.dy x)).congr_deriv; ring
  · intro x
    simp only [s.ph x,r.ph x]
  · intro x
    simp only [s.py x,r.py x]

theorem inverse (E : Oval) (c : Continuous f) (p : Function.Periodic f T)
    (m : E.Compatible f) : ∃ y, E.Solution (E.inv f) y f := by
  obtain ⟨h,y,s⟩ := E.solve c p m
  obtain ⟨u,v,n⟩ := E.proj_lin h y
  have e : E.inv f=fun x => h x-E.Lin u v x := by
    funext x; rw [←s.representation, n]
  rw [e]
  exact ⟨_,s.remove u v⟩

end Oval

end

end MigrationGeometry.Focus
