import Migration.Density.Inverse

/-! # A thickness-independent mass system and an exact factorization of both remainders -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

def forcing (u : Phase) (x : ℝ) := (u.d:ℂ)*co x*u.G x + u.J x

theorem pair_periodic (s : u.Periodic) :
    Function.Periodic u.p (2*π) ∧ Function.Periodic u.R (2*π) := by
  constructor
  · intro q
    simp only [Phase.p,s.py q,s.pi q,si,co,Real.sin_periodic q,Real.cos_periodic q]
  · intro q
    simp only [Phase.R,s.py q,s.pz q,s.pb q,wm,si,co,Real.sin_periodic q,Real.cos_periodic q]

/-- Neither the two thicknesses nor the two height sources need to agree. -/
theorem same_pair (a : u.Periodic) (b : v.Periodic) (r : u.om.re=1/2)
    (e : v.om=u.om) (f : forcing v = forcing u) (g : v.P=u.P) : v.p=u.p ∧ v.R=u.R := by
  obtain ⟨i,j⟩ := pair_periodic a
  obtain ⟨k,l⟩ := pair_periodic b
  have z := Transport.pair (p:=v.p-u.p) (R:=v.R-u.R)
    (P:=fun _ => 0) (H:=fun _ => 0) u.pm (d:=(0:ℝ)) le_rfl (N:=0) le_rfl r u.m_eq
    (k.sub i) (l.sub j)
    (fun q => ((v.dp q).sub (u.dp q)).congr_deriv (by rw [g]; simp))
    (fun q => ((v.dR q).sub (u.dR q)).congr_deriv (by
      have y := congrFun f q
      unfold forcing at y
      simp only [Pi.sub_apply,e]
      linear_combination -y))
    (fun _ => by simp)
  have h (q : ℝ) : v.p q=u.p q ∧ v.R q=u.R q := by
    have w := z q
    simp only [mul_zero,zero_mul] at w
    have p := le_antisymm w.2 (norm_nonneg _)
    have t := le_antisymm ((mul_le_mul_iff_right₀ u.pm).mp (w.1.trans_eq (mul_zero _).symm)) (norm_nonneg _)
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp p)).resolve_left u.freq),
      sub_eq_zero.mp (norm_eq_zero.mp t)⟩
  exact ⟨funext fun q => (h q).1,funext fun q => (h q).2⟩

end

/-! ## A zero-thickness flux system extracted from any positive-thickness solution -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

def wave (x : ℝ) := co x ^ 2 - si x ^ 2
def turn (u : Phase) := -(u.om+4) * u.R 0 / 2
def core (u : Phase) (x : ℝ) := -u.R x + wave x * u.R 0
def stream (u : Phase) (x : ℝ) := -u.p x + si x * co x * u.R 0
def primitive (u : Phase) (x : ℝ) := core u x - si x ^ 2 * turn u

theorem common (a : u.Periodic) (b : v.Periodic) (r : u.om.re=1/2)
    (e : v.om=u.om) (f : forcing v = forcing u) (g : v.P=u.P) :
    core v=core u ∧ stream v=stream u ∧ turn v=turn u ∧ primitive v=primitive u := by
  obtain ⟨p,j⟩ := same_pair a b r e f g
  unfold primitive core stream turn
  rw [e,p,j]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem initial (u : Phase) : primitive u 0 = 0 := by
  simp [primitive,core,wave,si,co]

theorem current_source (u : Phase) (x : ℝ) :
    HasDerivAt (stream u) (core u x + u.P x) x := by
  apply ((u.dp x).neg.add (((dsi x).mul (dco x)).mul_const (u.R 0))).congr_deriv
  unfold core wave
  ring

theorem flux_source (u : Phase) (x : ℝ) :
    HasDerivAt (primitive u) (u.om * stream u x + forcing u x) x := by
  have j := (((dco x).pow 2).sub ((dsi x).pow 2)).mul_const (u.R 0)
  apply (((u.dR x).neg.add j).sub (((dsi x).pow 2).mul_const (turn u))).congr_deriv
  unfold turn stream forcing
  push_cast
  ring

theorem core_periodic (a : u.Periodic) : Function.Periodic (core u) (2*π) ∧
    Function.Periodic (stream u) (2*π) ∧ Function.Periodic (primitive u) (2*π) := by
  obtain ⟨p,j⟩ := pair_periodic a
  refine ⟨fun q => ?_,fun q => ?_,fun q => ?_⟩ <;>
    simp only [core,wave,stream,primitive,si,co,Real.sin_periodic q,Real.cos_periodic q,j q,p q]

end

/-! ## An exact first-power factor of thickness in the mass and the frequency primitive of current -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

def traceTerm (u : Phase) := u.z 0 + (u.d:ℂ)*u.a
def density (u : Phase) (x : ℝ) := wm u.d x*u.b x + 2*u.d*co x*u.z x
def densityRest (u : Phase) (x : ℝ) :=
  co x*u.z x - si x*u.y x + wave x * traceTerm u
def streamRest (u : Phase) (x : ℝ) :=
  co x*u.y x + si x*co x*traceTerm u

theorem eliminate (u : Phase) :
    (1-(u.d:ℂ)^2)*u.A = -u.R 0 - (u.d:ℂ)*traceTerm u := by
  have c := u.center_eq
  unfold Phase.center at c
  unfold traceTerm
  linear_combination c / 2 - (u.d:ℂ)^2/2*u.shift

theorem density_split (u : Phase) (x : ℝ) :
    density u x = core u x + (u.d:ℂ)*densityRest u x := by
  unfold density core densityRest wave
  have v : u.R x = _ := rfl
  change u.R x = -(u.d:ℂ)*(si x*u.y x+co x*u.z x)-wm u.d x*u.b x -
    (1-(u.d:ℂ)^2)*(co x^2-si x^2)*u.A at v
  rw [v]
  linear_combination -(co x^2-si x^2)*eliminate u

theorem stream_split (u : Phase) (x : ℝ) :
    u.I x/u.om = stream u x + (u.d:ℂ)*streamRest u x := by
  unfold stream streamRest Phase.p
  linear_combination -(si x*co x)*eliminate u

theorem rest_derivative (u : Phase) (x : ℝ) :
    HasDerivAt (streamRest u) (densityRest u x) x := by
  apply (((dco x).mul (u.dy x)).add
    (((dsi x).mul (dco x)).mul_const (traceTerm u))).congr_deriv
  unfold densityRest wave
  ring

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.same_pair
#print axioms MigrationGeometry.Carrier.MovingDensity.common
#print axioms MigrationGeometry.Carrier.MovingDensity.current_source
#print axioms MigrationGeometry.Carrier.MovingDensity.flux_source
#print axioms MigrationGeometry.Carrier.MovingDensity.density_split
#print axioms MigrationGeometry.Carrier.MovingDensity.stream_split
#print axioms MigrationGeometry.Carrier.MovingDensity.rest_derivative
