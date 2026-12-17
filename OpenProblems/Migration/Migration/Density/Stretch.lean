import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Migration.Density.Mass
import Migration.Density.Equations

/-! The weighted comparison applied to the rescaled scalar equation. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase

open Real
variable (o : Phase) {μ : ℝ}

def stretch (h : 0<μ) : Mass where
  S := fun x => μ*Real.sin (x/μ)
  c := fun x => Real.cos (x/μ)
  k := 1-o.d^2
  D := μ*o.d
  dk := by nlinarith [o.pos,o.small]
  uk := by linarith [sq_nonneg o.d]
  pos := mul_pos h o.pos
  dc := fun _ => Real.abs_cos_le_one _
  ds := fun x => by
    convert (((hasDerivAt_id' x).div_const μ).sin).const_mul μ using 1 <;> try rfl
    field_simp

theorem period_s (h : 0<μ) : Function.Periodic (o.stretch h).S (μ*(2*π)) := by
  intro x
  change μ*Real.sin ((x+μ*(2*π))/μ)=μ*Real.sin (x/μ)
  rw [add_div,mul_div_cancel_left₀ _ h.ne',Real.sin_periodic]

theorem scaled (h : 0<μ) (x : ℝ) :
    (((o.stretch h).M x):ℂ)=(μ:ℂ)^2*wm o.d (x/μ) := by
  rw [←cast_mass]
  norm_cast
  dsimp [Mass.M,stretch,mass]
  ring

theorem scaled_b (h : 0<μ) (x : ℝ) : (((o.stretch h).b x):ℂ)*(μ:ℂ) =
    wd o.d (x/μ)/wm o.d (x/μ) := by
  unfold Mass.b
  rw [Complex.ofReal_div,o.scaled]
  have p := o.nz (x/μ)
  have nz := Complex.ofReal_ne_zero.mpr h.ne'
  dsimp only [stretch,wd,si,co]
  push_cast
  field_simp

theorem scaled_v (h : 0<μ) (x : ℝ) :
    o.om/(μ:ℂ)^2+((2*(1+o.d^2)/(o.stretch h).M x:ℝ):ℂ) =
      (o.om+2*(1+(o.d:ℂ)^2)/wm o.d (x/μ))/(μ:ℂ)^2 := by
  rw [Complex.ofReal_div,o.scaled]
  have p := o.nz (x/μ)
  have nz := Complex.ofReal_ne_zero.mpr h.ne'
  push_cast
  field_simp

def liftF (μ : ℝ) (a : ℂ) (f : ℝ → ℂ) (x : ℝ) := a*f (x/μ)

theorem lift_per {P : ℝ} {f : ℝ → ℂ} (h : 0<μ) (a : ℂ)
    (per : Function.Periodic f P) :
    Function.Periodic (liftF μ a f) (μ*P) := by
  intro x
  simp only [liftF,add_div,mul_div_cancel_left₀ _ h.ne',per (x/μ)]

theorem lift_d {f : ℝ → ℂ} {y : ℂ} (h : 0<μ) (a : ℂ) (x : ℝ)
    (d : HasDerivAt f y (x/μ)) :
    HasDerivAt (liftF μ ((μ:ℂ)*a) f) (a*y) x := by
  convert (d.scomp x ((hasDerivAt_id' x).div_const μ)).const_mul ((μ:ℂ)*a)
    using 1 <;> try rfl
  rw [Complex.real_smul]
  push_cast
  have nz := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

end Phase

end

section

namespace Phase
open Real
variable (o : Phase) {μ : ℝ}

theorem lift_v (h : 0<μ) (x : ℝ) :
    HasDerivAt (liftF μ (μ:ℂ) o.v)
      (o.F (x/μ)+(((o.stretch h).b x):ℂ)*liftF μ (μ:ℂ) o.v x-
       (o.om/(μ:ℂ)^2+((2*(1+o.d^2)/(o.stretch h).M x:ℝ):ℂ))*
       liftF μ ((μ:ℂ)^2) o.u x) x := by
  have a := lift_d h 1 x (o.dv (x/μ))
  rw [mul_one,one_mul] at a
  convert a using 1
  rw [o.scaled_v]
  unfold liftF
  rw [←mul_assoc,o.scaled_b,←mul_assoc,div_mul_cancel₀ _
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h.ne'))]
  rfl

/-- A direct estimate in the original Fourier equations, uniform in
the frequency and in the thickness in the resolved regime. -/
theorem resolved {N t : ℝ} (pm : 0<μ) (ht : 1≤t)
    (hd : 1≤t*(μ*o.d)^2) (hn : 0≤N)
    (hs : ‖o.om/(μ:ℂ)^2‖≤1) (hi : 1/2 ≤ |(o.om/(μ:ℂ)^2).im|)
    (py : Function.Periodic o.y (2*π)) (pz : Function.Periodic o.z (2*π))
    (src : ∀ q, ‖o.F q‖^2≤N*(1+(μ*Real.sin q)^2)) :
    ∀ q, μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2≤Mass.control t*N*(1+(μ*Real.sin q)^2) := by
  have ps : Function.Periodic si (2*π) := fun x => by simp only [si,Real.sin_periodic x]
  have pc : Function.Periodic co (2*π) := fun x => by simp only [co,Real.cos_periodic x]
  have j : |2*(1+o.d^2)|≤4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [o.small,o.pos]
  have hp : μ*(2*π) ≠ 0 := by positivity
  have d (x : ℝ) : HasDerivAt (liftF μ ((μ:ℂ)^2) o.u) (liftF μ (μ:ℂ) o.v x) x := by
    rw [pow_two]
    exact lift_d pm (μ:ℂ) x (o.du (x/μ))
  have h := (o.stretch pm).forced ht hd hn hs hi j hp (o.period_s pm)
    (lift_per pm _ (o.periodic_u ps py)) (lift_per pm _ (o.periodic_v ps pc py pz))
    d (o.lift_v pm) (fun x => src (x/μ))
  intro q
  have z := h (q*μ)
  simp only [liftF,stretch,mul_div_cancel_right₀ _ pm.ne',norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos pm] at z
  refine le_trans (le_of_eq ?_) z
  ring

end Phase

end

end MigrationGeometry.Density
