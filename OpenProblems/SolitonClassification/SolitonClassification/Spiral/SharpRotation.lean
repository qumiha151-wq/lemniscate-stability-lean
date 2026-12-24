import SolitonClassification.Spiral.RotatingPeak

/-! # Sharp rotation coefficient and the limiting crossing angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

theorem center_primitive : primitive Ray.center = π/(4*√(3*γ)) := by
  rw [primitive,Ray.center_mass,topHeight,Real.sqrt_div zero_le_one,Real.sqrt_one]
  have j := γ_pos
  field_simp
  ring_nf
  norm_num

theorem Inlet.spin_formula (g : Inlet q p) :
    g.spin*(1/√(3*γ))^((2:ℝ)/3) = -4*(3*γ)^((1:ℝ)/6)/π*g.coefficient := by
  have j := γ_pos
  have h : 0 < 3*γ := by positivity
  have l : √(3*γ) / √(3*γ)^((2:ℝ)/3) = (3*γ)^((1:ℝ)/6) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul h.le,←Real.rpow_sub h]
    norm_num
  rw [spin,center_primitive,Real.div_rpow zero_le_one (Real.sqrt_nonneg _),Real.one_rpow,←l]
  have t := Real.pi_pos
  field_simp


def pitchConstant (C : ℝ) := -4*(3*γ)^((1:ℝ)/6)/π*C

theorem Inlet.sharp (g : Inlet q p) : 0 < pitchConstant g.coefficient := by
  rw [pitchConstant,←g.spin_formula]
  have j := γ_pos
  exact mul_pos g.spin_pos (by positivity)

theorem Family.sharp_pitch (d : Family L A q K a b) (g : Inlet q p) :
    Tendsto (fun i => (d.profile i).b/(d.profile i).a * (d.profile i).A^((2:ℝ)/3))
      atTop (𝓝 (pitchConstant g.coefficient)) := by
  have y := (d.far g).speed.mul (d.amplitude.rpow_const (p:=(2:ℝ)/3) (Or.inr (by norm_num)))
  rw [g.spin_formula] at y
  apply y.congr
  intro i
  have m := (d.arc i).pos
  change (d.arc i).b*(d.arc i).R^2 * ((d.profile i).A/(d.arc i).R^3)^((2:ℝ)/3) =
    (d.arc i).b/1 * (d.profile i).A^((2:ℝ)/3)
  rw [Real.div_rpow (d.profile i).Ap.le (by positivity),←Real.rpow_natCast_mul m.le,
    show (↑(3:ℕ):ℝ)*(2/3)=↑(2:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

end

/-! ## Limiting right angle of the two central tangents -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

/-- Cosine of the acute angle between the tangent lines at the two
distinguished central inflections. -/
def angleCos (w : Profile) :=
  |w.c.tx 0*w.c.tx (w.c.period/2)+w.c.ty 0*w.c.ty (w.c.period/2)|

def crossingAngle (w : Profile) := Real.arccos (angleCos w)

namespace Trip
variable (h : Trip L A q K a b n)

theorem endpoint : h.arc.motion.W h.t =
    (h.arc.motion.J h.t:ℂ)*Complex.I*h.arc.motion.T h.t := by
  have m : h.arc.motion.K h.t=0 := by
    change h.arc.x.k (h.arc.time h.t)/h.arc.R^3=0
    rw [h.half.finish.inflection,zero_div]
  simp [Motion.W,m]

theorem cos_eq : angleCos h.profile = |(h.arc.motion.W h.t).im|/‖h.arc.motion.W h.t‖ := by
  have v : ‖h.arc.motion.W h.t‖ = |h.arc.motion.J h.t| := by
    rw [h.endpoint,norm_mul,norm_mul,Complex.norm_I,h.arc.motion.unit,Complex.norm_real,
      Real.norm_eq_abs,mul_one,mul_one]
  have u : |h.arc.motion.J h.t| ≠ 0 := by
    rw [← v]
    exact (h.signs.clear.pos h.inside).ne'
  have j : |(h.arc.motion.W h.t).im|/‖h.arc.motion.W h.t‖ =
      |(h.arc.motion.T h.t).re| := by
    rw [v,h.endpoint]
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    simp only [zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one,abs_mul]
    exact mul_div_cancel_left₀ _ u
  rw [j,angleCos,h.period,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  change |cos (angle h.arc.x 0)*cos (angle h.arc.x h.duration)+sin (angle h.arc.x 0)*sin (angle h.arc.x h.duration)| =
    |(dir h.arc.x h.duration).re|
  simp [angle_zero,dir,Ray.unitDir,Complex.exp_ofReal_mul_I_re]

end Trip

namespace Family
variable (d : Family L A q K a b)

theorem cosine : Tendsto (fun i => angleCos (d.profile i)) atTop (𝓝 0) := by
  have c := ((Complex.continuous_im.tendsto _).comp d.last_stress).abs.div d.last_mag
    Ray.top_pos.ne'
  simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,abs_zero,zero_div] at c
  exact c.congr (fun i => (d.trip i).cos_eq.symm)

theorem angle_limit : Tendsto (fun i => crossingAngle (d.profile i)) atTop (𝓝 (π/2)) := by
  rw [←Real.arccos_zero]
  exact (Real.continuous_arccos.tendsto _).comp d.cosine

theorem transverse : ∀ᶠ i in atTop, angleCos (d.profile i) < 1 :=
  d.cosine.eventually_lt_const zero_lt_one

end Family

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.center_primitive
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.spin_formula
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.sharp
#print axioms ClosedSimilarity.Limits.Spiral.Family.sharp_pitch
#print axioms ClosedSimilarity.Limits.Spiral.Trip.cos_eq
#print axioms ClosedSimilarity.Limits.Spiral.Family.angle_limit
#print axioms ClosedSimilarity.Limits.Spiral.Family.transverse
