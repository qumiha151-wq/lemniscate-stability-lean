import SolitonClassification.Limits.RepeatLoad
import SolitonClassification.Limits.RecoverSupport

/-! # The limit of the loads can be read in the nonoscillating stress frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem physical_load (t : ℝ) :
    (p.tangential t:ℂ)-(p.slow.F t:ℂ)*Complex.I =
      p.D*p.slow.Y t*conj (p.slow.T t) := by
  have h : (p.T (p.arcAt t))*conj (p.T (p.arcAt t))=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show ‖p.T (p.arcAt t)‖=1 from p.slow.unit _,one_pow,Complex.ofReal_one]
  change _=p.D*(p.X (p.arcAt t)/p.A)*conj (p.T (p.arcAt t))
  rw [p.reconstruct,mul_div_assoc,show
      p.D*((↑(p.c.tangentSupport (p.arcAt t))+↑(p.c.normalSupport (p.arcAt t))*Complex.I)*
        (p.T (p.arcAt t)/↑p.A))*conj (p.T (p.arcAt t))=
        p.D*((↑(p.c.tangentSupport (p.arcAt t))+↑(p.c.normalSupport (p.arcAt t))*Complex.I)/↑p.A)
        by rw [←one_mul (p.D*(_ / (p.A:ℂ))),←h];ring]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.Ap.ne')
  rw [mul_sub,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,
    p.scaled_force_formula,p.scaled_tangent_formula,D]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.Ap.ne']
  linear_combination -(p.b:ℂ)*p.c.normalSupport (p.arcAt t)*Complex.I_sq

theorem load_eq_frame {t : ℝ} (h : 0<p.slow.w t) :
    (p.along t:ℂ)+(p.across t:ℂ)*Complex.I =
    p.D*p.slow.Y t*conj (p.slow.e t) := by
  rw [p.slow.frame h,map_mul,mul_comm _ (conj (p.slow.T t)),←mul_assoc,←p.physical_load,
    map_add,map_pow,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
    along,across,Motion.cosine]
  push_cast
  linear_combination -(p.slow.F t:ℂ)*p.slow.v t*Complex.I_sq

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.load_eq_frame
