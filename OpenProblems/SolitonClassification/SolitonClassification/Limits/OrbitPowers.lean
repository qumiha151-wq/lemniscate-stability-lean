import SolitonClassification.Limits.LoadDerivative

/-! # The natural density yields the multiplier n minus one without negative powers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def density (p : Circuit) (n : ℕ) (t : ℝ) := (p.slow.w t)⁻¹^n
def weight (p : Circuit) (n : ℕ) (t : ℝ) := p.slow.w t*density p n t

theorem weight_succ (g : p.slow.Chart) (n : ℕ) (t : ℝ) :
    weight p (n+1) t=density p n t := by
  rw [weight,density,density,pow_succ',←mul_assoc,mul_inv_cancel₀ (g.live t).ne',one_mul]

theorem weight_d (n : ℕ) (o : Bool) (t : ℝ) :
    D p o t (weight p n)
      (weight p n t*(((n:ℝ)-1)*read g o t (frame g).W)) := by
  have h := g.live t
  have v := stress_d g o t
  have a : D p o t (fun t => (p.slow.w t)⁻¹)
      ((p.slow.w t)⁻¹*read g o t (frame g).W) := by
    apply (v.deriv.inv h.ne').congr_deriv
    field_simp
  apply (v.mul (a.power n)).change
  rw [weight,density]
  cases n with
  | zero => norm_num
  | succ k => rw [Nat.succ_sub_one,pow_succ];ring

theorem read_atom (o : Bool) (t : ℝ) (i j k : ℕ) (f : Wave) :
    read g o t ((frame g).atom i j k f)=
      X p o t^i * energy p o t^j * Y p t^k * atPhase f (θ g o t) := by
  simp only [Frame.atom,map_mul,map_pow,read_x,read_y,read_E,read_lift]

def observable (o : Bool) (n i j k : ℕ) (f : Wave) (t : ℝ) :=
  weight p n t * read g o t ((frame g).atom i j k f)

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.weight_d
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_atom
