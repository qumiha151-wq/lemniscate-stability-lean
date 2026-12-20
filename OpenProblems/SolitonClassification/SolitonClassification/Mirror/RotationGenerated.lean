import SolitonClassification.Mirror.PeriodIndex

/-! # The full rotation group consists of the powers produced by the least curvature period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open Phased

def angleAtLength (p : Profile) (L : ℝ) := cumulative p.c.k L

theorem periodic_position {p : Profile} {L : ℝ} (k : Function.Periodic p.c.k L) (t : ℝ) :
    p.X (t+L)=spin (angleAtLength p L)*p.X t := by
  have u := k.intervalIntegral_add_eq t 0
  rw [zero_add] at u
  have e : p.T (t+L)=spin (angleAtLength p L)*p.T t := by
    rw [angleAtLength,cumulative,←u]
    exact p.c.lowBendingCurve.tangent_eq_exp_integral_curvature _ _
  have y := (direct k).frame t
  simp only [one_mul,add_comm L] at y
  rw [p.reconstruct,p.reconstruct t,e,←y.1,←y.2]
  ring

theorem position_somewhere (p : Profile) : ∃ t, p.X t≠0 := by
  by_contra! h
  have d := position_deriv p 0
  rw [funext h] at d
  have y := d.unique (hasDerivAt_const (0:ℝ) (0:ℂ))
  have b := unit_tangent p 0
  rw [y,norm_zero] at b
  exact zero_ne_one b

def power (p : Profile) (L : ℝ) (m : ℕ) := spin (m*angleAtLength p L)

namespace IndexOf
variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem advance (m : ℕ) (x : ℝ) : p.X (x+m*L)=power p L m*p.X x :=
  repeat_spin (periodic_position h.least.1.2) m x

theorem generates (v : p.rotation≠0) :
    rotations p=power p L '' Iio d := by
  ext z
  constructor
  · intro e
    obtain ⟨s,b,k,y⟩ := rotation_lift v e
    obtain ⟨m,i⟩ : ∃ m : ℕ, s=m*L := by
      rcases b.1.eq_or_lt with c|c
      · exact ⟨0,by rw [Nat.cast_zero,zero_mul,c]⟩
      obtain ⟨m,_,f⟩ := multiples_of_least h.least ⟨c,k⟩
      exact ⟨m,f⟩
    have u := b.2
    rw [i,h.total] at u
    have l : m<d := by exact_mod_cast lt_of_mul_lt_mul_right u h.least.1.1.le
    obtain ⟨x,a⟩ := position_somewhere p
    exact ⟨m,l,mul_right_cancel₀ a (by rw [←h.advance,←y,i])⟩
  rintro ⟨m,_,rfl⟩
  exact realize_spin (show power p L m≠0 from Complex.exp_ne_zero _) (h.advance m)

end IndexOf

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.periodic_position
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.IndexOf.generates
