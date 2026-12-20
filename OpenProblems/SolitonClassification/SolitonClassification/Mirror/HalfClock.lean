import SolitonClassification.Mirror.SymmetricClock

/-! # The half geometric lap advances the oscillator by exactly M half cycles -/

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

def halfMass (p : Profile) (M : ℕ) := span M/p.H

def sampleTime {p : Profile} (g : p.slow.Chart) (x : ℝ) (M : ℕ) (s : ℝ) :=
  Profile.atTime g (g.time.symm x) (halfMass p M*s)

theorem phase_at_mass (p : Profile) (M : ℕ) : p.slow.rate*halfMass p M=phase M := by
  rw [p.rate_eq,halfMass,span_eq]
  have := p.Hp
  field_simp

theorem twice_mass (p : Profile) (M : ℕ) : 2*halfMass p M=M*p.slow.step := by
  apply mul_left_cancel₀ p.slow.rate_pos.ne'
  rw [mul_left_comm,phase_at_mass,mul_left_comm _ (M:ℝ),Motion.step,
    mul_div_cancel₀ _ p.slow.rate_pos.ne',phase]
  ring

theorem Counted.runs {N M : ℕ} {p : Profile} (h : Counted N M p) (g : p.slow.Chart) :
    p.Runs g p.length M := by
  obtain ⟨k,v⟩ := p.runs p.lap g
  have e := (v.anywhere Subset.rfl (fun _ h => h.1) 0).2
  rw [Profile.length,mul_div_cancel₀ _ p.Ap.ne',h.count] at e
  rwa [show M=k by omega]

theorem start_time {p : Profile} (g : p.slow.Chart) (x : ℝ) (M : ℕ) :
    sampleTime g x M 0=x := by
  rw [sampleTime,Profile.atTime,mul_zero,zero_add,g.time.apply_symm_apply]

theorem Origin.half_time {p : Profile} {x : ℝ} (o : Origin p x)
    {g : p.slow.Chart} {M : ℕ} (h : p.Runs g p.length M) :
    sampleTime g x M 1=x+p.length/2 := by
  have k := h.advance (x-p.length/2)
  rw [show x-p.length/2+p.length=x+p.length/2 by ring,←twice_mass] at k
  apply g.time.symm.injective
  rw [sampleTime,Profile.atTime,mul_one,g.time.symm_apply_apply]
  linarith [o.sym_clock g (p.length/2)]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.twice_mass
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Counted.runs
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.half_time
