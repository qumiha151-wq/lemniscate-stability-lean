import SolitonClassification.Sheets.WholeSamples

/-! # Smooth short-time input for a prescribed interval of oscillator phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
abbrev Defects := ℝ × ℝ
abbrev Coeff := ℝ × Defects
abbrev Window := Start Coeff Frame → Frame

def qualify (r : ℝ) (u : Coeff × Frame) : Launch :=
  (((r*√2,u.1.1),u.1.2),u.2)

def windowForce (r : ℝ) := force4 ∘ qualify r
def admissibleAt (r : ℝ) := qualify r ⁻¹' tube
def probe (θ r : ℝ) := read4 (localSampler θ r)
def defectOf (p : Profile) : Defects := (p.a-1,p.b)
def forcingOf (p : Profile) : Coeff := (p.H⁻¹,defectOf p)

def windowTime (p : Profile) (r : ℝ) := p.H⁻¹*(r*√2)

theorem rate_time (p : Profile) (r : ℝ) : p.slow.rate*windowTime p r=r := by
  have a : p.slow.rate=p.H/√2 := by rw [←p.A_sq];rfl
  have h := p.Hp
  rw [a,windowTime]
  field_simp

theorem window_step (p : Profile) : windowTime p cycle=p.slow.step := by
  apply mul_left_cancel₀ p.slow.rate_pos.ne'
  rw [rate_time,Motion.step,mul_div_cancel₀ _ p.slow.rate_pos.ne']

theorem qualify_cd (r : ℝ) : ContDiff ℝ ∞ (qualify r) := by unfold qualify;fun_prop

theorem admissible_open (r : ℝ) : IsOpen (admissibleAt r) :=
  tube_open.preimage (qualify_cd r).continuous

theorem window_cd (r : ℝ) : ContDiffOn ℝ ∞ (windowForce r) (admissibleAt r) :=
  force4_cd.comp (qualify_cd r).contDiffOn (fun _ h => h)

def Prepared (θ r : ℝ) (z : Frame) (J : Window) :=
  LocalStep (probe θ r) (windowForce r) (admissibleAt r) (0,0) z J

theorem window_exists {z : Frame} (h : 0<z.1.2) (θ r : ℝ) : ∃ J, Prepared θ r z J :=
  local_step _ (admissible_open r) (window_cd r) (in_arena (r*√2) h)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.window_exists
