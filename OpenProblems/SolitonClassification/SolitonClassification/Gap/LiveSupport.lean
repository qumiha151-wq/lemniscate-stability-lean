import SolitonClassification.Gap.FlowReturn

/-! # Physical coordinates on an arbitrary positive-stress support period. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

structure Support where
  p : Circuit
  g : p.slow.Chart
  l : ℝ
  lap : p.SupportLap l

namespace Support
variable (s : Support)

def A := Physical.arc s.g
def α := Physical.turn s.p s.l
def ε := s.p.H⁻¹
def ν := floor s.p
def rad := Orbit.s s.p
def σ := Orbit.speed s.p true

theorem ep : 0<s.ε := inv_pos.mpr s.p.Hp
theorem lp : 0<s.l := s.lap.positive
theorem rp (t) : 0<s.rad t := Orbit.s_pos s.g t
theorem sp (t) : 0<s.σ t := by
  rw [σ,Orbit.speed,Orbit.sign_true]
  exact div_pos one_pos (s.rp _)

theorem νp : 0<s.ν := by
  obtain ⟨x,_,e,_⟩ := s.p.least_stress
  exact sqrt_pos.mpr (e ▸ s.g.live x)

theorem eq (t : ℝ) : s.rad t^2=s.A.w t := Orbit.root_sq s.p t
theorem low (t : ℝ) : s.ν≤s.rad t := floor_bound s.p t
theorem high (t : ℝ) : s.rad t≤1 := by
  nlinarith only [s.eq t,show s.A.w t≤1 from Physical.ceiling s.p t]

theorem orbit (t : ℝ) : run s.A s.p.a s.p.b s.ε (s.σ t) t := actual _ _
theorem shift : Repeats s.A s.l s.α := repeats s.g s.lap

theorem load (t : ℝ) :
    s.rad t*s.A.x t=s.p.along t ∧ s.rad t*s.A.y t=s.p.across t := by
  have k := Orbit.s_pos s.g t
  simp only [rad,A,Physical.arc,Orbit.X,Orbit.Y,Orbit.sign_true,one_mul,
    mul_div_cancel₀ _ k.ne',and_self]

theorem active (t : ℝ) :
    |s.rad t*s.A.x t|≤2*Circuit.universal ∧ |s.rad t*s.A.y t|≤2*Circuit.universal := by
  rw [(s.load t).1,(s.load t).2]
  exact s.p.load_bounds (s.g.live t)

theorem extreme :
    (∃ t∈Ico 0 s.l, s.rad t=s.ν) ∧ (∃ t∈Ico 0 s.l, s.rad t=1) := by
  have i (t : ℝ) : ∃ x∈Ico 0 s.l, s.rad x=s.rad t := by
    obtain ⟨x,v,m⟩ := (s.p.w_period s.lap).exists_mem_Ico s.lp t 0
    rw [zero_add] at v
    exact ⟨x,v,congrArg Real.sqrt m.symm⟩
  obtain ⟨t,_,e,_⟩ := s.p.least_stress
  have u := i t
  have v := i (s.p.o/s.p.A)
  unfold rad Orbit.s at u v
  rw [e] at u
  have k : s.p.slow.w (s.p.o/s.p.A)=1 := by
    rw [s.p.scaled_size,mul_div_cancel₀ _ s.p.Ap.ne']
    exact div_self s.p.Hp.ne'
  rw [k,Real.sqrt_one] at v
  exact ⟨u,v⟩

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.extreme
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.active
