import SolitonClassification.Limits.CountFullCycles
import SolitonClassification.Limits.MeasuredArcs

/-! # The phase number and the physical zero count agree at every starting point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile

structure Runs (p : Profile) (a : p.slow.Chart) (u : ℝ) (k : ℕ) : Prop where
  lap : p.SupportLap u
  positive : 1≤k
  advance : ∀ x, a.time.symm (x+u)=a.time.symm x+k*p.slow.step

theorem runs (p : Profile) {u : ℝ} (j : p.SupportLap u) (a : p.slow.Chart) :
    ∃ k, p.Runs a u k := by
  obtain ⟨k,i,h⟩ := p.cycle_number j a
  exact ⟨k,j,i,h⟩

theorem simple_zeros (p : Profile) (a : p.slow.Chart) (s : ℝ) (h : p.c.k s=0) : p.c.v s≠0 := by
  intro g
  let t := (s-p.o)/p.A
  have i : p.arcAt t=s := by
    rw [arcAt,show t=(s-p.o)/p.A from rfl,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]
  have u := a.live t
  rw [p.slow_size,i,Radius.stress,h,g] at u
  simp at u

namespace Runs
variable {p : Profile} {a : p.slow.Chart} {u : ℝ} {k : ℕ} (r : p.Runs a u k)
include r

theorem translate (x : ℝ) : a.time (x+k*p.slow.step)=a.time x+u := by
  apply a.time.symm.injective
  rw [r.advance,a.time.symm_apply_apply,a.time.symm_apply_apply]

theorem counted {Z : Set ℝ} (i : crossings p.c.k ⊆ Z)
    (j : Z ⊆ {x | p.c.k x=0}) (s : ℝ) :
    (p.zerosOn s (s+u) Z).Finite ∧ (p.zerosOn s (s+u) Z).ncard=2*k := by
  obtain ⟨f,h⟩ := a.index_count (le_add_of_nonneg_right r.lap.positive.le)
    (r.advance s) (p.physical_roots i j)
  have v := p.zeros_bij Z s (s+u)
  exact ⟨by rw [←v.image_eq];exact f.image _,v.ncard_eq.symm.trans h⟩

theorem anywhere {Z : Set ℝ} (i : crossings p.c.k ⊆ Z)
    (j : Z ⊆ {x | p.c.k x=0}) (x : ℝ) :
    (Ico x (x+p.A*u) ∩ Z).Finite ∧ (Ico x (x+p.A*u) ∩ Z).ncard=2*k := by
  have e : p.arcAt ((x-p.o)/p.A)=x := by
    rw [arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]
  simpa only [zerosOn,p.arc_shift,e] using r.counted i j ((x-p.o)/p.A)

theorem changes (x : ℝ) : p.inflections x (x+u)=(2:ℝ)*k/p.H := by
  rw [inflections,normalizedCount,(r.counted Subset.rfl (fun _ h => h.1) x).2];push_cast;rfl

end Runs
end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.Runs.anywhere
#print axioms ClosedSimilarity.Limits.Profile.simple_zeros
