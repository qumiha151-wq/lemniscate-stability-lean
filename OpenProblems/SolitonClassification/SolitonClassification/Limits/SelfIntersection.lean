import SolitonClassification.Limits.LoopSeparation
import SolitonClassification.Limits.ClosedPeriod
import SolitonClassification.Limits.SignChanges

/-! # Both complementary arcs of a self-intersection have positive slow length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


/-- No point is covered twice before completing the given physical period. -/
def Simple : Prop := ∀ s t : ℝ, s<t → t<s+p.c.period → p.X t≠p.X s

theorem simple_iff :
    p.Simple ↔ ∀ s t : ℝ, s<t → t<s+p.length → p.slow.Y t≠p.slow.Y s := by
  constructor
  · intro a s t l i h
    have b := p.arcAt_strict i
    rw [p.arcAt_period] at b
    exact a _ _ (p.arcAt_strict l) b
      ((div_left_inj' (Complex.ofReal_ne_zero.mpr p.Ap.ne')).mp h)
  intro a s t l i h
  have j (x : ℝ) : p.arcAt ((x-p.o)/p.A)=x := by
    rw [arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]
  have m : (s-p.o)/p.A<(t-p.o)/p.A := p.arcAt_strict.lt_iff_lt.mp (by rw [j,j];exact l)
  have u : (t-p.o)/p.A<(s-p.o)/p.A+p.length := p.arcAt_strict.lt_iff_lt.mp
    (by rw [p.arcAt_period,j,j];exact i)
  apply a _ _ m u
  change p.X (p.arcAt _)/p.A=p.X (p.arcAt _)/p.A
  rw [j,j,h]

theorem crossing_pair {η : ℝ} (a : ¬p.Simple)
    (k : ∀ s t, s<t → t-s≤η → p.slow.Y t≠p.slow.Y s) :
    ∃ x : ℝ × ℝ, x.1∈Ico 0 p.length ∧ x.2∈Ico 0 (2*p.length) ∧
      η<x.2-x.1 ∧ η<x.1+p.length-x.2 ∧ p.slow.Y x.2=p.slow.Y x.1 := by
  rw [p.simple_iff] at a
  push Not at a
  obtain ⟨s,t,l,i,j⟩ := a
  obtain ⟨n,v,_⟩ := existsUnique_sub_zsmul_mem_Ico p.length_pos s 0
  rw [zero_add] at v
  let x := s-n • p.length
  let y := t-n • p.length
  have b : x<y := sub_lt_sub_right l _
  have c : y<x+p.length := by unfold x y;linarith
  have h : p.slow.Y y=p.slow.Y x := by
    rw [show y=t-n • p.length from rfl,show x=s-n • p.length from rfl,
      p.closed.sub_zsmul_eq,p.closed.sub_zsmul_eq,j]
  have u : 0≤x := v.1
  have m : x<p.length := v.2
  exact ⟨(x,y),v,⟨u.trans b.le,by change y<_;linarith⟩,
    lt_of_not_ge fun e => k x y b e h,
    lt_of_not_ge fun e => k y (x+p.length) c e ((p.closed x).trans h.symm),h⟩

theorem simple_iff_injective : p.Simple ↔
    ∀ s, InjOn p.X (Ico s (s+p.c.period)) := by
  constructor
  · intro a u x hx y hy h
    rcases lt_trichotomy x y with l|l|l
    · exact (a x y l (hy.2.trans_le (by linarith [hx.1])) h.symm).elim
    · exact l
    exact (a y x l (hx.2.trans_le (by linarith [hy.1])) h).elim
  intro a s t l j h
  exact l.ne (a s ⟨le_rfl,l.trans j⟩ ⟨l.le,j⟩ h.symm)

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.simple_iff_injective
#print axioms ClosedSimilarity.Limits.Profile.crossing_pair
