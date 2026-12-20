import SolitonClassification.Mirror.FourClosures

/-! # Maximum and minimum of the actual stress in units set at the first mark -/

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

def upper (p : Journey) := sSup (range p.arc.w)
def lower (p : Journey) := sInf (range p.arc.w)

theorem top_value (p : Journey) : IsGreatest (range p.arc.w) (upper p) := by
  obtain ⟨s,b⟩ := Pitch.peak p.reg.cw p.w_p (by norm_num)
  have k : IsGreatest (range p.arc.w) (p.arc.w s) :=
    ⟨⟨s,rfl⟩,by rintro _ ⟨t,rfl⟩;exact b t⟩
  rwa [upper,k.csSup_eq]

theorem bottom_value (p : Journey) : IsLeast (range p.arc.w) (lower p) := by
  obtain ⟨s,b⟩ := Pitch.peak p.reg.cw.neg (fun t => congrArg Neg.neg (p.w_p t))
    (by norm_num)
  have k : IsLeast (range p.arc.w) (p.arc.w s) :=
    ⟨⟨s,rfl⟩,by rintro _ ⟨t,rfl⟩;exact neg_le_neg_iff.mp (b t)⟩
  rwa [lower,k.csInf_eq]

theorem upper_one (p : Journey) : 1≤upper p :=
  (top_value p).2 ⟨0,p.w_zero⟩

theorem upper_pos (p : Journey) : 0<upper p := zero_lt_one.trans_le (upper_one p)

def normalizedWidth (p : Journey) (s : ℝ) := p.arc.w s/upper p

theorem Wind.maximum {σ : ℝ} {N M d : ℕ} {p : Journey} (h : Wind σ N M d p) :
    h.actual.H=p.R^2*upper p := by
  have e (x : ℝ) : Radius.stress h.actual.c x=p.R^2*p.arc.w (p.parameter x) :=
    p.stress_eq h.copies h.closes x
  have k : IsGreatest (range p.arc.w) (p.arc.w (p.parameter h.actual.o)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨s,rfl⟩
    have y := h.actual.peak (p.clock s)
    rw [e,e,Journey.parameter,p.clock.symm_apply_apply] at y
    exact le_of_mul_le_mul_left y (sq_pos_of_pos p.Rp)
  rw [Profile.H,e,k.unique (top_value p)]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.maximum
