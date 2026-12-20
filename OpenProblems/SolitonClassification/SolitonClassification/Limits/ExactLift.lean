import SolitonClassification.Limits.AnchorContrast

/-! # The phase coordinate recovers the full real angle, including its winding -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)

theorem unwrapped {f : ℝ → ℝ} (h : Continuous f) (z : f 0=0)
    (b : ∀ t, spin (f t)=1) (x : ℝ) : f x=0 := by
  have i := confined_lift (h.comp (continuous_id'.mul_const x))
    (by simp [z]) (fun t _ => by simp only [Function.comp_apply,b];norm_num)
  simp only [Function.comp_apply,one_mul,mem_Icc] at i
  exact spin_eq_one_near (by linarith [pi_pos]) (by linarith [pi_pos]) (b x)

theorem exact_lift (x : ℝ) : (viewArc g).ψ x=p.heading x-p.heading 0 := by
  have c : Continuous (viewArc g).ψ :=
    continuous_iff_continuousAt.mpr fun t => (Physical.follows (p.transfer g) t).dψ.continuousAt
  have d := p.heading_cont g.live
  apply sub_eq_zero.mp
  apply unwrapped (c.sub (d.sub continuous_const)) _ _ x
  · simp [viewArc,Physical.arc,cumulative]
  intro t
  have i : spin ((viewArc g).ψ t)=spin (p.heading t-p.heading 0) := by
    rw [viewArc,p.arc_spin,p.direction_sub (g.live 0) (g.live t),mul_assoc,
      Complex.mul_conj',p.slow.e_unit (g.live 0),Complex.ofReal_one,one_pow,mul_one]
  simp only [Pi.sub_apply]
  rw [sub_eq_add_neg,spin_add,i,←spin_add,add_neg_cancel,spin_zero]

theorem lift_step {u : ℝ} (j : p.SupportLap u) (x : ℝ) :
    (viewArc g).ψ (x+u)=(viewArc g).ψ x+p.totalTurn u := by
  rw [exact_lift,exact_lift,p.heading_step j]
  ring

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.exact_lift
#print axioms ClosedSimilarity.Limits.Profile.lift_step
