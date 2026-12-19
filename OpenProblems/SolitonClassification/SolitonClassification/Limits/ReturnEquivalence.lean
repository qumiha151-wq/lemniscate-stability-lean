import SolitonClassification.Limits.RecoverSupport

/-! # A positive number of phase cycles repeats exactly when the full support does -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

variable {p : Profile} {a : p.slow.Chart} {k : ℕ}

theorem return_iff (i : 1≤k) :
    Function.Periodic (path p a) (k*p.slow.step) ↔ ∃ u, p.Runs a u k := by
  refine ⟨fun h => ?_,fun ⟨_,j⟩ => path_period _ _ j⟩
  let u := a.time (k*p.slow.step)-a.time 0
  have j : 0<u := sub_pos.mpr (a.time.strictMono
    (mul_pos (by exact_mod_cast (show 0<k by omega)) p.slow.step_pos))
  have b (t : ℝ) : a.time (a.time.symm t+k*p.slow.step)=t+u := by
    rw [phase_time_period h,a.time.apply_symm_apply]
  have r (t : ℝ) := phase_repeat h (a.time.symm t)
  simp only [b,a.time.apply_symm_apply] at r
  have g (s : ℝ) :
      p.c.k (s+p.A*u)=p.c.k s ∧ p.c.v (s+p.A*u)=p.c.v s ∧
      p.c.normalSupport (s+p.A*u)=p.c.normalSupport s ∧
      p.c.tangentSupport (s+p.A*u)=p.c.tangentSupport s := by
    have e : p.arcAt ((s-p.o)/p.A)=s := by
      rw [Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]
    obtain ⟨m,v,w,x,y⟩ := r ((s-p.o)/p.A)
    simpa only [p.arc_shift,e] using p.recover_coordinates (a.live _) (a.live _) m v w x y
  refine ⟨u,⟨j,fun x => (g x).1,fun x => (g x).2.1,fun x => (g x).2.2.1,
    fun x => (g x).2.2.2⟩,i,fun x => ?_⟩
  rw [←b,a.time.symm_apply_apply]

theorem one_cycle :
    Function.Periodic (path p a) p.slow.step ↔ ∃ u, p.Runs a u 1 := by
  simpa only [Nat.cast_one,one_mul] using return_iff (a:=a) (le_refl 1)

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.return_iff
#print axioms ClosedSimilarity.Limits.Phased.one_cycle
