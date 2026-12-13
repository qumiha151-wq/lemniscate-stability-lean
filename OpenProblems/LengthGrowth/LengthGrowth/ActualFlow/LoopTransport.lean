import LengthGrowth.ActualFlow.LoopDrift
import LengthGrowth.ActualFlow.OdeTraceSmooth

/-! Extend the velocity driving material labels to all real times.
Only continuity in time is used at the cutoff. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

def labelTime (r : ℝ) : ℝ := max (1+r) (1/2)

theorem labelTime_cont : Continuous labelTime := by
  unfold labelTime
  fun_prop

theorem labelTime_pos (r : ℝ) : 0 < labelTime r :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)

theorem labelTime_eq {r : ℝ} (hr : 0 ≤ r) : labelTime r = 1+r :=
  max_eq_left (by linarith)

def labelRate (l : ℝ → ℝ) (W : LoopData) (r z : ℝ) : ℝ :=
  -(loopA l W (labelTime r) z) / l (labelTime r)

theorem label_periodic (l : ℝ → ℝ) (W : LoopData) (r : ℝ) :
    Function.Periodic (labelRate l W r) 4 := by
  intro z
  exact congrArg (fun x : ℝ => -x / l (labelTime r))
    (arcFold_periodic 1 (arcA l W (labelTime r)) z)

theorem LoopLocal.retime {f : ℝ → ℝ → ℝ} (h : LoopLocal f) {s : ℝ → ℝ}
    (hs : Continuous s) (hp : ∀ r, 0 < s r) :
    Continuous (Function.uncurry (fun r => f (s r))) := by
  have hm : Continuous (fun p : ℝ × ℝ => (s p.1, p.2)) :=
    (hs.comp continuous_fst).prodMk continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro p
  have ht := hp p.1
  have hc : ContinuousAt (Function.uncurry f) (s p.1, p.2) := by
    apply (h (show 0 < s p.1/2 by positivity) (show s p.1/2 ≤ s p.1+1 by linarith)).continuousAt
    exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  exact hc.comp (f := fun q : ℝ × ℝ => (s q.1,q.2)) hm.continuousAt

private theorem ode_scalar {c : ℝ → ℝ} (hc : Continuous c) (n : ℕ) :
    OdeSpace n (fun r _ => c r) := by
  induction n generalizing c with
  | zero => exact hc.comp continuous_fst
  | succ n ih =>
    exact OdeSpace.of_step (g := fun _ _ => 0) (hc.comp continuous_fst)
      (fun r x => hasDerivAt_const x (c r)) (ih (c := fun _ => 0) continuous_const)

namespace UnitFlow
variable {R ω : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem shift_field (n : ℕ) :
    Continuous (Function.uncurry (fun r z => iteratedDeriv n (loopA l W (labelTime r)) z)) :=
  (h.loopA_joint n).retime labelTime_cont labelTime_pos

theorem shift_space (n : ℕ) : OdeSpace n (fun r => loopA l W (labelTime r)) := by
  let F := fun i r => iteratedDeriv i (loopA l W (labelTime r))
  have hd (i : ℕ) (r x : ℝ) : HasDerivAt (F i r) (F (i+1) r x) x := by
    have hs := (contDiff_infty.mp (h.loopA_smooth (labelTime_pos r)) (i+1))
    have hi := hs.differentiable_iteratedDeriv i (by exact_mod_cast Nat.lt_succ_self i)
    unfold F
    rw [iteratedDeriv_succ]
    exact (hi x).hasDerivAt
  simpa only [F,iteratedDeriv_zero] using odeSpace_of_rows (F := F) h.shift_field hd n 0

theorem label_space (n : ℕ) : OdeSpace n (labelRate l W) := by
  have hc : Continuous (fun r => -(l (labelTime r))⁻¹) :=
    ((h.length.comp labelTime_cont).inv₀ (fun r => (zero_lt_one.trans_le (h.lower (labelTime r))).ne')).neg
  have he : labelRate l W = fun r z => loopA l W (labelTime r) z * (-(l (labelTime r))⁻¹) := by
    funext r z
    rw [labelRate,div_eq_mul_inv,neg_mul,mul_neg]
  rw [he]
  exact (h.shift_space n).mul (ode_scalar hc n)

#print axioms label_periodic
#print axioms LoopLocal.retime
#print axioms shift_field
#print axioms label_space

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join
