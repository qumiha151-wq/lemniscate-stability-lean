import BernoulliFlow.Rapid

/-! # Exponential estimates under averages and time-dependent evaluation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

variable {f g : Field}

theorem Rapid.zero (c : ForwardImmersion) : Rapid c (fun _ _ => 0) :=
  ⟨1,1,by norm_num,by norm_num,Eventually.of_forall (fun t x => by
    rw [abs_zero,one_mul];exact (dec_pos ..).le)⟩

theorem Rapid.neg (a : Rapid c f) : Rapid c (fun t x => -f t x) := by
  simpa only [Rapid,abs_neg] using a

theorem Rapid.sub (a : Rapid c f) (b : Rapid c g) :
    Rapid c (fun t x => f t x-g t x) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem Rapid.avg (a : Rapid c f) (cf : ∀ t, Continuous (f t)) :
    Rapid c (fun t _ => av (f t)) := by
  obtain ⟨u,M,up,mp,h⟩ := a
  refine ⟨u,M,up,mp,h.mono (fun t i _ => av_abs (cf t) i)⟩

theorem Rapid.smaller (a : Rapid c f)
    (p : ∀ᶠ t in atTop,∀ x, |g t x| ≤ |f t x|) : Rapid c g := by
  obtain ⟨u,M,up,mp,h⟩ := a
  exact ⟨u,M,up,mp,(h.and p).mono (fun _ i x => (i.2 x).trans (i.1 x))⟩

theorem Inside.exp_limit (a : Inside c s) {b : ℝ} (bp : 0<b) :
    Tendsto (dec c b) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (a.forever.const_mul_atTop_of_neg (neg_neg_of_pos bp))

theorem Rapid.small (a : Rapid c f) (p : Inside c s) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ t in atTop,∀ x, |f t x| < ε := by
  obtain ⟨u,M,up,_,h⟩ := a
  have i := (p.exp_limit up).const_mul M
  rw [mul_zero] at i
  filter_upwards [h,i.eventually (gt_mem_nhds ep)] with t j k
  exact fun x => (j x).trans_lt k

theorem Rapid.at_label (a : Rapid c f) (p : Inside c s) (x : ℝ → ℝ) :
    Tendsto (fun t => f t (x t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [a.small p ep] with t h
  rw [dist_zero_right,Real.norm_eq_abs]
  exact h (x t)

theorem Bounded.add (a : Bounded f) (b : Bounded g) :
    Bounded (fun t x => f t x+g t x) := by
  obtain ⟨M,p,u⟩ := a
  obtain ⟨N,q,v⟩ := b
  exact ⟨M+N,add_pos p q,(u.and v).mono
    (fun _ i x => (abs_add_le _ _).trans (add_le_add (i.1 x) (i.2 x)))⟩

theorem Bounded.mul (a : Bounded f) (b : Bounded g) :
    Bounded (fun t x => f t x*g t x) := by
  obtain ⟨M,p,u⟩ := a
  obtain ⟨N,q,v⟩ := b
  refine ⟨M*N,mul_pos p q,?_⟩
  filter_upwards [u,v] with t i j
  intro x;rw [abs_mul];exact mul_le_mul (i x) (j x) (abs_nonneg _) p.le
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Rapid.small
#print axioms BernoulliFlow.Evolution.Rapid.at_label
#print axioms BernoulliFlow.Evolution.Bounded.mul
