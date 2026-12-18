import SolitonClassification.Turning.Transverse

/-! # Exactly two crossings with a quantitative margin -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- One rising and one falling transverse crossing modulo the period. -/
structure Pair (k v : ℝ → ℝ) (l r : ℝ) : Prop where
  lr : l < r
  rl : r < l+tau
  kl : k l=0
  kr : k r=0
  vl : 0.01 < v l
  vr : v r < -0.01
  pos : ∀ t ∈ Ioo l r,0 < k t
  neg : ∀ t ∈ Ioo r (l+tau),k t < 0

theorem Pair.signs {k v : ℝ → ℝ} {l r : ℝ} (p : Pair k v l r) : TwoArcs k tau l r :=
  ⟨p.lr,p.rl,fun t h => (p.pos t h).le,fun t h => (p.neg t h).le⟩

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem middle {l r : ℝ} (p : Mark k v l)
    (q : Mark (fun t => -k (t+π)) (fun t => -v (t+π)) r) :
    ∀ t ∈ Ioo l (r+π),0 < k t := by
  intro t i
  rcases le_total t 0.55 with h|h
  · exact p.right t i.1 h
  rcases le_total t (π-0.55) with j|j
  · exact z.plateau_plus h j
  have e := q.left (t-π) (by linarith) (by linarith [i.2])
  simpa only [sub_add_cancel,neg_lt_zero] using e

theorem outside {l r : ℝ} (p : Mark k v l)
    (q : Mark (fun t => -k (t+π)) (fun t => -v (t+π)) r) :
    ∀ t ∈ Ioo (r+π) (l+tau),k t < 0 := by
  intro t i
  rcases le_total t (π+0.55) with h|h
  · have e := q.right (t-π) (by linarith [i.1]) (by linarith)
    simpa only [sub_add_cancel,neg_pos] using e
  rcases le_total t (tau-0.55) with j|j
  · exact z.plateau_minus h j
  have e := p.left (t-tau) (by linarith) (by linarith [i.2])
  have a := z.pk (t-tau)
  rw [sub_add_cancel] at a
  exact a.symm ▸ e

end Near

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem Near.pair {k v a : ℝ → ℝ} (z : Near k v a) : ∃ l r, Pair k v l r := by
  obtain ⟨l,p⟩ := z.mark
  obtain ⟨r,q⟩ := z.opposite.mark
  have x : k (r+π)=0 := neg_eq_zero.mp q.zero
  have y : v (r+π) < -0.01 := by
    have i : 0.01 < -v (r+π) := q.slope
    linarith
  exact ⟨l,r+π,⟨by linarith [p.loc.2,q.loc.1,pi_gt_three],
    by unfold tau;linarith [p.loc.1,q.loc.2,pi_gt_three],
    p.zero,x,p.slope,y,z.middle p q,z.outside p q⟩⟩

theorem undo {k v : ℝ → ℝ} {l r s : ℝ}
    (z : Pair (fun t => k (t+s)) (fun t => v (t+s)) l r) :
    Pair k v (l+s) (r+s) := by
  refine ⟨by linarith [z.lr],by linarith [z.rl],z.kl,z.kr,z.vl,z.vr,?_,?_⟩
  · intro t i
    have p := z.pos (t-s) ⟨by linarith [i.1],by linarith [i.2]⟩
    simpa only [sub_add_cancel] using p
  · intro t i
    have p := z.neg (t-s) ⟨by linarith [i.1],by linarith [i.2]⟩
    simpa only [sub_add_cancel] using p

/-- The force need not solve any pointwise equation. -/
theorem two_crossings {θ k v a : ℝ → ℝ}
    (h : ClosedAngle θ k) (z : Jet k v a)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18)
    (stress : raw (residual k a) ≤ 3.06) :
    ∃ l r, Pair k v l r := by
  obtain ⟨s,e⟩ := control h cap
  have b : Near (fun t => k (t+s)) (fun t => v (t+s)) (fun t => a (t+s)) := by
    refine ⟨z.shift s,e,?_⟩
    change raw (fun t => residual k a (t+s)) ≤ 3.06
    rw [raw_shift z.pr];exact stress
  obtain ⟨l,r,j⟩ := b.pair
  exact ⟨l+s,r+s,undo j⟩

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Half the dissipation of length times bending energy, divided by
the length, in angular units. Its sign is allowed to be positive. -/
def defect (k a : ℝ → ℝ) :=
  (∫ t in (0:ℝ)..tau, force k a t^2)-
    rms k^2/2*(∫ t in (0:ℝ)..tau,k t*force k a t)

theorem allowance {A B E : ℝ} (n : 0 ≤ A) (l : 2 ≤ E) (u : E ≤ 2.865)
    (d : A-E/2*B ≤ 0.02) : A-1.44*B ≤ 0.0288 := by
  rcases le_total 0 B with p|p
  · linarith only [d,mul_le_mul_of_nonneg_right (show E ≤ 2.88 by linarith) p]
  · linarith only [d,n,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) p]

theorem Jet.expand {k v a : ℝ → ℝ} (z : Jet k v a) :
    raw (residual k a)^2 =
      (∫ t in (0:ℝ)..tau, force k a t^2)-
      1.44*(∫ t in (0:ℝ)..tau,k t*force k a t)+0.72^2*(∫ t in (0:ℝ)..tau,k t^2) := by
  have c := z.ck
  have p := r_sub (force_c c z.ca) (c.const_mul (0.72:ℝ))
  have m : rms (fun t => 0.72*k t)^2=0.72^2*rms k^2 := by
    rw [rsq,rsq,←av_sm];apply av_eq;intro t;ring
  rw [m,av_right,av_eq (f:=fun t => force k a t*k t) (g:=fun t => k t*force k a t)
    (fun _ => mul_comm _ _)] at p
  unfold residual
  rw [rscale,p,av_def,av_def,av_def,←rsq,←rsq]
  ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem ClosedAngle.basic {θ k : ℝ → ℝ} (h : ClosedAngle θ k)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18) : 2 ≤ rms k^2 ∧ rms k^2 ≤ 2.865 := by
  rw [av_def,←rsq] at cap
  have p := period_d h.p h.d
  obtain ⟨s,z⟩ := h.fixed p cap
  have j := z.secondary
  rw [rms_shift p] at j
  constructor
  · linarith only [j,z.mass_r,z.floor,sq_nonneg (rms (rest (fun t => θ (t+s)-av θ)))]
  · linarith only [budget cap]

theorem Jet.relaxed {θ k v a : ℝ → ℝ} (z : Jet k v a) (h : ClosedAngle θ k)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18) (d : defect k a ≤ 0.02) :
    raw (residual k a) ≤ 3.06 := by
  obtain ⟨l,u⟩ := h.basic cap
  have i := allowance
    (intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t => force k a t^2)
      tp.le (fun _ _ => sq_nonneg _)) l u d
  apply (sq_le_sq₀ (un _) (by norm_num)).mp
  rw [z.expand]
  linarith only [i,cap]

theorem robust {θ k v a : ℝ → ℝ} (h : ClosedAngle θ k) (z : Jet k v a)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18) (d : defect k a ≤ 0.02) :
    ∃ l r, Pair k v l r :=
  two_crossings h z cap (z.relaxed h cap d)

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Pair.signs
#print axioms ClosedSimilarity.Turning.Near.middle
#print axioms ClosedSimilarity.Turning.Near.outside
#print axioms ClosedSimilarity.Turning.Near.pair
#print axioms ClosedSimilarity.Turning.undo
#print axioms ClosedSimilarity.Turning.two_crossings
#print axioms ClosedSimilarity.Turning.allowance
#print axioms ClosedSimilarity.Turning.Jet.expand
#print axioms ClosedSimilarity.Turning.ClosedAngle.basic
#print axioms ClosedSimilarity.Turning.Jet.relaxed
#print axioms ClosedSimilarity.Turning.robust
