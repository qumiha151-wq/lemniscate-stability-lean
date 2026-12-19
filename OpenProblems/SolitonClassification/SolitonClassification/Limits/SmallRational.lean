import SolitonClassification.Limits.RealizeCycle

/-! # All sufficiently small signed rational turns yield primitive high-stress solitons -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def RealizesAngle (R t : ℝ) : Prop :=
  ∀ (n : ℕ) (m : ℤ), 0<n → IsCoprime (n:ℤ) m → n*t=m*(2*π) →
    ∃ p : Profile, R<p.H ∧ RealCycle p n m

theorem Family.prescribed {q : ℝ} (f : Family q) (R : ℝ) :
    ∀ᶠ t in 𝓝 0, t*q<0 → RealizesAngle R t := by
  have i := f.analytic_param.continuousAt.tendsto.mul_const R
  rw [f.param_zero,zero_mul] at i
  filter_upwards [i.eventually_lt_const (by positivity : (0:ℝ)<√2),f.realized]
    with t h j
  intro v n m l u b
  obtain ⟨e,d⟩ := j v
  exact e.toArc.realize_high l u (by
    change n*angle (f.param t) (f.wave (f.param t))=_
    rwa [d]) h

theorem rational_returns (R : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, t≠0 → |t|<δ → RealizesAngle R t := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := two_signs
  obtain ⟨δ,d,k⟩ := Metric.eventually_nhds_iff.mp ((f.prescribed R).and (g.prescribed R))
  refine ⟨δ,d,fun t a b => ?_⟩
  obtain ⟨u,v⟩ := k (y:=t) (by simpa using b)
  have s := γ_pos
  rcases a.lt_or_gt with p|p
  · exact u (mul_neg_of_neg_of_pos p (by positivity))
  exact v (mul_neg_of_pos_of_neg p (neg_neg_of_pos (by positivity)))

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.prescribed
#print axioms ClosedSimilarity.Limits.Branch.rational_returns
