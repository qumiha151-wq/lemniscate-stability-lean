import SolitonClassification.Limits.SelfIntersection
import SolitonClassification.Limits.UniformFloor

/-! # A simple elliptic limit forces eventual embeddedness of the original profiles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem simple_eventually {L : ℝ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (e : Ellipse Y W) (k : angleFrom W 0 L=2*π) :
    ∀ᶠ n in atTop, (p n).Simple := by
  obtain ⟨δ,d,v⟩ := a.elliptic_floor l e
  obtain ⟨η,j,R,r⟩ := no_short_return d
  by_contra h
  obtain ⟨φ,m,u⟩ := extraction_of_frequently_atTop
    (((not_eventually.mp h).and_eventually v).and_eventually
      ((a.high.eventually (eventually_ge_atTop R)).and
       (l.eventually_lt_const (by linarith : L<L+1))))
  have b n := (p (φ n)).crossing_pair (u n).1.1
    (fun s t i g => r _ (u n).2.1 s t i g ((u n).1.2 s))
  choose x c f g w y using b
  have i (n : ℕ) : x n∈(Icc 0 (L+1)) ×ˢ (Icc 0 (2*(L+1))) :=
    ⟨⟨(c n).1,((c n).2.trans (u n).2.2).le⟩,
      ⟨(f n).1,by linarith [(f n).2,(u n).2.2]⟩⟩
  obtain ⟨z,_,ψ,q,t⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq i
  rw [nhds_prod_eq] at t
  have H := m.tendsto_atTop.comp q.tendsto_atTop
  have u₁ : η≤z.2-z.1 := ge_of_tendsto (t.snd.sub t.fst)
    (Eventually.of_forall fun n => (g (ψ n)).le)
  have u₂ : η≤z.1+L-z.2 := ge_of_tendsto ((t.fst.add (l.comp H)).sub t.snd)
    (Eventually.of_forall fun n => (w (ψ n)).le)
  apply (Profile.closed_trace a l).simple_ellipse e k
    (show z.1<z.2 by linarith) (by linarith)
  exact tendsto_nhds_unique ((a.pos z.2).comp (H.prodMk t.snd))
    (((a.pos z.1).comp (H.prodMk t.fst)).congr fun n => (y (ψ n)).symm)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.simple_eventually
