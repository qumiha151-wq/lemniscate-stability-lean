import SolitonClassification.Ray.AngleShooting

/-! # Unconditional long radial arcs with prescribed middle angle and negative stress projection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem small_angle {x : Shot} {R : ℝ} (n : Near x (L^3) m) (z : Strip x L R q) :
    ∀ t ∈ Icc 0 (R^3), |x.θ t| ≤ 31*q := by
  have p : 0 ≤ L := by linarith [b.base]
  have i : ∀ s ∈ Icc 0 (L^3), |x.θ s| ≤ q :=
    fun s h => (b.launch.theta_small n s h).trans b.angle
  intro s h
  rcases le_total s (L^3) with u | u
  · linarith only [i s ⟨h.1,u⟩,b.pos]
  obtain ⟨r,v,rfl⟩ := cube_cover z.order (show s ∈ Icc (L^3) (R^3) from ⟨u,h.2⟩)
  have w := z.angle le_rfl v.1 v.2
  rw [fade_self] at w
  have e := mul_le_mul_of_nonneg_left (fade_le (p.trans v.1) v.2) b.pos.le
  have y := i _ (right_mem_Icc.mpr (by positivity))
  have f := abs_add_le (x.θ (r^3) - x.θ (L^3)) (x.θ (L^3))
  rw [sub_add_cancel] at f
  linarith only [f,w,e,y]

end Bench

theorem long_arc {q : ℝ} (p : 0 < q) (t : q ≤ 1/10^13) :
    ∃ δ H : ℝ, 0 < δ ∧ 2000 ≤ H ∧ ∀ R ≥ H, ∀ β : ℝ, |β| ≤ δ →
      ∃ x : Shot, Mark x 1000 R q ∧ x.θ ((R/2)^3) = β ∧
        (∀ s ∈ Icc 0 (R^3), |x.θ s| ≤ 31*q) ∧ q^2/30 < (x.jet R).entry := by
  obtain ⟨a,m,b⟩ := prepare (L := 1000) le_rfl p (by linarith only [t]) (by linarith only [t])
  obtain ⟨δ,H,j,w,g⟩ := b.prescribe
  refine ⟨δ,H,j,by linarith only [w],?_⟩
  intro R hr β hb
  obtain ⟨c,d,k,f,z,u⟩ := g R hr β hb
  exact ⟨family c d,z,u,b.small_angle (b.launch.box _ _ k f) z.toStrip,z.projection z.tip⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.small_angle
#print axioms ClosedSimilarity.Limits.Ray.long_arc
