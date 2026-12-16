import SolitonClassification.MomentPhysicalScale

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

def unscale (d u : ℝ) (X : Position) (t : ℝ) := restore d u (X (d^4*t))

variable {d : ℝ}

theorem unscale_smooth (e : 0<d) (u : ℝ) {X : Position}
    (g : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => X z.1 z.2) (Ioi (-1/4) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => unscale d u X z.1 z.2) (Ici 0 ×ˢ univ) := by
  let F := fun z : ℝ × ℝ => (d^4*z.1,d*z.2)
  have m : MapsTo F (Ici 0 ×ˢ univ) (Ioi (-1/4) ×ˢ univ) := by
    rintro ⟨t,s⟩ ⟨h,_⟩
    change 0≤t at h
    exact ⟨show (-1:ℝ)/4<d^4*t from by linarith [mul_nonneg (pow_pos e 4).le h],mem_univ _⟩
  have r : ContDiff ℝ ∞ F := by unfold F;fun_prop
  exact ((g.comp r.contDiffOn m).div_const d).sub contDiffOn_const

theorem unscale_period (u : ℝ) {L : ℝ} {X : Position} {t : ℝ}
    (h : Function.Periodic (X (d^4*t)) (d*L)) : Function.Periodic (unscale d u X t) L := by
  intro s
  simp only [unscale,restore,mul_add,h _]

theorem unscale_law {c : ClosedUnitFrenetCurve} {X Y : Position} (e : 0<d) (u v : ℝ)
    (h : IsPureNormalElasticEvolution (d*c.period) X Y)
    (a : unscale d u X 0=c.x) (b : unscale d v Y 0=c.y) :
    Flow c (unscale d u X) (unscale d v Y) := by
  have valid (t : ℝ) (ht : 0≤t) : -1/4<d^4*t := by
    linarith [mul_nonneg (pow_pos e 4).le ht]
  refine ⟨a,b,unscale_smooth e u h.smooth_X,unscale_smooth e v h.smooth_Y,
    fun t ht => unscale_period u (h.closed_X _ (valid t ht)),
    fun t ht => unscale_period v (h.closed_Y _ (valid t ht)),?_,?_,?_⟩
  · intro t ht s
    rw [unscale,unscale,restore_speed _ _ _ _ e]
    exact h.regular _ (valid t ht) _
  · intro t ht s
    have k := h.evolution_X _ (valid t ht) (d*s)
    apply HasDerivAt.hasDerivWithinAt
    apply ((((k.comp t ((hasDerivAt_id' t).const_mul (d^4))).div_const d).sub_const u)).congr_deriv
    rw [unscale,unscale,restore_force _ _ _ _ e,restore_normalX _ _ _ _ e]
    field_simp
  · intro t ht s
    have k := h.evolution_Y _ (valid t ht) (d*s)
    apply HasDerivAt.hasDerivWithinAt
    apply ((((k.comp t ((hasDerivAt_id' t).const_mul (d^4))).div_const d).sub_const v)).congr_deriv
    rw [unscale,unscale,restore_force _ _ _ _ e,restore_normalY _ _ _ _ e]
    field_simp

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.unscale_smooth
#print axioms ClosedSimilarity.ShapeMoments.Images.unscale_period
#print axioms ClosedSimilarity.ShapeMoments.Images.unscale_law
