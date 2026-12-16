import SolitonClassification.MomentSignature
import SolitonClassification.MomentCircle
import SolitonClassification.MomentOrbit

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable {m n : Marked}

theorem representative (m : Marked) : ∃ n : Marked, n.Standard ∧ Similar m n := by
  obtain ⟨p,c,e,_⟩ := m.clean
  obtain ⟨s,h⟩ := p.top_exists
  obtain ⟨r,pos,a⟩ := p.scale_exists
  exact ⟨_,standard_shift pos a h c,(Similar.same e.symm).trans (Similar.shift p s pos)⟩

theorem translated (a : Standard m) (b : Standard n)
    (s : ℝ) (L : n.curve.period=m.curve.period)
    (h : ∀ t, n.curve.k t=m.curve.k (s+t)) : m=n := by
  let p := m.shift s one_pos
  have e : p.curve.k=n.curve.k := by
    funext t
    change m.curve.k (old s 1 t)/1=n.curve.k t
    rw [h,old,div_one,div_one]
  have g : p.dil=n.dil := by
    change m.dil/1^4=n.dil
    rw [a.scale,b.scale,one_pow,div_one]
  obtain ⟨r,l⟩ := same_motion e g (scaled_reduced s one_pos a.reduced) b.reduced
  have j : m.rot=n.rot := by
    change m.rot/1^4=n.rot at r
    simpa using r
  have A (t) : n.along t=m.along (s+t) := by
    rw [←l]
    dsimp only [p]
    rw [shift_along,old,div_one,one_pow,div_one]
  have B (t) : n.across t=m.across (s+t) := by
    rw [←same_across e]
    dsimp only [p]
    rw [shift_across,old,div_one,one_pow,div_one]
  have hs : m.TopAt s := by
    intro t
    have d := b.top (t-s)
    rw [h,h,A,A,B,B,add_sub_cancel,add_zero] at d
    exact d
  obtain ⟨k,u,w⟩ := m.top_same a.top hs
  apply eq_of_data a.toAnchored b.toAnchored L.symm j
  · rw [h,add_zero,k]
  · rw [A,add_zero,u]
  · rw [B,add_zero,w]

theorem Standard.unique (a : Standard m) (b : Standard n) (h : Similar m n) : m=n := by
  obtain ⟨s,d,pos,L,k⟩ := h
  have e : (m.shift s pos).curve.k=n.curve.k := funext fun t => (k t).symm
  have d4 : m.dil/d^4 = n.dil := same_dil e L.symm
  rw [a.scale,b.scale,div_eq_iff (pow_pos pos 4).ne',one_mul] at d4
  have v : d=1 := by
    have c : d^4=1^4 := by rw [one_pow,d4]
    exact (pow_left_inj₀ pos.le zero_le_one (by norm_num : (4:ℕ) ≠ 0)).mp c
  subst d
  rw [one_mul] at L
  exact translated a b s L (fun t => by simpa only [old,div_one] using k t)

theorem unique_representative (m : Marked) :
    ∃! n : Marked, n.Standard ∧ Similar m n := by
  obtain ⟨n,a,h⟩ := m.representative
  exact ⟨n,⟨a,h⟩,fun p hp => hp.1.unique a (hp.2.symm.trans h)⟩

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.representative
#print axioms ClosedSimilarity.ShapeMoments.Marked.unique_representative
