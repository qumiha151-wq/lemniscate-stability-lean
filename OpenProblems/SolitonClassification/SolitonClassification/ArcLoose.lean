import SolitonClassification.ArcRepeat

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Marked
variable {m n : Marked}

theorem common_scale (e : m.curve.k=n.curve.k) : m.dil=n.dil := by
  obtain ⟨s,f⟩ := cycle_top m.curve.period_pos m.along_period m.along_cont
  obtain ⟨t,g⟩ := cycle_top n.curve.period_pos
    (f:=fun x => -n.along x) (fun x => congrArg Neg.neg (n.along_period x)) n.along_cont.neg
  by_contra k
  let D := m.along s-n.along t-(m.along 0-n.along 0)+1
  let u := D/(m.dil-n.dil)
  have r : (m.dil-n.dil)*u=D := mul_div_cancel₀ _ (sub_ne_zero.mpr k)
  have v := same_drift e u
  rw [r] at v
  unfold D at v
  linarith only [v,f u,g u]

theorem translate_tail (a : m.Standard) (b : n.Standard)
    (s : ℝ)
    (h : ∀ t, n.curve.k t=m.curve.k (s+t)) : cut m.signature=cut n.signature := by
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
  have e₁ : m.curve.k 0=n.curve.k 0 := by rw [h,add_zero,k]
  have e₂ : m.vx=n.vx := by rw [←a.toAnchored.drift.1,←b.toAnchored.drift.1,A,add_zero,u]
  have e₃ : m.vy=n.vy := by rw [←a.toAnchored.drift.2,←b.toAnchored.drift.2,B,add_zero,w]
  funext i
  fin_cases i <;> simp [cut,signature,j,e₁,e₂,e₃]

def Loose (m n : Marked) :=
  ∃ s d : ℝ, 0<d ∧ ∀ t, n.curve.k t=m.curve.k (s+t/d)/d

theorem loose_invariants (a : m.Standard) (b : n.Standard) (h : Loose m n) :
    cut m.signature=cut n.signature := by
  obtain ⟨s,d,pos,k⟩ := h
  have e : (m.shift s pos).curve.k=n.curve.k := funext fun t => (k t).symm
  have d4 : m.dil/d^4 = n.dil := common_scale e
  rw [a.scale,b.scale,div_eq_iff (pow_pos pos 4).ne',one_mul] at d4
  have v : d=1 := by
    have c : d^4=1^4 := by rw [one_pow,d4]
    exact (pow_left_inj₀ pos.le zero_le_one (by norm_num : (4:ℕ) ≠ 0)).mp c
  subst d
  exact translate_tail a b s (fun t => by simpa only [div_one] using k t)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.common_scale
#print axioms ClosedSimilarity.ShapeMoments.Shooting.translate_tail
#print axioms ClosedSimilarity.ShapeMoments.Shooting.loose_invariants
