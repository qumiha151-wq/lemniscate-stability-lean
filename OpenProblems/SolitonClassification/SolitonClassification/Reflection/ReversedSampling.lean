import SolitonClassification.Reflection.ReversalSigns

/-! # The reflected wave samples and the positive clock on every period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Hits
variable {j : ℕ} {z : ℝ → State} {t H s : ℝ} (h : Hits t H j z)

omit h in
theorem range_even {E : Type} {f : ℝ → E} (a : Function.Periodic f 2)
    (b : ∀ s∈Icc (0:ℝ) 1, f (-s)=f s) (s : ℝ) :
    ∃ r∈Icc (0:ℝ) 1, f s=f r := by
  obtain ⟨n,k,_⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ)<2 by norm_num) s (-1)
  let y := s+n • (2:ℝ)
  have i : -1≤y := k.1
  have j : y< -1+2 := k.2
  have g : f s=f y := (a.zsmul n s).symm
  rcases le_total 0 y with l|l
  · exact ⟨y,⟨l,by linarith⟩,g⟩
  have p : -y∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  exact ⟨-y,p,g.trans (by simpa only [neg_neg] using b _ p)⟩

omit h in
theorem w_even (z : ℝ → State) (j : ℕ) (s : ℝ) (b : s∈Icc (0:ℝ) 1) :
    (reflected z j).w (-s)=(reflected z j).w s := by
  rw [(w_match z j).parity _ b,(w_match z j).agrees b,one_mul]

include h

theorem repeating (f : ℝ → ℝ → Wave) : Function.Periodic ((reflected z j).sample f) 2 := by
  intro s
  rw [Arc.sample,h.x_match.periodic s,(y_match z j).periodic s,Arc.sample]
  have q : (reflected z j).θ (s+2)=(reflected z j).θ s+j*cycle := by
    simp only [reflected,phase];ring
  rw [q,(at_p _).nat_mul j]

theorem negative (f : ℝ → ℝ → Wave) (b : s∈Icc (0:ℝ) 1) :
    (reflected z j).sample f (-s)=
      atPhase (reflect (f (-(asArc z j).x s) ((asArc z j).y s))) (phase j*s) := by
  rw [Arc.sample,h.x_match.parity s b,(y_match z j).parity s b,neg_one_mul,one_mul,
    reflect_at,show (reflected z j).θ (-s)= -(phase j*s) by simp [reflected]]

theorem moving_p : Function.Periodic (moving z j H) 2 := by
  intro x
  rw [moving,(w_match z j).periodic x,h.repeating fast x,moving]

theorem moving_even (x : ℝ) (b : x∈Icc (0:ℝ) 1) : moving z j H (-x)=moving z j H x := by
  rw [moving,moving,w_even z j _ b,h.negative _ b,rev_fast,h.sample_eq _ b];rfl

theorem w_pos (x : ℝ) : 0<(reflected z j).w x := by
  obtain ⟨y,k,r⟩ := range_even (w_match z j).periodic (w_even _ _) x
  rw [r,(w_match z j).agrees k];exact h.wp k

theorem moving_pos (x : ℝ) : 0<moving z j H x := by
  obtain ⟨y,k,r⟩ := range_even h.moving_p h.moving_even x
  rw [r,h.moving_eq k];exact h.factor_pos k

end Hits

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.moving_p
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Hits.moving_pos
