import SolitonClassification.MomentRows
import SolitonClassification.MomentRate
import SolitonClassification.MomentPure

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {R : ℚ} {x : Key → ℝ} {b : Label → ℝ} {z : ℝ → Slot → ℝ}

theorem Loop.cont (d : Loop b z) (i : Slot) : Continuous (fun t => z t i) :=
  continuous_iff_continuousAt.mpr fun t => (d.law i t).continuousAt

theorem Trace.decode (h : Trace R x) (hr : 0<R) :
    ∃ z : ℝ → Slot → ℝ, Loop (parameters x) z ∧ x = samples (parameters x) z := by
  have pos : 0 < (R:ℝ) := by exact_mod_cast hr
  choose f c ft using fun i : Slot =>
    extend (f:=fun s => atTime x s i) pos.le (fun s t => h.speed t s i)
  let z := fun t i => f i t
  have id (s : ℚ) : z s = atTime x s := funext fun i => ft i s
  refine ⟨z,⟨lt_of_lt_of_le (inv_pos.mpr pos) h.lower,?_,?_,?_⟩,?_⟩
  · intro t
    funext i
    apply rational_period (c i) _ t
    intro s
    rw [ft,ft]
    exact h.per s i
  · intro t
    refine Rat.denseRange_cast.induction_on
      (p:=fun y : ℝ => z y .tx^2 + z y .ty^2 = 1) t
      (isClosed_eq (((c .tx).pow 2).add ((c .ty).pow 2)) continuous_const) ?_
    intro s
    rw [id]
    exact h.unit s
  · intro i t
    apply rational_rate (g:=fun s => rhs (parameters x) (z s) i)
      (f:=fun s => z s i) (K:=R) (c i) (rhs_cont (z:=z) c _ _) _ t
    intro s u
    rw [id,id]
    exact h.remainder s u i
  · funext k
    rcases k with i|⟨s,i⟩
    · rfl
    · exact (ft i s).symm

theorem Loop.equal_of_sample {B : Label → ℝ} {Z : ℝ → Slot → ℝ}
    (d : Loop b z) (D : Loop B Z) (h : samples b z = samples B Z) :
    b=B ∧ z=Z := by
  refine ⟨funext fun i => congrFun h (.inl i),?_⟩
  funext t i
  exact congrFun (same_extension (d.cont i) (D.cont i)
    (fun s => congrFun h (.inr (s,i)))) t

theorem pure_decode {L : State Key} (hr : 0<R) (p : Pure R (rows R) L) :
    ∃ b z, Loop b z ∧ L = value (samples b z) := by
  obtain ⟨x,h,q⟩ := (pure_iff hr).mp p
  obtain ⟨z,d,id⟩ := (trace_iff.mp h).decode hr
  exact ⟨parameters x,z,d,q.trans (congrArg value id)⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Trace.decode
#print axioms ClosedSimilarity.ShapeMoments.Loop.equal_of_sample
#print axioms ClosedSimilarity.ShapeMoments.pure_decode
