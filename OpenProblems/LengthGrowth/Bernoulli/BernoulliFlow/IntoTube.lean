import BernoulliFlow.PeriodicPrimitive

/-! # Every optimal phase in the distance ball produces all tube data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

variable {θ k v f : ℝ → ℝ} {s : ℝ}

def angleErr (θ : ℝ → ℝ) (s t : ℝ) := center θ (t+s)-B t
def curvErr (k : ℝ → ℝ) (s t : ℝ) := k (t+s)-K t

theorem translate_deriv {g u : ℝ → ℝ} (d : ∀ t, HasDerivAt g (u t) t) (s t : ℝ) :
    HasDerivAt (fun x => g (x+s)) (u (t+s)) t := by
  apply ((d (t+s)).comp t ((hasDerivAt_id' t).add_const s)).congr_deriv
  ring

theorem optimal (a : ClosedAngle θ k) (m : loss k s=gap k) :
    Deviation (angleErr θ s) (curvErr k s) := by
  have c := center_closed a
  have h := cont c.d
  have p : Function.Periodic (fun t => cos (center θ t)) tau := c.p.comp cos
  refine ⟨?_,fun x => (translate_deriv c.d s x).sub (B_d x),?_,?_,?_,
    orthogonal (period_d a.p a.d) a.c m⟩
  · intro t;unfold angleErr;rw [add_right_comm,c.p,B_p]
  · have := a.c;unfold curvErr;fun_prop
  · unfold angleErr
    rw [av_sub (by fun_prop) B_c,av_shift c.p,center_m (cont a.d),B_m,sub_zero]
  · unfold angleErr;simp only [add_sub_cancel]
    rw [av_shift p,c.x]

def into (a : ClosedAngle θ k) (j : Jet k v f)
    (m : loss k s=gap k) (b : gap k ≤ 0.32504^2) : Tube where
  e := angleErr θ s
  h := curvErr k s
  y := fun t => v (t+s)-D t
  g := fun t => f (t+s)-(-2/9*K t^3)
  z := offset (curvErr k s)
  dev := optimal a m
  cap := (sq_le_sq₀ (rn _) (by norm_num)).mp (m.le.trans b)
  jet := ⟨(optimal a m).hp,fun x => (translate_deriv j.dk s x).sub (K_d x),
    fun x => (translate_deriv j.dv s x).sub (D_d x),by have := j.ca;fun_prop⟩
  zp := offset_p (optimal a m)
  zd := offset_d (optimal a m)
  zm := offset_m (optimal a m).hc

theorem into_k (a : ClosedAngle θ k) (j : Jet k v f)
    (m : loss k s=gap k) (b : gap k ≤ 0.32504^2) (t : ℝ) :
    (into a j m b).k t=k (t+s) := by unfold Tube.k;dsimp only [into,curvErr];ring

theorem into_F (a : ClosedAngle θ k) (j : Jet k v f)
    (m : loss k s=gap k) (b : gap k ≤ 0.32504^2) (t : ℝ) :
    (into a j m b).F t=f (t+s)+k (t+s)^3/2 := by
  rw [Tube.F,into_k];dsimp only [into];ring
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.optimal
#print axioms BernoulliFlow.Contraction.into_k
#print axioms BernoulliFlow.Contraction.into_F
