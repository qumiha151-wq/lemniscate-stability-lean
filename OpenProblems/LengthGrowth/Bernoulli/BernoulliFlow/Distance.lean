import BernoulliFlow.TubeForce
import LengthGrowth.ActualFlow.CompactParameterIntegral

/-! # Squared distance to the orbit of the true curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
open Entry

def loss (k : ℝ → ℝ) (s : ℝ) := rms (fun t => k (t+s)-K t)^2
def gap (k : ℝ → ℝ) := sInf (loss k '' Icc 0 tau)

theorem loss_c {k : ℝ → ℝ} (c : Continuous k) : Continuous (loss k) := by
  unfold loss
  simp only [rsq,av]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun s t => (k (t+s)-K t)^2) (by unfold Function.uncurry;fun_prop)
    continuous_const).div_const _

theorem loss_p {k : ℝ → ℝ} (p : Function.Periodic k tau) :
    Function.Periodic (loss k) tau := by
  intro s;unfold loss;simp only [←add_assoc,p _]

theorem best {k : ℝ → ℝ} (c : Continuous k) : ∃ s, loss k s=gap k := by
  obtain ⟨s,_,h⟩ := (isCompact_Icc.image (loss_c c)).sInf_mem
    ((nonempty_Icc.mpr tp.le).image _)
  exact ⟨s,h⟩

theorem gap_le {k : ℝ → ℝ} (p : Function.Periodic k tau) (s : ℝ) :
    gap k ≤ loss k s := by
  obtain ⟨t,i,m⟩ := (loss_p p).exists_mem_Ico tp s 0
  rw [zero_add] at i
  rw [m]
  apply csInf_le _ (mem_image_of_mem _ (Ico_subset_Icc_self i))
  exact ⟨0,by rintro _ ⟨x,_,rfl⟩;exact sq_nonneg _⟩

theorem gap_nonneg {k : ℝ → ℝ} (c : Continuous k) : 0 ≤ gap k := by
  obtain ⟨s,h⟩ := best c;rw [←h];exact sq_nonneg _

theorem loss_fixed {k : ℝ → ℝ} (p : Function.Periodic k tau) (s : ℝ) :
    loss k s=av (fun t => (k t-K (t-s))^2) := by
  have j : Function.Periodic (fun t => (k t-K (t-s))^2) tau := by
    intro t;dsimp only;rw [p,add_sub_right_comm,K_p]
  rw [←av_shift j s,loss,rsq]
  simp only [add_sub_cancel_right]

theorem loss_d {k : ℝ → ℝ} (p : Function.Periodic k tau) (c : Continuous k) (s : ℝ) :
    HasDerivAt (loss k) (2*av (fun t => (k (t+s)-K t)*D t)) s := by
  let f (a t : ℝ) := (k t-K (t-a))^2
  let d (a t : ℝ) := 2*((k t-K (t-a))*D (t-a))
  have i := LengthGrowth.ActualFlow.hasDerivAt_intervalIntegral_of_continuousOn
    (F:=f) (D:=d) (a:=0) (b:=tau) isOpen_univ (by unfold f;fun_prop)
    (by unfold d;fun_prop) (by
      intro a _ t _
      apply ((((K_d (t-a)).comp a ((hasDerivAt_id' a).const_sub t)).const_sub
        (k t)).pow 2).congr_deriv
      unfold d;dsimp only [Function.comp_apply];push_cast;ring) (mem_univ s)
  have j : Function.Periodic (d s) tau := by
    intro t;unfold d;rw [p,add_sub_right_comm,K_p,D_p]
  have u : av (d s)=2*av (fun t => (k (t+s)-K t)*D t) := by
    rw [←av_shift j s]
    unfold d;simp only [add_sub_cancel_right,av_sm]
  rw [←u,show loss k=(fun a => av (f a)) from funext (loss_fixed p)]
  exact i.div_const tau

theorem orthogonal {k : ℝ → ℝ} (p : Function.Periodic k tau) (c : Continuous k)
    {s : ℝ} (m : loss k s=gap k) : av (fun t => (k (t+s)-K t)*D t)=0 := by
  have l : IsLocalMin (loss k) s :=
    Eventually.of_forall (fun t => m.le.trans (gap_le p t))
  linarith only [l.hasDerivAt_eq_zero (loss_d p c s)]
end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.best
#print axioms BernoulliFlow.Contraction.gap_le
#print axioms BernoulliFlow.Contraction.orthogonal
