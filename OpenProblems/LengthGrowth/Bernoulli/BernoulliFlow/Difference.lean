import BernoulliFlow.VirtualWork

/-! # Displacement between equal-length curves with their own centroids -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

variable (p q : ClosedFrenetCurve)

theorem B_p : Function.Periodic (B p) p.period := by
  intro s
  simp only [B,ClosedFrenetCurve.normal,p.curvature_periodic s,p.tangent_periodic s]

theorem traction_p : Function.Periodic (traction p) p.period := by
  intro s
  simp only [traction,r2,p.stress_periodic s,p.tangent_periodic s,Z_p p s]

theorem first_variation {z u v : ℝ → ℂ} (pz : Function.Periodic z p.period)
    (pu : Function.Periodic u p.period) (a : ∀ x,HasDerivAt z (u x) x)
    (b : ∀ x,HasDerivAt u (v x) x) (cv : Continuous v) :
    (∫ x in (0:ℝ)..p.period,J p x*inner ℝ (p.normal x) (z x))=
      ∫ x in (0:ℝ)..p.period,work p z u v x := by
  have cz := continuous_iff_continuousAt.mpr (fun x => (a x).continuousAt)
  have cu := continuous_iff_continuousAt.mpr (fun x => (b x).continuousAt)
  have n := normal_c p
  have k := center_c p
  have t := p.tangent_continuous
  have j : Continuous (fun x => J p x*inner ℝ (p.normal x) (z x)) := by fun_prop
  have w : Continuous (work p z u v) := by unfold work;fun_prop
  have f : Function.Periodic (primitive p z u) p.period := by
    intro x
    simp only [primitive,traction_p p x,B_p p x,pz x,pu x]
  have r := periodic_integral p f (fun x => primitive_d p x (a x) (b x)) (j.sub w)
  rw [intervalIntegral.integral_sub (j.intervalIntegrable ..) (w.intervalIntegrable ..),
    sub_eq_zero] at r
  exact r

def Z := centerVec p-centerVec q
def U := p.tangent-q.tangent
def V := B p-B q
def normalShift (x : ℝ) := inner ℝ (p.normal x) (Z p q x)

@[fun_prop] theorem Z_c : Continuous (Z p q) := (center_c p).sub (center_c q)
@[fun_prop] theorem U_c : Continuous (U p q) := p.tangent_continuous.sub q.tangent_continuous
@[fun_prop] theorem V_c : Continuous (V p q) := (B_c p).sub (B_c q)
@[fun_prop] theorem shift_c : Continuous (normalShift p q) := (normal_c p).inner (Z_c p q)

theorem Z_d (x : ℝ) : HasDerivAt (Z p q) (U p q x) x :=
  (center_d p x).sub (center_d q x)
theorem U_d (x : ℝ) : HasDerivAt (U p q) (V p q x) x :=
  (T_d p x).sub (T_d q x)

theorem shifted_work (l : p.period=q.period) :
    (∫ x in (0:ℝ)..p.period,J p x*normalShift p q x)=
      ∫ x in (0:ℝ)..p.period,work p (Z p q) (U p q) (V p q) x := by
  exact first_variation p ((Z_p p).sub (l.symm ▸ Z_p q))
    (p.tangent_periodic.sub (l.symm ▸ q.tangent_periodic))
    (Z_d p q) (U_d p q) (V_c p q)

theorem compare_zero (l : p.period=q.period) (h : ∀ x,J q x=0) :
    (∫ x in (0:ℝ)..p.period,work q (Z p q) (U p q) (V p q) x)=0 := by
  rw [l,←first_variation q (z:=Z p q) (u:=U p q) ((l ▸ Z_p p : Function.Periodic (centerVec p) q.period).sub (Z_p q))
    ((l ▸ p.tangent_periodic : Function.Periodic p.tangent q.period).sub q.tangent_periodic)
    (Z_d p q) (U_d p q) (V_c p q)]
  simp only [h,zero_mul,intervalIntegral.integral_zero]

end BernoulliFlow

#print axioms BernoulliFlow.shifted_work
#print axioms BernoulliFlow.compare_zero
