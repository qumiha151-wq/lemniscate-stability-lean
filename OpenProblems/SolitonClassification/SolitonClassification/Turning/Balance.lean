import SolitonClassification.Turning.Flow

/-! # Stress balances for arbitrary generators -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

namespace Physical

def tang (C : ClosedUnitFrenetCurve) (α b u v t : ℝ) :=
  α*C.tangentSupport t-b*C.normalSupport t+u*C.tx t+v*C.ty t

theorem pkf (C : ClosedUnitFrenetCurve) :
    Function.Periodic C.positionCurvature C.period := by
  rw [C.positionCurvature_eq];exact C.periodic_k

theorem periodic_tang (C : ClosedUnitFrenetCurve) (α b u v : ℝ) :
    Function.Periodic (tang C α b u v) C.period := by
  intro t;unfold tang
  rw [C.periodic_tangentSupport,C.periodic_normalSupport,C.periodic_tx,C.periodic_ty]

variable {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (z : Similarity C α b u v)
include z

theorem periodic_force : Function.Periodic C.positionForce C.period := by
  intro t;rw [z,z,C.periodic_tangentSupport,C.periodic_normalSupport,C.periodic_tx,C.periodic_ty]

theorem d_tang (t : ℝ) : HasDerivAt (tang C α b u v) (α-C.k t*C.positionForce t) t := by
  apply (((((nq C t).const_mul α).sub ((np C t).const_mul b)).add
    ((C.dtx t).const_mul u)).add ((C.dty t).const_mul v)).congr_deriv
  rw [z];ring

theorem d_normal (t : ℝ) :
    HasDerivAt C.positionForce (-b+C.k t*tang C α b u v t) t := by
  have e : C.positionForce=fun s => -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s :=
    funext z
  rw [e]
  apply (((((np C t).const_mul (-α)).sub ((nq C t).const_mul b)).add
    ((C.dty t).const_mul u)).sub ((C.dtx t).const_mul v)).congr_deriv
  unfold tang;ring

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical

def flux (C : ClosedUnitFrenetCurve) (α b u v t : ℝ) :=
  C.positionForce t*C.v t-C.k t^2/2*tang C α b u v t+b*C.k t

theorem around {L : ℝ} {f g : ℝ → ℝ} (p : Function.Periodic f L)
    (d : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) :
    (∫ s in (0:ℝ)..L,g s)=0 := by
  have e : f L = f 0 := by simpa only [zero_add] using p 0
  rw [primitive d c,e,sub_self]

theorem continuous_force (C : ClosedUnitFrenetCurve) : Continuous C.positionForce := by
  rw [C.positionForce_eq];exact C.continuous_force

variable {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (z : Similarity C α b u v)
include z

theorem periodic_flux : Function.Periodic (flux C α b u v) C.period := by
  intro t;unfold flux
  rw [periodic_force z t,C.periodic_v,C.periodic_k,periodic_tang C α b u v t]

/-- Local stress balance before averaging. The angular term
is an exact derivative, even when the net turning is nonzero. -/
theorem d_flux (t : ℝ) : HasDerivAt (flux C α b u v)
    (C.positionForce t^2-α/2*C.k t^2) t := by
  apply ((((d_normal z t).mul (C.dv t)).sub ((((C.dk t).pow 2).div_const 2).mul
    (d_tang z t))).add ((C.dk t).const_mul b)).congr_deriv
  rw [C.positionForce_eq]
  unfold ClosedUnitFrenetCurve.force;simp only [Pi.pow_apply];push_cast;ring

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical
variable {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (z : Similarity C α b u v)
include z

theorem budget_work : work C=α*C.period := by
  have p := C.continuous_k.fun_mul (continuous_force C)
  have h := around (periodic_tang C α b u v) (g:=fun t => α-C.k t*C.positionForce t)
    (d_tang z) (continuous_const.fun_sub p)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (p.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at h
  rw [work,C.positionCurvature_eq]
  linarith only [h]

theorem budget_force : square C=α/2*bending C := by
  have p := (continuous_force C).fun_pow 2
  have q := (C.continuous_k.fun_pow 2).const_mul (α/2)
  have h := around (periodic_flux z) (g:=fun t => C.positionForce t^2-α/2*C.k t^2)
    (d_flux z) (p.fun_sub q)
  rw [intervalIntegral.integral_sub (p.intervalIntegrable _ _) (q.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  rw [square,bending,C.positionCurvature_eq]
  linarith only [h]

theorem identity : loss C=0 := by
  rw [loss,budget_force z,budget_work z]
  ring

theorem clean
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    ∃ l r, Crossings C l r :=
  inflections C zero cap (by rw [identity z];norm_num)

end Physical

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Physical.periodic_force
#print axioms ClosedSimilarity.Turning.Physical.d_tang
#print axioms ClosedSimilarity.Turning.Physical.d_normal
#print axioms ClosedSimilarity.Turning.Physical.periodic_flux
#print axioms ClosedSimilarity.Turning.Physical.d_flux
#print axioms ClosedSimilarity.Turning.Physical.budget_work
#print axioms ClosedSimilarity.Turning.Physical.budget_force
#print axioms ClosedSimilarity.Turning.Physical.identity
#print axioms ClosedSimilarity.Turning.Physical.clean
