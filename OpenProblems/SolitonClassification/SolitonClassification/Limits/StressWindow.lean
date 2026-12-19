import SolitonClassification.Limits.SpatialBound
import SolitonClassification.Limits.TangentFrame
import SolitonClassification.Limits.BendingDensity

/-! # Uniform length scale near zeros of the stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- The cube root of the fast time step. -/
def mesh (h : ℝ) := h ^ (-(1:ℝ)/3)

theorem mesh_pos {h : ℝ} (i : 0<h) : 0<mesh h := Real.rpow_pos_of_pos i _

theorem mesh_eq {h : ℝ} (i : 0<h) : h*mesh h^3=1 := by
  rw [mesh,←Real.rpow_mul_natCast i.le,show -(1:ℝ)/3*(↑(3:ℕ):ℝ)=-1 by norm_num,
    Real.rpow_neg_one,mul_inv_cancel₀ i.ne']

structure StressWindow (z : Motion) (C α : ℝ) : Prop where
  large : 1≤C
  pos : 0<α
  small : α≤1
  eq : z.h*α^3=1
  force : ∀ t, |z.F t|≤C
  cap : ∀ t, z.w t≤1

theorem Profile.windowData (p : Profile) (i : 1≤p.H) :
    StressWindow p.slow Profile.universal (mesh p.H) := by
  refine ⟨Profile.universal_large,mesh_pos p.Hp,
    Real.rpow_le_one_of_one_le_of_nonpos i (by norm_num),?_,p.sized.force,p.slow_unit⟩
  change p.A^2*_ = _
  rw [p.A_sq,mesh_eq p.Hp]

namespace Motion
variable (z : Motion)

theorem r_nn (t : ℝ) : 0≤z.r t := Real.sqrt_nonneg _

theorem K_bound (t : ℝ) : |z.K t|≤z.r t := by
  have d := z.density_le t
  rw [Real.norm_eq_abs,abs_of_nonneg (z.density_nn t),density] at d
  nlinarith [z.r_sq t,z.r_nn t,sq_abs (z.K t)]

theorem v_bound {t : ℝ} (p : 0<z.w t) : |z.v t|≤1 := by
  nlinarith [z.normalized p,sq_nonneg (z.m t^2),sq_abs (z.v t)]

end Motion

namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem Cpos : 0<C := zero_lt_one.trans_le a.large

theorem lip (s t : ℝ) : |z.w s-z.w t|≤C*|s-t| := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [←Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=z.W) (f':=fun x => (z.F x:ℂ)*Complex.I*z.T x)
    (fun u _ => (z.W_d u).hasDerivWithinAt) ?_ (mem_univ t) (mem_univ s)
  intro u _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,z.unit,Complex.norm_I,
      mul_one,mul_one]
  exact a.force _

theorem enter (s t : ℝ) (i : s≤t) (j : t-s≤α^2) (m : z.w s≤C*α^2) :
    z.w t≤2*(C*α^2) := by
  have q := a.lip t s
  rw [abs_of_nonneg (sub_nonneg.mpr i)] at q
  linarith [(abs_le.mp q).2,mul_le_mul_of_nonneg_left j a.Cpos.le]

theorem global (t : ℝ) : z.r t≤2 := by
  nlinarith [z.r_sq t,a.cap t]

theorem low {t : ℝ} (m : z.w t≤2*(C*α^2)) : z.r t≤2*C*α := by
  have u := a.large
  have i := a.pos
  have j : C*α^2≤C^2*α^2 := by gcongr;nlinarith
  nlinarith [z.r_sq t,mul_nonneg (a.Cpos.le) i.le]

theorem high {t : ℝ} (m : C*α^2≤z.w t) : 0<z.w t ∧ α<z.r t := by
  have i := a.pos
  have q := le_mul_of_one_le_left (sq_nonneg α) a.large
  constructor
  · exact (sq_pos_of_pos i).trans_le (q.trans m)
  nlinarith [z.r_sq t,z.r_nn t,sq_pos_of_pos i]

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.windowData
#print axioms ClosedSimilarity.Limits.StressWindow.lip
#print axioms ClosedSimilarity.Limits.StressWindow.high
