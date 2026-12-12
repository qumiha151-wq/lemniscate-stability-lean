import LengthGrowth.ActualFlow.PhaseTorque

noncomputable section
open Set Filter Topology
namespace LengthGrowth.PhaseLimit

/-- The similarity equation in the harmonic clock for the effective
phase evolution. H is the negative of the translation rate of the phase. -/
structure RelativeProfile (a b H : ℝ) where
  L : ℝ
  lp : 0 < L
  x : ℝ → ℝ
  y : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  px : Function.Periodic x L
  py : Function.Periodic y L
  pp : Function.Periodic p L
  pq : Function.Periodic q L
  nv : ∀ t, 0 < (p t)^2+(q t)^2
  dx : ∀ t, HasDerivAt x (p t) t
  dy : ∀ t, HasDerivAt y (q t) t
  dp : ∀ t, HasDerivAt p (-a*x t+b*y t+H*p t/(p t^2+q t^2)) t
  dq : ∀ t, HasDerivAt q (-a*y t-b*x t+H*q t/(p t^2+q t^2)) t

namespace RelativeProfile
variable {a b H : ℝ} (z : RelativeProfile a b H)

theorem balance (t : ℝ) :
    b*(z.x t*z.q t-z.y t*z.p t) = H ∧ b*(z.x t*z.p t+z.y t*z.q t) = 0 := by
  let j := fun s => b*(z.x s*z.q s-z.y s*z.p s)
  let e := fun s => z.p s^2+z.q s^2 + a*(z.x s^2+z.y s^2)
  let r := fun s => b*(z.x s*z.p s+z.y s*z.q s)
  let Q := fun s => z.p s^2+z.q s^2
  have dj (s : ℝ) :=
    ((((z.dx s).mul (z.dq s)).sub ((z.dy s).mul (z.dp s))).const_mul b)
  apply torque_balance z.lp j e r Q _ _ (fun s => (dj s).differentiableAt) _ _ t
  · intro s
    simp only [j,z.px s,z.py s,z.pp s,z.pq s]
  · intro s
    simp only [e,z.px s,z.py s,z.pp s,z.pq s]
  · intro s
    apply ((((z.dp s).pow 2).add ((z.dq s).pow 2)).add
      ((((z.dx s).pow 2).add ((z.dy s).pow 2)).const_mul a)).congr_deriv
    dsimp only [j]
    norm_num
    have h := (z.nv s).ne'
    field_simp
    ring
  · intro s
    rw [show deriv j s = _ from (dj s).deriv]
    dsimp only [j,r,Q]
    have h := (z.nv s).ne'
    field_simp
    ring

theorem harmonic (t : ℝ) :
    HasDerivAt z.p (-a*z.x t) t ∧ HasDerivAt z.q (-a*z.y t) t := by
  have h := (z.nv t).ne'
  obtain ⟨first,second⟩ := z.balance t
  constructor
  · apply (z.dp t).congr_deriv
    field_simp
    linear_combination z.q t * second - z.p t * first
  · apply (z.dq t).congr_deriv
    field_simp
    linear_combination -z.p t * second - z.q t * first

include z in
theorem expands : 0 < a := by
  let R (s : ℝ) := z.x s*z.p s + z.y s*z.q s
  have dR (s : ℝ) : HasDerivAt R
      (z.p s^2+z.q s^2-a*(z.x s^2+z.y s^2)) s := by
    apply (((z.dx s).mul (z.harmonic s).1).add
      ((z.dy s).mul (z.harmonic s).2)).congr_deriv
    ring
  have eq : R 0 = R z.L := by
    simpa only [R,zero_add] using (show R (0+z.L) = R 0 by
      simp only [R,z.px 0,z.py 0,z.pp 0,z.pq 0]).symm
  obtain ⟨s,_,zero⟩ := exists_hasDerivAt_eq_zero z.lp
    (show Continuous R from continuous_iff_continuousAt.mpr fun x =>
      (dR x).continuousAt).continuousOn eq (fun s _ => dR s)
  by_contra! h
  have q := mul_nonpos_of_nonpos_of_nonneg h
    (show 0 ≤ z.x s^2+z.y s^2 by positivity)
  linarith only [zero,q,z.nv s]

theorem circle_of_rotation (hb : b ≠ 0) (t : ℝ) :
    z.x t^2+z.y t^2=z.x 0^2+z.y 0^2 := by
  have der (s : ℝ) : HasDerivAt (fun x => z.x x^2+z.y x^2) 0 s := by
    apply (((z.dx s).pow 2).add ((z.dy s).pow 2)).congr_deriv
    norm_num
    linarith only [(mul_eq_zero.mp (z.balance s).2).resolve_left hb]
  exact is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) t 0

end RelativeProfile
end LengthGrowth.PhaseLimit
#print axioms LengthGrowth.PhaseLimit.RelativeProfile.harmonic
#print axioms LengthGrowth.PhaseLimit.RelativeProfile.expands
