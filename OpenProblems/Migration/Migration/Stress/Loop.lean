import Migration.Stress.Pairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Closed frames and the linear mean subtraction kernel. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem periodic_derivative {f g : ℝ → ℝ} {L : ℝ} (h : Function.Periodic f L)
    (d : ∀ x, HasDerivAt f (g x) x) : Function.Periodic g L := by
  intro s
  have h₁ := HasDerivAt.comp_add_const s L (d (s+L))
  rw [show (fun x => f (x+L)) = f from funext h] at h₁
  exact h₁.unique (d s)

/-- Closing conditions for an arclength curvature profile. The tangent
starts at 1. No assumptions on winding, intersections or signs are needed. -/
structure Loop (p : Jet) (L : ℝ) : Prop where
  pos : 0 < L
  period : Function.Periodic p.k L
  frame : p.T L = p.T 0
  closes : (∫ x in (0:ℝ)..L, p.T x) = 0

namespace Loop
variable {p : Jet} {L : ℝ} (h : Loop p L)
include h

theorem dk : Function.Periodic p.dk L := periodic_derivative h.period p.d0
theorem ddk : Function.Periodic p.ddk L := periodic_derivative h.dk p.d1

theorem F : Function.Periodic p.F L := by
  intro x
  rw [Jet.F,Jet.F,h.ddk,h.period]

theorem T : Function.Periodic p.T L := by
  intro x
  have a : p.θ (x+L) = p.θ x + p.θ L := by
    unfold Jet.θ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (p.ck.intervalIntegrable 0 x) (p.ck.intervalIntegrable x (x+L)),
      h.period.intervalIntegral_add_eq x 0,zero_add]
  have b := h.frame
  have c : p.T 0 = 1 := by simp [Jet.T,Jet.θ]
  rw [c] at b
  unfold Jet.T at *
  rw [a,Complex.ofReal_add,add_mul,Complex.exp_add,b,mul_one]

theorem V : Function.Periodic p.V L := by
  intro x
  rw [Jet.V,Jet.V,h.dk,h.period,h.T]

theorem k0 : p.k L = p.k 0 := by simpa using h.period 0
theorem dk0 : p.dk L = p.dk 0 := by simpa using h.dk 0
theorem V0 : p.V L = p.V 0 := by simpa using h.V 0

theorem peak : ∃ x ∈ Icc 0 L, ∀ s ∈ Icc 0 L, |p.k s| ≤ |p.k x| :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.pos.le) p.ck.abs.continuousOn

theorem E : 0 ≤ p.energy L := p.energy_nn h.pos.le
theorem D : 0 ≤ p.diss L := p.diss_nn h.pos.le

end Loop

end

section

open Real MeasureTheory
open scoped Interval

namespace Loop
variable {p : Jet} {L : ℝ} (h : Loop p L)
include h

/-- The vector mean of the elastic stress is controlled by bending energy. -/
theorem mean_bound :
    ‖∫ u in 0..L, p.V u‖ ≤ 3*p.energy L := by
  let y := fun u => (3/2:ℂ)*(p.k u:ℂ)^2*p.T u
  have cy : Continuous y :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp p.ck).pow 2)).mul
      p.cT
  have d (u : ℝ) : HasDerivAt (fun x => (p.k x:ℂ)*p.N x)
      (p.V u-y u) u := by
    apply (((p.d0 u).ofReal_comp).mul (p.N_deriv u)).congr_deriv
    dsimp [Jet.V,Jet.N,y]
    ring
  have intd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L)
    (fun u _ => d u) ((p.cV.sub cy).intervalIntegrable _ _)
  have kp : p.k L = p.k 0 := by simpa using h.period 0
  have np : p.N L = p.N 0 := by
    dsimp [Jet.N]
    rw [show p.T L=p.T 0 by simpa using h.T 0]
  rw [kp,np,sub_self,intervalIntegral.integral_sub
    (p.cV.intervalIntegrable _ _) (cy.intervalIntegrable _ _)] at intd
  rw [sub_eq_zero.mp intd]
  calc
    _ ≤ ∫ u in 0..L, ‖y u‖ :=
      intervalIntegral.norm_integral_le_integral_norm h.pos.le
    _ = ∫ u in 0..L, (3/2:ℝ)*p.k u^2 := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [y,norm_mul,norm_pow,p.T_unit,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,norm_div]
      norm_num
    _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold Jet.energy; ring

omit h in
/-- The sharp one-dimensional mean-subtraction kernel on a period. -/
private theorem square_linear_kernel (s L : ℝ) :
    (∫ u in s..s+L, (u-s-L/2)^2)=L^3/12 := by
  have h (u : ℝ) : HasDerivAt (fun x : ℝ => (x-s-L/2)^3/3) ((u-s-L/2)^2) u := by
    apply (((((hasDerivAt_id u).sub_const s).sub_const (L/2)).pow 3).div_const 3).congr_deriv
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (((continuous_id.sub continuous_const).sub continuous_const).pow 2 |>.intervalIntegrable _ _)]
  ring

/-- An actual closed curve at an arbitrary marked arclength, with no sign
    condition on the length velocity. -/
theorem point_stress_bound (s : ℝ) :
    L * ‖p.V s‖ ≤ 3 * p.energy L + Real.sqrt (L^3/12) * Real.sqrt (p.diss L) := by
  let w := fun u : ℝ => u-s-L/2
  let f := fun u : ℝ => (w u:ℂ)*((p.F u:ℂ)*p.N u)
  have lp : 0<L := h.pos
  have cw : Continuous w := (continuous_id.sub continuous_const).sub continuous_const
  have cn : Continuous p.N :=
    continuous_iff_continuousAt.mpr fun u => (p.N_deriv u).continuousAt
  have cf : Continuous f := (Complex.continuous_ofReal.comp cw).mul
    ((Complex.continuous_ofReal.comp p.cF).mul cn)
  have dw (u : ℝ) : HasDerivAt w 1 u :=
    ((hasDerivAt_id u).sub_const s).sub_const (L/2)
  have hmul (u : ℝ) : HasDerivAt (fun x => (w x:ℂ)*p.V x)
      (p.V u + f u) u := by
    apply (((dw u).ofReal_comp).mul (p.V_deriv u)).congr_deriv
    simp [f]
  have ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=s+L)
    (fun u _ => hmul u) ((p.cV.add cf).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (p.cV.intervalIntegrable _ _)
    (cf.intervalIntegrable _ _),h.V s] at ibp
  have bd : (w (s+L):ℂ)*p.V s-(w s:ℂ)*p.V s=(L:ℂ)*p.V s := by
    dsimp [w]; push_cast; ring
  rw [bd,h.V.intervalIntegral_add_eq s 0,zero_add] at ibp
  have pf : Function.Periodic (fun u => p.F u^2) L := by
    intro u
    exact congrArg (· ^ 2) (h.F u)
  have hs : s≤s+L := by linarith
  have bound : ‖∫ u in s..s+L, f u‖ ≤ Real.sqrt (L^3/12)*Real.sqrt (p.diss L) := by
    calc
      _ ≤ ∫ u in s..s+L, ‖f u‖ := intervalIntegral.norm_integral_le_integral_norm hs
      _ = ∫ u in s..s+L, |w u*p.F u| := by
        apply intervalIntegral.integral_congr
        intro u _
        simp [f,p.N_unit,abs_mul]
      _ ≤ _ := by
        have b := int_abs_mul_le cw p.cF hs
        rw [show (∫ u in s..s+L, w u^2)=L^3/12 from square_linear_kernel s L,
          pf.intervalIntegral_add_eq s 0,zero_add] at b
        exact b
  have hb := (norm_add_le (∫ u in 0..L, p.V u) (∫ u in s..s+L, f u)).trans
    (add_le_add h.mean_bound bound)
  rw [ibp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lp] at hb
  exact hb

end Loop

end

end MigrationGeometry.Stress
