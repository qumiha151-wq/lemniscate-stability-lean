import LengthGrowth.Scale.Geometry
import Mathlib.Algebra.QuadraticDiscriminant

/-! Oscillation and the integral identities imposed by closure. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem int_mul_sq_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b) :
    (∫ s in a..b, f s * g s)^2 ≤
      (∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2) := by
  let A := ∫ s in a..b, f s ^ 2
  let B := ∫ s in a..b, f s * g s
  let C := ∫ s in a..b, g s ^ 2
  have hpoly : ∀ t : ℝ, 0 ≤ C * (t*t) + (2*B)*t + A := by
    intro t
    have hpos : 0 ≤ ∫ s in a..b, (f s + t * g s)^2 :=
      intervalIntegral.integral_nonneg_of_forall hab (fun s => sq_nonneg _)
    have heq : (fun s => (f s + t*g s)^2) =
        (fun s => f s^2 + (2*t)*(f s*g s) + (t*t)*(g s^2)) := by
      funext s
      ring
    rw [heq, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hpos
    · dsimp [A, B, C]
      nlinarith
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact ((hf.mul hg).const_mul (2*t)).intervalIntegrable _ _
    · exact ((hf.pow 2).add ((hf.mul hg).const_mul (2*t))).intervalIntegrable _ _
    · exact ((hg.pow 2).const_mul (t*t)).intervalIntegrable _ _
  have hdisc := discrim_le_zero hpoly
  dsimp [discrim] at hdisc
  change B^2 ≤ A*C
  nlinarith

theorem int_abs_mul_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b) :
    (∫ s in a..b, |f s * g s|) ≤
      Real.sqrt (∫ s in a..b, f s ^ 2) * Real.sqrt (∫ s in a..b, g s ^ 2) := by
  have h := int_mul_sq_le hf.abs hg.abs hab
  simp only [sq_abs] at h
  have hA := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun s => sq_nonneg (f s))
  have hB := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (fun s => sq_nonneg (g s))
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (fun s => abs_nonneg (f s*g s))
  have hAs := Real.sq_sqrt hA
  have hBs := Real.sq_sqrt hB
  have hAB : (Real.sqrt (∫ s in a..b, f s^2) *
      Real.sqrt (∫ s in a..b, g s^2))^2 =
      (∫ s in a..b, f s^2)*(∫ s in a..b, g s^2) := by
    rw [mul_pow, hAs, hBs]
  have hn := mul_nonneg (Real.sqrt_nonneg (∫ s in a..b, f s^2))
    (Real.sqrt_nonneg (∫ s in a..b, g s^2))
  rw [show (fun s => |f s| * |g s|) = (fun s => |f s*g s|) by
    funext s; exact (abs_mul _ _).symm] at h
  nlinarith

theorem sq_mass {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    (∫ x in a..b, |f x|)^2 ≤ (b-a) * (∫ x in a..b, f x ^ 2) := by
  simpa only [one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,one_mul,sq_abs]
    using int_mul_sq_le (continuous_const (y := (1:ℝ))) hf.abs hab

theorem sq_mono {f : ℝ → ℝ} {a b c d : ℝ} (hf : Continuous f) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ x in c..d, f x ^ 2) ≤ ∫ x in a..b, f x ^ 2 :=
  intervalIntegral.integral_mono_interval hac hcd hdb
    (Eventually.of_forall fun _ => sq_nonneg _) ((hf.pow 2).intervalIntegrable _ _)

/-- A periodic scalar changes by at most half its total variation
between any two points, including the marked point. -/
theorem osc_half {H f : ℝ → ℝ} {x y L : ℝ} (hp : H L = H 0) (cf : Continuous f)
    (d : ∀ s, HasDerivAt H (2*f s) s)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |H y-H x| ≤ ∫ s in (0:ℝ)..L, |f s| := by
  have seg {a b : ℝ} (hab : a ≤ b) : |H b-H a| ≤ 2 * ∫ s in a..b, |f s| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      ((cf.const_mul 2).intervalIntegrable ..),intervalIntegral.integral_const_mul,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f) hab
  have ord {x y : ℝ} (ha : 0 ≤ x) (hb : y ≤ L) (hc : x ≤ y) :
      |H y-H x| ≤ ∫ s in (0:ℝ)..L, |f s| := by
    have a := seg ha
    have b := seg hb
    rw [hp] at b
    have t : |H y-H x| ≤ |H 0-H y| + |H x-H 0| := by
      rw [abs_sub_comm (H 0),abs_sub_comm (H x)]
      exact abs_sub_le _ _ _
    have z := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=x) (c:=y)
      (μ:=volume) (cf.abs.intervalIntegrable ..) (cf.abs.intervalIntegrable ..)
    have w := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=y) (c:=L)
      (μ:=volume) (cf.abs.intervalIntegrable ..) (cf.abs.intervalIntegrable ..)
    linarith only [a,b,t,seg hc,z,w]
  rcases le_total x y with e|e
  · exact ord hx.1 hy.2 e
  · rw [abs_sub_comm]
    exact ord hy.1 hx.2 e

/-- In a periodic estimate one may freely subtract a total derivative.
By retaining this freedom up to the pointwise inequality, a positive
curvature-gradient term can be eliminated exactly. -/
theorem subtract_derivative {x L : ℝ} {H f R r g : ℝ → ℝ}
    (hx : x ∈ Icc 0 L) (pH : H L = H 0) (pR : R L = R 0)
    (cf : Continuous f) (cr : Continuous r) (cg : Continuous g)
    (dH : ∀ s, HasDerivAt H (2*f s) s) (dR : ∀ s, HasDerivAt R (r s) s)
    (major : ∀ s ∈ Icc 0 L, H s + L*|f s| ≤ g s + r s) :
    L*H x ≤ ∫ s in (0:ℝ)..L, g s := by
  have hL := hx.1.trans hx.2
  have cH : Continuous H := continuous_iff_continuousAt.mpr fun s => (dH s).continuousAt
  let B := ∫ s in (0:ℝ)..L, |f s|
  have q := intervalIntegral.integral_mono_on (μ:=volume) hL
    ((continuous_const (y:=H x-B)).intervalIntegrable ..) (cH.intervalIntegrable ..)
    (fun s hs => show H x-B ≤ H s from sub_le_comm.mp
      ((le_abs_self _).trans (osc_half pH cf dH hs hx)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at q
  unfold B at q
  have m := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun s => H s + L*|f s|)
    (g:=fun s => g s + r s) hL ((cH.add (cf.abs.const_mul _)).intervalIntegrable ..)
    ((cg.add cr).intervalIntegrable ..) major
  rw [intervalIntegral.integral_add (cH.intervalIntegrable ..)
    ((cf.abs.const_mul L).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cg.intervalIntegrable ..) (cr.intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dR s) (cr.intervalIntegrable ..),
    pR,sub_self,add_zero] at m
  linarith only [q,m]

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace V]

theorem integral_variation {f g : ℝ → V} {L : ℝ} (cg : Continuous g)
    (d : ∀ x, HasDerivAt f (g x) x) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ‖f x - f 0‖ ≤ ∫ s in (0:ℝ)..L, ‖g s‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (cg.intervalIntegrable ..)]
  exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall (fun s => norm_nonneg _)) (cg.norm.intervalIntegrable ..))

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem constant_work (v : V) : (∫ x in (0:ℝ)..L, ⟪v,p.T x⟫) = 0 := by
  have e := (innerSL ℝ v).intervalIntegral_comp_comm
    (μ:=volume) (h.cT.intervalIntegrable 0 L)
  rw [h.zero_displacement,map_zero] at e
  exact e

theorem bending : 1 ≤ 2*L*p.energy L := by
  let A := ∫ x in (0:ℝ)..L, ‖p.K x‖
  have b : L ≤ L*A := by
    have k : Continuous (fun s => ⟪p.T 0,p.T s⟫) := continuous_const.inner h.cT
    have z : (∫ s in (0:ℝ)..L, (1:ℝ)-⟪p.T 0,p.T s⟫) ≤ ∫ _s in (0:ℝ)..L, A := by
      apply intervalIntegral.integral_mono_on h.pos.le
        ((continuous_const.sub k).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      intro s hs
      have j := real_inner_le_norm (p.T s-p.T 0) (p.T s)
      rw [inner_sub_left,real_inner_self_eq_norm_sq,h.unit,mul_one,one_pow] at j
      exact j.trans (integral_variation h.cK h.Ts hs)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      (k.intervalIntegrable ..),h.constant_work,intervalIntegral.integral_const,
      intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at z
    linarith only [z]
  have a : 1 ≤ A := le_of_mul_le_mul_left (by simpa using b : L*1 ≤ L*A) h.pos
  have q := sq_mass h.pos.le h.cK.norm
  simp only [abs_norm,sub_zero] at q
  have r := (pow_le_pow_left₀ zero_le_one a 2).trans q
  unfold Arc.energy Arc.e
  rw [intervalIntegral.integral_div]
  linarith only [r]

theorem energy_pos : 0 < p.energy L := by
  by_contra! w
  linarith only [h.bending,mul_nonpos_of_nonneg_of_nonpos h.pos.le w]

theorem virial : p.energy L ^ 2 ≤ L^3 * p.diss L := by
  let A := ∫ x in (0:ℝ)..L, ‖p.F x‖
  have b : p.energy L ≤ L*A := by
    have k : Continuous (fun s => ⟪p.W 0,p.T s⟫) := continuous_const.inner h.cT
    have z : (∫ s in (0:ℝ)..L, p.e s-⟪p.W 0,p.T s⟫) ≤ ∫ _s in (0:ℝ)..L, A := by
      apply intervalIntegral.integral_mono_on h.pos.le
        ((h.ce.sub k).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      intro s hs
      have j := real_inner_le_norm (p.W s-p.W 0) (p.T s)
      rw [inner_sub_left,h.pure,h.unit,mul_one] at j
      exact j.trans (integral_variation h.cF h.Ws hs)
    rwa [intervalIntegral.integral_sub (h.ce.intervalIntegrable ..)
      (k.intervalIntegrable ..),h.constant_work,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero,sub_zero] at z
  have q := sq_mass h.pos.le h.cF.norm
  simp only [abs_norm,sub_zero] at q
  have w : A^2 ≤ L*p.diss L := q
  exact (pow_le_pow_left₀ h.energy_pos.le b 2).trans (by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg L)])
end Curve

end

end LengthGrowth.Scale
