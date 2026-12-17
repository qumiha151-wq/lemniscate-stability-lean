import Migration.Stress.Interval
import Migration.Stress.Loop

/-! Variation on the circle and elimination of the curvature-gradient term. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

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

/-- Mean plus a product of two L² norms, without a factor of two. -/
theorem mean_peak {H f g : ℝ → ℝ} {x L : ℝ} (hp : H L = H 0)
    (cf : Continuous f) (cg : Continuous g)
    (d : ∀ s, HasDerivAt H (2*(f s*g s)) s)
    (hx : x ∈ Icc 0 L) :
    L*H x ≤ (∫ s in (0:ℝ)..L, H s) +
      L*(Real.sqrt (∫ s in (0:ℝ)..L, f s^2) * Real.sqrt (∫ s in (0:ℝ)..L, g s^2)) := by
  have hL := hx.1.trans hx.2
  let B := Real.sqrt (∫ s in (0:ℝ)..L, f s^2) * Real.sqrt (∫ s in (0:ℝ)..L, g s^2)
  have cH : Continuous H := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have q := intervalIntegral.integral_mono_on (μ:=volume) hL
    ((continuous_const (y:=H x-B)).intervalIntegrable ..) (cH.intervalIntegrable ..)
    (fun s hs => show H x-B ≤ H s from sub_le_comm.mp
      (((le_abs_self _).trans (osc_half hp (cf.mul cg) d hs hx)).trans (int_abs_mul_le cf cg hL)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at q
  unfold B at q
  linarith only [q]

end

section

open Real MeasureTheory
open scoped Interval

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

/-- The pointwise completion of the square. The two choices of sign both
leave the same total derivative. Here y represents k' and z represents F. -/
theorem complete_square {x y z M c a L : ℝ} (hl : 0 < L) (hc : 0 < c)
    (ha : L*a = 2*c*(1+L*c)) (hm : x^2 ≤ M^2) :
    y^2+x^4/4+a*x^2 + L*|y*(z+a*x)| ≤
    L/(4*c)*z^2 + (((3:ℝ)/4+L*c/2)*M^2+(3/2+L*c/2)*a)*x^2 +
      (1+L*c)*(y^2+x*(z-x^3/2)) := by
  have id : L*a/(2*c) = 1+L*c := by
    rw [ha]; field_simp
  have q : 2*|y*(z+a*x)| ≤ 2*c*y^2 + (z+a*x)^2/(2*c) := by
    apply le_add_of_sub_left_le
    rw [le_div_iff₀ (by positivity)]
    rw [abs_mul]
    nlinarith only [sq_nonneg (2*c*|y| - |z+a*x|),sq_abs y,sq_abs (z+a*x),
      congrArg (fun t => 4*c^2*t) (sq_abs y)]
  have u := mul_le_mul_of_nonneg_left q hl.le
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (sq_nonneg x))
    (show (0:ℝ) ≤ 3/4+L*c/2 by positivity)
  have r : L/(4*c)*(z+a*x)^2 = L/(4*c)*z^2 +
      (1+L*c)*(x*z+a*x^2/2) := by
    rw [← id]
    ring
  rw [show L*(2*c*y^2+(z+a*x)^2/(2*c)) =
        L*(2*c*y^2)+2*(L/(4*c)*(z+a*x)^2) by ring,r] at u
  linarith only [u,v]

namespace Jet
variable (p : Jet)

/-- A real first integral modified by a quadratic potential. -/
def H (a s : ℝ) := p.dk s^2 + p.k s^4/4 + a*p.k s^2
def cross (a s : ℝ) := p.dk s * (p.F s + a*p.k s)

theorem H_deriv (a s : ℝ) :
    HasDerivAt (p.H a) (2*p.cross a s) s := by
  apply ((((p.d1 s).pow 2).add (((p.d0 s).pow 4).div_const 4)).add
    (((p.d0 s).pow 2).const_mul a)).congr_deriv
  simp only [cross,F]
  norm_num
  ring

end Jet

end

section

open Real MeasureTheory
open scoped Interval

namespace Jet
variable (p : Jet)

/-- A periodic scalar curvature with matching first derivatives, even
without geometric closure. The auxiliary parameters are coupled. -/
theorem completed {x L c a M : ℝ} (hl : 0 < L) (hx : x ∈ Icc 0 L)
    (hk : p.k L = p.k 0) (hd : p.dk L = p.dk 0)
    (hc : 0 < c) (ha : L*a = 2*c*(1+L*c))
    (hm : ∀ s ∈ Icc 0 L, |p.k s| ≤ M) :
    L * p.H a x ≤ L/(4*c)*p.diss L +
      ((3/2+L*c)*M^2+(3+L*c)*a)*p.energy L := by
  let R := fun s => (1+L*c)*(p.k s*p.dk s)
  let r := fun s => (1+L*c)*(p.dk s^2+p.k s*p.ddk s)
  let C := (3/4+L*c/2)*M^2+(3/2+L*c/2)*a
  let g := fun s => L/(4*c)*p.F s^2 + C*p.k s^2
  have pR : R L = R 0 := by dsimp [R]; rw [hk,hd]
  have pH : p.H a L = p.H a 0 := by unfold H; rw [hk,hd]
  have dr (s : ℝ) : HasDerivAt R (r s) s := by
    apply (((p.d0 s).mul (p.d1 s)).const_mul _).congr_deriv
    simp only [r]
    ring
  have cf : Continuous (p.cross a) := p.cdk.mul (p.cF.add (p.ck.const_mul _))
  have cr : Continuous r := ((p.cdk.pow 2).add (p.ck.mul p.c2)).const_mul _
  have cg : Continuous g := ((p.cF.pow 2).const_mul _).add ((p.ck.pow 2).const_mul _)
  have major (s : ℝ) (hs : s ∈ Icc 0 L) :
      p.H a s + L*|p.cross a s| ≤ g s + r s := by
    have m := pow_le_pow_left₀ (abs_nonneg _) (hm s hs) 2
    rw [sq_abs] at m
    have b := complete_square (y:=p.dk s) (z:=p.F s) hl hc ha m
    rw [show p.F s-p.k s^3/2=p.ddk s by unfold F; ring] at b
    exact b
  refine (subtract_derivative hx pH pR cf cr cg (p.H_deriv a) dr major).trans_eq ?_
  unfold g
  rw [intervalIntegral.integral_add (f:=fun s => L/(4*c)*p.F s^2) (g:=fun s => C*p.k s^2)
    (((p.cF.pow 2).const_mul _).intervalIntegrable ..)
    (((p.ck.pow 2).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold C diss energy
  ring

theorem peak_quadratic {x L M : ℝ} (hl : 0 < L) (hx : x ∈ Icc 0 L)
    (hk : p.k L = p.k 0) (hd : p.dk L = p.dk 0)
    (hm : ∀ s ∈ Icc 0 L, |p.k s| ≤ M) (hp : |p.k x| = M) {c : ℝ} (hc : 0 < c) :
    L*c*M^4 ≤ L*p.diss L + (6+4*L*c)*c*M^2*p.energy L := by
  let a := 2*c*(1+L*c)/L
  have ha : L*a = 2*c*(1+L*c) := mul_div_cancel₀ _ hl.ne'
  have na : 0 ≤ a := by dsimp [a]; positivity
  have en := p.energy_nn hl.le
  have dn := p.diss_nn hl.le
  rcases le_total ((3+L*c)*p.energy L) (L*M^2) with e | e
  · have q := p.completed hl hx hk hd hc ha hm
    have z : M^4/4+a*M^2 ≤ p.H a x := by
      have x2 : p.k x^2 = M^2 := by rw [← sq_abs,hp]
      unfold H
      rw [show p.k x^4=(p.k x^2)^2 by ring,x2]
      nlinarith only [sq_nonneg (p.dk x)]
    have f : L*M^4/4 ≤ L/(4*c)*p.diss L+(3/2+L*c)*M^2*p.energy L := by
      linarith only [q,mul_le_mul_of_nonneg_left z hl.le,mul_le_mul_of_nonneg_left e na]
    have y := mul_le_mul_of_nonneg_left f (show 0 ≤ 4*c by positivity)
    rw [mul_add,show 4*c*(L/(4*c)*p.diss L)=L*p.diss L by field_simp] at y
    linarith only [y]
  · linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ c*M^2 by positivity),
      mul_nonneg hl.le dn,show 0 ≤ (3+3*L*c)*c*M^2*p.energy L by positivity]

/-- Periodic estimate before geometric closure. This also holds for an
open arc whenever curvature and its first derivative agree at the ends. -/
theorem periodic_peak {x L M : ℝ} (hl : 0 < L) (hx : x ∈ Icc 0 L)
    (hk : p.k L = p.k 0) (hd : p.dk L = p.dk 0)
    (hm : ∀ s ∈ Icc 0 L, |p.k s| ≤ M) (hp : |p.k x| = M) :
    L*M^3 ≤ 6*p.energy L*M + 4*L*Real.sqrt (p.energy L*p.diss L) := by
  let X := L*M^3-6*p.energy L*M
  have hn : 0 ≤ M := hp ▸ abs_nonneg _
  have en := p.energy_nn hl.le
  have dn := p.diss_nn hl.le
  suffices X ≤ 4*L*Real.sqrt (p.energy L*p.diss L) by
    unfold X at this
    linarith only [this]
  rcases le_or_gt X 0 with t | t
  · exact t.trans (by positivity)
  have mp : 0 < M := by
    exact lt_of_le_of_ne hn (by intro e; dsimp [X] at t; rw [← e] at t; simp at t)
  have quad (c : ℝ) :
      0 ≤ (4*L*p.energy L*M^2)*(c*c) + (-(M*X))*c + L*p.diss L := by
    rcases lt_or_ge 0 c with pc | nc
    · unfold X
      linarith only [p.peak_quadratic hl hx hk hd hm hp pc]
    · exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg c))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) nc))
        (by positivity)
  have h := discrim_le_zero quad
  unfold discrim at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos mp)
  linarith only [h]

end Jet

end

end MigrationGeometry.Stress
