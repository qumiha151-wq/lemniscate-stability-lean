import Migration.Carrier.LengthFrame.InitialCriteria

/-! # Initial radial estimates from two bounded primitives on a cosine oval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}

/-- A bounded primitive for the normalized curvature envelope near the
turns, and for the horizontal component of the observation kernel. -/
def width (d x : ℝ) := Real.sqrt (x^2+d^2)
def profile (d x : ℝ) := x/width d x
def kernel (d x : ℝ) := d^2/(width d x)^3

theorem width_pos (p : 0<d) (x : ℝ) : 0<width d x := by unfold width; positivity
theorem width_sq (d x : ℝ) : width d x ^ 2 = x^2+d^2 := Real.sq_sqrt (by positivity)
theorem abs_le_width (d x : ℝ) : |x|≤width d x := by
  apply le_of_sq_le_sq _ (show 0≤width d x from Real.sqrt_nonneg _)
  rw [sq_abs,width_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)
theorem scale_le (d x : ℝ) : d≤width d x := by
  apply le_of_sq_le_sq _ (show 0≤width d x from Real.sqrt_nonneg _)
  rw [width_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem profile_bound (p : 0<d) (x : ℝ) : |profile d x|≤1 := by
  rw [profile,abs_div,abs_of_pos (width_pos p x),div_le_iff₀ (width_pos p x),one_mul]
  exact abs_le_width d x

theorem kernel_nn (p : 0<d) (x : ℝ) : 0≤kernel d x :=
  div_nonneg (sq_nonneg d) (pow_pos (width_pos p x) 3).le

theorem kernel_cont (p : 0<d) : Continuous (kernel d) := by
  unfold kernel width
  fun_prop (disch:=intros; positivity)

theorem profile_d (p : 0<d) (x : ℝ) : HasDerivAt (profile d) (kernel d x) x := by
  have f : HasDerivAt (width d) (2*x/(2*width d x)) x := by
    apply ((((hasDerivAt_id' x).pow 2).add_const (d^2)).sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv
    norm_num [width]
  have i := width_pos p x
  apply ((hasDerivAt_id' x).div f i.ne').congr_deriv
  unfold kernel
  field_simp
  linarith only [width_sq d x]

end

/-! ## A period derivative bound uniform in the tip scale -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}

theorem transverse (p : 0<d) (x : ℝ) : x^2*kernel d x ≤ |x| := by
  rw [kernel,←mul_div_assoc,div_le_iff₀ (pow_pos (width_pos p x) _)]
  have w := width_pos p x
  calc
    _ = |x| * |x| *d^2 := by rw [←pow_two,sq_abs]
    _ ≤ |x| *width d x *width d x^2 := by
      gcongr
      · exact abs_le_width _ _
      exact scale_le _ _
    _ = _ := by ring

def bridge (d q : ℝ) := cos q * profile d (sin q)
def bridgeSlope (d q : ℝ) := -sin q * profile d (sin q)+cos q^2 * kernel d (sin q)

theorem bridge_d (p : 0<d) (q : ℝ) :
    HasDerivAt (bridge d) (bridgeSlope d q) q := by
  apply ((Real.hasDerivAt_cos q).mul ((profile_d p _).comp q (Real.hasDerivAt_sin q))).congr_deriv
  simp only [Function.comp_apply,bridgeSlope]
  ring

theorem cap_majorant (p : 0<d) (q : ℝ) :
    kernel d (sin q) ≤ 2+bridgeSlope d q := by
  have i := Real.abs_sin_le_one q
  have j : sin q * profile d (sin q) ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_one₀ i (abs_nonneg _) (profile_bound p _))
  unfold bridgeSlope
  linear_combination (transverse p (sin q))+i+j - kernel d (sin q)*(Real.sin_sq_add_cos_sq q)

theorem cap_mass (p : 0<d) :
    (∫ q in (0:ℝ)..2*π, kernel d (sin q)) ≤ 4*π := by
  have c : Continuous (profile d) :=
    continuous_iff_continuousAt.mpr fun x => (profile_d p x).continuousAt
  have k := (kernel_cont p).comp Real.continuous_sin
  have j : Continuous (bridgeSlope d) :=
    (Real.continuous_sin.neg.mul (c.comp Real.continuous_sin)).add
      ((Real.continuous_cos.pow 2).mul k)
  have h := intervalIntegral.integral_mono_on (μ:=volume) ArcGauge.cycle_pos.le
    (k.intervalIntegrable _ _) ((j.const_add 2).intervalIntegrable _ _) (fun q _ => cap_majorant p q)
  erw [intervalIntegral.integral_add intervalIntegrable_const (j.intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => bridge_d p x)
      (j.intervalIntegrable ..),intervalIntegral.integral_const] at h
  simp only [bridge,Real.cos_two_pi,Real.sin_two_pi,Real.cos_zero,Real.sin_zero,
    sub_self,add_zero,sub_zero,smul_eq_mul,Function.comp_apply] at h
  linarith only [h]

end

/-! ## The horizontal integral costs at most four windows -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}

def horizontal (N a x q : ℝ) := kernel 1 (a*(N*cos q-x))*N*|sin q|
def path (N a x q : ℝ) := profile 1 (a*(N*cos q-x))

theorem horizontal_cont (N a x : ℝ) : Continuous (horizontal N a x) :=
  (((kernel_cont zero_lt_one).comp (((Real.continuous_cos.const_mul N).sub
    continuous_const).const_mul a)).mul continuous_const).mul Real.continuous_sin.abs

theorem horizontal_nn (n : 0≤N) (a x q : ℝ) : 0≤horizontal N a x q :=
  mul_nonneg (mul_nonneg (kernel_nn zero_lt_one _) n) (abs_nonneg _)

theorem path_d (N a x q : ℝ) :
    HasDerivAt (path N a x)
      (-(a*(kernel 1 (a*(N*cos q-x))*N*sin q))) q := by
  apply ((profile_d zero_lt_one _).comp q
    ((((Real.hasDerivAt_cos q).const_mul N).sub_const x).const_mul a)).congr_deriv
  ring

theorem horizontal_mass (N a x : ℝ) :
    a*(∫ q in (0:ℝ)..2*π, horizontal N a x q) ≤ 4 := by
  let f := path N a x
  let g (q) := a*horizontal N a x q
  have c : Continuous g := (horizontal_cont N a x).const_mul a
  have l : (∫ q in (0:ℝ)..π, g q) = -f π - -f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun q => -f q) (fun q u => ?_)
      (c.intervalIntegrable ..)
    rw [uIcc_of_le Real.pi_pos.le] at u
    apply (path_d N a x q).neg.congr_deriv
    rw [neg_neg]
    unfold g horizontal
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi u.1 u.2)]
  have r : (∫ q in π..2*π, g q) = f (2*π)-f π := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun q u => ?_)
      (c.intervalIntegrable ..)
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π≤2*π)] at u
    have k := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤q-π by linarith [u.1]) (by linarith [u.2])
    rw [Real.sin_sub_pi] at k
    apply (path_d N a x q).congr_deriv
    unfold g horizontal
    rw [abs_of_nonpos (by linarith only [k] : sin q≤0)]
    ring
  have z (q : ℝ) : |f q|≤1 := profile_bound zero_lt_one _
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 π)
      (c.intervalIntegrable π (2*π)),l,r]
  linarith only [(abs_le.mp (z 0)).2,(abs_le.mp (z π)).1,(abs_le.mp (z (2*π))).2]

end

/-! ## Angular densities for bending and length -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}

def bending (γ : ℝ → ℂ) (x : ℝ) := Flow.curvature γ x^2*Flow.speed γ x
def weighted (γ : ℝ → ℂ) (a : ℝ) (p : ℂ) (x : ℝ) :=
  window γ a p x^3 * Flow.curvature γ x^2 * Flow.speed γ x
def lengthRow (γ : ℝ → ℂ) (a : ℝ) (p : ℂ) (x : ℝ) :=
  max (window γ a p x-1/2) 0 ^ 2 * Flow.speed γ x

structure Shape (γ : ℝ → ℂ) (N : ℝ) : Prop where
  pos : 0<N
  real : ∀ x, (γ x).re=N*cos x
  smooth : ContDiff ℝ ∞ γ
  regular : ∀ x, deriv γ x≠0

namespace Shape
variable (h : Shape γ N)
include h

theorem speed_pos (x : ℝ) : 0<Flow.speed γ x := norm_pos_iff.mpr (h.regular x)
theorem speed : ContDiff ℝ ∞ (Flow.speed γ) :=
  (contDiff_infty_iff_deriv.mp h.smooth).2.norm ℝ h.regular

theorem tangent : ContDiff ℝ ∞ (Flow.tangent γ) :=
  (h.speed.inv (fun x => (h.speed_pos x).ne')).smul (contDiff_infty_iff_deriv.mp h.smooth).2

theorem curvature : Continuous (Flow.curvature γ) := by
  have b := (contDiff_infty_iff_deriv.mp h.tangent).2.continuous
  have e := h.tangent.continuous
  exact (Complex.continuous_im.comp (e.star.mul b)).div h.speed.continuous
    (fun x => (h.speed_pos x).ne')

theorem window_cont (a : ℝ) (p : ℂ) : Continuous (window γ a p) :=
  (Stress.radial_cont a).comp (h.smooth.continuous.sub continuous_const)

theorem weighted_cont (a : ℝ) (p : ℂ) : Continuous (weighted γ a p) :=
  (((h.window_cont a p).pow 3).mul (h.curvature.pow 2)).mul h.speed.continuous

theorem length_cont (a : ℝ) (p : ℂ) : Continuous (lengthRow γ a p) :=
  ((((h.window_cont a p).sub continuous_const).max continuous_const).pow 2).mul h.speed.continuous

end Shape

end

/-! ## Projecting the radial window onto the horizontal axis -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
namespace Shape
variable (h : Shape γ N)
include h

theorem shadow (p : ℂ) (a q : ℝ) :
    window γ a p q^3 ≤ kernel 1 (a*(N*cos q-p.re)) := by
  have e : |N*cos q-p.re|≤‖γ q-p‖ := by
    simpa only [Complex.sub_re,h.real] using Complex.abs_re_le_norm (γ q-p)
  have k : width 1 (a*(N*cos q-p.re)) ≤ Real.sqrt (1+a^2*‖γ q-p‖^2) := by
    unfold width
    apply Real.sqrt_le_sqrt
    have f := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at f
    rw [mul_pow,one_pow,add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left f (sq_nonneg a))
  rw [window,Stress.radial,inv_pow,←one_div,kernel,one_pow]
  exact one_div_le_one_div_of_le (pow_pos (width_pos zero_lt_one _) 3)
    (pow_le_pow_left₀ (width_pos zero_lt_one _).le k 3)

theorem shadow_area (e : Flow.speed γ q ≤ 2*N*|sin q|) (p : ℂ) (a : ℝ) :
    window γ a p q^3 * Flow.speed γ q ≤ 2*horizontal N a p.re q := by
  unfold horizontal
  exact (mul_le_mul (h.shadow p a q) e (h.speed_pos q).le
    (kernel_nn zero_lt_one _)).trans_eq (by ring)

theorem band_area (e : Flow.speed γ q ≤ 2*N*|sin q|) (p : ℂ) (a : ℝ) :
    lengthRow γ a p q ≤ 2*horizontal N a p.re q := by
  let u := window γ a p q
  have j : u≤1 := Stress.radial_le _ _
  have i : 0<u := Stress.radial_pos _ _
  suffices (max (u-1/2) 0)^2≤u^3 from
    (mul_le_mul_of_nonneg_right this (h.speed_pos q).le).trans (h.shadow_area e p a)
  have v : max (u-1/2) 0≤u^2 := max_le (by nlinarith [sq_nonneg (u-1/2)]) (sq_nonneg _)
  apply (pow_le_pow_left₀ (le_max_right _ _) v 2).trans
  rw [←pow_mul]
  exact pow_le_pow_of_le_one i.le j (by decide)

end Shape

end

/-! ## Separate estimates at shallow points and high turns -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}

def Middle (γ : ℝ → ℂ) (N δ q : ℝ) :=
  Flow.speed γ q ≤ 2*N*|sin q| ∧ Flow.curvature γ q^2 ≤ δ^23

def Cap (γ : ℝ → ℂ) (δ d q : ℝ) :=
  2≤δ^4*(γ q).im ∧
    16*bending γ q ≤ δ^18*(δ^4*(γ q).im)^3*kernel d (sin q)

/-- The two estimates may overlap and may be checked point by point. -/
structure Bounds (γ : ℝ → ℂ) (N δ d : ℝ) : Prop extends Shape γ N where
  scale : 0<d
  tiny : Tiny δ
  regions : ∀ q, Middle γ N δ q ∨ Cap γ δ d q

namespace Cap
variable (h : Cap γ δ d q)
include h

theorem distant (k : p.im≤0) : 2≤δ^4*‖γ q-p‖ :=
  h.1.trans (mul_le_mul_of_nonneg_left
    ((show (γ q).im≤(γ q-p).im by rw [Complex.sub_im]; linarith).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (γ q-p))))
    (by positivity))

theorem band_zero (k : p.im≤0) : lengthRow γ (δ^4) p q=0 := by
  have u : window γ (δ^4) p q ≤ 1/2 := by
    unfold window
    linarith only [Stress.radial_distance (δ^4) (γ q-p),
      mul_le_mul_of_nonneg_right (h.distant k) (Stress.radial_pos (δ^4) (γ q-p)).le]
  rw [lengthRow,max_eq_right (by linarith : window γ (δ^4) p q-1/2≤0)]
  norm_num

theorem low (k : p.im≤0) (j : 0<d) :
    weighted γ (δ^4) p q ≤ δ^18/16*kernel d (sin q) := by
  have u : 0≤window γ (δ^4) p q := (Stress.radial_pos _ _).le
  have r : δ^4*(γ q).im*window γ (δ^4) p q ≤ 1 := by
    apply le_trans _ (Stress.radial_distance (δ^4) (γ q-p))
    have f : (γ q).im ≤ ‖γ q-p‖ :=
      (show (γ q).im≤(γ q-p).im by rw [Complex.sub_im]; linarith).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (γ q-p)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by positivity)) u
  have t := kernel_nn j (sin q)
  have v := pow_le_one₀ (mul_nonneg ((by norm_num : (0:ℝ)≤2).trans h.1) u) r (n:=3)
  have e := h.2
  unfold bending at e
  unfold weighted
  linear_combination (window γ (δ^4) p q)^3/16*e+(δ^18/16*kernel d (sin q))*v

end Cap

end

/-! ## Integrating the projected and turn contributions together -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
namespace Bounds
variable (h : Bounds γ N δ d)
include h

theorem length_row (k : p.im≤0) (q : ℝ) :
    lengthRow γ (δ^4) p q ≤ 2*horizontal N (δ^4) p.re q := by
  rcases h.regions q with u|u
  · exact h.toShape.band_area u.1 _ _
  rw [u.band_zero k]
  exact mul_nonneg (by norm_num) (horizontal_nn h.pos.le _ _ _)

theorem bending_row (k : p.im≤0) (q : ℝ) :
    weighted γ (δ^4) p q ≤ 2*δ^23*horizontal N (δ^4) p.re q +
      δ^18/16*kernel d (sin q) := by
  have z := h.tiny.pos
  rcases h.regions q with u|u
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (kernel_nn h.scale _))
    have i : 0<window γ (δ^4) p q := Stress.radial_pos _ _
    have v := h.toShape.speed_pos q
    unfold weighted
    linear_combination (window γ (δ^4) p q ^ 3 * Flow.speed γ q)*u.2 +
      δ^23 * h.toShape.shadow_area u.1 p (δ^4)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (horizontal_nn h.pos.le _ _ _)) (u.low k h.scale)

theorem length (k : p.im≤0) : δ^5*localLength γ (δ^4) p ≤ 1 := by
  have c := horizontal_cont N (δ^4) p.re
  have j := intervalIntegral.integral_mono_on (μ:=volume) ArcGauge.cycle_pos.le
    ((h.toShape.length_cont _ p).intervalIntegrable _ _) ((c.const_mul 2).intervalIntegrable _ _)
    (fun q _ => h.length_row k q)
  rw [intervalIntegral.integral_const_mul] at j
  have a := horizontal_mass N (δ^4) p.re
  have i := h.tiny.pos
  change δ^5*(∫ q in (0:ℝ)..2*π, lengthRow γ (δ^4) p q) ≤ 1
  linarith only [mul_le_mul_of_nonneg_left j (pow_pos i 5).le,
    mul_le_mul_of_nonneg_left a i.le,h.tiny.small,i]

end Bounds

end

/-! ## Bounds for both weighted integrals below the separating line -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w H r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
namespace Bounds
variable (h : Bounds γ N δ d)
include h

theorem energy (k : p.im≤0) : localBending γ (δ^4) p ≤ δ^18 := by
  have i := (horizontal_cont N (δ^4) p.re).const_mul (2*δ^23)
  have u : Continuous (fun q => δ^18/16*kernel d (sin q)) :=
    ((kernel_cont h.scale).comp Real.continuous_sin).const_mul _
  have j := intervalIntegral.integral_mono_on (μ:=volume) ArcGauge.cycle_pos.le
    ((h.toShape.weighted_cont _ p).intervalIntegrable _ _) ((i.add u).intervalIntegrable _ _)
    (fun q _ => h.bending_row k q)
  erw [intervalIntegral.integral_add (i.intervalIntegrable ..) (u.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at j
  have y := cap_mass h.scale
  have o := horizontal_mass N (δ^4) p.re
  have d₀ := h.tiny.pos
  have e : 8*δ≤1 := by linarith only [h.tiny.small,d₀]
  have t : (∫ q in (0:ℝ)..2*π, kernel d (sin q)) ≤ 16 := by
    linarith only [y,Real.pi_lt_four]
  change (∫ q in (0:ℝ)..2*π, weighted γ (δ^4) p q)/2 ≤ δ^18
  linear_combination j/2 + δ^19 * o + (δ^18/32)*t + (δ^18/2)*e

theorem ready (i : 0<s) (u : 2560000*δ*s≤1)
    (r : ∀ p : ℂ, p.im≤0 → Contact γ δ p →
      ∃ V, Trial V ∧ Shallow V (δ^3) ∧ δ^37<V s p.re ∧
        ∀ x, δ^4*‖γ x-p‖≤2 → localError γ V x≤δ^82) :
    Ready γ s δ :=
  ⟨i,h.tiny,u,fun _ => h.energy,fun _ k _ => h.length k,r⟩

end Bounds

end

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.profile_d
#print axioms MigrationGeometry.Carrier.WeightedOval.cap_majorant
#print axioms MigrationGeometry.Carrier.WeightedOval.cap_mass
#print axioms MigrationGeometry.Carrier.WeightedOval.horizontal_mass
#print axioms MigrationGeometry.Carrier.WeightedOval.Shape.weighted_cont
#print axioms MigrationGeometry.Carrier.WeightedOval.Shape.band_area
#print axioms MigrationGeometry.Carrier.WeightedOval.Cap.band_zero
#print axioms MigrationGeometry.Carrier.WeightedOval.Cap.low
#print axioms MigrationGeometry.Carrier.WeightedOval.Bounds.length
#print axioms MigrationGeometry.Carrier.WeightedOval.Bounds.energy
#print axioms MigrationGeometry.Carrier.WeightedOval.Bounds.ready
