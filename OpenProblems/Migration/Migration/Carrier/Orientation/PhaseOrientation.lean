import Migration.Carrier.InitialEnergy.PrescribedEnergy

/-! # The natural positive orientation of the phase and its stability under oscillatory matching -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orientation

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}

/-- At a leftmost point, a downward tangent fixes the sign. The secants
stay in a single chart and their endpoint arguments differ by positive π. -/
theorem positive (p : Gap.Embedded X) (s : ∀ y, (X x).re ≤ (X y).re)
    (m : (deriv X x).im < 0) : Turns X 1 := by
  obtain ⟨A,k⟩ := secant_lift p
  let _ : PreconnectedSpace cell := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f := fun h : cell => A (x,h.val)
  let g := fun h : cell => (secant X x h.val).arg
  have c : Continuous f := k.cont.comp (continuous_const.prodMk continuous_subtype_val)
  have w : Continuous (fun t : cell => secant X x t.val) :=
    (secant_cont p).comp ((continuous_const (y:=x)).prodMk continuous_subtype_val)
  have d : Continuous g := continuous_iff_continuousAt.mpr fun h =>
    (Complex.continuousAt_arg (single_chart p s h.property)).comp
      (f:=fun t : cell => secant X x t.val) w.continuousAt
  have e (h : cell) : (f h : Angle) - (g h : Angle) = 0 :=
    sub_eq_zero.mpr (k.angle x h.val h.property)
  have z := lift_difference c d e ⟨2*π,right_mem_Icc.mpr period_pos.le⟩
    ⟨0,left_mem_Icc.mpr period_pos.le⟩
  dsimp only [f,g] at z
  rw [secant_end p,secant_zero,Complex.arg_neg_eq_arg_add_pi_of_im_neg m] at z
  refine ⟨p.regular,fun y => A (y,0),k.cont.comp (continuous_id.prodMk continuous_const),
    fun y => ?_,fun y => ?_⟩
  · rw [← secant_zero]
    exact k.angle _ _ (left_mem_Icc.mpr period_pos.le)
  · rw [Int.cast_one,one_mul]
    linarith [k.double p y x]

end

/-! ## The linear sheet separation fixes the direction at the left tip -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open SlowHeat EvenHeat.Background
variable {H : ℝ → ℝ}

/-- The given lower bound on the vertical gap yields the signed derivative
at the left tip, without an interpolation through time-dependent curves. -/
theorem tip (p : Embedded H d) (m : DifferentiableAt ℝ H π) :
    2*deriv H π ≤ -d := by
  let f := fun q : ℝ => H q - H (2*π-q) - d*sin q
  have r : HasDerivAt f (deriv H π - deriv H π * (-1) - d*cos π) π :=
    (m.hasDerivAt.sub (m.hasDerivAt.comp_of_eq π ((hasDerivAt_id' π).const_sub (2*π))
      (by ring))).sub ((Real.hasDerivAt_sin π).const_mul d)
  have y : f π = 0 := by simp [f,show 2*π-π=π by ring]
  have h : deriv H π - deriv H π * (-1) - d*cos π ≤ 0 := by
    apply le_of_tendsto r.tendsto_slope_zero_left
    have z : ∀ᶠ a : ℝ in 𝓝[<] 0, -π < a :=
      (lt_mem_nhds (neg_lt_zero.mpr pi_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [z,self_mem_nhdsWithin] with t u b
    have i : t<0 := b
    have a := p.separation (π+t) ⟨by linarith,by linarith⟩
    have w : H (2*π-(π+t)) = H (-(π+t)) := by
      rw [sub_eq_neg_add]
      exact (oval_eq (p.period _)).2
    rw [smul_eq_mul,y,sub_zero]
    apply mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr i.le)
    unfold f
    rw [w]
    exact sub_nonneg.mpr a
  rw [cos_pi] at h
  linarith

end

/-! ## The material parametrization preserves the positive phase orientation -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open SlowHeat EvenHeat.Background
variable {H : ℝ → ℝ}
open MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields}

theorem slope (h : Interior Φ) (b : t<0) : Φ.z t π < 0 := by
  obtain ⟨_,p⟩ := (h.valid.2 _ b.le).2.2.2
  have v := h.laws.slope _ b.le π
  have e := tip p v.differentiableAt
  rw [v.deriv] at e
  linarith [p.margin]

/-- All past slices of every admissible material solution have turning
number +1 with their supplied parametrization. -/
theorem material (h : Interior Φ) (r : τ<0) (b : t<0) :
    Turns (flow Φ τ (MaterialPhase.clock Φ τ t)) 1 := by
  have p := h.regular r
  have u : MaterialPhase.clock Φ τ t ∈ times Φ τ := ⟨t,b,rfl⟩
  have v := (Gap.embedded_iff (h.cyclic r _) ((Modulation.smooth_slice
    (p.smooth _ u)).of_le (by decide))).mpr ⟨p.regular _ u,h.simple r b⟩
  apply positive (x:=label Φ t π) v
  · intro y
    rw [h.flow_clock r b]
    simp only [profile,Material.curve,pos,oval,h.angle_label b,Complex.mul_re,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,zero_mul,
      mul_zero,sub_zero,add_zero,cos_pi]
    exact mul_le_mul_of_nonneg_left (neg_one_le_cos _) (size_pos _ _ _).le
  · rw [h.flow_clock r b,profile,(Material.spatial h.toSound b.le (h.angle_a b) _).deriv,
      h.angle_label b,Material.T,tangent,← Complex.ofReal_mul,← Complex.ofReal_div]
    simp only [Complex.mul_im,Complex.add_im,Complex.neg_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_im,neg_zero,zero_mul,zero_add,add_zero,mul_one]
    exact mul_neg_of_pos_of_neg (div_pos (size_pos _ _ _) (mul_pos h.factor_pos
      (h.m_pos b.le π))) (slope h b)

end

/-! ## A directional neighborhood of the wave that cannot change the winding -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open Repeat
variable {Y : ℝ → ℂ} {Z : ℕ → ℝ → ℂ} {m : ℤ} {n : ℕ} {s : ℝ}

theorem slit {z : ℂ} (h : ‖T s-z‖ < 1) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! u
  have w : (T s).re ≥ 0 := by simpa [T] using tx_nonneg s
  have a := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ)≠0)
  have r := T_norm s
  have b := congrArg (fun y : ℝ => y^2) r
  rw [Complex.sq_norm,Complex.normSq_apply] at b
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,u.2,sub_zero] at a
  nlinarith [mul_nonpos_of_nonneg_of_nonpos w u.1,sq_nonneg z.re]

theorem ratio {z w : ℂ} (p : z ≠ 0) (a : ‖z*T s-w‖ < ‖z‖) :
    w/z ∈ Complex.slitPlane := by
  apply slit (s:=s)
  rw [←mul_div_cancel_left₀ (T s) p,←sub_div,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr p)).mpr a

/-- The relative tangent may wind through a half circle. It suffices to
avoid the negative real ray, even when the wave has a vertical tangent. -/
theorem transfer (p : Function.Periodic X (2*π)) (d : Continuous (deriv X))
    (e : Function.Periodic Y (2*π)) (f : Continuous (deriv Y)) (k : Turns X m)
    (a : ∀ x∈cell, (drift:ℂ)*deriv Y x / deriv X x ∈ Complex.slitPlane) :
    Turns Y m := by
  let Q := fun x => (drift:ℂ)*deriv Y x / deriv X x
  have w : Function.Periodic Q (2*π) := fun x => by
    simp only [Q,derivative_periodic e x,derivative_periodic p x]
  have v (x : ℝ) : Q x ∈ Complex.slitPlane := by
    obtain ⟨y,i,j⟩ := w.exists_mem_Ico period_pos x 0
    rw [zero_add] at i
    rw [j]
    exact a y (Ico_subset_Icc_self i)
  obtain ⟨r,g,b,c,u⟩ := k
  have t : Continuous Q := (continuous_const.mul f).div d r
  have o : Continuous (fun x => (Q x).arg) := continuous_iff_continuousAt.mpr
    fun x => (Complex.continuousAt_arg (v x)).comp t.continuousAt
  have h (x : ℝ) : deriv Y x≠0 := by
    intro i
    apply Complex.slitPlane_ne_zero (v x)
    simp [Q,i]
  refine ⟨h,fun x => g x+(Q x).arg,b.add o,fun x => ?_,fun x => ?_⟩
  · have l := mul_ne_zero (Complex.ofReal_ne_zero.mpr drift_pos.ne') (h x)
    dsimp only [Q]
    rw [Angle.coe_add,c,Complex.arg_div_coe_angle l (r x),Complex.arg_real_mul _ drift_pos]
    abel
  dsimp only
  rw [w,u]
  ring

end

/-! ## The exact initial oscillatory curves inherit the macroscopic signed turning number -/

section
open Degree
variable {X : ℝ → ℂ} {x y h d u t τ : ℝ}
open Repeat
variable {Y : ℝ → ℂ} {Z : ℕ → ℝ → ℂ} {m : ℤ} {n : ℕ} {s : ℝ}

theorem inherit_turns (k : Match (deriv X) Z) (p : Function.Periodic X (2*π))
    (r : Turns X m) :
    ∀ᶠ n in atTop, Function.Periodic (normalize n (Z n)) (2*π) →
      Turns (normalize n (Z n)) m := by
  obtain ⟨y,_,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_isMinOn
    (nonempty_Icc.mpr period_pos.le) k.cont.norm.continuousOn
  filter_upwards [eventually_gt_atTop (0:ℕ),k.smooth,
    k.near _ (norm_pos_iff.mpr (k.reg y))] with n a d u h
  apply transfer p k.cont h ((Gap.normalize_smooth n
    (d.of_le (by decide))).continuous_deriv le_rfl) r
  intro x i
  have v := u x i
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm] at v
  have j : ‖deriv X x*T ((n:ℝ)*x)-deriv (Z n) ((n:ℝ)*x)‖ < ‖deriv X x‖ :=
    v.1.trans_le (b i)
  rw [normalize_d a (d.differentiable (by decide)),← mul_assoc,
    ← Complex.ofReal_mul,mul_inv_cancel₀ drift_pos.ne',Complex.ofReal_one,one_mul]
  exact ratio (k.reg x) j

end

end Orientation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orientation.positive
#print axioms MigrationGeometry.Carrier.Orientation.tip
#print axioms MigrationGeometry.Carrier.Orientation.slope
#print axioms MigrationGeometry.Carrier.Orientation.material
#print axioms MigrationGeometry.Carrier.Orientation.slit
#print axioms MigrationGeometry.Carrier.Orientation.ratio
#print axioms MigrationGeometry.Carrier.Orientation.transfer
#print axioms MigrationGeometry.Carrier.Orientation.inherit_turns
