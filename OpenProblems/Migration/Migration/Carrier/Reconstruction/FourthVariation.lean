import Migration.Carrier.Reconstruction.InteriorResponse

/-! # The normal equation and first variation with finite space and time regularity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Modulation
namespace Fourth
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem lower {f : ℝ → ℂ} {m : ℕ∞ω} (h : ContDiff ℝ (m+1) f) :
    ContDiff ℝ m (deriv f) := h.deriv'

theorem take3 {f : ℝ → ℂ} (h : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (deriv f) := lower h

theorem take2 {f : ℝ → ℂ} (h : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := lower h

theorem log_first (d : ContDiff ℝ 3 U) (p : U x ≠ 0) :
    HasDerivAt (logSlope U) (first (U x) (deriv U x) (deriv (deriv U) x)) x := by
  apply (((take3 d).differentiable (by simp) x).hasDerivAt.div
    (d.differentiable (by simp) x).hasDerivAt p).congr_deriv
  unfold first
  field_simp

theorem log_second (d : ContDiff ℝ 3 U) (p : U x ≠ 0) :
    HasDerivAt (deriv (logSlope U)) (second (U x) (deriv U x) (deriv (deriv U) x)
      (deriv (deriv (deriv U)) x)) x := by
  have a := ((take2 (take3 d)).differentiable (by simp) x).hasDerivAt.div
    (d.differentiable (by simp) x).hasDerivAt p
  have b := a.sub ((log_first d p).pow 2)
  apply (b.congr_of_eventuallyEq (f₁:=deriv (logSlope U)) ?_).congr_deriv
  · simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,first,second,logSlope]
    field_simp
    ring
  filter_upwards [d.continuous.continuousAt.eventually_ne p] with y e
  exact (log_first d e).deriv

theorem grad_deriv {a : ℂ} (d : ContDiff ℝ 3 (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (u : HasDerivAt (logSlope (deriv γ)) a x) :
    HasDerivAt (Flow.curvature γ) (bend (logSlope (deriv γ) x) a / Flow.speed γ x) x := by
  have h := speed_rate (d.differentiable (by simp) x) p₀
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  have m := (im_deriv u).div h l
  apply (m.congr_of_eventuallyEq (f₁:=Flow.curvature γ) ?_).congr_deriv
  · unfold bend
    field_simp
  filter_upwards [d.continuous.continuousAt.eventually_ne p₀] with y e
  exact curvature (d.differentiable (by simp) y) e

theorem grad (d : ContDiff ℝ 3 (deriv γ)) (p₀ : deriv γ x ≠ 0) :
    Flow.curvatureGradient γ x =
      bend (logSlope (deriv γ) x) (deriv (logSlope (deriv γ)) x) / Flow.speed γ x ^ 2 := by
  have q := log_first d p₀
  rw [Flow.curvatureGradient,Flow.arcDerivative,(grad_deriv d p₀ q).deriv,q.deriv,smul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

theorem grad_rate {a b : ℂ} (d : ContDiff ℝ 3 (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (u : HasDerivAt (logSlope (deriv γ)) a x) (v : HasDerivAt (deriv (logSlope (deriv γ))) b x) :
    let q := logSlope (deriv γ) x
    HasDerivAt (Flow.curvatureGradient γ)
      ((bendX q a b - 2*q.re*bend q a) / Flow.speed γ x ^ 2) x := by
  have h := speed_rate (d.differentiable (by simp) x) p₀
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  have m := (bend_rate u v).div (h.pow 2) (pow_ne_zero 2 l)
  apply (m.congr_of_eventuallyEq (f₁:=Flow.curvatureGradient γ) ?_).congr_deriv
  · simp only [u.deriv,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    field_simp
  filter_upwards [d.continuous.continuousAt.eventually_ne p₀] with y e
  exact grad d e

theorem force_cubic {q a b : ℂ} (d : ContDiff ℝ 3 (deriv γ)) (p₀ : deriv γ x ≠ 0)
    (w : logSlope (deriv γ) x = q) (u : HasDerivAt (logSlope (deriv γ)) a x)
    (v : HasDerivAt (deriv (logSlope (deriv γ))) b x) :
    Flow.speed γ x ^ 3 * Flow.force γ x = cubic q a b := by
  have l : Flow.speed γ x ≠ 0 := norm_ne_zero_iff.mpr p₀
  rw [Flow.force,Flow.curvatureSecond,Flow.arcDerivative,(grad_rate d p₀ u v).deriv,
    curvature (d.differentiable (by simp) _) p₀,smul_eq_mul,w]
  unfold cubic bendX bend
  field_simp
  ring

end Fourth

end

/-! ## A pointwise geometric identity even for a curve with just four derivatives -/

section

open Modulation
namespace Fourth
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem product_slope (d : ContDiff ℝ 3 Z) (v : Z x ≠ 0) :
    logSlope (Z*T) =ᶠ[𝓝 x] (fun y => logSlope Z y + axis (k y)) := by
  filter_upwards [d.continuous.continuousAt.eventually_ne v] with y n
  dsimp only [logSlope,axis]
  rw [((d.differentiable (by simp) y).hasDerivAt.mul (T_d y)).deriv,Pi.mul_apply,N]
  field_simp [T_ne]

theorem product_first {a : ℂ} (d : ContDiff ℝ 3 Z) (v : Z x ≠ 0)
    (h : HasDerivAt (logSlope Z) a x) :
    HasDerivAt (logSlope (Z*T)) (a + axis (p x)) x :=
  (h.add (axis_rate (k_d x))).congr_of_eventuallyEq (product_slope d v)

theorem product_second {b : ℂ} (d : ContDiff ℝ 3 Z) (v : Z x ≠ 0)
    (h : HasDerivAt (deriv (logSlope Z)) b x) :
    HasDerivAt (deriv (logSlope (Z*T))) (b + axis (-(k x)^3/2)) x := by
  apply (h.add (axis_rate (p_d x))).congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.eventually_ne v] with y n
  rw [Pi.add_apply,(product_first d n (log_first d n)).deriv,(log_first d n).deriv]

theorem force_product {a b : ℂ} (h : deriv γ = Z*T) (d : ContDiff ℝ 3 Z) (v : Z x ≠ 0)
    (u : HasDerivAt (logSlope Z) a x) (w : HasDerivAt (deriv (logSlope Z)) b x) :
    ‖Z x‖^3 * Flow.force γ x =
      -3*stress * transverse x (conj (logSlope Z x)) + rest x (logSlope Z x) a b := by
  rw [← speed_product h,← separate]
  apply force_cubic
  · rw [h]; exact d.mul (T_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (3:ℕ∞)))))
  · rw [h,Pi.mul_apply]; exact mul_ne_zero v (T_ne _)
  · rw [h]; exact (product_slope d v).eq_of_nhds
  · rw [h]; exact product_first d v u
  rw [h]; exact product_second d v w

theorem split {a b : ℂ} (h : deriv γ = Z*T) (d : ContDiff ℝ 3 Z) (v : Z x ≠ 0)
    (u : HasDerivAt (logSlope Z) a x) (w : HasDerivAt (deriv (logSlope Z)) b x) (V : ℂ) :
    ‖Z x‖^3 * defect γ x V =
      transverse x (weight (Z x) * V - ((3*stress:ℝ):ℂ)*conj (logSlope Z x)) +
        rest x (logSlope Z x) a b := by
  rw [defect,mul_add,projected h v,force_product h d v u w,transverse_sub,transverse_scale]
  ring


variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

theorem frame_three {X : ℝ → ℂ} (d : ContDiff ℝ 4 X) : ContDiff ℝ 3 (frame X) :=
  (lower d).mul ((Complex.conjCLE.contDiff.comp T_smooth).of_le (WithTop.coe_le_coe.mpr (le_top (a := (3:ℕ∞)))))

theorem weighted_law (d : ContDiff ℝ 4 (X τ)) (u : frame (X τ) x ≠ 0) :
    weighted X τ x = law x (fields X τ x) := by
  rw [weighted,frame_norm]
  have h := frame_three d
  exact split (frame_rep _) h u (log_first h u) (log_second h u) _

theorem equilibrium (d : ContDiff ℝ 4 (X τ)) (u : frame (X τ) x ≠ 0) :
    law x (fields X τ x) = 0 ↔ normalDefect X τ x = 0 := by
  rw [← weighted_law d u]
  exact weighted_zero u

end Fourth

end

/-! ## Affine dependence of the four spatial entries and velocity -/

section

open Modulation
namespace Fourth
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

variable {f g : ℝ → ℂ}

theorem finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ n f :=
  h.of_le (WithTop.coe_le_coe.mpr (le_top (a := (n:ℕ∞))))

theorem vary_deriv {m : ℕ∞ω} (d : ContDiff ℝ (m+1) f) (b : ContDiff ℝ (m+1) g) (s : ℝ) :
    deriv (varyCurve f g s) = varyCurve (deriv f) (deriv g) s :=
  funext fun x => (((d.differentiable (by simp) x).hasDerivAt).add
    ((b.differentiable (by simp) x).hasDerivAt.const_mul (s:ℂ))).deriv

theorem vary_frame (d : ContDiff ℝ 4 f) (b : ContDiff ℝ 4 g) (s : ℝ) :
    frame (varyCurve f g s) = varyCurve (frame f) (frame g) s := by
  funext x
  rw [frame,vary_deriv (m:=3) d b]
  simp only [varyCurve,path,frame,add_mul,mul_assoc]

theorem fields_affine (d : ContDiff ℝ 4 (X τ)) (b : ContDiff ℝ 4 (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ)
    (w : DifferentiableAt ℝ (fun t => H t x) τ) (s : ℝ) :
    fields (perturb X H s) τ x = fields X τ x + s • fields H τ x := by
  have a := frame_three d
  have c := frame_three b
  have j : dt (perturb X H s) τ x = path (dt X τ x) (dt H τ x) s :=
    (v.hasDerivAt.add (w.hasDerivAt.const_mul (s:ℂ))).deriv
  simp only [fields,j]
  unfold perturb
  rw [vary_frame d b,vary_deriv (m:=2) a c,vary_deriv (m:=1) (take3 a) (take3 c),
    vary_deriv (m:=0) (take2 (take3 a)) (take2 (take3 c))]
  simp [varyCurve,path,Prod.smul_mk,Prod.mk_add_mk,Complex.real_smul]

theorem fields_add {X H : ℝ → ℝ → ℂ} (d : ContDiff ℝ 4 (X τ)) (b : ContDiff ℝ 4 (H τ))
    (v : DifferentiableAt ℝ (fun s => X s x) τ)
    (w : DifferentiableAt ℝ (fun s => H s x) τ) :
    fields (X+H) τ x = fields X τ x + fields H τ x := by
  have a : perturb X H 1 = X+H := by
    funext t y
    simp [perturb,varyCurve,path]
  simpa only [a,one_smul] using fields_affine d b v w 1

end Fourth

end

/-! ## First variation along any four-times continuously differentiable spatial displacement -/

section

open Modulation
namespace Fourth
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

theorem weighted_d (d : ContDiff ℝ 4 (X τ)) (b : ContDiff ℝ 4 (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ)
    (w : DifferentiableAt ℝ (fun t => H t x) τ)
    (u : frame (X τ) x ≠ 0) :
    HasDerivAt (fun s => weighted (perturb X H s) τ x) (linear X H τ x) 0 := by
  apply (jac_path x (p := fields X τ x) u (fields H τ x)).congr_of_eventuallyEq
  have l : ∀ᶠ s in 𝓝 (0:ℝ), path (frame (X τ) x) (frame (H τ) x) s ≠ 0 :=
    (path_d _ _ _).continuousAt.eventually_ne (by rwa [path_zero])
  filter_upwards [l] with s hs
  have j : frame (perturb X H s τ) x ≠ 0 := by
    unfold perturb
    rw [vary_frame d b]
    exact hs
  rw [weighted_law (X := perturb X H s) (τ := τ) (show ContDiff ℝ 4 (perturb X H s τ) from d.add (contDiff_const.mul b)) j,fields_affine d b v w]

theorem speed_path (d : ContDiff ℝ 4 (X τ)) (b : ContDiff ℝ 4 (H τ))
    (u : frame (X τ) x ≠ 0) :
    HasDerivAt (fun s => Flow.speed (perturb X H s τ) x)
      ((frame (H τ) x / frame (X τ) x).re * Flow.speed (X τ) x) 0 := by
  have w : (fun s => frame (perturb X H s τ) x) = path (frame (X τ) x) (frame (H τ) x) := by
    funext s
    unfold perturb
    rw [vary_frame d b,varyCurve]
  let z := frame (X τ) x
  let a := frame (H τ) x
  have l : path z a 0 ≠ 0 := by rwa [path_zero]
  have j := norm_rate (q := a/z)
    ((path_d z a 0).congr_deriv (by rw [path_zero,div_mul_cancel₀ _ u])) l
  rw [path_zero] at j
  simp only [frame_norm,congrFun w]
  exact j

theorem unweight_d (d : ContDiff ℝ 4 (X τ)) (b : ContDiff ℝ 4 (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ) (w : DifferentiableAt ℝ (fun t => H t x) τ)
    (u : frame (X τ) x ≠ 0) {r : ℝ} (l : r ≠ 0) :
    HasDerivAt (fun s => normalDefect (perturb X H s) τ x / r)
      ((‖frame (X τ) x‖^3*r)⁻¹ * linear X H τ x -
        3*(normalDefect X τ x/r)*(frame (H τ) x / frame (X τ) x).re) 0 := by
  have a : perturb X H 0 = X := by
    funext t y
    exact path_zero _ _
  have g := (speed_path d b u).pow 3
  have m := weighted_d d b v w u
  have p : Flow.speed (perturb X H 0 τ) x ^3 ≠ 0 := by
    rw [a,frame_norm]
    exact pow_ne_zero 3 (norm_ne_zero_iff.mpr u)
  have y := (m.div g p).div_const r
  apply (y.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Pi.pow_apply,a,weighted,Nat.cast_ofNat,Nat.reduceSubDiff,frame_norm]
    have s := norm_pos_iff.mpr u
    field_simp
  filter_upwards [g.continuousAt.eventually_ne p] with s hs
  change _ = weighted (perturb X H s) τ x / (Flow.speed (perturb X H s τ) x ^3) / r
  change Flow.speed (perturb X H s τ) x ^3 ≠ 0 at hs
  rw [weighted,mul_div_cancel_left₀ _ hs]

variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem normalized_d (g : Follows Y J) (he : e ∈ Icc (-δ) δ) (b : e ≠ 0)
    (ht : slowTime e τ ∈ J) {H : ℝ → ℝ → ℂ} (d : ContDiff ℝ 4 (H τ))
    (w : DifferentiableAt ℝ (fun t => H t x) τ) :
    HasDerivAt (fun s => normalDefect (perturb (track Y e) H s) τ x /
        ‖da Y (slowTime e τ) (e*x)‖)
      (original Y (e,x,slowTime e τ,e*x) (fields H τ x)) 0 := by
  let q := (e,x,slowTime e τ,e*x)
  have hp : q ∈ region J δ := ⟨he,ht⟩
  have z : frame (track Y e τ) x = factor Y q :=
    congrArg Prod.fst (h.base.track_fields g b ht x)
  have v := h.base.track_smooth ht
  have a := unweight_d (X := track Y e) (finite (smooth_slice v) 4) d
    (time_slice (v x)).differentiableAt w (z ▸ h.full r hp)
    (norm_ne_zero_iff.mpr (h.base.regular _ ht (e*x)))
  rw [linear,h.base.track_fields g b ht,z,h.identity r g he b ht x] at a
  rw [h.original_eq r hp]
  exact a

end Fourth

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.force_cubic
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.weighted_law
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.equilibrium
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.fields_affine
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.fields_add
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.unweight_d
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.normalized_d
