import Migration.Carrier.Release.ReleaseBounds

/-! # Exact cancellation of the localized release at zero inverse period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {ζ : ℂ}

def rescale (ζ : ℂ) (p : Fields) : Fields :=
  (ζ*p.1,ζ*p.2.1,ζ*p.2.2.1,ζ*p.2.2.2.1,ζ*speedScale ζ*p.2.2.2.2)

theorem time_cancel (u : ζ ≠ 0) (z v : ℂ) :
    Modulation.weight (ζ*z) * (ζ*speedScale ζ*v) = Modulation.weight z*v := by
  have l : (Complex.normSq ζ:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr u).ne'
  rw [Modulation.weight,Modulation.weight,speedScale,map_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  field_simp
  rw [← Complex.mul_conj]
  ring

theorem law_rescale (u : ζ ≠ 0) (x : ℝ) (q : Fields) :
    Modulation.law x (rescale ζ q) = Modulation.law x q := by
  simp only [Modulation.law,rescale,Modulation.first,second,time_cancel u,mul_div_mul_left _ _ u]

theorem closed_test (u : ζ ≠ 0) (x : ℝ) (q : Fields)
    (c : ‖q.1-1‖ ≤ 1/18) (l : Modulation.law x q = 0) :
    Wiener.Polynomial.test x ζ ‖ζ‖ (rescale ζ q) = 0 := by
  have b : ‖((rescale ζ q).1-ζ)*ζ⁻¹‖ ≤ 1/18 := by
    rw [show ((rescale ζ q).1-ζ)*ζ⁻¹ = q.1-1 by
      simp only [rescale]
      field_simp]
    exact c
  exact (Wiener.Polynomial.zero_iff u (norm_ne_zero_iff.mpr u) b).mpr
    ((law_rescale u x q).trans l)

end

/-! ## Identifying the exact frame of a frozen copy of the moving profile -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {ζ : ℂ}
open Modulation.Vertical
variable {V : ℝ → Jet} {b : ℝ}

theorem constant_fields (x : ℝ)
    (h : HasDerivAt (fun s => (V s).v x) (b * speedScale ζ) t) :
    frozen ζ + fields (moving (fun _ _ => ζ) V) t x =
      rescale ζ (frameData x (entries (V t) x b)) := by
  rw [moving_fields (Z:=fun _ _ => ζ) contDiff_const (differentiableAt_const _) h,
    frameData,normalMap_eq]
  simp [changes,da,dt,main,Vertical.mix,matrix_apply,rescale,frozen,Departure.base,
    components,entries,mul_add]
  ring

def fixedJet (D : Branch) (ζ : ℂ) (r t : ℝ) :=
  profile D.D D.j D.V D.δ D.X (Departure.clock (r^2) (speedScale ζ*t))

def fixedMotion (D : Branch) (ζ : ℂ) (r : ℝ) :=
  moving (fun _ _ => ζ) (fixedJet D ζ r)

theorem fixed_data (r t x : ℝ) :
    let c := speedScale ζ
    let a := Branch.run r (c*t)
    D.data (a,x) = entries (fixedJet D ζ r t) x
      (profileSpeed D.D D.j D.V D.δ D.X (Departure.clock (r^2) (c*t)) x) := by
  simp only [Branch.data,Branch.surface,Branch.velocity,Branch.run_square,fixedJet]

theorem fixed_fields (s : |r| ≤ 1/4) (n : ζ ≠ 0) (l : t ≤ 0) (x : ℝ) :
    frozen ζ + fields (fixedMotion D ζ r) t x =
      rescale ζ (frameData x (D.data (Branch.run r (speedScale ζ*t),x))) := by
  have u : speedScale ζ*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (speedScale_pos n).le l
  have a : |Departure.clock (r^2) (speedScale ζ*t)| < 1 := by
    rw [← Branch.run_square,abs_of_nonneg (sq_nonneg _)]
    exact Strip.square_bound (Branch.run_band s u)
  have d := profile_time D.D D.j D.X x D.V D.δ (Departure.clock_d (r^2)) a
  have g : HasDerivAt (fun s => speedScale ζ*s) (speedScale ζ) t :=
    ((hasDerivAt_id' t).const_mul _).congr_deriv (mul_one _)
  rw [fixed_data D]
  exact constant_fields x (d.comp t g)

end

/-! ## The frozen physical scan really is the rotated motion near every past time -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {ζ : ℂ}
open Modulation.Vertical
variable {V : ℝ → Jet} {b : ℝ}

variable {u v : ℝ}

theorem fields_congr {H G : ℝ → ℝ → ℂ} (h : H =ᶠ[𝓝 t] G) (x : ℝ) :
    fields H t x = fields G t x := by
  have a : (fun y => H y x) =ᶠ[𝓝 t] (fun y => G y x) :=
    h.mono fun _ e => congrFun e _
  simp only [fields,dt,h.eq_of_nhds,a.deriv_eq]

theorem frozen_site (u v r t x : ℝ) : site u v 0 r t x = ((0,r,window t,u),v,x) := by
  simp [site,slowTime]

include d in
theorem freeze_near (s : |r| ≤ 1/4) (p : u ∈ J) (l : t ≤ 0) (v : ℝ) :
    scan u v 0 r (height D Y) =ᶠ[𝓝 t] fixedMotion D (da Y u v) r := by
  let ζ := da Y u v
  filter_upwards [core_near D s (speedScale_pos (d.regular _ p v)) l] with τ h
  funext x
  rw [scan,frozen_site]
  change coeffTime r τ * (ζ * N x * (core D (r,window τ,speedScale ζ,x):ℂ)) =
    ζ * N x * (D.displacement r (speedScale ζ*τ) x:ℂ)
  rw [show D.displacement r (speedScale ζ*τ) x = _ from h x]
  unfold coeffTime ζ
  push_cast
  ring

include d w in
theorem freeze_fields (s : |r| ≤ 1/4) (p : u ∈ J) (l : t ≤ 0) (v x : ℝ) :
    coeffTime r t • jetFields (height D Y) ((0,r,window t,u),v,x) =
      fields (fixedMotion D (da Y u v) r) t x := by
  rw [← fields_congr (freeze_near D d s p l v),← frozen_site]
  exact (scan_fields (height_pattern D d w 1) s (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
    (by simpa [slowTime] using p) l v x).symm

end

/-! ## Pointwise cancellation of the unmodulated polynomial defect -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {ζ : ℂ}

theorem baseline (n : ζ ≠ 0) (x : ℝ) :
    Wiener.Polynomial.test x ζ ‖ζ‖ (frozen ζ) = 0 := by
  have l : Modulation.law x (frozen 1) = 0 := by
    simp [Modulation.law,frozen,transverse,rest,Modulation.first,second]
  have e := closed_test n x (frozen 1) (by norm_num [frozen]) l
  simpa [rescale,frozen] using e

theorem fixed_test (s : |r| ≤ 1/4) (n : ζ ≠ 0) (l : t ≤ 0) (x : ℝ) :
    Wiener.Polynomial.test x ζ ‖ζ‖ (frozen ζ + fields (fixedMotion D ζ r) t x) = 0 := by
  let a := Branch.run r (speedScale ζ*t)
  have p : a ∈ Strip.band := Branch.run_band s
    (mul_nonpos_of_nonneg_of_nonpos (speedScale_pos n).le l)
  rw [fixed_fields D s n l]
  exact closed_test n x (frameData x (D.data (a,x)))
    (D.checked (a,x) (Strip.mem p x)).1 (D.geometric (a,x) (Strip.mem p x)).2

include d w in
theorem frozen_test (s : |r| ≤ 1/4) {u : ℝ} (p : u ∈ J) (l : t ≤ 0) (v x : ℝ) :
    let ζ := da Y u v
    let H := coeffTime r t • jetFields (height D Y) ((0,r,window t,u),v,x)
    Wiener.Polynomial.test x ζ ‖ζ‖ (frozen ζ + H) =
      Wiener.Polynomial.test x ζ ‖ζ‖ (frozen ζ) := by
  simp only [freeze_fields D d w s p l v x,baseline (d.regular u p v),
    fixed_test D s (d.regular u p v) l]

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.law_rescale
#print axioms MigrationGeometry.Carrier.Release.closed_test
#print axioms MigrationGeometry.Carrier.Release.fixed_fields
#print axioms MigrationGeometry.Carrier.Release.freeze_fields
#print axioms MigrationGeometry.Carrier.Release.fixed_test
#print axioms MigrationGeometry.Carrier.Release.frozen_test
