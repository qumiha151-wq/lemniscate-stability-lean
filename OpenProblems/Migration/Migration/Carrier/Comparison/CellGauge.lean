import Migration.Carrier.Comparison.VectorEquation

/-! # Lifting the moving cell in a gauge with zero frozen error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Site := ℝ × ℝ × ℝ

def ds : Site := (1,0,0)
def dy : Site := (0,1,0)
def dx : Site := (0,0,1)

def fy : Site := (0,2*π,0)
def fx : Site := (0,0,2*π)

def diff (w : Site) (f : Site → E) (p : Site) := fderiv ℝ f p w

structure Smooth (f : Site → E) : Prop where
  regular : ∀ p : Site, 0 ≤ p.1 → ContDiffAt ℝ ∞ f p
  slow : Function.Periodic f fy
  fast : Function.Periodic f fx

variable {f : Site → E} {h : Site → F} (u : Smooth f)
include u
theorem Smooth.diff (w : Site) : Smooth (diff w f) :=
  ⟨fun p l => ((u.regular p l).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const,
    fun p => congrArg (fun m : Site →L[ℝ] E => m w) (shift_derivative u.slow p),
    fun p => congrArg (fun m : Site →L[ℝ] E => m w) (shift_derivative u.fast p)⟩

theorem Smooth.prod (v : Smooth h) : Smooth (fun p => (f p,h p)) :=
  ⟨fun p l => (u.regular p l).prodMk (v.regular p l),
    fun p => Prod.ext (u.slow p) (v.slow p),fun p => Prod.ext (u.fast p) (v.fast p)⟩

theorem Smooth.comp {k : E → F} (d : ∀ p : Site, 0 ≤ p.1 → ContDiffAt ℝ ∞ k (f p)) :
    Smooth (fun p => k (f p)) :=
  ⟨fun p l => (d p l).comp p (u.regular p l),
    fun p => congrArg k (u.slow p),fun p => congrArg k (u.fast p)⟩

theorem Smooth.add {g : Site → E} (v : Smooth g) : Smooth (fun p => f p + g p) :=
  ⟨fun p l => (u.regular p l).add (v.regular p l),
    fun p => congrArg₂ (·+·) (u.slow p) (v.slow p),
    fun p => congrArg₂ (·+·) (u.fast p) (v.fast p)⟩

omit u in
theorem constant (c : E) : Smooth (fun _ => c) :=
  ⟨fun _ _ => contDiffAt_const,fun _ => rfl,fun _ => rfl⟩

omit u in
theorem Smooth.mul {f g : Site → ℂ} (v : Smooth f) (w : Smooth g) :
    Smooth (fun p => f p * g p) :=
  ⟨fun p l => (v.regular p l).mul (w.regular p l),
    fun p => congrArg₂ (·*·) (v.slow p) (w.slow p),
    fun p => congrArg₂ (·*·) (v.fast p) (w.fast p)⟩

omit u in
theorem Smooth.family {g : Site → ℂ} (v : Smooth g) (S : ℝ) :
    Release.Family (Icc 0 S) g := by
  refine ⟨fun t h y x => v.regular (t,y,x) h.1,?_,?_⟩
  · intro t _ y x
    simpa [fy] using v.slow (t,y,x)
  intro t _ y x
  simpa [fx] using v.fast (t,y,x)

end

/-! ## A fixed slow curve and a freely moving cell with nonzero period displacement -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

structure Phase (γ : ℝ → ℂ) : Prop where
  regular : ContDiff ℝ ∞ γ
  cyclic : Function.Periodic γ (2*π)
  nonzero : ∀ x, deriv γ x ≠ 0

/-- The periodicity of the lift is global. The evolution law is needed only forward. -/
structure Forward (Z : ℝ → ℝ → ℂ) : Prop where
  smooth : ∀ s ≥ 0, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry Z) (s,x)
  advance : ∀ s x, Z s (x+2*π) = Z s x + (step:ℂ)
  nonzero : ∀ s ≥ 0, ∀ x, deriv (Z s) x ≠ 0
  free : ∀ s ≥ 0, ∀ x, normalDefect Z s x = 0

variable (h : Phase γ) (w : Forward Z)

def axis (γ : ℝ → ℂ) (p : Site) := deriv γ p.2.1

def clock (γ : ℝ → ℂ) (p : Site) := speedScale (axis γ p) * p.1

def ripple (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (p : Site) :=
  axis γ p * Terminal.periodicPart (Z (clock γ p)) p.2.2

include h in
theorem Phase.axis : Smooth (axis γ) := by
  have d := h.regular.differentiable (by simp)
  have u (y : ℝ) : deriv γ (y+2*π) = deriv γ y := by
    have m := ((d (y+2*π)).hasDerivAt.scomp y ((hasDerivAt_id' y).add_const (2*π)))
    have v : (γ ∘ fun z => z+2*π) = γ := funext h.cyclic
    simpa only [v,one_smul] using m.deriv.symm
  constructor
  · intro p _
    have a : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp h.regular).2
    exact a.contDiffAt.comp p contDiffAt_snd.fst
  · rintro ⟨t,y,x⟩
    simp [Comparison.axis,fy,u]
  rintro ⟨t,y,x⟩
  simp [Comparison.axis,fx]

include w in
theorem Forward.periodic (t : ℝ) : Function.Periodic (Terminal.periodicPart (Z t)) (2*π) := by
  intro x
  have a : (drift:ℂ) * (↑(2*π:ℝ):ℂ) = (step:ℂ) := by
    rw [← Complex.ofReal_mul,drift,div_mul_cancel₀ _ (by positivity)]
  rw [Terminal.periodicPart,Terminal.periodicPart,w.advance,Complex.ofReal_add,mul_add,a]
  abel

include h in
theorem clock_nonneg {q : Site} (u : 0 ≤ q.1) : 0 ≤ clock γ q :=
  mul_nonneg (speedScale_pos (h.nonzero _)).le u

include h w in
theorem ripple_smooth : Smooth (ripple γ Z) := by
  constructor
  · intro p l
    have a := h.axis.regular p l
    have b := (speedScale_smooth (ζ:=axis γ p) (h.nonzero _)).comp p a
    have d : ContDiffAt ℝ ∞ (clock γ) p := b.mul contDiffAt_fst
    have x : ContDiffAt ℝ ∞ (fun q : Site => q.2.2) p := contDiffAt_snd.snd
    have v := (w.smooth _ (clock_nonneg h (q:=p) l) p.2.2).comp p
      (f:=fun q => (clock γ q,q.2.2)) (d.prodMk x)
    exact a.mul ((v.sub (contDiffAt_const.mul (castC x))).sub contDiffAt_const)
  · intro p
    simp only [ripple,clock,h.axis.slow p]
    simp only [fy,Prod.snd_add,Prod.fst_add,add_zero]
  intro p
  have a := h.axis.fast p
  unfold ripple
  have d : clock γ (p+fx) = clock γ p := by rw [clock,clock,a]; simp [fx]
  rw [d,a]
  exact congrArg _ (w.periodic _ _)

end

/-! ## Spatial derivatives and velocity at a fixed slow point -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

variable {f : Site → ℂ} (u : Smooth f) (v₀ : 0 ≤ t)

include u v₀
theorem Smooth.in_x (y x : ℝ) :
    HasDerivAt (fun z => f (t,y,z)) (Comparison.diff dx f (t,y,x)) x := by
  have j := (hasDerivAt_const x t).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_id' x))
  exact ((u.regular (t,y,x) v₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x j

theorem Smooth.in_t (y x : ℝ) :
    HasDerivAt (fun s => f (s,y,x)) (Comparison.diff ds f (t,y,x)) t := by
  have j := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y,x))
  exact ((u.regular (t,y,x) v₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t j

theorem Smooth.in_long (e x : ℝ) :
    HasDerivAt (fun z => f (t,e*z,z))
      (Comparison.diff dx f (t,e*x,x) + (e:ℂ) * Comparison.diff dy f (t,e*x,x)) x := by
  have j := (hasDerivAt_const x t).prodMk
    (((hasDerivAt_id' x).const_mul e).prodMk (hasDerivAt_id' x))
  refine (((u.regular (t,e*x,x) v₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x j).congr_deriv ?_
  rw [show (0,e*1,1) = dx + e • dy by simp [dx,dy,Prod.smul_mk],
    map_add,map_smul,Complex.real_smul]
  rfl

omit u v₀

def localSlope (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (q : Site) :=
  axis γ q * (drift:ℂ) + diff dx (ripple γ Z) q

def localData (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (q : Site) : Fields :=
  let f := localSlope γ Z
  (f q,diff dx f q,diff dx (diff dx f) q,diff dx (diff dx (diff dx f)) q,
    diff ds (ripple γ Z) q)

include h w
theorem slope_smooth : Smooth (localSlope γ Z) :=
  (h.axis.mul (constant _)).add ((ripple_smooth h w).diff dx)

theorem data_smooth : Smooth (localData γ Z) := by
  have a := slope_smooth h w
  have b := a.diff dx
  have c := b.diff dx
  exact a.prod (b.prod (c.prod ((c.diff dx).prod ((ripple_smooth h w).diff ds))))

omit h w in
theorem copy_eq (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (t y x : ℝ) :
    copy (deriv γ y) Z t x =
      deriv γ y*(drift:ℂ)*(x:ℂ) + ripple γ Z (t,y,x) := by
  simp only [copy,ripple,axis,clock,Terminal.periodicPart]
  ring

include v₀
theorem copy_slope (y : ℝ) :
    deriv (copy (deriv γ y) Z t) = fun x => localSlope γ Z (t,y,x) := by
  funext x
  have a := ((hasDerivAt_id' x).ofReal_comp.const_mul (deriv γ y*(drift:ℂ))).add
    ((ripple_smooth h w).in_x v₀ y x)
  rw [show copy (deriv γ y) Z t = _ from funext (copy_eq γ Z t y)]
  simpa only [Complex.ofReal_one,mul_one] using! a.deriv

theorem copy_velocity (y x : ℝ) :
    dt (copy (deriv γ y) Z) t x = diff ds (ripple γ Z) (t,y,x) := by
  have m := ((ripple_smooth h w).in_t v₀ y x).const_add (deriv γ y*(drift:ℂ)*(x:ℂ))
  unfold dt
  simp only [copy_eq]
  exact m.deriv

end

/-! ## Exact cancellation of the vector equation at fixed slow position -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

theorem x_partial {f : Site → ℂ} (u : Smooth f) (l : 0 ≤ t) (y : ℝ) :
    deriv (fun x => f (t,y,x)) = fun x => diff dx f (t,y,x) :=
  funext fun x => (u.in_x l y x).deriv

include h w
theorem copy_raw (u : 0 ≤ t) (y x : ℝ) :
    raw (copy (deriv γ y) Z) t x = localData γ Z (t,y,x) := by
  have a := slope_smooth h w
  simp only [raw,copy_slope h w u,x_partial a u,x_partial (a.diff dx) u,
    x_partial ((a.diff dx).diff dx) u,copy_velocity h w u,localData]

theorem localData_eq (u : 0 ≤ q.1) :
    localData γ Z q = rescale (axis γ q) (raw Z (clock γ q) q.2.2) := by
  have b := w.smooth _ (clock_nonneg h u)
  rw [← copy_raw h w u q.2.1 q.2.2]
  exact copy_data _ (Fourth.finite (smooth_slice b) 4) (time_slice (b q.2.2)).differentiableAt

theorem localSlope_eq (u : 0 ≤ q.1) :
    localSlope γ Z q = axis γ q * deriv (Z (clock γ q)) q.2.2 :=
  congrArg Prod.fst (localData_eq h w u)

theorem localSlope_ne (u : 0 ≤ q.1) : localSlope γ Z q ≠ 0 := by
  rw [localSlope_eq h w u]
  exact mul_ne_zero (h.nonzero _) (w.nonzero _ (clock_nonneg h u) _)

def gauge (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (q : Site) :=
  (rate (localData γ Z q)).re

theorem local_free (u : 0 ≤ q.1) : residual (gauge γ Z q) (localData γ Z q) = 0 := by
  have t := clock_nonneg h u
  have d := Fourth.finite (smooth_slice (w.smooth _ t)) 4
  have n : axis γ q ≠ 0 := h.nonzero _
  unfold gauge
  rw [localData_eq h w u,rate_rescale n,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact frozen_gauge d (w.nonzero _ t _) (w.free _ t _) n

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.Smooth.diff
#print axioms MigrationGeometry.Carrier.Comparison.Smooth.family
#print axioms MigrationGeometry.Carrier.Comparison.Phase.axis
#print axioms MigrationGeometry.Carrier.Comparison.Forward.periodic
#print axioms MigrationGeometry.Carrier.Comparison.ripple_smooth
#print axioms MigrationGeometry.Carrier.Comparison.Smooth.in_long
#print axioms MigrationGeometry.Carrier.Comparison.data_smooth
#print axioms MigrationGeometry.Carrier.Comparison.copy_slope
#print axioms MigrationGeometry.Carrier.Comparison.localData_eq
#print axioms MigrationGeometry.Carrier.Comparison.localSlope_ne
#print axioms MigrationGeometry.Carrier.Comparison.local_free
