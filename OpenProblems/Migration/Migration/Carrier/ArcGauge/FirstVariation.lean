import Migration.Carrier.ArcGauge.TwoSliceFormula

/-! # Subarc lengths on a closed time slab without spatial differentiation of velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def lengthTo (γ : ℝ → ℂ) (x : ℝ) := ∫ y in (0:ℝ)..x, Flow.speed γ y

def pairBoundary (γ η : ℝ → ℂ) (x : ℝ) :=
  inner ℝ (meanAxis γ η x) (γ x - η x)

def variation (γ η V : ℝ → ℂ) (x : ℝ) :=
  inner ℝ (meanAxis γ η x) (V x) - inner ℝ (meanAxis γ η 0) (V 0) -
    ∫ y in (0:ℝ)..x, inner ℝ (axisSlope γ η y) (V y)

variable (d : Immersion a b X) (h : t ∈ Icc a b) (k : s ∈ Icc a b)
include d h k

theorem boundary_deriv (x : ℝ) :
    HasDerivAt (pairBoundary (X s) (X t))
      ((Flow.speed (X s) x - Flow.speed (X t) x) +
        inner ℝ (axisSlope (X s) (X t) x) (X s x-X t x)) x := by
  have u := meanAxis_deriv (slope_d d k x) (d.speed s k x)
    (slope_d d h x) (d.speed t h x)
  have p := (curve_d d k x).hasDerivAt.sub (curve_d d h x).hasDerivAt
  have v := u.inner ℝ p
  rw [Pi.sub_apply,meanAxis_diff (d.speed s k x)] at v
  exact v

theorem two_slice_length (x : ℝ) :
    lengthTo (X s) x - lengthTo (X t) x =
      variation (X s) (X t) (X s - X t) x := by
  have c := at_slice (speed_cont d) k
  have m := at_slice (speed_cont d) h
  have a₀ : Continuous (fun y => Flow.speed (X s) y - Flow.speed (X t) y) := c.sub m
  have r : Continuous (fun y => inner ℝ (axisSlope (X s) (X t) y) (X s y-X t y)) :=
    (at_slice (axisSlope_cont d (frozen d h)) k).inner (𝕜:=ℝ)
      ((d.space k).continuous.sub (d.space h).continuous)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (fun y _ => boundary_deriv d h k y) ((a₀.add r).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (a₀.intervalIntegrable _ _) (r.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c.intervalIntegrable _ _) (m.intervalIntegrable _ _)] at e
  exact eq_sub_of_add_eq e

theorem length_change (v : FaceVelocity a b κ X V) (x : ℝ) :
    lengthTo (X s) x - lengthTo (X t) x =
      (s-t)*variation (X s) (X t) (average V t s) x := by
  have u : X s-X t = (s-t) • average V t s := funext (position_change d v h k)
  rw [two_slice_length d h k,u]
  simp only [variation,Pi.smul_apply,real_inner_smul_right,intervalIntegral.integral_const_mul,mul_sub]

end

/-! ## Continuity of primitives and removal of the zero time increment -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → E}

theorem primitive_cont (h : Continuous (family a b f)) :
    Continuous (family a b (fun t x => ∫ y in (0:ℝ)..x, f t y)) := by
  have c : Continuous (fun p : Cylinder a b × ℝ => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun p : Cylinder a b => f p.1) (h.comp c) continuous_snd

omit [NormedSpace ℝ E] in
theorem family_time (h : Continuous (family a b f)) (x : ℝ) :
    ContinuousOn (fun t => f t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (continuous_id.prodMk continuous_const)

omit [NormedSpace ℝ E] in
theorem on_slab (h : Continuous (Function.uncurry f)) : Continuous (family a b f) :=
  h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end

theorem length_cont (d : Immersion a b X) :
    Continuous (family a b (fun t => lengthTo (X t))) := primitive_cont (speed_cont d)

theorem variation_cont (d : Immersion a b X) (h : t ∈ Icc a b)
    (v : FaceVelocity a b κ X V) :
    Continuous (family a b (fun s => variation (X s) (X t) (average V t s))) := by
  have q := on_slab (a:=a) (b:=b) (average_cont v.cont t)
  have f := frozen d h
  have w := (meanAxis_cont d f).inner (𝕜:=ℝ) q
  have m := w.comp (continuous_fst.prodMk (continuous_const (y:=(0:ℝ))) :
    Continuous (fun p : Cylinder a b => (p.1,(0:ℝ))))
  have k := primitive_cont (a:=a) (b:=b)
    (f:=fun s y => inner ℝ (axisSlope (X s) (X t) y) (average V t s y))
    ((axisSlope_cont d f).inner q)
  exact (w.sub m).sub k

theorem factor_deriv {f g : ℝ → ℝ}
    (c : ContinuousWithinAt g J t) (e : ∀ s ∈ J, f s - f t = (s-t)*g s) :
    HasDerivWithinAt f (g t) J t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply (c.mono (sdiff_subset : J \ {t} ⊆ J)).congr'
  filter_upwards [self_mem_nhdsWithin] with s u
  rw [slope_def_field,e s u.1,mul_div_cancel_left₀ _ (sub_ne_zero.mpr u.2)]

end

/-! ## The tangential boundary term and the work of normal velocity on any parameter subarc -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def slide (γ V : ℝ → ℂ) (x : ℝ) := inner ℝ (Flow.tangent γ x) (V x)
def density (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) := Flow.curvature γ x * normalSpeed κ γ x
def workTo (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  ∫ y in (0:ℝ)..x, density κ γ y * Flow.speed γ y

theorem work_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun s => workTo κ (X s))) :=
  primitive_cont (f:=fun s x => density κ (X s) x * Flow.speed (X s) x)
    ((d.bend.mul (d.normalSpeed_cont κ)).mul (speed_cont d))

theorem slide_cont (d : Immersion a b X) (v : FaceVelocity a b κ X V) :
    Continuous (family a b (fun s => slide (X s) (V s))) :=
  d.tan.inner (on_slab v.cont)

theorem first_variation (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivWithinAt (fun s => lengthTo (X s) x)
      (slide (X t) (V t) x - slide (X t) (V t) 0 - workTo κ (X t) x) (Icc a b) t := by
  have f := factor_deriv (family_time (variation_cont d h v) x t h)
    (fun _ k => length_change d h k v x)
  apply f.congr_deriv
  simp only [variation,meanAxis_self,average_self,slide,workTo]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [axisSlope_self (slope_d d h y) (d.speed t h y),real_inner_smul_left,
    v.normal t h,density]
  ring

theorem periodic_velocity (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (p : a < b) (h : t ∈ Icc a b) :
    Function.Periodic (V t) (2*π) := by
  intro x
  have c (x : ℝ) : Continuous (fun s => V s x) :=
    v.cont.comp (continuous_id.prodMk continuous_const)
  have e : EqOn (fun s => V s (x+2*π)) (fun s => V s x) (Ioo a b) := by
    intro s j
    have k := Ioo_subset_Icc_self j
    have u := (v.time s k (x+2*π)).hasDerivAt (Icc_mem_nhds j.1 j.2)
    have w := (v.time s k x).hasDerivAt (Icc_mem_nhds j.1 j.2)
    refine u.unique (w.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds j.1 j.2] with z i
    exact d.closed z (Ioo_subset_Icc_self i) x
  have u := e.closure (c _) (c _)
  rw [closure_Ioo p.ne] at u
  exact u h

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.two_slice_length
#print axioms MigrationGeometry.Carrier.ArcGauge.length_change
#print axioms MigrationGeometry.Carrier.ArcGauge.primitive_cont
#print axioms MigrationGeometry.Carrier.ArcGauge.factor_deriv
#print axioms MigrationGeometry.Carrier.ArcGauge.first_variation
#print axioms MigrationGeometry.Carrier.ArcGauge.periodic_velocity
