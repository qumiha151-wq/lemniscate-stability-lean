import LengthGrowth.ActualFlow.ShortBalanced
import LengthGrowth.ActualFlow.ShortGeometry
import LengthGrowth.ActualFlow.ShortLabels

/-! A complete, nonperiodic, rotating solution. The normal law below uses
the intrinsic force computed from the actual immersion. Material motion
is expressed in the same regular spatial chart. -/
noncomputable section
open scoped ComplexConjugate ContDiff
open FreeElasticScalar
namespace LengthGrowth.RotatingFront
open ActualFlow

open Filter Topology

def label (a : Profile) (f : LabelFlow a) (s t : ℝ) : ℝ := f.σ s (clock t)

structure MaterialMotion (a : Profile) (u : ℝ → ℝ → ℝ) : Prop where
  start : ∀ s, u s 0 = s
  oriented : ∀ t, StrictMono (fun s => u s t)
  onto : ∀ t, Function.Surjective (fun s => u s t)
  motion : ∀ s t, 0 ≤ t → HasDerivAt (fun z => a.turning z (u s z))
    ((-force (a.turning t) (u s t)) • normal (a.turning t) (u s t)) t

theorem material_motion (a : Profile) (f : LabelFlow a) : MaterialMotion a (label a f) where
  start s := by simp [label,clock,f.initial]
  oriented _ := f.strictMono _
  onto _ := f.surjective _
  motion s _ ht := a.moving_point _ (f.deriv s) ht

/-- The parameter line is complete, with constant speed at each fixed
time. No periodicity or compactness of the parameter domain is assumed. -/
structure RotatingImmersion (a : Profile) (r : ℝ) : Prop where
  front : Matching.Front a
  center : a.place 0 = 0
  symmetric : ∀ s, a.place (-s) = -a.place s
  bounded : ∀ s, ‖a.place s‖ ≤ 112
  right : ∀ s, 112 ≤ s → ‖a.place s + Complex.I * a.direction s‖ ≤
    (8/10^10) * Real.exp (-(s-112)/8)
  left : ∀ s, s ≤ -112 → ‖a.place s - Complex.I * a.direction s‖ ≤
    (8/10^10) * Real.exp ((s+112)/8)
  smooth : ∀ t s, 0 ≤ t → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.turning p.1 p.2) (t,s)
  regular : ∀ t, 0 ≤ t → ∀ s, deriv (a.turning t) s ≠ 0
  metric : ∀ t, 0 ≤ t → ∀ s, speed (a.turning t) s = dilation t
  nonperiodic : ∀ t, 0 ≤ t → ∀ L, 0 < L → ¬ Function.Periodic (a.turning t) L
  inflections : ∀ t, 0 ≤ t → ∀ s,
    (curvature (a.turning t) s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧
    (curvature (a.turning t) s = 0 → curvatureGradient (a.turning t) s ≠ 0)
  velocity : ∀ t, 0 ≤ t → ∀ s, inner ℝ (deriv (fun u => a.turning u s) t)
    (normal (a.turning t) s) = -force (a.turning t) s
  material : ∃ u, MaterialMotion a u

/-- Spatial solution, complete physical-time normal flow, and balance
laws, with every finite test discharged in the Lean kernel. -/
theorem exists_rotating_immersion :
    ∃ (a : Profile) (r : ℝ), 0 < a.w ∧ a.w < 1/8 ∧
      5/2 < r ∧ r < 21/8 ∧ RotatingImmersion a r ∧
      Tendsto (fun s => ∫ x in (0:ℝ)..s,
        (a.place x * conj (a.direction x)).re * a.F x) atTop (𝓝 (-1/2)) ∧
      Tendsto (fun s => ∫ x in (0:ℝ)..s, (a.F x)^2 - (a.k x)^2/4) atTop (𝓝 (-a.w/2)) ∧
      Tendsto (fun s => ∫ x in (0:ℝ)..s, a.k x * a.F x - 1/2) atTop (𝓝 a.w) ∧
      Tendsto (fun s => ∫ x in (-s:ℝ)..s, excess (a.k x) (a.F x)) atTop (𝓝 (-2*a.w)) := by
  obtain ⟨a,r,h,lo,hi,_,_,l,u,hz,_,_,ex⟩ := exists_balanced_front
  obtain ⟨f⟩ := h.labels
  refine ⟨a,r,lo,hi,l,u,?_,a.half_tangential h,h.half_power,h.half_kF,ex⟩
  exact ⟨h,a.place_zero h,a.place_neg h,a.place_norm_le h,
    fun _ hs => a.circle_right h hs, fun _ hs => a.circle_left h hs,a.chart_smooth,
    fun _ ht => a.turning_regular ht,fun _ ht => a.turning_speed ht,
    fun _ ht _ hL => a.no_period h ht hL,fun _ ht => a.turning_zeros ht hz,
    fun _ ht => a.turning_law ht,⟨label a f,material_motion a f⟩⟩

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.exists_rotating_immersion
