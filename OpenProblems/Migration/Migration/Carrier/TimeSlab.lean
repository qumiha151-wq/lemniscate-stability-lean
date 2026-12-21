import Migration.Carrier.SpatialTrace

/-! # From a twice differentiable time slab to the restart hypotheses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {F : ℝ → ℝ → ℂ} {R s : ℝ}

structure Slab (R : ℝ) (F : ℝ → ℝ → ℂ) : Prop where
  pos : 0 < R
  reg : ContDiffOn ℝ 2 (Function.uncurry F) (strip R)
  per : ∀ t ∈ Icc 0 R, Function.Periodic (F t) (2*π)
  speed : ∀ t ∈ Icc 0 R, ∀ x, deriv (F t) x ≠ 0
  smooth : ∀ t ∈ Ioo 0 R, ContDiff ℝ ∞ (F t)

def clip (R t : ℝ) := max 0 (min R t)

theorem clip_in (p : 0 < R) (t : ℝ) : clip R t ∈ Icc 0 R :=
  ⟨le_max_left _ _,max_le p.le (min_le_left _ _)⟩

theorem clip_eq (h : s ∈ Icc 0 R) : clip R s = s := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem clip_cont (p : 0 < R) (h : ContinuousOn (Function.uncurry F) (strip R)) :
    Continuous (Function.uncurry (fun t => F (clip R t))) :=
  h.comp_continuous ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
    continuous_snd) (fun _ => ⟨clip_in p _,mem_univ _⟩)

theorem Slab.track (h : Slab R F) : RegularTrack (fun t => F (clip R t)) := by
  have d := spatial (m := 1) h.pos h.reg (by decide)
  have e := spatial (m := 0) h.pos d (by decide)
  refine ⟨⟨fun t => h.per _ (clip_in h.pos t),fun t => ?_,clip_cont h.pos h.reg.continuousOn,
    clip_cont h.pos d.continuousOn⟩,fun t => h.speed _ (clip_in h.pos t),
    clip_cont h.pos e.continuousOn⟩
  exact (trace h.reg (clip_in h.pos t)).of_le (by decide)

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Slab.track
