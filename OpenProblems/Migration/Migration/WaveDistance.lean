import Migration.WaveExplicit
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable {f d : ℝ → ℝ} {K : ℝ}

theorem within_pi (per : Function.Periodic f T) (zero : ∃ y, f y = 0)
    (df : ∀ z, HasDerivAt f (d z) z) (bd : ∀ z, |d z| ≤ K) (x : ℝ) :
    |f x| ≤ Real.pi * K := by
  obtain ⟨y,hy⟩ := zero
  obtain ⟨z,⟨lo,hi⟩,eq⟩ := per.exists_mem_Ico pos x (y-Real.pi)
  unfold T at hi
  have near : |z-y| ≤ Real.pi := abs_le.mpr ⟨by linarith,by linarith⟩
  have e := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := K) (fun a _ => (df a).differentiableAt)
    (fun a _ => by rw [(df a).deriv,Real.norm_eq_abs]; exact bd a)
    (mem_univ y) (mem_univ z)
  rw [hy,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at e
  rw [eq,mul_comm]
  exact e.trans (mul_le_mul_of_nonneg_left near ((abs_nonneg _).trans (bd 0)))

theorem int_bound (cf : Continuous f) (pf : Function.Periodic f T)
    (hf : int f T = 0) (bf : ∀ z, |f z| ≤ K) (x : ℝ) :
    |int f x| ≤ Real.pi * K := by
  have p : Function.Periodic (int f) T := by
    intro z
    simpa only [anchored,zero_add] using close cf pf hf 0 z
  exact within_pi p ⟨0,start f⟩ (apply_int cf) bf x

theorem shifted (cf : Continuous f) (pf : Function.Periodic f T)
    (hf : int f T = 0) : Function.Periodic (adjust f) T := by
  intro x
  have e := close cf pf hf 0 x
  simp only [anchored,zero_add] at e
  unfold adjust
  rw [e]

theorem adjust_bound (cf : Continuous f) (pf : Function.Periodic f T)
    (hf : int f T = 0) (bf : ∀ z, |f z| ≤ K) (x : ℝ) :
    |adjust f x| ≤ Real.pi * K := by
  have da (z : ℝ) : HasDerivAt (adjust f) (f z) z := (apply_int cf z).sub_const _
  have ca := continuous_iff_continuousAt.mpr (fun z => (da z).continuousAt)
  have c := apply_int ca
  obtain ⟨y,_,e⟩ := exists_hasDerivAt_eq_zero (f := int (adjust f)) (f' := adjust f) pos
    (fun z _ => (c z).continuousAt.continuousWithinAt)
    (by rw [start,balanced cf]) (fun z _ => c z)
  exact within_pi (shifted cf pf hf) ⟨y,e⟩ da bf x

theorem forward_bound (cf : Continuous f) (pf : Function.Periodic f T)
    (hf : int f T = 0) (bf : ∀ z, |f z| ≤ K) (x : ℝ) :
    |int (adjust f) x| ≤ Real.pi * (Real.pi * K) := by
  have da (z : ℝ) : HasDerivAt (adjust f) (f z) z := (apply_int cf z).sub_const _
  have ca := continuous_iff_continuousAt.mpr (fun z => (da z).continuousAt)
  exact int_bound ca (shifted cf pf hf) (balanced cf) (adjust_bound cf pf hf bf) x

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.forward_bound
