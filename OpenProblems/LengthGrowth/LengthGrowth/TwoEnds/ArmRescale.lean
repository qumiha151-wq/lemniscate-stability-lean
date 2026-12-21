import LengthGrowth.TwoEnds.WeakScale

/-! # The actual weak derivative in the fixed outward parameter on each arm -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

theorem local_affine (h : unweighted l w f q) (hl : 1 ≤ l) (hw : 0 ≤ w)
    (c : ∀ t, 0 ≤ t → Continuous (p t))
    (d : ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 (lengthAt l w t),
      HasDerivWithinAt (f t) (p t s) (Icc 0 (lengthAt l w t)) s) :
    unweighted 1 0 (flat l w f) (velocity l w p q) := by
  let F := fun t s => (∫ r in (0:ℝ)..s, p t r) + f t 0
  have j (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : s ∈ Icc 0 (lengthAt l w t)) :
      F t s = f t s := by
    have k : ∀ u ∈ Icc 0 s, HasDerivWithinAt (f t) (p t u) (Icc 0 s) u :=
      fun u hu => (d t ht u (Icc_subset_Icc_right hs.2 hu)).mono (Icc_subset_Icc_right hs.2)
    rw [show F t s = _ + f t 0 from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (show ContinuousOn (f t) (Icc 0 s) from fun u hu => (k u hu).continuousWithinAt)
        (fun u hu => (k u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
        ((c t ht).intervalIntegrable 0 s),sub_add_cancel]
  have hF : unweighted l w F q := by
    apply scale h 1
    filter_upwards [half_pos] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [j t ht.le s (Ioc_subset_Icc_self hs),one_mul,one_mul]
    exact ⟨rfl,rfl⟩
  apply scale (affine hF hl hw c fun t ht s => (read_ftc (c t ht) s).add_const _) 1
  filter_upwards [half_pos] with t ht
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have k := zero_le_one.trans (hl.trans (length_min hw l t))
  have v : s ≤ 1 := by simpa [lengthAt] using hs.2
  rw [flat,flat,j t ht.le _ ⟨mul_nonneg k hs.1.le,mul_le_of_le_one_right k v⟩,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

end Weak
open Weak Chart
namespace Wing
variable (P : Wing l a.w η C)

def spatialRate (x : Sources) (t s : ℝ) := P.J x t s * P.slope x t s

def unitValue (x : Sources) := flat l a.w (P.curvature x)
def unitRate (x : Sources) := Weak.velocity l a.w (P.spatialRate x) (P.dot x)

end Wing
namespace Gauge.Strip
variable (S : Strip a η C)

theorem spatial_cont (hx : S.In x) : Continuous (Function.uncurry (S.P.spatialRate x)) :=
  ((Gauge.jacobian a S.weight S.cost).cont S x hx).mul (S.slope_cont hx)

theorem weak_unit (hx : S.In x) :
    unweighted 1 0 (S.P.unitValue x) (S.P.unitRate x) :=
  Weak.local_affine (p := S.P.spatialRate x) (S.P.weak S.initial S.speed.le x) S.initial S.speed.le
    (fun t _ => (S.spatial_cont hx).uncurry_left t)
    (fun t ht _ hs => S.P.derivative_curvature S.initial S.speed.le x ht (S.move hx t) hs)

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.weak_unit
