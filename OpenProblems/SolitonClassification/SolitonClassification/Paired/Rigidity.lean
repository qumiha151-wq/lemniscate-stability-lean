import SolitonClassification.Paired.Weights

/-! # The full conclusion for two matched arcs -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

theorem flat {l r : ℝ} {f g : ℝ → ℝ}
    (df : ∀ s ∈ Ioo l r, HasDerivAt f (g s) s) (z : ∀ s ∈ Ioo l r, f s=0) :
    ∀ s ∈ Ioo l r, g s=0 := by
  intro s hs
  exact (df s hs).unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun t ht => z t ht))

theorem extend_zero {l r : ℝ} {f : ℝ → ℝ} (lr : l < r) (c : Continuous f)
    (z : ∀ s ∈ Ioo l r, f s=0) : ∀ s ∈ Icc l r, f s=0 := by
  have i : EqOn f (fun _ => 0) (Ioo l r) := fun {s} hs => z s hs
  have j := i.closure c continuous_const
  rw [closure_Ioo lr.ne] at j
  exact fun _ hs => j hs

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)
variable (m : C.M=0)
include m

theorem unit_ratio (hs : s ∈ Ioo C.l C.r) : C.f s=1 := by
  have i := C.f_near C.captured hs
  rw [m,abs_nonpos_iff] at i
  nlinarith [C.fpos hs]

theorem kp (hs : s ∈ Ioo C.l C.r) : 0 < C.k s := by
  rw [C.rescale hs,C.unit_ratio m hs,one_mul]
  exact C.Kp hs

theorem uz (s : ℝ) (hs : s ∈ Ioo C.l C.r) : C.u s=0 := by
  have i := C.captured s hs
  rwa [m,zero_mul,abs_nonpos_iff] at i

theorem ξz (s : ℝ) (hs : s ∈ Ioo C.l C.r) : C.ξ s=0 :=
  (mul_eq_zero.mp (flat (g:=fun t => C.k t*C.ξ t) (fun _ h => C.du h) (C.uz m) s hs)).resolve_left
    (C.kp m hs).ne'

theorem Qz (s : ℝ) (hs : s ∈ Ioo C.l C.r) : C.Q s=0 := by
  have i := flat (g:=fun t => C.Q t-C.k t*C.u t) (fun _ h => C.dξ h) (C.ξz m) s hs
  simpa only [C.uz m s hs,mul_zero,sub_zero] using i

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

variable (m : C.M=0) (j : a=0)
include m j

theorem force_zero (s : ℝ) (hs : s ∈ Ioo C.l C.r) : C.ν s=0 := by
  have r := (C.rect hs).r_bound
  have g := (C.rect hs).r₂_bound
  rw [show |a| = 0 by rw [j,abs_zero],mul_zero,abs_nonpos_iff] at g r
  rw [g,mul_zero,zero_div,sub_zero] at r
  rw [C.residual hs,C.Qz m s hs,r,C.rescale hs,C.unit_ratio m hs]
  ring

theorem rotation_relation : ∀ s ∈ Icc C.l C.r,C.k s*C.η s-β=0 :=
  extend_zero C.lr ((C.ck.mul C.cη).sub continuous_const)
    (flat (f:=C.ν) (fun _ h => C.dν h) (C.force_zero m j))

theorem no_rotation : β=0 := by
  have i := C.rotation_relation m j C.l (left_mem_Icc.mpr C.lr.le)
  simpa [C.kl] using i

theorem tangent_zero : ∀ s ∈ Icc C.l C.r,C.η s=0 := by
  apply extend_zero C.lr C.cη
  intro s hs
  have i := C.rotation_relation m j s (Ioo_subset_Icc_self hs)
  exact (mul_eq_zero.mp ((sub_eq_zero.mp i).trans (C.no_rotation m j))).resolve_left (C.kp m hs).ne'

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Leaf
variable {a ω₀ β s : ℝ} (C : Leaf a ω₀ β)

theorem fixed_ends (m : C.M=0) (j : a=0) :
    C.w C.l=0 ∧ C.z C.l=0 ∧ C.w C.r=0 ∧ C.z C.r=0 := by
  subst a
  have t := extend_zero C.lr C.cν (C.force_zero m rfl)
  have v := C.tangent_zero m rfl
  have i := left_mem_Icc.mpr C.lr.le
  have h := right_mem_Icc.mpr C.lr.le
  have w := And.intro (t _ i) (And.intro (v _ i) (And.intro (t _ h) (v _ h)))
  simpa [ν,η,C.tl,C.tr,F,G,J₂] using w

end Leaf

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Joined
variable {a ω₀ β : ℝ} {C Y : Leaf a ω₀ β} (J : Joined C Y)
include J

/-- Rigidity for a closed pair.  The matching equations specify neither
a center crossing nor the angular coefficient nor the turning frequency. -/
theorem exact_pair (u : (C.size+Y.size)*(C.bend+Y.bend) ≤ 36*π) :
    β=0 ∧ ω₀=3/2 ∧ (C.w C.l=0 ∧ C.z C.l=0 ∧ C.w C.r=0 ∧ C.z C.r=0) ∧
      (Y.w Y.l=0 ∧ Y.z Y.l=0 ∧ Y.w Y.r=0 ∧ Y.z Y.r=0) ∧
      (∀ s ∈ Ioo C.l C.r,0 < C.k s) ∧ (∀ s ∈ Ioo Y.l Y.r,0 < Y.k s) := by
  have j := J.vanish u
  have h := J.fine u
  rw [show |a|=0 by rw [j,abs_zero]] at h
  have c : C.M=0 := by linarith [C.mn,Y.mn]
  have y : Y.M=0 := by linarith [C.mn,Y.mn]
  have w : ω₀=3/2 := by
    have t := C.band.eq
    rw [j,X] at t
    nlinarith [C.band.pos]
  exact ⟨C.no_rotation c j,w,C.fixed_ends c j,Y.fixed_ends y j,fun _ i => C.kp c i,
    fun _ i => Y.kp y i⟩

end Joined

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.flat
#print axioms ClosedSimilarity.Paired.extend_zero
#print axioms ClosedSimilarity.Paired.Leaf.unit_ratio
#print axioms ClosedSimilarity.Paired.Leaf.uz
#print axioms ClosedSimilarity.Paired.Leaf.ξz
#print axioms ClosedSimilarity.Paired.Leaf.Qz
#print axioms ClosedSimilarity.Paired.Leaf.force_zero
#print axioms ClosedSimilarity.Paired.Leaf.rotation_relation
#print axioms ClosedSimilarity.Paired.Leaf.no_rotation
#print axioms ClosedSimilarity.Paired.Leaf.tangent_zero
#print axioms ClosedSimilarity.Paired.Leaf.fixed_ends
#print axioms ClosedSimilarity.Paired.Joined.exact_pair
