import Migration.Carrier.StraightLimits

/-! # Stress and displacement for a general immersed periodic cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def sx (s : ℝ) := A.k s ^2/2 * cos (A.θ s) - A.p s * sin (A.θ s)
def sy (s : ℝ) := A.k s ^2/2 * sin (A.θ s) + A.p s * cos (A.θ s)

theorem sx_d (s : ℝ) :
    HasDerivAt A.sx (-(A.σ s * A.force s) * sin (A.θ s)) s := by
  apply (((((A.dk s).pow 2).div_const 2).mul (A.dt s).cos).sub
    ((A.dp s).mul (A.dt s).sin)).congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply]
  ring

theorem sy_d (s : ℝ) :
    HasDerivAt A.sy (A.σ s * A.force s * cos (A.θ s)) s := by
  apply (((((A.dk s).pow 2).div_const 2).mul (A.dt s).sin).add
    ((A.dp s).mul (A.dt s).cos)).congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply]
  ring

theorem sx_period : Function.Periodic A.sx (2*π) := fun s => by
  simp only [sx,A.pt s,A.pk s,A.pp s]
theorem sy_period : Function.Periodic A.sy (2*π) := fun s => by
  simp only [sy,A.pt s,A.pk s,A.pp s]

structure Track (A : Slice) (P : ℝ) (X Y : ℝ → ℝ) : Prop where
  dx : ∀ s, HasDerivAt X (A.σ s * cos (A.θ s)) s
  dy : ∀ s, HasDerivAt Y (A.σ s * sin (A.θ s)) s
  shift : ∀ s, X (s+2*π) = X s + P
  per : Function.Periodic Y (2*π)

variable {A} {P : ℝ}

theorem Track.horizontal (q : A.Track P f g) (p : 0 < P) :
    A.Horizontal ∧ A.advance = P := by
  have h := q.shift 0
  have j := q.per 0
  rw [zero_add] at h j
  have e : A.advance = P := by
    unfold advance total moment
    rw [prim_eq q.dx (A.cs.mul (Real.continuous_cos.comp A.ct)),h,add_sub_cancel_left]
  have w : A.offset = 0 := A.total_d q.per (Real.continuous_sin.comp A.ct) q.dy
  exact ⟨⟨p.trans_eq e.symm,w⟩,e⟩

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.sx_d
#print axioms MigrationGeometry.Carrier.Slice.sy_d
#print axioms MigrationGeometry.Carrier.Slice.Track.horizontal
