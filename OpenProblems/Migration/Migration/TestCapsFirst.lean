import Migration.TestCapsFactor

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ} (u : Piece n m)

def drift := minus (pairScale 4 u.pCode) (pairScale 5 u.db)

theorem drift_cert (h : u.FitsAll) : Cert (stride n) (2*n+2) m (drift u)
    (fun s x => (4*(scaleA:ℝ))*u.drift s x) := by
  have e := ((h.ramp.cert (stride n)).scale 4).diff ((h.square.slope_cert (stride n)).scale 5)
  unfold drift minus Piece.pCode Piece.db
  convert e using 1
  funext s x
  unfold Piece.drift Piece.P Piece.B
  push_cast
  ring

def driftData (w : ℕ) :=
  Fast.sub (scalePair 4 (FastTime.even w (stride n) n u.p))
    (scalePair 5 (FastTime.even w (stride n) n (slopeRows u.b)))

theorem drift_data (w : ℕ) : driftData u w = summaryPair w (drift u) := by
  simp only [driftData,FastTime.even_eq,Compact.even_eq,drift,minus,Piece.pCode,Piece.db,
    Fast.add,Fast.sub,Fast.neg,Fast.scale,Fast.even_eq]

def first (w : ℕ) :=
  let a := w+1
  Compact.test ⟨w,512*scaleA⟩ (FastTime.angle a (stride n) n m 1 u.a) &&
    Compact.test ⟨w,2^20*scaleA⟩ (FastTime.angle a (stride n) n m 2 u.a) &&
    Compact.test ⟨w,2^36*(4*scaleA)⟩ (driftData u a)

theorem first_spec {w : ℕ} (h : u.FitsAll) (a : first u w = true) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : ℝ) :
    |u.q 1 s x| ≤ 512 ∧ |u.q 2 s x| ≤ 2^20 ∧ |u.drift s x| ≤ 2^36 := by
  have y (j : ℕ) : FastTime.angle (w+1) (stride n) n m j u.a =
      summaryPair (w+1) (u.arc j) := by
    rw [FastTime.angle_eq,Compact.angle_eq,Piece.arc,Fast.angle_eq]
  simp only [first,Compact.test_eq,y,drift_data,Fast.test_eq,Bool.and_eq_true] at a
  have f := ProductTest.bound (f:=u.q 1) (h.angle_code 1) (by unfold stride;omega)
    scale_pos a.1.1 hs x
  have g := ProductTest.bound (f:=u.q 2) (h.angle_code 2) (by unfold stride;omega)
    scale_pos a.1.2 hs x
  have e := ProductTest.bound (f:=u.drift) (drift_cert u h) (by unfold stride;omega)
    (mul_pos (by norm_num) scale_pos) a.2 hs x
  have d := scale_pos.ne'
  refine ⟨f.trans_eq ?_,g.trans_eq ?_,e.trans_eq ?_⟩ <;> push_cast <;> field_simp <;> norm_num

theorem shift {δ : ℚ} {c : ℝ} {w : ℕ} (h : u.FitsAll) (hc : |c| ≤ (δ:ℝ))
    (t : δ ≤ 1) (a : δ = 0 ∨ first u w = true) : u.Shift c (δ:ℝ) := by
  refine ⟨hc,by exact_mod_cast t,?_⟩
  rcases a with h₀|h₀
  · rw [h₀,Rat.cast_zero] at hc
    exact Or.inl (abs_nonpos_iff.mp hc)
  · exact Or.inr (fun _ hs x => first_spec u h h₀ hs x)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.drift_cert
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.drift_data
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.first_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.shift
