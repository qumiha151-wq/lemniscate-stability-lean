import Migration.BandTestDerivative

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem rate {W k l w : ℕ} {p : Pair} {f : ℝ → ℝ → ℝ} {s x r : ℝ}
    (c : Cert W k l p f) (hk : k < W) (a : admissible w p = true)
    (hs : s ∈ Icc 0 1) (hr : HasDerivAt (f s) r x) :
    |r| ≤ k*(score w p:ℝ) := by
  let t := Real.arccos (1-2*s)
  have e : Real.cos t = 1-2*s := Real.cos_arccos (by linarith only [hs.2]) (by linarith only [hs.1])
  have eq (y : ℝ) := read_pair (c s t y e) hk
  have d := (differentiates W k t x p.1).add ((differentiates W k t x p.2).mul_const Complex.I)
  have u : HasDerivAt (fun y => carrier l t*(f s y:ℂ))
      (diff W k t x p.1+diff W k t x p.2*Complex.I) x := by
    simp_rw [←eq]
    exact d
  have b := congrArg norm (HasDerivAt.unique (hr.ofReal_comp.const_mul (carrier l t)) u)
  rw [norm_mul,carrier_unit,one_mul,Complex.norm_real,Real.norm_eq_abs] at b
  obtain ⟨q,v⟩ := Bool.and_eq_true_iff.mp a
  rw [b,score,Lane.total,Nat.cast_add,mul_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact add_le_add (diff_bound _ _ _ _ p.1 q) (diff_bound _ _ _ _ p.2 v)

theorem slope {n m : ℕ} {u : Piece n m} {e : Error} {s : ℝ}
    (f : u.FitsAll) (a : e.accepts u.J = true)
    (hs : s ∈ Icc 0 1) (x : ℝ) :
    |2*u.q 1 s x*u.q 2 s x-deriv (u.B s) x| ≤
      ((4*n+2:ℕ):ℝ)*(e.cap:ℝ)/(scaleA:ℝ)^2 := by
  have z : HasDerivAt (u.q 1 s) (u.q 2 s x) x := by
    unfold Piece.q Piece.ang
    rw [Arc.row_eq,Arc.row_eq]
    exact (u.a.drow 1 s x).div_const _
  have b : HasDerivAt (u.B s) (deriv (u.B s) x) x :=
    (field_deriv u.b s x).differentiableAt.hasDerivAt
  have d : HasDerivAt (fun y => (scaleA:ℝ)^2*(u.q 1 s y^2-u.B s y))
      ((scaleA:ℝ)^2*(2*u.q 1 s x*u.q 2 s x-deriv (u.B s) x)) x :=
    (((z.pow 2).sub b).const_mul _).congr_deriv (by norm_num)
  obtain ⟨v,h⟩ := Bool.and_eq_true_iff.mp a
  have g := rate f.square_code (by unfold stride;omega) (w:=e.w) v hs d
  have pos := pow_pos scale_pos 2
  rw [abs_mul,abs_of_pos pos,mul_comm] at g
  exact (le_div_iff₀ pos).mpr (g.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (of_decide_eq_true h)) (by positivity)))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Band.slope
