import Migration.TimeDataSample

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ}

theorem away (a : Coeff m) {s : ℝ} (hs : s ∈ Icc 0 1) {δ : ℝ}
    (h : (spread a:ℝ)+unit*δ < |(a 0:ℝ)|) : δ < |eval a unit s| := by
  have e := abs_sub_le (a 0:ℝ) (data a s) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at e
  rw [eval,abs_div,abs_of_pos unit_pos,lt_div_iff₀ unit_pos]
  linarith only [e,oscillation a hs,h]

theorem constant_jet {p : Piece n m} {c s : ℝ} (h : ∀ x y, p.F c s x = p.F c s y) :
    iteratedDeriv 1 (p.F c s) 0 = 0 := by
  rw [show p.F c s = fun _ => p.F c s 0 from funext (fun x => h x 0)]
  simp [iteratedDeriv_succ]

theorem constant_angle {p : Piece n m} {c s : ℝ} (o : p.a.odd)
    (h : ∀ x y, p.F c s x = p.F c s y) : p.ang s 0 = 0 := by
  have t := h (0+Real.pi) 0
  simp only [Piece.F,Arc.angle,Arc.pure,p.a.reflected o,Real.sin_add_pi,Real.sin_zero,neg_zero,
    mul_zero,sub_zero,neg_div] at t
  unfold Piece.ang Arc.pure
  linarith only [t]

theorem regular {p : Piece n m} {c δ : ℝ} {a b : Coeff (p.a.tail.length+1)}
    (sz : 0 < p.S) (o : p.a.odd) (sh : p.Shift c δ)
    (q : sample p.a 0 a = true) (v : sample p.a 1 b = true)
    (g : (spread a:ℝ) < |(a 0:ℝ)| ∨ (spread b:ℝ)+unit*δ < |(b 0:ℝ)|) :
    p.Regular c := by
  refine ⟨sz,o,fun s hs => ?_⟩
  by_contra! h
  rcases g with g|g
  · have z := away a hs (δ:=0) (by simpa using g)
    have y := jet_value (p:=p) q s
    rw [Piece.q,iteratedDeriv_zero,constant_angle o h] at y
    rw [←y,abs_zero] at z
    exact lt_irrefl _ z
  · have z := away b hs g
    have y := sh.diff hs (by decide : 0 < 1) 0
    rw [constant_jet h,zero_sub,abs_neg,jet_value (p:=p) v] at y
    exact z.not_ge y

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.away
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.constant_jet
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.constant_angle
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.regular
