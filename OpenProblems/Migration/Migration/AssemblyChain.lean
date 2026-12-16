import Migration.AssemblyEdge

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- An interval of edges. Compatibility at its internal vertices is
encoded by a single boundary function. -/
def Chain (l r : ℕ) (x y : Boundary) := l ≤ r ∧ ∃ f : ℕ → Boundary,
    f l = x ∧ f r = y ∧ ∀ i, l ≤ i → i < r → Edge i (f i) (f (i+1))

variable {i l j r : ℕ} {x y z : Boundary}

theorem line (a : Edge i x y) : Chain i (i+1) x y := by
  refine ⟨by omega,fun t => if t=i then x else y,if_pos rfl,if_neg (by omega),?_⟩
  intro t u v
  obtain rfl : t=i := by omega
  change Edge t (if t=t then x else y) (if t+1=t then x else y)
  rw [if_pos rfl,if_neg (by omega)]
  exact a

theorem Chain.join (a : Chain l j x y) (b : Chain j r y z) : Chain l r x z := by
  obtain ⟨h,f,fl,fj,e⟩ := a
  obtain ⟨k,g,gj,gr,d⟩ := b
  let p := fun i => if i<j then f i else g i
  have low {i : ℕ} (t : i ≤ j) : p i = f i := by
    rcases t.eq_or_lt with rfl|u
    · simp [p,fj,gj]
    · exact if_pos u
  have high {i : ℕ} (t : j ≤ i) : p i = g i := if_neg (by omega)
  refine ⟨h.trans k,p,(low h).trans fl,(high k).trans gr,?_⟩
  intro i t u
  by_cases v : i<j
  · rw [low v.le,low (i:=i+1) (by omega)]
    exact e i t v
  · rw [high (i:=i) (by omega),high (i:=i+1) (by omega)]
    exact d i (by omega) u

theorem Chain.obtain_pieces {a : ℝ} (h : Chain 0 454 x y) (root : Seed.Root a) :
    ∃ (f : ℕ → Boundary) (u : ℕ → PieceData), f 0=x ∧ f 454=y ∧
      ∀ i ≤ 453, Valid a i (f i) (f (i+1)) (u i) := by
  obtain ⟨_,f,l,r,t⟩ := h
  have e (i : ℕ) : ∃ u, Valid a (min i 453) (f (min i 453)) (f (min i 453+1)) u :=
    t _ (Nat.zero_le _) (by omega) a root
  choose u g using e
  refine ⟨f,u,l,r,fun i hi => ?_⟩
  simpa only [min_eq_left hi] using g i

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.line
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.Chain.join
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.Chain.obtain_pieces
