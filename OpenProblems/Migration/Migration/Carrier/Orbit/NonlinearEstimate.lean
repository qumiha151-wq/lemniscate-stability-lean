import Migration.Carrier.Orbit.UniformFields

/-! # The uniform nonlinear estimate for the actual coupled right inverse -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

def layer (N : ℤ) (j : ℕ) (R : Section a b) (δ : ℝ) :=
  ∀ m, Coupled N j (rateOf N m) (project m R) δ

def input (Y : ℝ → ℝ → ℂ) (N : ℤ) (W : Section a b)
    (i : Bool) (y : Cylinder a b) : Wiener.Polynomial.Data :=
  let p := point N y.1 y.2
  ⟨y.2,Modulation.factor Y p,‖(sample Y p).z‖,W i y⟩

def error (Y : ℝ → ℝ → ℂ) (N : ℤ) (W : Section a b) : Pair a b :=
  fun i y => Wiener.Polynomial.output (input Y N W i y)

def total (S : Solver D N a b j C L J) (R : Section a b) (P : Pair a b) :=
  start Y a b N + R + trace S P

def equation (S : Solver D N a b j C L J) (R : Section a b) (P : Pair a b) :=
  error Y N (total S R P)

def testPath (S : Solver D N a b j C L J) (R : Section a b) (P Q : Pair a b) :
    Wiener.Slot → Section a b
  | .path r => start Y a b N + r • trace S (P-Q)
  | .left => total S R P
  | .right => total S R Q

def window (a b : ℝ) (j : ℕ) (n : 0 < N) (u : 0 ≤ δ) (v : δ ≤ 1) (w : 0 ≤ d) : Wiener.Window :=
  ⟨a,b,N,j,δ,d,n,u,v,w⟩

def tested (S : Solver D N a b j C L J) (R : Section a b) (P Q : Pair a b) :=
  fun s => input Y N (testPath S R P Q s)

theorem test_base (P Q : Pair a b) (R : Section a b) :
    testPath S R P Q (.path 0) = start Y a b N := by
  simp [testPath]

theorem test_diff (p : Strong N j P M) (q : Strong N j Q M) (R : Section a b) :
    testPath S R P Q .left - testPath S R P Q .right = trace S (P-Q) := by
  rw [testPath,testPath,total,total,add_sub_add_left_eq_sub,trace_sub S p q]

theorem polynomial_tangent (h : Strong N j (P-Q) d) (R : Section a b) :
    Wiener.Tangent (fun s => error Y N (testPath S R P Q s)) (re (P-Q)) := by
  intro i y
  exact (closed_derivative S i (each_cap S.positive i h) y).ofReal_comp

end

/-! ## Affine tests of the five fields satisfy the required differences -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable (H : Bounds S K) (r : layer N j R δ) (l : M ≤ δ)
  (p : Strong N j P M) (q : Strong N j Q M) (z : Strong N j (P-Q) d)

theorem axis_tangent (m : Fin 5) (p : Strong N j P M) (q : Strong N j Q M)
    (R : Section a b) :
    Wiener.Tangent (fun s => project m (testPath S R P Q s))
      (project m (testPath S R P Q .left) - project m (testPath S R P Q .right)) := by
  rw [← project_sub,test_diff S p q]
  intro i y
  let T := component m
  let x := start Y a b N i y
  let v := trace S (P-Q) i y
  change HasDerivAt (fun t : ℝ => T (x + t • v)) (T v) 0
  simp only [map_add,map_smul,Complex.real_smul]
  exact (path_d (T x) (T v) 0)

include H r l p

theorem endpoint_bound :
    Coupled N j (rateOf N m) (project m (total S R P) - project m (start Y a b N)) ((K+1)*δ) := by
  rw [total,project_add,project_add]
  rw [show ∀ X Y Z : Pair a b, X+Y+Z-X = Y+Z by intros; abel]
  have k := zero_le_one.trans H.one
  exact ((r m).add (H.operation p m)).enlarge S.positive (rate_nn S.positive _)
    (by linarith [mul_le_mul_of_nonneg_left l k])

include q z

theorem axis_test :
    Secant N j (rateOf N m) δ d (fun s => project m (testPath S R P Q s)) (K+1) := by
  have n := S.positive
  have u := rate_nn n m
  refine Secant.affine n u (p.nn.trans l) z.nn ?_ ?_ ?_ ?_ (axis_tangent S m p q R)
  · rw [test_base]
    exact (H.base m).enlarge n u (by linarith)
  · rw [test_base]
    exact endpoint_bound S m H r l p
  · rw [test_base]
    exact endpoint_bound S m H r l q
  rw [← project_sub,test_diff S p q]
  exact (H.operation z m).enlarge n u (mul_le_mul_of_nonneg_right (by linarith) z.nn)

end

/-! ## The actual moving fields meet all hypotheses of the polynomial estimate -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

variable {R : Section a b} {d : ℝ}

variable (H : Bounds S K) (r : layer N j R δ) (l : M ≤ δ)
  (p : Strong N j P M) (q : Strong N j Q M) (z : Strong N j (P-Q) d)

include H r l p q z

theorem ready (v : δ ≤ 1) :
    Wiener.Polynomial.Ready (window a b j S.positive (p.nn.trans l) v z.nn)
      (tested S R P Q) (K+1) := by
  have c (m : Fin 5) := Secant.const ((H.fixedPart m).raise S.positive
    (show K ≤ K+1 by linarith)) (p.nn.trans l) z.nn S.positive zero_le_one
  have e (m) := axis_test S m H r l p q z
  exact ⟨c 0,c 1,c 2,c 3,c 4,e 0,e 1,e 2,e 3,e 4⟩

omit H r l p q z in
theorem nonlinear_estimate (k : 1 ≤ K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {N a b j C L J δ M d} (S : Solver D N a b j C L J),
      Bounds S K → ∀ {R : Section a b}, layer N j R δ → δ ≤ 1 → M ≤ δ →
      ∀ {P Q}, Strong N j P M → Strong N j Q M → Strong N j (P-Q) d →
      Strong N j (equation S R P - equation S R Q - re (P-Q)) (U*δ*d) := by
  obtain ⟨U,u,h⟩ := Wiener.Polynomial.secant_bound (show 0 ≤ K+1 by linarith)
  refine ⟨U,u,?_⟩
  intro N a b j C L J δ M d S H R r v l P Q p q z
  exact h _ _ (ready S H r l p q z v) _ (polynomial_tangent S z R)

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.test_diff
#print axioms MigrationGeometry.Carrier.Orbit.polynomial_tangent
#print axioms MigrationGeometry.Carrier.Orbit.axis_tangent
#print axioms MigrationGeometry.Carrier.Orbit.endpoint_bound
#print axioms MigrationGeometry.Carrier.Orbit.axis_test
#print axioms MigrationGeometry.Carrier.Orbit.ready
#print axioms MigrationGeometry.Carrier.Orbit.nonlinear_estimate
