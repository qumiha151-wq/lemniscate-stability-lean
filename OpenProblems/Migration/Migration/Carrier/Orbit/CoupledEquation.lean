import Migration.Carrier.Orbit.NonlinearEstimate

/-! # One common nonlinear solve and its application to the moving background -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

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

def Safe (Y : ℝ → ℝ → ℂ) (N : ℤ) (W : Section a b) : Prop :=
  ∀ i y, let z := Modulation.factor Y (point N y.1 y.2)
    ‖((W i y).1-z)*z⁻¹‖ ≤ 1/18

theorem each_weak (k : Bool) (h : Weak N j P M) : Cap N j (P k) M := by
  cases k
  · simpa only [one_mul] using h.base
  exact h.total

include H r l p in
theorem preserve (t : (K+1)*δ*K ≤ 1/18) : Safe Y N (total S R P) := by
  intro i y z
  have e : Weak N j (project 0 (total S R P) - project 0 (start Y a b N)) ((K+1)*δ) :=
    endpoint_bound S 0 H r l p
  have u := ((each_weak i e).mul (each_weak i (H.fixedPart 1))).point y
  exact u.trans t

theorem small_radius {U K : ℝ} (h : 0 ≤ U) (k : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ U*δ ≤ 1/2 ∧ (K+1)*δ*K ≤ 1/18 := by
  have p := zero_lt_one.trans_le k
  let c := 1+2*U+18*(K+1)*K
  have g : 0 < c := by unfold c; positivity
  refine ⟨c⁻¹,by positivity,inv_le_one_of_one_le₀ ?_,?_,?_⟩
  · unfold c
    linarith [show 0 ≤ 18*(K+1)*K by positivity]
  · rw [← div_eq_mul_inv,div_le_iff₀ g]
    unfold c
    linarith [show 0 ≤ 18*(K+1)*K by positivity]
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ g]
  unfold c
  linarith

end

/-! ## A simultaneous solution of the moving equation for any small release with small residual -/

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

theorem real_error (P : Pair a b) (R : Section a b) :
    re (equation S R P) = equation S R P := by
  funext i y
  exact congrArg Complex.ofReal (Complex.ofReal_re _)

theorem equation_zero (R : Section a b) :
    equation S R 0 = error Y N (start Y a b N + R) := by
  rw [equation,total,trace_zero,add_zero]

theorem simultaneous (D : Background Y A B) (k : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {N a b j C L J M} (S : Solver D N a b j C L J),
      Bounds S K → ∀ {R : Section a b}, layer N j R δ → M ≤ δ →
      Strong N j (error Y N (start Y a b N + R)) (M/2) →
      ∃ P, Strong N j P M ∧ re P = P ∧ equation S R P = 0 ∧ Safe Y N (total S R P) := by
  obtain ⟨U,u,c⟩ := nonlinear_estimate (D:=D) k
  obtain ⟨δ,w,v,t,g⟩ := small_radius u k
  refine ⟨δ,w,v,?_⟩
  intro N a b j C L J M S H R r l e
  rw [← equation_zero S] at e
  have a : ∀ {P Q d}, Strong N j P M → Strong N j Q M → Strong N j (P-Q) d →
      Strong N j (equation S R P - equation S R Q - re (P-Q)) (d/2) := by
    intro P Q d p q z
    exact (c S H r v l p q z).grow S.positive (by linarith [mul_le_mul_of_nonneg_right t z.nn])
  obtain ⟨P,p,s,h⟩ := real_equation S.positive (fun P => real_error S P R) e a
  exact ⟨P,p,s,h,preserve S H r l p g⟩

end

/-! ## The moving background enters the contraction with a bound of order inverse period -/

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

include n in
theorem empty_layer (j : ℕ) (v : 0 ≤ δ) : layer N j (0 : Section a b) δ := by
  intro m
  have e : project m (0 : Section a b) = 0 := by
    funext i y
    exact map_zero _
  rw [e]
  exact (Coupled.zero N j _).enlarge n (rate_nn n m) v

include S in
theorem base_value (i : Bool) (y : Cylinder a b) :
    error Y N (start Y a b N) i y = errorField Y (N:ℝ)⁻¹ y.1 y.2 := by
  have n := S.positive
  have v : (N:ℝ)⁻¹ ≠ 0 := by positivity
  exact congrArg Complex.ofReal ((Wiener.Polynomial.base D.control D.cycle D.follows S.small v
    (S.range y.1.property) y.2).trans (D.control.identity D.cycle D.follows S.small v
      (S.range y.1.property) y.2).symm)

include S in
theorem base_bound {w : ℤ → Paths a b} (u : 0 ≤ M)
    (e : Expansion N j w (errorField Y (N:ℝ)⁻¹) (M*(N:ℝ)⁻¹^2)) :
    Strong N j (error Y N (start Y a b N)) (M*(N:ℝ)⁻¹) := by
  have n := S.positive
  have t : error Y N (start Y a b N) =
      diagonal (fun y : Cylinder a b => errorField Y (N:ℝ)⁻¹ y.1 y.2) :=
    funext fun i => funext fun y => base_value S i y
  rw [t]
  exact Coupled.small_diag n ((Wiener.Bound.expansion e).enlarge (le_of_eq (by ring))) (by positivity)

theorem eventually_small (M : ℝ) (v : 0 < δ) :
    ∀ᶠ N : ℤ in atTop, 2*M*(N:ℝ)⁻¹ ≤ δ := by
  have t : Tendsto (fun N : ℤ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
  simpa only [mul_zero] using (t.const_mul (2*M)).eventually_le_const
    (show 2*M*0 < δ by simpa)

end

/-! ## Exact solutions of the polynomial equation with no added layer -/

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

theorem solve_background (D : Background Y A B) (j : ℕ) :
    ∃ C L J M : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ M ∧
    ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∀ {a b}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
      ∃ (S : Solver D N a b j C L J) (P : Pair a b),
        Strong N j P (M*(N:ℝ)⁻¹) ∧ re P = P ∧ equation S 0 P = 0 ∧ Safe Y N (total S 0 P) := by
  obtain ⟨C,L,J,T,c,l,u,t,w⟩ := D.solvers j
  obtain ⟨K,k,H⟩ := uniform_bounds D j c l
  obtain ⟨δ,v,_,f⟩ := simultaneous D k
  refine ⟨C,L,J,2*T,c,l,u,by positivity,?_⟩
  filter_upwards [w,eventually_small T v] with N g h
  refine ⟨g.1,?_⟩
  intro a b e
  obtain ⟨⟨S⟩,p,r⟩ := g.2 e
  refine ⟨S,f S (H S) (empty_layer S.positive j v.le) h ?_⟩
  rw [add_zero,show 2*T*(N:ℝ)⁻¹/2 = T*(N:ℝ)⁻¹ by ring]
  exact base_bound S t r

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.preserve
#print axioms MigrationGeometry.Carrier.Orbit.small_radius
#print axioms MigrationGeometry.Carrier.Orbit.simultaneous
#print axioms MigrationGeometry.Carrier.Orbit.base_value
#print axioms MigrationGeometry.Carrier.Orbit.base_bound
#print axioms MigrationGeometry.Carrier.Orbit.eventually_small
#print axioms MigrationGeometry.Carrier.Orbit.solve_background
