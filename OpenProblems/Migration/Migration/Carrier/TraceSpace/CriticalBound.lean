import Migration.Carrier.TraceSpace.CurvatureProducts

/-! # A uniform critical Lipschitz estimate for the nonlinear geometric equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

structure Change (N : ℤ) (L R δ ρ : ℝ) (W : Wiener.Field a b)
    (i : ℕ) (x f g : Wiener.Field a b) : Prop where
  left : Graded N L R i (f-x) δ
  right : Graded N L R i (g-x) δ
  distance : Graded N L R i (W*(f-g)) ρ

structure Variation (N : ℤ) (L R δ ρ : ℝ) (W : Wiener.Field a b)
    (Z P Q : BaseJet a b) : Prop where
  slope : Change N L R δ ρ W 0 Z.z P.z Q.z
  second : Change N L R δ ρ W 1 Z.z₂ P.z₂ Q.z₂
  third : Change N L R δ ρ W 2 Z.z₃ P.z₃ Q.z₃
  fourth : Change N L R δ ρ W 3 Z.z₄ P.z₄ Q.z₄
  tangent : P.tangent = Z.tangent ∧ Q.tangent = Z.tangent
  penalty : P.penalty = Z.penalty ∧ Q.penalty = Z.penalty

theorem Change.test (p : Change N L R δ ρ W i x f g) (q : Cap N 4 x K) (v : 1 ≤ K)
    (e : i ≠ 3) : TripleTest N L R δ ρ W i x f g K := by
  have t {f : Wiener.Field a b} {B : ℝ} (d : Graded N L R i f B) :
      Touched N L R δ i f (K*B) := by
    refine ⟨mul_nonneg q.nn d.nn,?_⟩
    rw [saving,if_neg e,mul_one]
    exact d.enlarge (le_mul_of_one_le_left d.nn v)
  exact ⟨q,t p.left,t p.right,t p.distance⟩

def slopeCost (K : ℝ) := K + 2*K^2 + (K+16*(2*K^2))^2

theorem slope_le (K : ℝ) : K ≤ slopeCost K := by
  unfold slopeCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end

/-! ## A single constant for the inverse slope and its weighted variations -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

variable (h : Range L R δ) (d : Bounded N 4 Z K) (v : Variation N L R δ ρ W Z P Q)
  (s : 16*(δ*K) ≤ 1/2)

include h d v s
theorem inverse_test :
    TripleTest N L R δ ρ W 0 Z.z⁻¹ P.z⁻¹ Q.z⁻¹ (slopeCost K) := by
  obtain ⟨p,e⟩ := v.slope.left.perturb h.ratio.le d.inv d.unit s
  obtain ⟨q,g⟩ := v.slope.right.perturb h.ratio.le d.inv d.unit s
  have k := d.inv.nn
  have a := h.nonnegative
  have b := v.slope.distance.nn
  have t : 0 ≤ slopeCost K := k.trans (slope_le K)
  have z := mul_nonneg t a
  have u : 2*(δ*K)*K ≤ slopeCost K * δ := by
    unfold slopeCost
    linarith [mul_nonneg k a,mul_nonneg (sq_nonneg (K+16*(2*K^2))) a]
  refine ⟨d.inv.enlarge (slope_le K),⟨z,?_⟩,⟨z,?_⟩,⟨mul_nonneg t b,?_⟩⟩
  · simpa [saving] using p.enlarge u
  · simpa [saving] using q.enlarge u
  have w := Graded.divisor_change h.ratio.le d.inv p q e g v.slope.distance
  simp only [saving,show (0:ℕ) ≠ 3 by decide,if_false,mul_one]
  apply w.enlarge
  have l : 2*(δ*K)*K ≤ 2*K^2 := by
    linarith [mul_le_mul_of_nonneg_right h.small (sq_nonneg K),sq_nonneg K]
  have i : K+16*(2*(δ*K)*K) ≤ K+16*(2*K^2) := by linarith
  rw [mul_assoc,← sq,mul_comm]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) i 2).trans ?_) b
  exact le_add_of_nonneg_left (by positivity)

theorem variation_tests : TestedData N L R δ ρ W Z P Q (slopeCost K) := by
  have r := v.slope.distance.nn
  have k := slope_le K
  refine ⟨(v.slope.test d.first d.one (by decide)).enlarge h k r,inverse_test h d v s,
    (v.second.test d.second d.one (by decide)).enlarge h k r,
    (v.third.test d.third d.one (by decide)).enlarge h k r,?_,?_⟩
  · rw [v.tangent.1,v.tangent.2]
    exact same h (d.tangent.enlarge k) r _
  rw [v.penalty.1,v.penalty.2]
  exact same h (d.penalty.enlarge k) r _

end

/-! ## Critical Lipschitz bound for the full nonlinear remainder -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

variable (h : Range L R δ) (d : Bounded N 4 Z K) (v : Variation N L R δ ρ W Z P Q)
  (s : 16*(δ*K) ≤ 1/2)

variable (p : Prices (slopeCost K) A) (e : star W = W)

include h d v s p e
theorem principal_difference :
    Joint N 1 R (W*((coeff P-coeff Z)*P.z₄-(coeff Q-coeff Z)*Q.z₄))
      (16*(A*δ*ρ) + (16*(A*ρ*δ) + L⁻¹*(A*ρ*K))) := by
  have t := (p h e v.slope.distance.nn (variation_tests h d v s)).1
  have l := t.left.plain h
  have z := t.change.plain h
  have u := (l.product h.ratio.le v.fourth.distance).joint h.ratio.le (by decide)
  have i := (z.product h.ratio.le v.fourth.right).joint h.ratio.le (by decide)
  have j := (z.smooth h.ratio.le d.fourth).subcritical h.ratio.le h.pos (by decide)
  rw [show W*((coeff P-coeff Z)*P.z₄-(coeff Q-coeff Z)*Q.z₄) =
    (coeff P-coeff Z)*(W*(P.z₄-Q.z₄)) + (W*(coeff P-coeff Q)*(Q.z₄-Z.z₄) +
      W*(coeff P-coeff Q)*Z.z₄) by ring]
  exact u.add (i.add j)

theorem critical_difference :
    Joint N 1 R (W*(remainderTerm (coeff Z) P-remainderTerm (coeff Z) Q))
      (A*(K+33)*(L⁻¹+δ)*ρ) := by
  have t := (p h e v.slope.distance.nn (variation_tests h d v s)).2
  have l := principal_difference h d v s p e
  have q := l.add (t.joint_change h le_rfl)
  unfold remainderTerm
  rw [show (coeff P-coeff Z)*P.z₄+lower P-((coeff Q-coeff Z)*Q.z₄+lower Q) =
    ((coeff P-coeff Z)*P.z₄-(coeff Q-coeff Z)*Q.z₄)+(lower P-lower Q) by abel,mul_add]
  apply q.enlarge h.ratio.le
  have a₀ := t.change.nn
  have k₀ := d.fourth.nn
  linarith [mul_nonneg a₀ (inv_nonneg.mpr h.pos.le),
    mul_nonneg (mul_nonneg a₀ k₀) h.nonnegative]

end

/-! ## An explicit smallness threshold for weighted differences of perturbed spatial jets -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

variable {Z : BaseJet a b}
def Close (N : ℤ) (L R : ℝ) (u : Wiener.Field a b) (δ : ℝ) :=
  ∀ i ≤ 3, Graded N L R i (jet (i+1) u) δ

def Apart (N : ℤ) (L R : ℝ) (W u v : Wiener.Field a b) (ρ : ℝ) :=
  ∀ i ≤ 3, Graded N L R i (W*(jet (i+1) u-jet (i+1) v)) ρ

theorem variation_update (Z : BaseJet a b) (p : Close N L R u δ) (q : Close N L R v δ)
    (t : Apart N L R W u v ρ) :
    Variation N L R δ ρ W Z (update Z u) (update Z v) := by
  have e (i : ℕ) (k : i ≤ 3) (x : Wiener.Field a b) :
      Change N L R δ ρ W i x (x+jet (i+1) u) (x+jet (i+1) v) := by
    constructor
    · rw [add_sub_cancel_left]; exact p i k
    · rw [add_sub_cancel_left]; exact q i k
    rw [add_sub_add_left_eq_sub]
    exact t i k
  exact ⟨e 0 (by decide) _,e 1 (by decide) _,e 2 (by decide) _,e 3 le_rfl _,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem Close.regular (p : Close N L R u δ) (d : Bounded N 4 Z K)
    (r : 0 ≤ R) (s : 16*(δ*K) ≤ 1/2) (y : Cylinder a b) : (update Z u).z y ≠ 0 := by
  have t : Graded N L R 0 ((update Z u).z-Z.z) δ := by
    simp only [update,add_sub_cancel_left]; exact p 0 (by decide)
  have a := (t.perturb r d.inv d.unit s).2
  intro e
  have v : (update Z u).z y * ((update Z u).z y)⁻¹ = 1 := congrFun a y
  simp [e] at v

def ChangeBound (K C : ℝ) :=
  ∀ {a b L R δ ρ : ℝ} {N : ℤ} {W u v : Wiener.Field a b} {Z : BaseJet a b},
    Range L R δ → Bounded N 4 Z K → 16*(δ*K) ≤ 1/2 → star W = W →
    Close N L R u δ → Close N L R v δ → Apart N L R W u v ρ →
    Joint N 1 R (W*(remainderTerm (coeff Z) (update Z u)-remainderTerm (coeff Z) (update Z v)))
      (C*(L⁻¹+δ)*ρ)

theorem critical_bound (k : 0 ≤ K) : ∃ C, 0 ≤ C ∧ ChangeBound K C := by
  obtain ⟨A,m,t⟩ := prices (k.trans (slope_le K))
  exact ⟨A*(K+33),by positivity,fun h d s e p q u =>
    critical_difference h d (variation_update _ p q u) s t e⟩

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Change.test
#print axioms MigrationGeometry.Carrier.TraceSpace.variation_tests
#print axioms MigrationGeometry.Carrier.TraceSpace.critical_difference
#print axioms MigrationGeometry.Carrier.TraceSpace.critical_bound
#print axioms MigrationGeometry.Carrier.TraceSpace.Close.regular
