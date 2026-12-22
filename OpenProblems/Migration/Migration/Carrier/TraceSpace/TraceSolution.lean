import Migration.Carrier.TraceSpace.LiftedData

/-! # Combining the nonzero initial lift with a correction in both time norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable (p : Seed l N L R φ u A) (n : 0 < N) (h : Range L R δ) (z : Bounded N 4 Z K)
  (s : 16*(δ*K) ≤ 1/2) (c : ChangeBound K C) (k : 65*A ≤ δ)

variable (o : StrongSolve l N 1 L μ (coeff Z) T B H) (m : 0 ≤ μ)
  (x : Joint N 1 R f M) (y : Joint N 1 R g M) (d : Joint N 1 R (f-g) D)

def combined (H B : ℝ) := H+64*B

theorem twice_updated (Z : BaseJet a b) (r : Classical 4 u) (t : Classical 4 v) :
    update (update Z u) v = update Z (u+v) := by
  simp only [update,jet_add r t (i:=1) (by decide),jet_add r t (i:=2) (by decide),
    jet_add r t (i:=3) (by decide),jet_add r t (i:=4) le_rfl,add_assoc]

include p n h o x
include m in
theorem sum_close :
    Close N L R (u + adjusted μ T f) (65*A + swell a b μ * (combined H B*M)) := by
  refine (p.close n h.one h.ratio).add ?_ p.regular
    (adjusted_classical o.toLinearSolve x.cap)
  intro i k
  rw [adjusted,factor_jet μ (o.regular x.cap) (by omega),mul_comm]
  exact (((o.size x).graded n h.one h.ratio k).smooth h.ratio.le (factor_bound N 4 m)).enlarge
    (le_of_eq (by unfold combined swell; ring))

include y d
theorem sum_apart :
    Apart N L R (factor (-μ)) (u+adjusted μ T f) (u+adjusted μ T g) (combined H B*D) := by
  intro i k
  rw [jet_add p.regular (adjusted_classical o.toLinearSolve x.cap) (by omega),
    jet_add p.regular (adjusted_classical o.toLinearSolve y.cap) (by omega),
    add_sub_add_left_eq_sub,weighted_jet o.toLinearSolve x.cap y.cap (by omega)]
  exact ((o.change x y d).graded n h.one h.ratio k).enlarge (le_of_eq (by unfold combined; ring))

end

/-! ## Compression for an arbitrary nonzero starting error -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable (p : Seed l N L R φ u A) (n : 0 < N) (h : Range L R δ) (z : Bounded N 4 Z K)
  (s : 16*(δ*K) ≤ 1/2) (c : ChangeBound K C) (k : 65*A ≤ δ)

variable (o : StrongSolve l N 1 L μ (coeff Z) T B H) (m : 0 ≤ μ)
  (x : Joint N 1 R f M) (y : Joint N 1 R g M) (d : Joint N 1 R (f-g) D)

variable (small : 65*A + swell a b μ * (combined H B*M) ≤ δ)
  (contract : C*(L⁻¹+δ)*combined H B ≤ 1/2)

def traceMap (L μ : ℝ) (V u : Wiener.Field a b) (Z : BaseJet a b) (T : Action a b) :=
  forcing μ (coeff Z) (shiftedVelocity L V u) (update Z u) T

include p n h z s c o m small contract
theorem trace_compresses (V : Wiener.Field a b) :
    Compresses N 1 R (traceMap L μ V u Z T) M := by
  intro f g D x y d
  have e := c h z s (factor_star (-μ)) ((sum_close p n h o m x).enlarge small)
    ((sum_close p n h o m y).enlarge small) (sum_apart p n h o x y d)
  rw [traceMap,Corrector.forcing_difference,
    twice_updated _ p.regular (adjusted_classical o.toLinearSolve x.cap),
    twice_updated _ p.regular (adjusted_classical o.toLinearSolve y.cap)]
  apply e.neg.enlarge h.ratio.le
  linarith [mul_le_mul_of_nonneg_right contract d.nn]

omit small contract
include k
theorem trace_origin (v₀ : Joint N 1 R (original V Z) A) (c₀ : 0 ≤ C) :
    Joint N 1 R (traceMap L μ V u Z T 0) (overhead K C*A) := by
  rw [traceMap,forcing,adjusted_zero o.toLinearSolve,update_zero,← original_eq]
  exact ((seed_residual p n h z s c k v₀ c₀).mul_left (weight_bound N 1 m)).neg.enlarge
    h.ratio.le (one_mul _).le

end

/-! ## An exact classical perturbation with small trace and integrated derivatives -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable (p : Seed l N L R φ u A) (n : 0 < N) (h : Range L R δ) (z : Bounded N 4 Z K)
  (s : 16*(δ*K) ≤ 1/2) (c : ChangeBound K C) (k : 65*A ≤ δ)

variable (o : StrongSolve l N 1 L μ (coeff Z) T B H) (m : 0 ≤ μ)
  (x : Joint N 1 R f M) (y : Joint N 1 R g M) (d : Joint N 1 R (f-g) D)

variable (small : 65*A + swell a b μ * (combined H B*M) ≤ δ)
  (contract : C*(L⁻¹+δ)*combined H B ≤ 1/2)

theorem Size.add (p : Size N L R u A B) (q : Size N L R v H D)
    (u₀ : Classical 4 u) (v₀ : Classical 4 v) : Size N L R (u+v) (A+H) (B+D) := by
  refine ⟨p.trace.add q.trace,?_⟩
  intro i k
  rw [jet_add u₀ v₀ k,mul_add]
  exact (p.jets _ k).add (q.jets _ k)

structure Solution (l : a ≤ b) (N : ℤ) (L R : ℝ) (φ : ℝ → ℂ)
    (Z : BaseJet a b) (V u : Wiener.Field a b) (A B : ℝ) : Prop where
  size : Size N L R u A B
  regular : Classical 4 u
  initial : ∀ x, u (⟨a,left_mem_Icc.mpr l⟩,x) = φ x
  positive : ∀ y, (update Z u).z y ≠ 0
  equation : Time l u (-original V (update Z u))

include o x m
theorem adjusted_size :
    Size N L R (adjusted μ T f) (swell a b μ*(H*M)) (swell a b μ*(B*M)) := by
  have t := o.size x
  refine ⟨(factor_bound N 1 m).mul t.trace,?_⟩
  intro i k
  rw [adjusted,factor_jet μ (o.regular x.cap) k,mul_left_comm]
  exact (t.jets i k).mul_left (factor_bound N 1 m)

include p n h z s small
theorem fixed_solution (e : traceMap L μ V u Z T f = f) :
    Solution l N L R φ Z V (u+adjusted μ T f)
      (A+swell a b μ*(H*M)) (A+swell a b μ*(B*M)) := by
  have v := adjusted_classical o.toLinearSolve x.cap
  have j := (sum_close p n h o m x).enlarge small
  refine ⟨p.size.add (adjusted_size o m x) p.regular v,p.regular.add v,?_,
    j.regular z h.ratio.le s,?_⟩
  · intro y
    rw [Pi.add_apply,p.initial,adjusted_start o.toLinearSolve x.cap,add_zero]
  unfold traceMap at e
  have b := p.equation.add (fixed_equation o.toLinearSolve x.cap e)
  rw [twice_updated Z p.regular v] at b
  convert b using 1
  unfold original shiftedVelocity
  abel

end

/-! ## Solve the geometric equation at the same initial position by contraction -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable (p : Seed l N L R φ u A) (n : 0 < N) (h : Range L R δ) (z : Bounded N 4 Z K)
  (s : 16*(δ*K) ≤ 1/2) (c : ChangeBound K C) (k : 65*A ≤ δ)

variable (o : StrongSolve l N 1 L μ (coeff Z) T B H) (m : 0 ≤ μ)
  (x : Joint N 1 R f M) (y : Joint N 1 R g M) (d : Joint N 1 R (f-g) D)

variable (small : 65*A + swell a b μ * (combined H B*M) ≤ δ)
  (contract : C*(L⁻¹+δ)*combined H B ≤ 1/2)

include p n h z s c k o m small contract
theorem trace_solve (v₀ : Joint N 1 R (original V Z) A) (c₀ : 0 ≤ C)
    (u₀ : overhead K C*A ≤ M/2) :
    ∃ v, Solution l N L R φ Z V v (A+swell a b μ*(H*M)) (A+swell a b μ*(B*M)) := by
  obtain ⟨f,t,e⟩ := Compresses.solve h.ratio n
    (trace_compresses p n h z s c o m small contract V)
    ((trace_origin p n h z s c k o m v₀ c₀).enlarge h.ratio.le u₀)
  exact ⟨_,fixed_solution p n h z s o m t small e⟩

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.sum_close
#print axioms MigrationGeometry.Carrier.TraceSpace.sum_apart
#print axioms MigrationGeometry.Carrier.TraceSpace.trace_compresses
#print axioms MigrationGeometry.Carrier.TraceSpace.trace_origin
#print axioms MigrationGeometry.Carrier.TraceSpace.fixed_solution
#print axioms MigrationGeometry.Carrier.TraceSpace.trace_solve
