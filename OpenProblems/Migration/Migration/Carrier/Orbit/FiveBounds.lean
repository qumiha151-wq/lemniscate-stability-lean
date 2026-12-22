import Migration.Carrier.Orbit.ClosedTrace

/-! # Four strong estimates and one weak estimate for the physical linear response -/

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

open ContinuousLinearMap in
def component : Fin 5 → Fields →L[ℝ] ℂ
  | 0 => fst _ _ _
  | 1 => (fst _ _ _).comp (snd _ _ _)
  | 2 => (fst _ _ _).comp ((snd _ _ _).comp (snd _ _ _))
  | 3 => (fst _ _ _).comp ((snd _ _ _).comp ((snd _ _ _).comp (snd _ _ _)))
  | 4 => (snd _ _ _).comp ((snd _ _ _).comp ((snd _ _ _).comp (snd _ _ _)))

def project (m : Fin 5) (W : Section a b) : Pair a b :=
  fun k y => component m (W k y)

theorem project_sub (m : Fin 5) (W Z : Section a b) :
    project m (W-Z) = project m W - project m Z :=
  funext fun _ => funext fun _ => map_sub _ _ _

theorem project_add (m : Fin 5) (W Z : Section a b) :
    project m (W+Z) = project m W + project m Z :=
  funext fun _ => funext fun _ => map_add _ _ _

def kernel (Y : ℝ → ℝ → ℂ) (m : Fin 5) (i : Column) (p : CellPoint) :=
  component m (vector Y i p)

theorem vanish (Y : ℝ → ℝ → ℂ) {m : Fin 5} (u : m ≠ 0)
    (v : steep i = true) : kernel Y m i = 0 := by
  rcases i with (⟨r,i⟩|i|i)
  · fin_cases r
    · funext y
      fin_cases m <;> first | contradiction | rfl
    all_goals contradiction
  all_goals contradiction

theorem kernel_coefficient (D : Background Y A B) (m : Fin 5) :
    Coefficient (Icc A B) D.δ (kernel Y m i) :=
  applied (fixed_coefficient (component m)) (vector_coefficient D i)

end

/-! ## All smooth cell kernels have uniform physical supremum bounds -/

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

def sampleField (a b : ℝ) (N : ℤ) (F : CellPoint → ℂ) : Field a b :=
  fun y => F (point N y.1 y.2)

def fixed (a b : ℝ) (N : ℤ) (F : CellPoint → ℂ) : Pair a b :=
  diagonal (sampleField a b N F)

include S in
theorem sample_weak {F : CellPoint → ℂ} (u : Uniform A B D.δ F j M) :
    Weak N j (fixed a b N F) M := by
  have n := S.positive
  obtain ⟨p,g⟩ := u S.small (by positivity) n S.clock.clock
  exact Coupled.diag (Bound.expansion g) n

theorem trace_projection (P : Pair a b) :
    project m (trace S P) = ∑ i, fixed a b N (kernel Y m i) * coordinate S P i := by
  funext k y
  simp only [project,trace,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Complex.real_smul,Pi.mul_apply,Pi.mul_apply]
  unfold coordinate re
  rw [Complex.ofReal_re,mul_comm]
  rfl

theorem kernels (D : Background Y A B) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m i, ∀ {N a b C L J}, Solver D N a b j C L J →
      Weak N j (fixed a b N (kernel Y m i)) K := by
  choose k g h using fun u : Fin 5 × Column => uniform_series (kernel_coefficient u.2 D u.1) j
  refine ⟨∑ u, k u,Finset.sum_nonneg (fun u _ => g u),?_⟩
  intro m i N a b C L J S
  exact (sample_weak S (h (m,i))).raise S.positive
    (Finset.single_le_sum (f:=k) (fun u _ => g u) (Finset.mem_univ (m,i)))

end

/-! ## Strong control of every positive spatial derivative of the frame and the time velocity -/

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

variable {K : ℝ} (h : 0 ≤ C) (v : 0 ≤ L)
  (u : ∀ m i, Weak N j (fixed a b N (kernel Y m i)) K)

def rateOf (N : ℤ) (m : Fin 5) : ℝ := if m = 0 then 1 else (N:ℝ)⁻¹

def liftCost (C L K : ℝ) := (Fintype.card Column:ℝ) * (2*K*price C L)

include h v

theorem liftCost_nn (w : 0 ≤ K) : 0 ≤ liftCost C L K := by
  have t := price_nn h v
  unfold liftCost
  positivity

include u

theorem term_bound (p : Strong N j P M) :
    Coupled N j (rateOf N m) (fixed a b N (kernel Y m i) * coordinate S P i)
      (2*K*(price C L*M)) := by
  unfold rateOf
  split
  · exact (u m i).mul (every_column S i h v p)
  next d =>
    cases r : steep i
    · exact (u m i).act S.positive (ordinary S i h v p r)
    have a : fixed a b N (kernel Y m i) = 0 := by
      rw [vanish i Y d r]
      rfl
    rw [a,zero_mul]
    have w := (u m i).nn
    have y := price_nn h v
    have z := p.nn
    exact (Coupled.zero N j _).grow S.positive (by positivity)

theorem five_bounds (p : Strong N j P M) :
    Coupled N j (rateOf N m) (project m (trace S P)) (liftCost C L K*M) := by
  rw [trace_projection]
  have e := Coupled.sum Finset.univ (K:=fun _ => 2*K*(price C L*M))
    (fun i _ => term_bound S i m h v u p)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  unfold liftCost
  convert e using 1
  ring

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.vanish
#print axioms MigrationGeometry.Carrier.Orbit.kernel_coefficient
#print axioms MigrationGeometry.Carrier.Orbit.trace_projection
#print axioms MigrationGeometry.Carrier.Orbit.kernels
#print axioms MigrationGeometry.Carrier.Orbit.five_bounds
