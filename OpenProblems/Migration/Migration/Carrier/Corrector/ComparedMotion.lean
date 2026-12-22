import Migration.Carrier.Corrector.PhysicalDynamics

/-! # Period, regularity, initial placement and the pointwise normal law -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Correction l N j (penalize (base X G) κ) (velocity X) u M)

variable (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

open Terminal
theorem spatial_raise {v : ℝ → ℂ} (d : ContDiff ℝ i v)
    (h : ∀ m ≤ i, Spatial j (iteratedDeriv m v) M) : Spatial (j+i) v M := by
  induction i generalizing v with
  | zero => simpa using h 0 le_rfl
  | succ i ih =>
    have e : Differentiable ℝ v := d.differentiable (by simp)
    have c : ContDiff ℝ i (deriv v) := Fourth.lower (by simpa using d)
    have b : ∀ x, ‖v x‖ ≤ M := by
      intro x
      simpa using (h 0 (by omega)).bound 0 (Nat.zero_le j) x
    have z := Spatial.step e b (ih c (fun m k => by
      rw [← iteratedDeriv_succ']; exact h _ (Nat.succ_le_succ k)))
    simpa only [max_self,Nat.add_assoc] using z

variable {D : BaseJet a b} (q : Correction l N j D V u M)
include q

theorem Correction.spatial (τ : Icc a b) :
    Spatial (j+4) (Terminal.slice u τ) M :=
  spatial_raise (i:=4) (q.regular τ) (fun _ k => cap_spatial (q.bounds _ k) τ)

theorem Correction.period (n : 0 < N) (τ : Icc a b) :
    Function.Periodic (Terminal.slice u τ) ((N:ℝ)*(2*π)) := by
  have h := q.bounds 0 (by decide)
  rw [zero_jet] at h
  exact (field_regular n h).2 τ

theorem Correction.joint (n : 0 < N) (k : i ≤ 4) :
    Continuous (Damped.jet i u) := (field_regular n (q.bounds _ k)).1

theorem Correction.starting (X : ℝ → ℝ → ℂ) : deform l X u a = X a := by
  have e : atTime l u a = 0 := by
    funext x
    exact (atTime_eq l u ⟨a,left_mem_Icc.mpr l⟩ x).trans (q.start x)
  rw [deform,e,add_zero]

end

/-! ## A comparison with the actual normal motion at the same initial placement -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Correction l N j (penalize (base X G) κ) (velocity X) u M)

variable (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

open Terminal
variable {Y : ℝ → ℝ → ℂ}

structure Compared (a b : ℝ) (N : ℤ) (j : ℕ) (κ : ℝ) (X Y : ℝ → ℝ → ℂ) (M : ℝ) : Prop where
  initial : Y a = X a
  closed : ∀ t ∈ Icc a b, Function.Periodic (Y t) ((N:ℝ)*(2*π))
  space : ∀ t ∈ Icc a b, ContDiff ℝ (↑(j+4:ℕ)) (Y t)
  speed : ∀ t ∈ Icc a b, ∀ x, deriv (Y t) x ≠ 0
  time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => Y s x) t
  law : ∀ t ∈ Ioo a b, ∀ x, normalDefect Y t x = κ*Flow.curvature (Y t) x
  distance : ∀ t ∈ Icc a b, Spatial (j+4) (Y t-X t) M
  fourier : ∀ i ≤ 4, Cap N j (Damped.jet i (fun p : Cylinder a b => Y p.1 p.2-X p.1 p.2)) M

include p m
theorem Correction.compared (n : 0 < N)
    (s : ∀ t ∈ Icc a b, ContDiff ℝ (↑(j+4:ℕ)) (X t))
    (c : ∀ t ∈ Icc a b, Function.Periodic (X t) ((N:ℝ)*(2*π))) :
    Compared a b N j κ X (deform l X u) M := by
  have k (t) (h : t ∈ Icc a b) : ContDiff ℝ 4 (X t) :=
    (s t h).of_le (by exact_mod_cast (show 4 ≤ j+4 by omega))
  have e (t) (h : t ∈ Icc a b) :
      deform l X u t - X t = Terminal.slice u ⟨t,h⟩ := by
    exact (congrArg (fun y => y-X t) (deform_slice l X u ⟨t,h⟩)).trans
      (add_sub_cancel_left _ _)
  refine ⟨p.starting X,?_,?_,fun t h => p.nonzero k ⟨t,h⟩,?_,p.normal k m,?_,?_⟩
  · intro t h
    exact (deform_slice l X u ⟨t,h⟩).symm ▸ ((c t h).add (p.period n ⟨t,h⟩))
  · intro t h
    rw [show deform l X u t = _ from deform_slice l X u ⟨t,h⟩]
    exact (s t h).add (p.spatial ⟨t,h⟩).smooth
  · intro t h x
    exact (p.time m ⟨t,Ioo_subset_Icc_self h⟩ h x).differentiableAt
  · intro t h
    rw [e t h]
    exact p.spatial _
  intro i h
  rw [show (fun y : Cylinder a b => deform l X u y.1 y.2-X y.1 y.2) = u from
    funext fun y => congrFun (e y.1 y.1.property) y.2]
  exact p.bounds _ h

end

/-! ## One estimate for the free motion and a common interval of penalties -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

open Modulation Reconstruction Release
variable {κ t x ξ : ℝ} {X : ℝ → ℝ → ℂ} {γ : ℝ → ℂ}

variable {G : Cylinder a b → ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Correction l N j (penalize (base X G) κ) (velocity X) u M)

variable (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

open Terminal
variable {Y : ℝ → ℝ → ℂ}


variable (p₀ : Corrects S j α K δ H) (n : 0 < N) (r : Icc a b ⊆ Icc 0 S)
  (s₀ : ∀ t ∈ Icc a b, ContDiff ℝ (↑(j+4:ℕ)) (X t))
  (c₀ : ∀ t ∈ Icc a b, Function.Periodic (X t) ((N:ℝ)*(2*π)))
  (z : Bounded N j (base X G) K)
  (d₀ : Cap N j (coeff (base X G) - material α N) δ)
  (v₀ : Cap N j (original (velocity X) (base X G)) M)

include p₀ n r s₀ c₀ z d₀ v₀ m
theorem compare_penalty (l : a ≤ b) (h : |κ| ≤ 1) (y : M+|κ| *K^3 ≤ δ) :
    ∃ Y, Compared a b N j κ X Y (H*(M+|κ| *K^3)) := by
  obtain ⟨u,q⟩ := p₀ l r n (z.penalize h) d₀ (penalty_price z rfl v₀ κ) y
  exact ⟨deform l X u,q.compared m n s₀ c₀⟩

theorem compare_free (l : a ≤ b) (y : M ≤ δ) :
    ∃ Y, Compared a b N j 0 X Y (H*M) := by
  have u := compare_penalty m p₀ n r s₀ c₀ z d₀ v₀ l
    (by norm_num : |(0:ℝ)| ≤ 1) (by simpa)
  simpa using u

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.Correction.spatial
#print axioms MigrationGeometry.Carrier.Corrector.Correction.starting
#print axioms MigrationGeometry.Carrier.Corrector.Correction.compared
#print axioms MigrationGeometry.Carrier.Corrector.compare_penalty
#print axioms MigrationGeometry.Carrier.Corrector.compare_free
