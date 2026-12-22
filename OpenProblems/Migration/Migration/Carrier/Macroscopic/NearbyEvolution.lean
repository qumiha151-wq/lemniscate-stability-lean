import Migration.Carrier.Macroscopic.TraceHandoff

/-! # The normal equation and first-order proximity with a nonzero initial displacement -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {u : Wiener.Field a b} {κ t : ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Solution l N L R φ (penalize (base X G) κ) (velocity X) u A B)
  (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

include d p
theorem deformed_speed (τ : Icc a b) (x : ℝ) :
    deriv (deform l X u τ) x ≠ 0 := by
  have w := p.positive (τ,x)
  rw [← deform_data d l p.regular] at w
  exact w


omit d p
include p m
theorem deformed_velocity (τ : Icc a b) (i : (τ:ℝ) ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => deform l X u s x)
      (dt X τ x-original (velocity X) (update (penalize (base X G) κ) u) (τ,x)) (τ:ℝ) := by
  have c := p.equation _ i x
  rw [atTime_eq,Pi.neg_apply] at c
  rw [sub_eq_add_neg]
  exact ((m τ i x).hasDerivAt.add c)

include d
theorem deformed_original (τ : Icc a b) (i : (τ:ℝ) ∈ Ioo a b) (x : ℝ) :
    original (velocity (deform l X u)) (penalize (base (deform l X u) G) κ) (τ,x) = 0 := by
  have h : velocity (deform l X u) (τ,x) =
      velocity X (τ,x)-original (velocity X) (update (penalize (base X G) κ) u) (τ,x) :=
    (deformed_velocity p m τ i x).deriv
  rw [deform_data d l p.regular]
  simp only [Corrector.original,Pi.add_apply] at h ⊢
  rw [h]
  abel

theorem deformed_law (t : ℝ) (i : t ∈ Ioo a b) (x : ℝ) :
    normalDefect (deform l X u) t x = κ*Flow.curvature (deform l X u t) x := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self i⟩
  have z := deformed_speed d p τ x
  have e := deformed_original d p m τ i x
  rw [measurement (τ,x) z] at e
  exact penalty_normal (deform_regular p.regular τ (d t τ.property)) z _ _ e

end

/-! ## One-derivative control of the actual regular motion, with finite higher norms -/

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {u : Wiener.Field a b} {κ t : ℝ}

variable (d : ∀ t ∈ Icc a b, ContDiff ℝ 4 (X t))
  (p : Solution l N L R φ (penalize (base X G) κ) (velocity X) u A B)
  (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)

open Terminal

def displacement (X Y : ℝ → ℝ → ℂ) : Wiener.Field a b := fun y => Y y.1 y.2-X y.1 y.2

structure NearMotion (a b : ℝ) (N : ℤ) (κ : ℝ) (X Y : ℝ → ℝ → ℂ) (A : ℝ) : Prop where
  closed : ∀ t ∈ Icc a b, Function.Periodic (Y t) ((N:ℝ)*(2*π))
  space : ∀ t ∈ Icc a b, ContDiff ℝ 5 (Y t)
  speed : ∀ t ∈ Icc a b, ∀ x, deriv (Y t) x ≠ 0
  time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => Y s x) t
  law : ∀ t ∈ Ioo a b, ∀ x, normalDefect Y t x = κ*Flow.curvature (Y t) x
  low : Cap N 1 (displacement (a:=a) (b:=b) X Y) A
  high : ∃ H, ∀ i ≤ 4, Cap N 1 (Damped.jet i (displacement (a:=a) (b:=b) X Y)) H

theorem NearMotion.distance (q : NearMotion a b N κ X Y A) (t : ℝ) (h : t ∈ Icc a b) :
    Spatial 1 (Y t-X t) A := cap_spatial q.low ⟨t,h⟩

theorem NearMotion.enlarge (q : NearMotion a b N κ X Y A) (w : A ≤ B) :
    NearMotion a b N κ X Y B :=
  { q with low := q.low.enlarge w }

include p
theorem initial_placement : deform l X u a = X a + φ := by
  have e : Damped.atTime l u a = φ :=
    funext fun x => (atTime_eq l u ⟨a,left_mem_Icc.mpr l⟩ x).trans (p.initial x)
  rw [deform,e]

include m
theorem deformed_motion (n : 0 < N) (r : 0 < R) (v : 1 ≤ L)
    (s : ∀ t ∈ Icc a b, ContDiff ℝ 5 (X t))
    (c : ∀ t ∈ Icc a b, Function.Periodic (X t) ((N:ℝ)*(2*π))) :
    NearMotion a b N κ X (deform l X u) A := by
  have k (t) (h : t ∈ Icc a b) : ContDiff ℝ 4 (X t) := (s t h).of_le (by norm_num)
  have j (i : ℕ) (t : i ≤ 4) : Cap N 1 (Damped.jet i u) (R*B) :=
    (p.size.jets i t).cap.enlarge (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left p.size.nonnegative (gain_small v i)) r.le)
  have e : displacement (a:=a) (b:=b) X (deform l X u) = u := by
    funext y
    simp only [displacement,deform,Pi.add_apply,atTime_eq,add_sub_cancel_left]
  refine ⟨?_,?_,fun t h => deformed_speed k p ⟨t,h⟩,?_,deformed_law k p m,
    by rw [e]; exact p.size.trace,by rw [e]; exact ⟨_,j⟩⟩
  · intro t h
    exact (deform_slice l X u ⟨t,h⟩).symm ▸
      ((c t h).add ((field_regular n p.size.trace).2 ⟨t,h⟩))
  · intro t h
    let τ := (⟨t,h⟩ : Icc a b)
    rw [show deform l X u t = _ from deform_slice l X u τ]
    exact (s t h).add (spatial_raise (i:=4) (p.regular τ)
      (fun i w => cap_spatial (j i w) τ)).smooth
  intro t h x
  exact (deformed_velocity p m ⟨t,Ioo_subset_Icc_self h⟩ h x).differentiableAt

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.deformed_law
#print axioms MigrationGeometry.Carrier.Macroscopic.deformed_motion
#print axioms MigrationGeometry.Carrier.Macroscopic.NearMotion.distance
