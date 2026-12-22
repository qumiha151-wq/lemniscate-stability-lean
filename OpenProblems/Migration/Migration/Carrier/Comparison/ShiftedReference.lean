import Migration.Carrier.Comparison.ExactAlignment

/-! # The shifted motion retains all leading and error estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Terminal
variable {F G : ℝ} {u : ℝ → ℂ} {V : Offsets} {i : ℕ}

def offsetEntry (u : ℝ → ℂ) (x : ℝ) : Fields :=
  (deriv u x,deriv (deriv u) x,deriv (deriv (deriv u)) x,
    deriv (deriv (deriv (deriv u))) x,0)

theorem Admissible.regular (d : Admissible N j u F G) :
    ContDiff ℝ (↑j+1) u :=
  contDiff_succ_iff_deriv.mpr
    ⟨d.differentiable,fun z => by simp at z,d.small.spatial.smooth⟩

theorem Admissible.smooth4 (d : Admissible N j u F G) (k : 3 ≤ j) : ContDiff ℝ 4 u :=
  d.regular.of_le (by exact_mod_cast (show 4 ≤ j+1 by omega))

theorem fourth_add (d : ContDiff ℝ 4 (X t)) (s : ContDiff ℝ 4 u) (x : ℝ) :
    raw (fun t => X t + u) t x = raw X t x + offsetEntry u x := by
  have z (i : ℕ) (l : i ≤ 4) :
      iteratedDeriv i (X t + u) x = iteratedDeriv i (X t) x + iteratedDeriv i u x :=
    iteratedDeriv_add (d.of_le (by exact_mod_cast l)).contDiffAt
      (s.of_le (by exact_mod_cast l)).contDiffAt
  have e := z 1 (by decide)
  have f := z 2 (by decide)
  have g := z 3 (by decide)
  have b := z 4 le_rfl
  norm_num [iteratedDeriv_succ] at e f g b
  simp only [raw,offsetEntry,e,f,g,b,dt,Prod.mk_add_mk,Pi.add_apply,deriv_add_const,add_zero]

theorem Admissible.components (d : Admissible N (j+3) u F G) (l : 0 ≤ G) (n : 0 < N)
    (i : Fin 5) : Static N j (fun x => Orbit.component i (offsetEntry u x)) (G*(N:ℝ)⁻¹) := by
  have a := d.small
  fin_cases i
  · exact a.lower (by omega)
  · exact a.derivative.lower (by omega)
  · exact a.derivative.derivative.lower (by omega)
  · exact a.derivative.derivative.derivative
  · exact ⟨fun {_ _} => (Wiener.Bound.zero _ _ _).enlarge (by positivity)⟩

end

/-! ## The shifted reference has the same leading data and the same error order -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Terminal
variable {F G : ℝ} {u : ℝ → ℂ} {V : Offsets} {i : ℕ}


variable (v : ∀ᶠ N : ℤ in atTop, Admissible N (j+3) (V N) F G) (l : 0 ≤ G)

include h w v

theorem shifted_regular (S : ℝ) : ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S,
    Function.Periodic (shifted γ Z V N t) ((N:ℝ)*(2*π)) ∧
    ContDiff ℝ (↑(j+3:ℕ)+1) (shifted γ Z V N t) := by
  filter_upwards [v,eventually_gt_atTop (0:ℤ)] with N d n t b
  exact ⟨(reference_closed h w n t).add d.periodic,
    ((reference_regular h w n b.1).of_le (by rw [← Nat.cast_succ]; exact WithTop.coe_le_coe.mpr le_top)).add d.regular⟩

include l
theorem shifted_prepared (S : ℝ) : Prepared γ Z S j (measure (shifted γ Z V)) := by
  apply (reference_prepared h w S j).change
  intro i
  refine ⟨G,l,?_⟩
  filter_upwards [v,eventually_gt_atTop (0:ℤ)] with N d n a b k
  have e : fieldOf (t₀:=a) (t₁:=b) (entry (measure (shifted γ Z V)) i -
      entry (measure (reference γ Z)) i) N =
      fun y => Orbit.component i (offsetEntry (V N) y.2) := by
    funext y
    have p := Fourth.finite (reference_regular h w n (k y.1.property).1) 4
    simp only [fieldOf,Pi.sub_apply,entry,measure]
    rw [show raw (shifted γ Z V N) y.1 y.2 = _ from
      fourth_add (X:=reference γ Z N) p (d.smooth4 (by omega)) y.2,map_add,
      add_sub_cancel_left]
  rw [e]
  exact (d.components l n i).cap

theorem shifted_normal (S : ℝ) :
    Small S j (physicalError (shifted γ Z V)) := by
  apply (shifted_prepared h w v l S).normal h w
  filter_upwards [shifted_regular h w v S] with N d t k
  exact (d t k).2.of_le (by exact_mod_cast (show 4 ≤ (j+3)+1 by omega))

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.fourth_add
#print axioms MigrationGeometry.Carrier.Comparison.Admissible.components
#print axioms MigrationGeometry.Carrier.Comparison.shifted_prepared
#print axioms MigrationGeometry.Carrier.Comparison.shifted_normal
