import Migration.Carrier.Wiener.PolynomialEstimate

/-! # Column estimates for the unscaled physical variations -/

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

open TwoModes Assembly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} {y z : Macro.Slot → E} {u v : ℤ → E}

def steep : Column → Bool
  | .inl (0,_) => true
  | _ => false

def factor (N : ℤ) (i : Column) : ℝ := if steep i then N else 1

def low (N : ℤ) (y z : Macro.Slot → E) (i : Bool) : Fin 3 → (ℤ → E)
  | 0 => planeTerm N 1 i y
  | 1 => planeTerm N 2 i y
  | 2 => planeTerm N 0 i z

def normal (N : ℤ) (u v : ℤ → E) : Fin 6 → (ℤ → E)
  | 0 => scalarTerm N 0 u
  | 1 => scalarTerm N 1 u
  | 2 => scalarTerm N 2 u
  | 3 => scalarTerm N 3 u
  | 4 => scalarTerm N 4 u
  | 5 => v

def raw (N : ℤ) (y z : Macro.Slot → E) (u v : ℤ → E) : Column → ℤ → E
  | .inl (r,i) => low N y z i r
  | .inr (.inl (r,i)) => higherPlane N y z i r
  | .inr (.inr r) => normal N u v r

theorem raw_sub (N : ℤ) (y' z' : Macro.Slot → E) (u' v' : ℤ → E) (i : Column) :
    raw N (y-y') (z-z') (u-u') (v-v') i = raw N y z u v i - raw N y' z' u' v' i := by
  funext n
  rcases i with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [raw,low,higherPlane,normal,planeTerm,scalarTerm,jets,smul_sub]

theorem raw_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    (N : ℤ) (i : Column) :
    T ∘ raw N y z u v i = raw N (T ∘ y) (T ∘ z) (T ∘ u) (T ∘ v) i := by
  funext n
  rcases i with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [raw,low,higherPlane,normal,planeTerm,scalarTerm,jets]

end

/-! ## Only the pure slope may lose a factor of the long period -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

open TwoModes Assembly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} {y z : Macro.Slot → E} {u v : ℤ → E}

variable (n : 0 < N) (e : 0 < η) (l : η ≤ 1/2)
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}
  (t : Planar N S j η Y z C) (w : Assembly.Vertical N S j U v L)

include n t in
theorem slope (i : Bool) :
    Bounded N j (planeTerm N 1 i (S.out ∘ Y)) ((N:ℝ)*(allowance*C)) := by
  obtain ⟨s,h⟩ := component_bound t.slope.1 i
  let f := planeTerm N 1 i (S.out ∘ Y)
  change OrderSum (weight N) j ((N:ℂ)⁻¹ • f) at s
  have d : ‖(N:ℂ)‖ = (N:ℝ) := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  obtain ⟨a,u⟩ := PhaseLinear.order_ratio (g:=(N:ℂ) • ((N:ℂ)⁻¹ • f)) s
    (fun k => norm_smul (N:ℂ) (((N:ℂ)⁻¹ • f) k))
  rw [d,smul_inv_smul₀ (by exact_mod_cast n.ne' : (N:ℂ) ≠ 0)] at u
  rw [smul_inv_smul₀ (by exact_mod_cast n.ne' : (N:ℂ) ≠ 0)] at a
  exact ⟨a,u.trans_le (mul_le_mul_of_nonneg_left (h.trans (t.slope.2.trans
    (mul_le_mul_of_nonneg_right allowance_loss (plane_nn t)))) (by positivity))⟩

include w in
theorem normal_bound (r : Fin 6) : Bounded N j (normal N (S.out ∘ U) v r) L := by
  have a := (le_add_of_nonneg_left (norm_nn (long_weight N).nn j v)).trans w.bound
  have b := (le_add_of_nonneg_right (norm_nn (long_weight N).nn (j+4) (S.out ∘ U))).trans w.bound
  have h (k : ℕ) (p : k ≤ 4) := (scalar_bound p w.space).mono a
  fin_cases r
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 le_rfl
  exact ⟨w.time,b⟩

include n t in
theorem low_bound (r : Fin 3) (i : Bool) :
    Bounded N j (low N (S.out ∘ Y) z i r) (factor N (.inl (r,i)) * (allowance*C)) := by
  have p := plane_nn t
  fin_cases r
  · exact slope n t i
  · change Bounded _ _ _ (1 * _)
    rw [one_mul]
    have b := plane_bound i (t.space 0 (by decide))
    rw [pow_zero,one_mul] at b
    exact b.mono (mul_le_mul_of_nonneg_right allowance_loss p)
  change Bounded _ _ _ (1 * _)
  rw [one_mul]
  have b := plane_bound i (t.time 0 (by decide))
  rw [pow_zero,one_mul] at b
  exact b.mono (le_mul_of_one_le_left p allowance_one)

end

/-! ## A common column estimate in either time scale -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

open TwoModes Assembly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} {y z : Macro.Slot → E} {u v : ℤ → E}

variable (n : 0 < N) (e : 0 < η) (l : η ≤ 1/2)
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}
  (t : Planar N S j η Y z C) (w : Assembly.Vertical N S j U v L)

theorem fac_nn (n : 0 < N) (i : Column) : 0 ≤ factor N i := by
  unfold factor
  split <;> positivity

def cost (C L : ℝ) := allowance*C+L

theorem cost_nn (h : 0 ≤ C) (w : 0 ≤ L) : 0 ≤ cost C L :=
  add_nonneg (mul_nonneg allowance_pos.le h) w

include n e l t w in
theorem raw_bound (i : Column) :
    Bounded N j (raw N (S.out ∘ Y) z (S.out ∘ U) v i) (factor N i * cost C L) := by
  have a := plane_nn t
  have b := micro_nn w
  have c := allowance_pos.le
  rcases i with (⟨r,i⟩ | ⟨r,i⟩ | r)
  · exact (low_bound n t r i).mono (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right b) (fac_nn n _))
  · change Bounded _ _ _ (1 * _)
    rw [one_mul]
    exact (high_bound t e l i r).mono ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left a (show η ≤ 1 by linarith)) c).trans (le_add_of_nonneg_right b))
  change Bounded _ _ _ (1 * _)
  rw [one_mul]
  exact (normal_bound w r).mono (le_add_of_nonneg_left (mul_nonneg c a))

theorem cost_scale (C L M : ℝ) : cost (C*M) (L*M) = cost C L * M := by
  unfold cost
  ring

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.raw_sub
#print axioms MigrationGeometry.Carrier.Orbit.raw_map
#print axioms MigrationGeometry.Carrier.Orbit.slope
#print axioms MigrationGeometry.Carrier.Orbit.normal_bound
#print axioms MigrationGeometry.Carrier.Orbit.low_bound
#print axioms MigrationGeometry.Carrier.Orbit.raw_bound
