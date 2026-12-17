import Migration.Drift.Profile
import Migration.Drift.Resonance

/-! Exact coefficients, two frequencies and sharp phase bounds. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

namespace Profile

variable {ι : Type*} [Fintype ι] (p : ι → Mode)

theorem cube_expand (f : ι → ℝ) :
    (∑ i, f i)^3 = ∑ q : ι × ι × ι, f q.1 * f q.2.1 * f q.2.2 := by
  rw [pow_succ,pow_two]
  simp only [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum]

theorem J_formula (s : ℝ) :
    (cell p).J 0 s =
      ∑ q : ι × ι × ι, Mode.piece (p q.1) (p q.2.1) (p q.2.2) s := by
  let f (q : ι × ι × ι) := Mode.product (p q.1) (p q.2.1) (p q.2.2) s
  have hf (q) : Continuous (f q) := Mode.product_cont ..
  have e : (cell p).J 0 s = avg (2*π) (fun x => ∑ q, f q x) := by
    change avg (2*π) (fun x => (∑ i, (p i).u 0 s x)^3) = _
    congr 1
    funext x
    exact cube_expand (fun i => (p i).u 0 s x)
  rw [e,avg,intervalIntegral.integral_finsetSum
    (f := f) (fun q _ => (hf q).intervalIntegrable ..),Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Mode.product_avg ..

def Qsum := ∑ q : ι × ι × ι, Mode.term (p q.1) (p q.2.1) (p q.2.2)

theorem Q_formula : (cell p).Q₃ = Qsum p := by
  let f (q : ι × ι × ι) := Mode.piece (p q.1) (p q.2.1) (p q.2.2)
  have e : (cell p).J 0 = fun s => ∑ q, f q s := funext (J_formula p)
  rw [Cell.Q₃,e,mass,integral_finsetSum
    (f := f) _ (fun q _ => Mode.piece_int ..),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  change -(1/2:ℝ) * mass (Mode.piece (p q.1) (p q.2.1) (p q.2.2)) = _
  rw [Mode.piece_mass]
  ring

theorem P_formula : (cell p).P₃ = -2 * Qsum p := by
  rw [Cell.factor_two,Q_formula]

theorem Q_expanded : (cell p).Q₃ = ∑ i, ∑ j, ∑ k, Mode.term (p i) (p j) (p k) := by
  simp only [Q_formula,Qsum,Fintype.sum_prod_type]

end Profile

end

section

open MeasureTheory Real
open scoped Interval

namespace Profile

/-- Two frequencies k and 2k, with no restriction on relative phase. -/
def pair (k : ℕ) (hk : 0 < k) (a b α β : ℝ) : Bool → Mode
  | false => ⟨k,hk,a,α⟩
  | true => ⟨k+k,by omega,b,β⟩

variable (k : ℕ) (hk : 0 < k) (a b α β : ℝ)

theorem two_Q : (cell (pair k hk a b α β)).Q₃ =
    (k:ℝ)^2 * a^2 * b * cos (2*α-β) / 12 := by
  have e1 : k + k ≠ k := by omega
  have e2 : k + (k+k) ≠ k := by omega
  have e3 : k + (k+k) ≠ k+k := by omega
  have e4 : k+k+k ≠ k := by omega
  have e5 : k+k+k ≠ k+k := by omega
  have e6 : k+k+(k+k) ≠ k := by omega
  have e7 : k+k+(k+k) ≠ k+k := by omega
  rw [Q_expanded]
  simp only [Fintype.sum_bool,pair,Mode.term,Mode.coeff,Mode.speed,Mode.resonance,
    Mode.matchPhase,Mode.w,e1,e2,e3,e4,e5,e6,e7,↓reduceIte,add_zero,zero_add,mul_zero,
    zero_div,Nat.cast_add,← two_mul α]
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  field_simp
  ring

theorem two_P : (cell (pair k hk a b α β)).P₃ =
    -((k:ℝ)^2 * a^2 * b * cos (2*α-β)) / 6 := by
  rw [Cell.factor_two,two_Q]
  ring

/-- The even profile used in the closed-loop construction. -/
def exampleCell := cell (pair 1 (by decide) 1 (-1) 0 0)

theorem example_graph (x : ℝ) :
    graph (pair 1 (by decide) 1 (-1) 0 0) 0 0 x = cos x - cos (2*x) := by
  rw [initial]
  norm_num [Fintype.sum_bool,pair,Mode.w]
  ring

theorem example_drift :
    exampleCell.P₃ = 1/6 ∧ exampleCell.Q₃ = -1/12 ∧
    exampleCell.P₃ + exampleCell.Q₃ = 1/12 := by
  unfold exampleCell
  rw [two_P,two_Q]
  norm_num

end Profile

end

section

open MeasureTheory Real
open scoped Interval

namespace Mode

variable (m n l : Mode)

/-- Line up the crests at x = -δ while keeping the same amplitudes. -/
def align (δ : ℝ) := {m with a := |m.a|, θ := m.w * δ}
def flip := {m with a := -m.a}

theorem phase_bound (δ : ℝ) :
    |matchPhase m n l| ≤ matchPhase (m.align δ) (n.align δ) (l.align δ) := by
  by_cases h : m.k + n.k = l.k
  · have hw : m.w + n.w = l.w := by unfold w; exact_mod_cast h
    have e : m.w * δ + n.w * δ - l.w * δ = 0 := by rw [← add_mul,hw,sub_self]
    simp only [matchPhase,align,h,↓reduceIte,e,Real.cos_zero]
    exact Real.abs_cos_le_one _
  · simp only [matchPhase,align,h,↓reduceIte,abs_zero,le_refl]

theorem resonance_bound (δ : ℝ) :
    |resonance m n l| ≤ resonance (m.align δ) (n.align δ) (l.align δ) :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (phase_bound m n l δ) (phase_bound n l m δ)))
    (phase_bound l m n δ))

theorem term_bound (δ : ℝ) :
    |term m n l| ≤ term (m.align δ) (n.align δ) (l.align δ) := by
  have d : speed (m.align δ) (n.align δ) (l.align δ) = speed m n l := rfl
  rw [term,term,d,abs_div,abs_of_pos (speed_pos m n l)]
  apply div_le_div_of_nonneg_right _ (speed_pos m n l).le
  rw [coeff,coeff,abs_div,abs_of_pos (show (0:ℝ) < 8 by norm_num),abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (resonance_bound m n l δ) (by positivity)) (by norm_num)

theorem term_flip : term m.flip n.flip l.flip = -term m n l := by
  change (m.w*n.w*l.w)^2 * (-m.a * -n.a * -l.a) * resonance m n l / 8 / speed m n l = _
  unfold term coeff
  ring

end Mode
namespace Profile
variable {ι : Type*} [Fintype ι] (p : ι → Mode)

/-- For given frequencies and moduli of amplitudes, lining up all crests is optimal. -/
theorem maximum (δ : ℝ) :
    |(cell p).Q₃| ≤ (cell (fun i => (p i).align δ)).Q₃ := by
  rw [Q_formula,Q_formula,Qsum,Qsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ => Mode.term_bound ..)

theorem reverse : (cell (fun i => (p i).flip)).Q₃ = -(cell p).Q₃ := by
  simp only [Q_formula,Qsum,Mode.term_flip,Finset.sum_neg_distrib]

theorem sharp_range (δ : ℝ) :
    (cell (fun i => ((p i).align δ).flip)).Q₃ =
      -(cell (fun i => (p i).align δ)).Q₃ ∧
    (cell (fun i => ((p i).align δ).flip)).Q₃ ≤ (cell p).Q₃ ∧
    (cell p).Q₃ ≤ (cell (fun i => (p i).align δ)).Q₃ := by
  have e := reverse (fun i => (p i).align δ)
  rw [e]
  exact ⟨rfl,abs_le.mp (maximum p δ)⟩

end Profile

end

end MigrationGeometry.Drift
