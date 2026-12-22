import Migration.Carrier.Departure.UnstableExpansion
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Identifying the six convergent series as one evolving periodic normal graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

def higher (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ) : ℝ :=
  ∑' n, r^(n+2)*select (powerJet D j X n x) i

theorem power_size (n : ℕ) :
    ‖select (powerJet D j X n x) i‖ ≤ cost j * ‖X n‖ := by
  rw [part_entry,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (((parts D j X i).good n).point x)

theorem higher_sum (c : |r| ≤ 1) :
    HasSum (fun n => r^(n+2)*select (powerJet D j X n x) i) (higher D j X i r x) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((Space.norm_sum X).summable.mul_left (cost j)) ?_
  intro n
  rw [norm_mul,norm_pow,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) c)).trans
    (power_size D j X i x n)

theorem higher_eq (a : Amplitude) :
    higher D j X i a x = (a:ℝ)^2 * select (state D j X (a,x)) i := by
  apply HasSum.tsum_eq
  apply ((entry_sum D j X i (a,x)).mul_left ((a:ℝ)^2)).congr_fun
  intro n
  rw [add_comm,pow_add,mul_assoc]

theorem higher_size (a : Amplitude) :
    |higher D j X i a x| ≤ (a:ℝ)^2 * (cost j*‖X‖) := by
  rw [higher_eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using (state_limits D j X i).point (a,x)

end

/-! ## Differentiation of the four spatial rows, with periodicity preserved -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

theorem power_cont (n : ℕ) : Continuous (fun x => select (powerJet D j X n x) i) := by
  simp only [part_entry,part]
  exact Complex.continuous_re.comp
    (field_continuous (output_bound D j i (Space.row_sum j X n) n).1)

theorem power_period (n : ℕ) :
    Function.Periodic (fun x => select (powerJet D j X n x) i) (2*π) := by
  intro x
  simp only [part_entry,part,field_period (output_bound D j i (Space.row_sum j X n) n).1 x]

theorem higher_period : Function.Periodic (higher D j X i r) (2*π) := by
  intro x
  exact tsum_congr fun n => congrArg (r^(n+2)*·) (power_period D j X i n x)

theorem higher_term (s : |r| ≤ 1) (n : ℕ) :
    ‖r^(n+2)*select (powerJet D j X n x) i‖ ≤ cost j*‖X n‖ := by
  rw [norm_mul,norm_pow,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) s)).trans
    (power_size D j X i x n)

theorem higher_continuous (s : |r| ≤ 1) : Continuous (higher D j X i r) :=
  continuous_tsum (fun n => continuous_const.mul (power_cont D j X i n))
    ((Space.norm_sum X).summable.mul_left (cost j)) (fun n x => higher_term D j X i r x s n)

theorem higher_deriv (s : |r| ≤ 1) (l : Fin 6)
    (a : ∀ (v : Jet) (w y : ℝ), HasDerivAt (fun u => select (entries v u (w*v.v u)) i)
      (select (entries v y (w*v.v y)) l) y) :
    HasDerivAt (higher D j X i r) (higher D j X l r x) x := by
  exact series_derivative
    (F:=fun n z => r^(n+2) * select (powerJet D j X n z) i)
    (G:=fun n z => r^(n+2) * select (powerJet D j X n z) l)
    (fun z => higher_sum D j X i r z s) (fun z => higher_sum D j X l r z s)
    (fun n y => (a (response (Space.row_sum j X n) D n) (rate n) y).const_mul _)
    (fun n => continuous_const.mul (power_cont D j X l n))
    (fun n y => higher_term D j X l r y s n)
    ((Space.norm_sum X).summable.mul_left (cost j)) x

def jetAt (s : |r| ≤ 1) : Jet where
  v := higher D j X 0 r
  u := higher D j X 1 r
  w := higher D j X 2 r
  z := higher D j X 3 r
  r := higher D j X 4 r
  dv y := higher_deriv D j X 0 r y s 1 (fun v _ => v.dv)
  du y := higher_deriv D j X 1 r y s 2 (fun v _ => v.du)
  dw y := higher_deriv D j X 2 r y s 3 (fun v _ => v.dw)
  dz y := higher_deriv D j X 3 r y s 4 (fun v _ => v.dz)
  cr := higher_continuous D j X 4 r s

end

/-! ## Time differentiation along any exponential clock -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}

theorem power_clock (d : HasDerivAt a (growth * a t) t) (n : ℕ) :
    HasDerivAt (fun t => a t^(n+2)*select (powerJet D j X n x) 0)
      (a t^(n+2)*select (powerJet D j X n x) 5) t := by
  have e : select (powerJet D j X n x) 5 = rate n * select (powerJet D j X n x) 0 := rfl
  apply ((d.pow (n+2)).mul_const _).congr_deriv
  rw [e,rate,Nat.cast_add,Nat.cast_ofNat,show n+2-1 = n+1 by omega,pow_succ (a t) (n+1)]
  ring

theorem higher_clock (d : ∀ t, HasDerivAt a (growth * a t) t) (p : |a t| < 1) :
    HasDerivAt (fun t => higher D j X 0 (a t) x) (higher D j X 5 (a t) x) t := by
  obtain ⟨u,v,l,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((d t).continuousAt.abs).eventually_lt continuousAt_const p)
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun n s => a s^(n+2)*select (powerJet D j X n x) 0)
    (g':=fun n s => a s^(n+2)*select (powerJet D j X n x) 5)
    ((Space.norm_sum X).summable.mul_left (cost j)) isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => power_clock D j X x (d s) n)
    (fun n s m => higher_term D j X 5 (a s) x (show |a s| < 1 from h m).le n)
    l (higher_sum D j X 0 (a t) x p.le).summable l

end

/-! ## The assembled branch as a time dependent spatial jet -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}

def profile (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) (r : ℝ) : Jet :=
  if h : |r| ≤ 1 then V.mix (jetAt D j X r h) (r*δ) 1 else V

def profileSpeed (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) (r x : ℝ) : ℝ :=
  r*δ*(growth*V.v x) + higher D j X 5 r x

theorem profile_period (p : V.Negative Jet.ground) (δ : ℝ) :
    Function.Periodic (profile D j V δ X r).v (2*π) := by
  unfold profile
  split
  · exact Jet.mix_period V _ _ p.per (higher_period D j X 0 r)
  exact p.per

theorem profile_time (V : Jet) (δ : ℝ)
    (d : ∀ t, HasDerivAt a (growth * a t) t) (p : |a t| < 1) :
    HasDerivAt (fun t => (profile D j V δ X (a t)).v x) (profileSpeed D j V δ X (a t) x) t := by
  apply ((((d t).mul_const δ).mul_const (V.v x)).add
    (higher_clock D j X x d p)).congr_deriv
    (show growth * a t * δ * V.v x + higher D j X 5 (a t) x = profileSpeed D j V δ X (a t) x by
      unfold profileSpeed; ring) |>.congr_of_eventuallyEq
  filter_upwards [((d t).continuousAt.abs).eventually_lt continuousAt_const p] with s w
  simp only [profile,dif_pos w.le,Jet.mix,jetAt,one_mul,Pi.add_apply]

theorem amp_range (u : Amplitude) : |(u:ℝ)| ≤ 1 := by
  rw [abs_of_pos u.2.1]
  exact u.2.2

theorem profile_entries (V : Jet) (δ : ℝ) (u : Amplitude) :
    entries (profile D j V δ X u) x (profileSpeed D j V δ X u x) =
      branch D j V δ X (u,x) := by
  simp only [profile,dif_pos (amp_range u),Jet.mix,jetAt,profileSpeed,higher_eq,entries,
    branch,seed,select,one_mul,Prod.smul_mk]
  rfl

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.higher_sum
#print axioms MigrationGeometry.Carrier.Departure.higher_eq
#print axioms MigrationGeometry.Carrier.Departure.higher_size
#print axioms MigrationGeometry.Carrier.Departure.higher_period
#print axioms MigrationGeometry.Carrier.Departure.higher_deriv
#print axioms MigrationGeometry.Carrier.Departure.higher_clock
#print axioms MigrationGeometry.Carrier.Departure.profile_time
#print axioms MigrationGeometry.Carrier.Departure.profile_entries
