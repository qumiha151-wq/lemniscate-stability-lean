import Migration.Carrier.WaveFlow.PathResolvers

/-! # Heat, reversed heat and fourth order operators on one weighted space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def solve (a : ℝ) : Line →L[ℝ] Line :=
  if h : 0<a then past a h else if h : a<0 then -future (-a) (neg_pos.mpr h) else 0

theorem solve_est (a : ℝ) (f : Line) : |a| * ‖solve a f‖ ≤ ‖f‖ := by
  rcases lt_trichotomy 0 a with h|h|h
  · rw [abs_of_pos h,solve,dif_pos h]
    exact (mul_le_mul_of_nonneg_left (past_bound h f) h.le).trans_eq
      (mul_inv_cancel_left₀ h.ne' _)
  · subst a
    simp
  · rw [abs_of_neg h,solve,dif_neg h.not_gt,dif_pos h,neg_apply,norm_neg]
    have k := neg_pos.mpr h
    exact (mul_le_mul_of_nonneg_left (future_bound k f) k.le).trans_eq
      (mul_inv_cancel_left₀ k.ne' _)

theorem solve_rate (ha : a ≠ 0) (f : Line) (ht : 0<t) :
    HasDerivAt (fun s => solve a f s) (f t - (a:ℂ) * solve a f t) t := by
  rcases ha.lt_or_gt with h|h
  · rw [solve,dif_neg h.not_gt,dif_pos h]
    simp only [neg_apply,BoundedContinuousFunction.neg_apply]
    apply (future_deriv (neg_pos.mpr h) f t).neg.congr_deriv
    rw [Complex.ofReal_neg]
    ring
  rw [solve,dif_pos h]
  exact past_deriv h f ht

theorem solve_start (ha : 0<a) (f : Line) : solve a f 0 = 0 := by
  rw [solve,dif_pos ha,past_zero]

/-- These three laws correspond to a heat equation, the reversed heat equation
and the linear fourth order graph equation, respectively. -/
inductive Law | heat | reverse | beam
  deriving DecidableEq

namespace Law

def order : Law → ℕ
  | .heat | .reverse => 2
  | .beam => 4

def sign : Law → ℝ
  | .heat => -1
  | _ => 1

def freq (L : Law) (n : ℤ) : ℝ :=
  if L = .reverse then -|(n:ℝ)|^L.order else |(n:ℝ)|^L.order

def rate (L : Law) (n : ℤ) : ℝ := L.freq n - 1/2

theorem symbol (L : Law) (n : ℤ) : (L.freq n:ℂ) = L.sign * ξ n^L.order := by
  have h : |(n:ℝ)|^4 = (n:ℝ)^4 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs]
  cases L <;> simp [freq,order,sign,h,sq_abs,ξ,mul_pow,Complex.I_sq,Complex.I_pow_four]

theorem pos_freq {L : Law} (h : L ≠ .reverse) (k : n ≠ 0) : 0 < L.rate n := by
  have d : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs k
  rw [rate,freq,if_neg h]
  linarith only [one_le_pow₀ (n:=L.order) d]

theorem rate_zero (L : Law) : L.rate 0 = -(1/2) := by
  cases L <;> simp [rate,freq,order]

theorem rate_ne (L : Law) (n : ℤ) : L.rate n ≠ 0 := by
  by_cases k : n=0
  · rw [k,rate_zero]
    norm_num
  by_cases h : L = .reverse
  · rw [rate,freq,if_pos h]
    exact ne_of_lt (by have e : 0 ≤ |(n:ℝ)|^L.order := by positivity
                       linarith)
  exact (pos_freq h k).ne'

theorem gain (L : Law) (n : ℤ) (hj : j ≤ L.order) : ‖ξ n‖^j ≤ 2*|L.rate n| := by
  rw [ξ_norm]
  by_cases k : n=0
  · rw [k,rate_zero]
    norm_num
    exact pow_le_one₀ le_rfl zero_le_one
  have d : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs k
  have b := pow_le_pow_right₀ d hj
  have e := one_le_pow₀ (n:=L.order) d
  rw [rate,freq]
  split
  · linarith only [b,e,neg_le_abs (-|(n:ℝ)|^L.order-1/2)]
  linarith only [b,e,le_abs_self (|(n:ℝ)|^L.order-1/2)]

end Law

end

/-! ## Uniform Fourier solution maps into the same path space -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def pick (n : ℤ) : Waves →L[ℝ] Line :=
  (lp.evalₗ (𝕜:=ℝ) (fun _ : ℤ => Line) 1 n).mkContinuous 1 fun u =>
    (lp.norm_apply_le_norm one_ne_zero u n).trans (one_mul _).symm.le

theorem diagonal (T : ℤ → Line →L[ℝ] Line)
    (h : ∀ n f, ‖((place n).comp (T n)) f‖ ≤ a*‖f‖) (u : Waves) (n : ℤ) :
    assemble (fun m => (place m).comp (T m)) a h u n = T n (u n) := by
  have s := (pick n).hasSum (assemble_sum (fun m => (place m).comp (T m)) a h u)
  change HasSum (fun m => place m (T m (u m)) n) _ at s
  have e := s.tsum_eq.symm
  rw [tsum_eq_single n,place_eq] at e
  · exact e
  intro m k
  exact place_ne (Ne.symm k) _

namespace Law

def transfer (L : Law) (j : ℕ) (n : ℤ) : Line →L[ℝ] Line :=
  (ξ n)^j • solve (L.rate n)

theorem transfer_bound (L : Law) (hj : j ≤ L.order) (n : ℤ) (f : Line) :
    ‖((place n).comp (L.transfer j n)) f‖ ≤ 2 * ‖f‖ := by
  rw [ContinuousLinearMap.comp_apply,place_norm,transfer,smul_apply,
    norm_smul,norm_pow]
  apply (mul_le_mul_of_nonneg_right (L.gain n hj) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (solve_est _ _) zero_le_two

def lift (L : Law) (j : ℕ) (hj : j ≤ L.order) : Waves →L[ℝ] Waves :=
  assemble (fun n => (place n).comp (L.transfer j n)) 2 (L.transfer_bound hj)

abbrev run (L : Law) := L.lift 0 (Nat.zero_le _)

theorem lift_apply (L : Law) (hj : j ≤ L.order) (u : Waves) (n : ℤ) (t : ℝ) :
    L.lift j hj u n t = (ξ n)^j * solve (L.rate n) (u n) t := by
  unfold lift
  rw [diagonal]
  rfl

theorem run_apply (L : Law) (u : Waves) (n : ℤ) (t : ℝ) :
    L.run u n t = solve (L.rate n) (u n) t := by
  rw [run,lift_apply,pow_zero,one_mul]

theorem lift_bound (L : Law) (hj : j ≤ L.order) (u : Waves) :
    ‖L.lift j hj u‖ ≤ 2 * ‖u‖ :=
  (sum_bound u (fun n => L.transfer_bound hj n (u n))).2

theorem lift_read (L : Law) (hj : j ≤ L.order) (k : ℕ) (u : Waves) (t x : ℝ) :
    read k t x (L.lift j hj u) = read (k+j) t x (L.run u) := by
  apply (read_sum ..).unique
  apply (read_sum ..).congr_fun
  intro n
  rw [lift_apply,run_apply,carrier,carrier,pow_add]
  ring

theorem lift_view (L : Law) (hj : j ≤ L.order) (u : Waves) (t x : ℝ) :
    view t x (L.lift j hj u) = jet j t x (L.run u) := by
  rw [view,jet_eq,jet_eq,lift_read,zero_add]

end Law

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Law.symbol
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.gain
#print axioms MigrationGeometry.Carrier.WaveFlow.solve_rate
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.lift_view
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.lift_bound
