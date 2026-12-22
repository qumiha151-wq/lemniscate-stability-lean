import Migration.Carrier.TraceSpace.LowTraceStability

/-! # Absolute placements and small first-order traces under the macroscopic normalization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

theorem static_smul (p : Static N j φ A) (z : ℂ) : Static N j (z • φ) (‖z‖*A) :=
  ⟨fun {_ _} => p.cap.smul z⟩

theorem weight_stretch (n : 0 < N) (m : ℤ) :
    LongPeriod.weight 1 m ≤ N * LongPeriod.weight N m := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from n)
  have t : 0 < (N:ℝ) := by positivity
  simp only [LongPeriod.weight,waveNo,Int.cast_one,div_one,abs_div,
    abs_of_pos t,mul_add,mul_one,mul_div_cancel₀ _ t.ne']
  linarith

theorem stretch (p : Static N j φ A) (n : 0 < N) :
    Static 1 j (fun x => φ (N*x)) ((N:ℝ)^j*A) := by
  constructor
  intro a b
  obtain ⟨q,s,e,h⟩ := p.cap (a:=a) (b:=b)
  have u (m : ℤ) : LongPeriod.weight 1 m^j * ‖q m‖ ≤
      (N:ℝ)^j*(LongPeriod.weight N m^j * ‖q m‖) := by
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((long_weight 1).nn _)
      (weight_stretch n _) _) (norm_nonneg _)
  have t : OrderSum (LongPeriod.weight 1) j q :=
    (s.mul_left ((N:ℝ)^j)).of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg ((long_weight 1).nn _) _) (norm_nonneg _)) u
  refine ⟨q,t,?_,(hasSum_le u t.hasSum (s.hasSum.mul_left _)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))⟩
  funext y
  apply HasSum.tsum_eq
  have z := value_sum y.1 ((N:ℝ)*y.2) s
  rw [show value N q y.1 (N*y.2) = φ (N*y.2) from congrFun e (y.1,N*y.2)] at z
  apply z.congr_fun
  intro m
  simp only [tone_scaled,Int.cast_one,inv_one,one_mul,
    inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

end

/-! ## A scalar Fourier characterization of a fixed periodic trace -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

theorem static_spectrum (p : Static 1 j φ A) :
    OrderSum (LongPeriod.weight 1) j (cf 0 φ) ∧
    orderNorm (LongPeriod.weight 1) j (cf 0 φ) ≤ A := by
  obtain ⟨q,s,e,h⟩ := p.cap (a:=0) (b:=0)
  let τ := (⟨0,left_mem_Icc.mpr le_rfl⟩ : Icc (0:ℝ) 0)
  have d (m : ℤ) : ‖cf 0 φ m‖ ≤ 1*‖q m‖ := by
    have l := Wiener.recover (by decide) s τ m
    rw [e] at l
    simp only [Int.cast_one,one_mul] at l
    rw [l,one_mul]
    exact ContinuousMap.norm_coe_le_norm (q m) τ
  have l := TraceSpace.dominated s d
  rw [one_mul] at l
  exact ⟨l.1,l.2.trans h⟩

theorem spectrum_static (p : Function.Periodic φ (2*π)) (c : Continuous φ)
    (s : OrderSum (LongPeriod.weight 1) j (cf 0 φ))
    (h : orderNorm (LongPeriod.weight 1) j (cf 0 φ) ≤ A) :
    Static 1 j φ A := by
  constructor
  intro a b
  let q (m : ℤ) : Paths a b := ContinuousMap.const _ (cf 0 φ m)
  have d (m : ℤ) : ‖q m‖ ≤ 1*‖cf 0 φ m‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)
  obtain ⟨v,z⟩ := TraceSpace.dominated s d
  rw [one_mul] at z
  refine ⟨q,v,?_,z.trans h⟩
  have w : Summable fun m => ‖cf 0 φ m‖ := by
    simpa only [OrderSum,pow_zero,one_mul] using
      (order_lower (weight_one 1) (Nat.zero_le j) s).1
  funext y
  apply HasSum.tsum_eq
  apply (CellFourier.recover p c w y.2).congr_fun
  intro m
  simp [q,tone_scaled]

end

/-! ## Recovering the absolute position from its mean and its slope -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

theorem primitive_bound (d : Differentiable ℝ φ) (p : Function.Periodic φ (2*π))
    (c : Continuous (deriv φ)) (u : ∀ x, ‖φ x‖ ≤ F) (j : ℕ) (m : ℤ) :
    LongPeriod.weight 1 m^(j+1) * ‖cf 0 φ m‖ ≤ (if m = 0 then F else 0) +
      2*(LongPeriod.weight 1 m^j*‖cf 0 (deriv φ) m‖) := by
  have e := cf_deriv (cyclic_zero.mpr p) (fun x => (d x).hasDerivAt) c m
  by_cases k : m = 0
  · subst m
    simp only [LongPeriod.weight,waveNo,Int.cast_zero,zero_div,abs_zero,add_zero,
      one_pow,one_mul,if_true]
    exact (cf_bound (fun x _ => u x) 0 0).trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg k,zero_add,e,norm_mul,norm_mul,Complex.norm_I,mul_one,symbol,
    add_zero,Complex.norm_real,Real.norm_eq_abs,pow_succ]
  have z : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs k
  have b : LongPeriod.weight 1 m ≤ 2*|(m:ℝ)| := by
    simp only [LongPeriod.weight,waveNo,Int.cast_one,div_one]
    linarith
  have t := mul_le_mul_of_nonneg_left b (pow_nonneg ((long_weight 1).nn m) j)
  exact (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans (le_of_eq (by ring))

theorem restore (d : Differentiable ℝ φ) (p : Function.Periodic φ (2*π))
    (u : ∀ x, ‖φ x‖ ≤ F) (h : Static 1 j (deriv φ) G) :
    Static 1 (j+1) φ (F+2*G) := by
  obtain ⟨s,e⟩ := static_spectrum h
  have z := (hasSum_ite_eq (0:ℤ) F).add (s.hasSum.mul_left 2)
  have t := primitive_bound d p h.spatial.smooth.continuous u j
  have l : OrderSum (LongPeriod.weight 1) (j+1) (cf 0 φ) :=
    z.summable.of_nonneg_of_le (fun _ =>
      mul_nonneg (pow_nonneg ((long_weight 1).nn _) _) (norm_nonneg _)) t
  exact spectrum_static p d.continuous l ((hasSum_le t l.hasSum z).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by norm_num))))

end

/-! ## The integer-period normalization of a position and its slope -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

def reduce (N : ℤ) (φ : ℝ → ℂ) (x : ℝ) := ((N:ℂ)*(drift:ℂ))⁻¹ * φ ((N:ℝ)*x)

theorem reduce_nat (n : ℕ) (φ : ℝ → ℂ) : reduce n φ = Repeat.normalize n φ := by
  funext x
  simp only [reduce,Repeat.normalize,Int.cast_natCast]

theorem reduce_add (N : ℤ) (φ ψ : ℝ → ℂ) : reduce N (φ+ψ) = reduce N φ + reduce N ψ := by
  funext x; simp only [reduce,Pi.add_apply,mul_add]

theorem reduce_period (p : Function.Periodic φ ((N:ℝ)*(2*π))) :
    Function.Periodic (reduce N φ) (2*π) := by
  intro x
  rw [reduce,reduce,mul_add,p]

theorem reduce_bound (n : 0 < N) (p : ∀ x, ‖φ x‖ ≤ F) (x : ℝ) :
    ‖reduce N φ x‖ ≤ drift⁻¹*((N:ℝ)⁻¹*F) := by
  have h := drift_pos
  rw [reduce,norm_mul,norm_inv,norm_mul,Complex.norm_intCast,abs_of_pos (by positivity),
    Complex.norm_of_nonneg h.le,mul_inv_rev,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _) (by positivity)) (by positivity)

theorem reduce_derivative (n : 0 < N) (p : Differentiable ℝ φ) :
    Differentiable ℝ (reduce N φ) ∧
    deriv (reduce N φ) = (drift:ℂ)⁻¹ • (fun x => deriv φ (N*x)) := by
  have t : Differentiable ℝ (fun x : ℝ => φ (N*x)) :=
    p.comp (differentiable_const _ |>.mul differentiable_id)
  refine ⟨t.const_mul _,?_⟩
  funext x
  unfold reduce
  rw [deriv_const_mul _ (t x),deriv_comp_mul_left,Complex.real_smul,Complex.ofReal_intCast,
    Pi.smul_apply,smul_eq_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀
      (by exact_mod_cast n.ne' : (N:ℂ) ≠ 0)]

end

/-! ## Small first derivative after rescaling with no loss from the high norm -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

theorem reduce_static (n : 0 < N) (p : Function.Periodic φ ((N:ℝ)*(2*π)))
    (d : Differentiable ℝ φ) (h : ∀ x, ‖φ x‖ ≤ F) (w : Static N j (deriv φ) G) :
    Static 1 (j+1) (reduce N φ) (drift⁻¹*((N:ℝ)⁻¹*F+2*((N:ℝ)^j*G))) := by
  obtain ⟨u,e⟩ := reduce_derivative n d
  have t := static_smul (stretch w n) (drift:ℂ)⁻¹
  rw [← e,norm_inv,Complex.norm_of_nonneg drift_pos.le] at t
  exact (restore u (reduce_period p) (reduce_bound n h) t).enlarge (le_of_eq (by ring))

structure Trace (φ : ℝ → ℂ) (A : ℝ) : Prop where
  low : Static 1 1 φ A
  high : ∃ B, Static 1 5 φ B

theorem Trace.enlarge (p : Trace φ A) (d : A ≤ B) : Trace φ B := ⟨p.low.enlarge d,p.high⟩
theorem Trace.add (p : Trace φ A) (q : Trace ψ B) : Trace (φ+ψ) (A+B) := by
  obtain ⟨C,m⟩ := p.high
  obtain ⟨D,z⟩ := q.high
  exact ⟨p.low.add q.low,_,m.add z⟩

theorem reduced_trace (n : 0 < N) (p : Function.Periodic φ ((N:ℝ)*(2*π)))
    (d : Differentiable ℝ φ) (h : ∀ x, ‖φ x‖ ≤ F)
    (w : Static N 0 (deriv φ) G) (k : Static N 4 (deriv φ) K) :
    Trace (reduce N φ) (drift⁻¹*((N:ℝ)⁻¹*F+2*G)) := by
  have t := reduce_static n p d h w
  rw [pow_zero,one_mul] at t
  exact ⟨t,_,reduce_static n p d h k⟩

theorem reduced_offset (n : 0 < N) (p : Admissible N 9 φ F G) :
    Trace (reduce N φ) (drift⁻¹*(F+2*G)*(N:ℝ)⁻¹) :=
  (reduced_trace n p.periodic p.differentiable p.bounded (p.small.lower (by decide))
    (p.small.lower (by decide))).enlarge (le_of_eq (by ring))

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.stretch
#print axioms MigrationGeometry.Carrier.Macroscopic.static_spectrum
#print axioms MigrationGeometry.Carrier.Macroscopic.spectrum_static
#print axioms MigrationGeometry.Carrier.Macroscopic.restore
#print axioms MigrationGeometry.Carrier.Macroscopic.reduce_derivative
#print axioms MigrationGeometry.Carrier.Macroscopic.reduced_trace
#print axioms MigrationGeometry.Carrier.Macroscopic.reduced_offset
