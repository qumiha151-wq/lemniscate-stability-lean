import Migration.Carrier.TraceSpace.CriticalBound

/-! # A homogeneous fourth-order extension with sharp integrated gain -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

variable {r ξ : ℝ} {l : a ≤ b}

def initialPath (l : a ≤ b) (r : ℝ) (x : Paths a b) : Paths a b :=
  ⟨fun t => Damped.kernel r t a * x ⟨a,left_mem_Icc.mpr l⟩,
    ((kernel_cont r).comp (continuous_subtype_val.prodMk continuous_const)).mul continuous_const⟩

theorem decay_integral (a b r : ℝ) :
    r * (∫ t in a..b, fade 1 r t a) ≤ 1 := by
  have e : (-1*r) * (∫ t in a..b, fade 1 r t a) = fade 1 r b a - fade 1 r a a := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => fade 1 r t a) (fun t _ => fade_deriv 1 r t a)
      ((continuous_const.mul ((fade_cont 1 r).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable ..)
  have x : fade 1 r a a = 1 := by simp [fade]
  linarith [(fade_pos 1 r b a).le]

theorem initial_mass (l : a ≤ b) (r : ℝ) (x : Paths a b) :
    r * ‖incl a b (initialPath l r x)‖ ≤ ‖x‖ := by
  let τ := (⟨a,left_mem_Icc.mpr l⟩ : Icc a b)
  rw [incl_norm_of_eq l (g:=fun t => Damped.kernel r t a*x τ) (fun _ => rfl),timeMass]
  simp only [norm_mul,Damped.kernel,Complex.norm_of_nonneg (fade_pos ..).le]
  rw [intervalIntegral.integral_mul_const,← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg (x τ)) (decay_integral a b r)).trans
    (ContinuousMap.norm_coe_le_norm x τ)

theorem initial_cap (l : a ≤ b) (h : 0 ≤ r) (x : Paths a b) :
    ‖initialPath l r x‖ ≤ ‖x‖ := by
  apply path_bound (norm_nonneg _)
  intro t
  change ‖Damped.kernel r t a*x ⟨a,left_mem_Icc.mpr l⟩‖ ≤ _
  rw [norm_mul,Damped.kernel,Complex.norm_of_nonneg (fade_pos ..).le]
  exact (mul_le_of_le_one_left (norm_nonneg (x ⟨a,left_mem_Icc.mpr l⟩)) (fade_one zero_le_one
    (mul_nonneg h (sub_nonneg.mpr t.property.1)))).trans (ContinuousMap.norm_coe_le_norm x _)

end

/-! ## The rescaled exponential path solves the exact mode equation -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

variable {r ξ : ℝ} {l : a ≤ b}

theorem decay_law (l : a ≤ b) (r : ℝ) (x : Paths a b) :
    Evolves (initialPath l r x) (incl a b ((-(r:ℂ)) • initialPath l r x)) := by
  let c := x ⟨a,left_mem_Icc.mpr l⟩
  let f (t : ℝ) := Damped.kernel r t a*c
  have t : Continuous f := ((kernel_cont r).comp
    (continuous_id.prodMk continuous_const)).mul continuous_const
  refine evolves_of_deriv (f:=f) (g:=fun t => (-(r:ℂ))*f t)
    (fun _ => rfl) (fun _ => rfl) ?_ (continuous_const.mul t)
  intro t
  simpa only [f,mul_assoc] using (kernel_derivative r t a).mul_const c

def cooling (l : a ≤ b) (N : ℤ) (L : ℝ) (p : ℤ → Paths a b) (m : ℤ) :=
  initialPath l (price L (waveNo N m)) (p m)

theorem cooling_mode (l : a ≤ b) (N : ℤ) (L : ℝ) (p : ℤ → Paths a b) (m : ℤ) :
    Evolves (cooling l N L p m)
      (incl a b (balance N 1 L 0 (cooling l N L p) m)) := by
  have e : balance N 1 L 0 (cooling l N L p) m =
      (-(price L (waveNo N m):ℂ)) • cooling l N L p m := by
    simp only [balance,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,scalarTerm,fourth_symbol,price,
      Complex.ofReal_add,Complex.ofReal_one,one_smul]
    ext t : 1
    simp only [ContinuousMap.zero_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact decay_law _ _ _

theorem cooling_trace (l : a ≤ b) (N : ℤ) (L : ℝ) (p : ℤ → Paths a b) (x : ℝ) :
    view N (cooling l N L p) (⟨a,left_mem_Icc.mpr l⟩,x) =
    view N p (⟨a,left_mem_Icc.mpr l⟩,x) := by
  simp [view,value,cooling,initialPath,Damped.kernel,fade]

end

/-! ## Fourth-order integrated gain from the initial trace alone -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

variable {r ξ : ℝ} {l : a ≤ b}

theorem cooling_cap (l : a ≤ b) (s : OrderSum (LongPeriod.weight N) 5 p)
    (L : ℝ) (k : i ≤ 4) :
    OrderSum (LongPeriod.weight N) 1 (scalarTerm N i (cooling l N L p)) ∧
    uniform N (scalarTerm N i (cooling l N L p)) ≤ orderNorm (LongPeriod.weight N) 5 p := by
  have u (m : ℤ) : LongPeriod.weight N m^1 * ‖scalarTerm N i (cooling l N L p) m‖ ≤
      LongPeriod.weight N m^5 * ‖p m‖ := by
    let w := LongPeriod.weight N m
    have d : 1 ≤ w := weight_one N m
    have r := pow_le_pow_left₀ (abs_nonneg (waveNo N m))
      (show |waveNo N m| ≤ w from le_add_of_nonneg_left zero_le_one) i
    have t : ‖cooling l N L p m‖ ≤ ‖p m‖ := initial_cap l (by unfold price; positivity) _
    rw [scalarTerm,norm_smul,norm_pow,TwoModes.symbolN,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    apply mul_le_mul _ t (norm_nonneg _) (pow_nonneg (zero_le_one.trans d) _)
    exact (mul_le_mul_of_nonneg_left r (pow_nonneg (zero_le_one.trans d) _)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ d (by omega))
  have z : OrderSum (LongPeriod.weight N) 1 (scalarTerm N i (cooling l N L p)) :=
    s.of_nonneg_of_le (fun m =>
      mul_nonneg (pow_nonneg ((long_weight N).nn _) _) (norm_nonneg _)) u
  exact ⟨z,z.tsum_le_tsum u s⟩

theorem cooling_integral (l : a ≤ b) (uL : 0 < L) (s : OrderSum (LongPeriod.weight N) 1 p)
    (k : i ≤ 4) : integralCost N (scalarTerm N i (cooling l N L p)) ≤ gain L i * uniform N p := by
  apply (dominated (M:=gain L i) (q:=incl a b ∘ scalarTerm N i (cooling l N L p)) s ?_).2
  intro m
  have t := initial_mass l (price L (waveNo N m)) (p m)
  rw [Function.comp_apply,scalarTerm,map_smul,norm_smul,norm_pow,TwoModes.symbolN,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,gain,
    le_inv_mul_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (price_bound uL _ k) (norm_nonneg _)).trans t

end

/-! ## Physical evolution of the homogeneous lift on every closed slab -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

variable {r ξ : ℝ} {l : a ≤ b}

variable (l : a ≤ b) (s : OrderSum (LongPeriod.weight N) 5 p) (L : ℝ)

include s
theorem cooling_classical : Classical 4 (view N (cooling l N L p)) := by
  have g (i) (r : i ≤ 4) := (cooling_cap l s L r).1
  intro τ
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
  · intro i k
    change Continuous (Terminal.slice (jet i (view N (cooling l N L p))) τ)
    rw [closed_jet g k]
    exact Terminal.slice_cont (show Cap N 1 _ _ from ⟨_,g i k,rfl,le_rfl⟩) τ
  intro i k
  change Differentiable ℝ (Terminal.slice (jet i (view N (cooling l N L p))) τ)
  rw [closed_jet g k.le,Terminal.slice_eq]
  exact fun x => (signal_space l x (g i k.le) (g (i+1) k) τ).differentiableAt

theorem cooling_equation :
    let u := view N (cooling l N L p)
    Time l u (-weighted L u-jet 4 u) := by
  intro u
  have g (i) (r : i ≤ 4) := (cooling_cap l s L r).1
  have t := g 0 (by decide)
  rw [Damped.scalar_zero] at t
  have z : OrderSum (LongPeriod.weight N) 1 (0 : ℤ → Paths a b) := by simp [OrderSum]
  have h : Time l u (view N (balance N 1 L 0 (cooling l N L p))) :=
    fun _ y x => signal_time l x t (balance_sum z 1 L t (g 4 le_rfl))
      (cooling_mode l N L p) y
  rw [balance_value z _ _ t (g 4 le_rfl),view_zero,Complex.ofReal_one,one_smul,zero_sub,
    ← closed_jet g le_rfl] at h
  exact h

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.initial_mass
#print axioms MigrationGeometry.Carrier.TraceSpace.initial_cap
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_mode
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_trace
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_cap
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_integral
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_classical
#print axioms MigrationGeometry.Carrier.TraceSpace.cooling_equation
