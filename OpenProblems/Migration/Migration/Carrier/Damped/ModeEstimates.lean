import Migration.Carrier.Comparison.ComparisonInput

/-! # Causal zero-data fourth-order multipliers and sharp derivative estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

def kernel (r t s : ℝ) : ℂ := fade 1 r t s

theorem kernel_cont (r : ℝ) : Continuous (Function.uncurry (kernel r)) := by
  unfold kernel fade Function.uncurry
  fun_prop

theorem kernel_bound (r a b : ℝ) :
    KernelBound 1 r a b 1 (kernel r) := by
  refine ⟨kernel_cont r,zero_lt_one,zero_le_one,?_⟩
  intro t _ s _ _
  rw [kernel,Complex.norm_of_nonneg (fade_pos ..).le,one_mul]

theorem kernel_derivative (r t s : ℝ) :
    HasDerivAt (fun u => kernel r u s) (-(r:ℂ)*kernel r t s) t := by
  have d := ((((hasDerivAt_id' t).sub_const s).const_mul r).const_mul (-1)).exp
  apply d.ofReal_comp.congr_deriv
  simp only [kernel,fade,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem response_deriv (r a t : ℝ) {f : ℝ → ℂ} (h : Continuous f) :
    HasDerivAt (response (kernel r) a f)
      (f t - (r:ℂ)*response (kernel r) a f t) t := by
  have k := (kernel_cont r).mul (h.comp continuous_snd)
  have g := triangle_deriv (F:=fun p => kernel r p.1 p.2*f p.2)
    (G:=fun p => (-(r:ℂ))*(kernel r p.1 p.2*f p.2))
    k (continuous_const.mul k)
    (fun y x => by simpa only [mul_assoc] using
      (kernel_derivative r y x).mul_const (f x)) a t
  apply g.congr_deriv
  have z : kernel r t t = 1 := by simp [kernel,fade]
  rw [z,one_mul,intervalIntegral.integral_const_mul,neg_mul,sub_eq_add_neg]
  rfl

end

/-! ## Zero initial data, sharp bound and time equation for one frequency -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) {x y : Paths a b}

def source (l : a ≤ b) (d : ℝ) (x : Paths a b) := (d:ℂ) • liftPath l x
def responsePath (l : a ≤ b) (d r : ℝ) (x : Paths a b) : Paths a b :=
  ⟨fun t => response (kernel (d*r)) a (source l d x) t,
    (response_cont (kernel_cont _) (continuous_const.smul (liftPath_cont l x)) _).comp
      continuous_subtype_val⟩

theorem response_zero (d r : ℝ) (x : Paths a b) :
    responsePath l d r x ⟨a,left_mem_Icc.mpr l⟩ = 0 := response_start ..

theorem response_sub (d r : ℝ) (x y : Paths a b) :
    responsePath l d r (x-y) = responsePath l d r x - responsePath l d r y := by
  have k : source l d (x-y) + source l d y = source l d x := by
    funext t
    simp [source,liftPath,mul_sub]
  symm
  apply sub_eq_iff_eq_add.mpr
  refine ContinuousMap.ext (fun t => ?_)
  have e := response_add (kernel_cont (d*r))
    (show Continuous (source l d (x-y)) from continuous_const.smul (liftPath_cont l _))
    (show Continuous (source l d y) from continuous_const.smul (liftPath_cont l _)) a
  rw [k] at e
  exact congrFun e t

theorem response_law (d r : ℝ) (x : Paths a b) :
    Evolves (responsePath l d r x)
      (incl a b ((d:ℂ) • (x-(r:ℂ) • responsePath l d r x))) := by
  let y := response (kernel (d*r)) a (source l d x)
  have s : Continuous (source l d x) := continuous_const.smul (liftPath_cont l x)
  refine evolves_of_deriv (f:=y) (g:=fun t => source l d x t - ((d*r:ℝ):ℂ)*y t)
    (fun _ => rfl) ?_ (fun t => response_deriv _ _ t s)
    (s.sub (continuous_const.mul (response_cont (kernel_cont _) s _)))
  intro t
  change (d:ℂ)*(x t-(r:ℂ)*y t) = (d:ℂ)*liftPath l x t - _*y t
  rw [liftPath_eq,Complex.ofReal_mul,mul_sub,mul_assoc]

end

/-! ## The sharp fourth derivative and the gain on every lower derivative -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) {x y : Paths a b}

theorem response_norm (hd : 0 < d) (hr : 0 < r) (x : Paths a b) :
    r * ‖responsePath l d r x‖ ≤ ‖x‖ := by
  rw [mul_comm,← le_div_iff₀ hr]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  have h : ∀ s ∈ Icc a b, ‖source l d x s‖ ≤ d*‖x‖ := by
    intro s _
    change ‖(d:ℂ)*liftPath l x s‖ ≤ _
    rw [norm_mul,Complex.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (liftPath_le ..) hd.le
  have z := (kernel_bound (d*r) a b).sup
    (show Continuous (source l d x) from continuous_const.smul (liftPath_cont l x))
    h t.property
  rw [abs_of_pos (mul_pos hd hr),one_mul,one_mul,start,if_pos (mul_pos hd hr).le,
    mul_assoc,mul_comm r] at z
  exact (le_div_iff₀ hr).mpr (le_of_mul_le_mul_left z hd)

def price (L ξ : ℝ) := L^4 + ξ^4
def gain (L : ℝ) (i : ℕ) := (L^(4-i))⁻¹

theorem price_bound (u : 0 < L) (ξ : ℝ) (k : i ≤ 4) :
    L^(4-i)*|ξ|^i ≤ price L ξ := by
  unfold price
  rcases le_total L |ξ| with a|a
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.le a _) (by positivity)).trans ?_
    rw [← pow_add,Nat.sub_add_cancel k,show |ξ|^4 = ξ^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]]
    exact le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) a _) (by positivity)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel k]
  exact le_add_of_nonneg_right (by positivity)

end

/-! ## Sharp estimates for the actual long-period spatial symbols -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) {x y : Paths a b}

variable (hd : 0 < d) (uL : 0 < L)

def paths (l : a ≤ b) (N : ℤ) (d L : ℝ) (p : ℤ → Paths a b) (m : ℤ) :=
  responsePath l d (price L (waveNo N m)) (p m)

theorem paths_sub (N : ℤ) (d L : ℝ) (p q : ℤ → Paths a b) :
    paths l N d L (p-q) = paths l N d L p - paths l N d L q :=
  funext fun m => response_sub _ _ _ (p m) (q m)

theorem fourth_symbol (N m : ℤ) : TwoModes.symbolN N m ^ 4 = ((waveNo N m ^ 4:ℝ):ℂ) := by
  rw [TwoModes.symbolN,mul_pow,Complex.ofReal_pow,show Complex.I^4=1 by
    rw [show 4 = 2*2 by rfl,pow_mul,Complex.I_sq]; norm_num,mul_one]

include hd uL
theorem spatial_gain (N : ℤ) (p : ℤ → Paths a b) (k : i ≤ 4) (m : ℤ) :
    ‖scalarTerm N i (paths l N d L p) m‖ ≤ gain L i * ‖p m‖ := by
  let ξ := waveNo N m
  have c : 0 < price L ξ := by unfold price; positivity
  have t := response_norm l hd c (p m)
  rw [scalarTerm,norm_smul,norm_pow,TwoModes.symbolN,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,gain,le_inv_mul_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (price_bound uL ξ k) (norm_nonneg _)).trans t

end

/-! ## Weighted summability without a loss in the fourth-order constant -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) {x y : Paths a b}

variable (hd : 0 < d) (uL : 0 < L)

theorem coefficient_bound (s : OrderSum (LongPeriod.weight N) j p)
    (d : ∀ m, ‖q m‖ ≤ M*‖p m‖) :
    OrderSum (LongPeriod.weight N) j q ∧ orderNorm (LongPeriod.weight N) j q ≤ M*orderNorm (LongPeriod.weight N) j p := by
  have h (m : ℤ) : LongPeriod.weight N m ^ j * ‖q m‖ ≤ M*(LongPeriod.weight N m ^ j * ‖p m‖) := by
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (d m) (pow_nonneg ((long_weight N).nn _) _)
  have z := s.hasSum.mul_left M
  have u : OrderSum (LongPeriod.weight N) j q := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg ((long_weight N).nn _) _) (norm_nonneg _)) h z.summable
  exact ⟨u,hasSum_le h u.hasSum z⟩

theorem scalar_zero (N : ℤ) (p : ℤ → Paths a b) : scalarTerm N 0 p = p := by
  funext m; simp [scalarTerm]

include hd uL
theorem summed_gain (s : OrderSum (LongPeriod.weight N) j p) (k : i ≤ 4) :
    OrderSum (LongPeriod.weight N) j (scalarTerm N i (paths l N d L p)) ∧
    orderNorm (LongPeriod.weight N) j (scalarTerm N i (paths l N d L p)) ≤
      gain L i * orderNorm (LongPeriod.weight N) j p :=
  coefficient_bound s (spatial_gain l hd uL N p k)

theorem paths_sum (s : OrderSum (LongPeriod.weight N) j p) : OrderSum (LongPeriod.weight N) j (paths l N d L p) := by
  simpa only [scalar_zero] using (summed_gain l hd uL s (i:=0) (by decide)).1

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.response_deriv
#print axioms MigrationGeometry.Carrier.Damped.response_zero
#print axioms MigrationGeometry.Carrier.Damped.response_sub
#print axioms MigrationGeometry.Carrier.Damped.response_law
#print axioms MigrationGeometry.Carrier.Damped.response_norm
#print axioms MigrationGeometry.Carrier.Damped.price_bound
#print axioms MigrationGeometry.Carrier.Damped.fourth_symbol
#print axioms MigrationGeometry.Carrier.Damped.spatial_gain
#print axioms MigrationGeometry.Carrier.Damped.coefficient_bound
#print axioms MigrationGeometry.Carrier.Damped.summed_gain
