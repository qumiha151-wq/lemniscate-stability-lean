import Migration.Carrier.TimeSynthesis.MovingRadius

/-! # A quarter power for height and one hundredth for mass after all logarithmic losses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Correction
variable {f g : ℝ → ℝ} {x y A B K N V : ℝ} {p k J : ℕ} {c : ℕ → ℝ}

def LogBound (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N in atTop, 0 ≤ f N ∧ f N ≤ C*loss j N

namespace LogBound

theorem const (a : 0≤A) : LogBound (fun _ => A) := by
  refine ⟨A+1,by positivity,0,Eventually.of_forall fun N => ⟨a,?_⟩⟩
  simp [loss]

theorem logarithm : LogBound log := by
  refine ⟨1,zero_lt_one,1,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N n
  exact ⟨log_nonneg n,by rw [loss,pow_one,one_mul]; linarith⟩

theorem prod_loss (p k : ℕ) (N : ℝ) : loss (p+k) N = loss p N * loss k N :=
  pow_add ..

theorem add (a : LogBound f) (b : LogBound g) : LogBound (fun N => f N+g N) := by
  obtain ⟨C,c,p,h⟩ := a
  obtain ⟨D,d,q,i⟩ := b
  refine ⟨C+D,by positivity,p+q,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,i] with N n v w
  rw [add_mul,prod_loss]
  have s := loss_ge n p
  have t := loss_ge n q
  refine ⟨add_nonneg v.1 w.1,add_le_add (v.2.trans ?_) (w.2.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) t) c.le
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) s) d.le

theorem mul (a : LogBound f) (b : LogBound g) : LogBound (fun N => f N*g N) := by
  obtain ⟨C,c,p,h⟩ := a
  obtain ⟨D,d,q,i⟩ := b
  refine ⟨C*D,by positivity,p+q,?_⟩
  filter_upwards [h,i] with N v w
  refine ⟨mul_nonneg v.1 w.1,(mul_le_mul v.2 w.2 w.1 (v.1.trans v.2)).trans_eq ?_⟩
  rw [prod_loss]
  ring

theorem pow (a : LogBound f) (p : ℕ) : LogBound (fun N => f N^p) := by
  induction p with
  | zero => simpa only [pow_zero] using (const zero_le_one)
  | succ p i => simpa only [pow_succ] using i.mul a

theorem absorb (a : LogBound f) (b : x<y) :
    ∀ᶠ N : ℝ in atTop, f N*N^x ≤ N^y := by
  obtain ⟨C,c,p,h⟩ := a
  filter_upwards [h,absorb_gap b (inv_pos.mpr c) p,eventually_gt_atTop 0] with N v r n
  apply (mul_le_mul_of_nonneg_right v.2 (rpow_pos_of_pos n x).le).trans
  rw [mul_assoc]
  exact (le_inv_mul_iff₀ c).mp r

end LogBound

end

/-! ## Polylogarithmic control of all costs in the moving symbol estimates -/

section
open Correction
variable {f g : ℝ → ℝ} {x y A B K N V : ℝ} {p k J : ℕ} {c : ℕ → ℝ}

theorem eventually_thin : ∀ᶠ N in atTop, Thin N (frequency 0) := by
  have e := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<77/100)).eventually_le_const
    (by norm_num : (0:ℝ)<1/200000000)
  filter_upwards [e,eventually_ge_atTop 1] with N r n
  exact ⟨n,r,frequency_line _⟩

namespace LogBound

theorem height : LogBound ceiling := by
  have z := Density.Phase.height_large
  refine ⟨(213820*Density.Phase.heightC)*(3+101/100),by positivity,1,?_⟩
  filter_upwards [eventually_thin] with N h
  exact ⟨zero_le_one.trans h.ceilings.1,h.ceiling_log⟩

theorem derivatives : LogBound budget :=
  ((const (by norm_num : (0:ℝ)≤16)).mul height).add (const (by norm_num : (0:ℝ)≤18))

theorem distance_bound (p : 0≤B) (J : ℕ) (c : ℕ → ℝ) :
    LogBound (distance J c B) :=
  (const p).add ((const (zero_le_one.trans (cap_one J c))).mul logarithm)

theorem factor_bound (k : ℕ) : LogBound (TimeAlgebra.factor k) :=
  (const (by positivity : (0:ℝ)≤2^(k+2))).mul
    ((const (by norm_num : (0:ℝ)≤16)).mul logarithm)

theorem spread_bound (a : LogBound f) (s : LogBound g) (p : 0≤B) (J : ℕ) (c : ℕ → ℝ) :
    LogBound (fun N => spread J N B c (f N) (g N)) :=
  (((const (Nat.cast_nonneg J.factorial)).mul (s.pow J)).mul a).mul
    ((const zero_le_one).add ((const zero_le_two).mul (distance_bound p J c)))

theorem cost_bound (a : LogBound f) (s : LogBound g) (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (fun N => cost J k N B c (f N) (g N)) :=
  a.add ((factor_bound k).mul ((const (expense_pos (rate_one (cap_one J c) J) k).le).mul
    (spread_bound a s p J c)))

def shiftFactor (r i J : ℕ) (c : ℕ → ℝ) (N : ℝ) :=
  8 * log N * expense (r+i+1) (rate J (cap J c))

theorem shift_bound (r i J : ℕ) (c : ℕ → ℝ) : LogBound (shiftFactor r i J c) :=
  ((const (by norm_num : (0:ℝ)≤8)).mul logarithm).mul
    (const (expense_pos (rate_one (cap_one J c) J) _).le)

theorem high_bound (a : LogBound f) (s : LogBound g) (p : 0≤B) (J k ℓ : ℕ) (c : ℕ → ℝ) :
    LogBound (fun N => highCost J k ℓ N B c (f N) (g N)) := by
  simpa only [highCost,moveCost,pow_zero,one_mul,shiftFactor] using
    a.add ((shift_bound (k+1+ℓ) 0 J c).mul (spread_bound a s p J c))

end LogBound

end

/-! ## Exact extraction of the two high frequency powers before absorbing logarithmic losses -/

section
open Correction
variable {f g : ℝ → ℝ} {x y A B K N V : ℝ} {p k J : ℕ} {c : ℕ → ℝ}

open LogBound

theorem spread_linear (J : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S K : ℝ) :
    spread J N B c (A*K) S = spread J N B c A S * K := by
  unfold spread MovingDensity.major
  ring

theorem cost_linear (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S K : ℝ) :
    cost J k N B c (A*K) S = cost J k N B c A S * K := by
  rw [cost,cost,spread_linear]
  ring

theorem move_linear (J r : ℕ) (N : ℝ) (c : ℕ → ℝ) :
    moveCost r 1 (rate J (cap J c)) N = shiftFactor r 1 J c N * width N := by
  unfold shiftFactor moveCost
  ring

def heightFactor (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  8*shiftFactor (k+5) 1 J c N*spread J N B c (ceiling N) (budget N)

def massFactor (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  cost J k N B c (24*shiftFactor (k+4) 1 J c N*spread J N B c (4*ceiling N) (budget N)) 16

theorem height_factor (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (heightFactor J k B c) :=
  ((const (by norm_num : (0:ℝ)≤8)).mul (shift_bound _ _ _ _)).mul
    (spread_bound height derivatives p J c)

theorem mass_factor (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (massFactor J k B c) :=
  cost_bound (((const (by norm_num : (0:ℝ)≤24)).mul (shift_bound _ _ _ _)).mul
    (spread_bound ((const (by norm_num : (0:ℝ)≤4)).mul height) derivatives p J c))
    (const (by norm_num : (0:ℝ)≤16)) p J k c

theorem height_power (n : 1≤N) (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (K : ℝ) :
    heightCost J k N B c K = heightFactor J k B c N * N^(-(26/100:ℝ)) * K := by
  have y : width N/cutoff N=N^(-(26/100:ℝ)) := by
    rw [width,cutoff,← rpow_sub (zero_lt_one.trans_le n)]
    norm_num
  rw [heightCost,move_linear,spread_linear,heightFactor,←y]
  ring

theorem mass_power (n : 1≤N) (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (K : ℝ) :
    massPrice J k N B c K = massFactor J k B c N * N^(-(2/100:ℝ)) * K := by
  have u : width N*N^(24/100:ℝ)/cutoff N=N^(-(2/100:ℝ)) := MovingDensity.high_gain n
  rw [massPrice,massCost,move_linear,← mul_assoc 4,spread_linear,massFactor,
    ← cost_linear,← cost_linear,←u]
  congr 1
  ring

end

/-! ## Uniform smallness for the two actual Fourier error densities -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

theorem high_prices (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ K : ℝ, 0≤K →
      heightCost J k N B c K ≤ N^(-(25/100:ℝ))*K ∧
      massPrice J k N B c K ≤ N^(-(1/100:ℝ))*K := by
  filter_upwards [eventually_ge_atTop 1,
    (height_factor p J k c).absorb (by norm_num : -(26/100:ℝ)< -(25/100:ℝ)),
    (mass_factor p J k c).absorb (by norm_num : -(2/100:ℝ)< -(1/100:ℝ))] with N n a b
  intro K e
  rw [height_power n,mass_power n]
  exact ⟨mul_le_mul_of_nonneg_right a e,mul_le_mul_of_nonneg_right b e⟩

theorem high_small (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∀ᶠ N : ℝ in atTop, ∀ {K : ℝ} {D : ℝ → Split} {d : ℝ → ℝ} {l : ℝ}, 0≤K →
    Lines D (fun η => K*high N (envelope k N) η) →
    Parameters.Control J N B c d l →
    Continuous (Function.uncurry (correction 1 d l (fullSlot D .y))) ∧
    (∀ ξ q, ‖correction 1 d l (fullSlot D .y) ξ q‖ ≤
      N^(-(25/100:ℝ))*K*TimeAlgebra.weight 1 k N ξ) ∧
    Swept d l (massError N D d l) (N^(-(1/100:ℝ))*K) (envelope k N) := by
  filter_upwards [eventually_ge_atTop 2,eventually_thin,high_prices p J k c] with N n t e
  intro K D d l u h v
  have m := h.mass_price u t n r v a
  have b := (h.high_time u t n (by omega) v a 0 0).2.2.1
  obtain ⟨y,z⟩ := e K u
  refine ⟨b,fun ξ q => ((h.high_errors u t n r v ξ q).1.trans
    (mul_le_mul_of_nonneg_right y (TimeAlgebra.weight_pos _ _ _ _).le)),
    m.joint,?_,m.integrable,m.exact_at⟩
  exact fun ξ q => (m.bound ξ q).trans (mul_le_mul_of_nonneg_right z (envelope_pos _ _ _).le)

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.add
#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.mul
#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.pow
#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.absorb
#print axioms MigrationGeometry.Carrier.TimeSynthesis.eventually_thin
#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.cost_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.LogBound.high_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.spread_linear
#print axioms MigrationGeometry.Carrier.TimeSynthesis.cost_linear
#print axioms MigrationGeometry.Carrier.TimeSynthesis.height_factor
#print axioms MigrationGeometry.Carrier.TimeSynthesis.mass_factor
#print axioms MigrationGeometry.Carrier.TimeSynthesis.height_power
#print axioms MigrationGeometry.Carrier.TimeSynthesis.mass_power
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_prices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_small
