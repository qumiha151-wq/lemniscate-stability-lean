import Migration.Carrier.HeightSeparation
import Migration.Carrier.Evolution.FrozenInverse

/-! # Uniform inversion of the Jacobi operator on every higher power of the unstable amplitude -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency Evolution Evolution.Frozen
variable {j m : ℕ} {μ : ℝ} (D : JacobiBasis 0)

def growth := -Jet.ground

theorem growth_pos : 0 < growth := neg_pos.mpr Jet.ground_neg

theorem negative_unique {V W : Jet} (p : μ < 0) (h : Jet.value V W ≠ 0)
    (c : Quasi (Frequency.phase 0) (Jet.value V W))
    (e : ∀ x, Jet.image V W x = μ * Jet.value V W x) : μ = Jet.ground := by
  obtain ⟨_,A,j,_⟩ := Jet.ground_state
  have q := cyclic_zero.mp c
  by_cases r : V.v = 0
  · have w : W.v ≠ 0 := by
      intro k
      apply h
      funext x
      simp [Jet.value,pair_expr,r,k]
    have t : W.Negative μ := ⟨p,fun x => congrArg Complex.im (q x),w,fun x => by
      simpa [Jet.image,Jet.value,pairC] using congrArg Complex.im (e x)⟩
    exact t.unique_value j
  have t : V.Negative μ := ⟨p,fun x => congrArg Complex.re (q x),r,fun x => by
    simpa [Jet.image,Jet.value,pairC] using congrArg Complex.re (e x)⟩
  exact t.unique_value j

theorem minimum (i : D.I) : -growth ≤ D.μ i := by
  rw [growth,neg_neg]
  rcases lt_or_ge (D.μ i) 0 with p|p
  · obtain ⟨V,W,u,q,e⟩ := (D.eigen i).jets
    exact (negative_unique p (u ▸ D.nonzero i) q e).symm.le
  exact Jet.ground_neg.le.trans p

/-- Physical time derivative on the power of degree m+2. -/
def rate (m : ℕ) : ℝ := ((m:ℝ)+2)*growth

def divisor (m : ℕ) (μ : ℝ) := rate m + μ

theorem twice (m : ℕ) : 2*growth ≤ rate m := by
  unfold rate
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) growth_pos.le

theorem bounds (m : ℕ) (q : -growth ≤ μ) :
    growth ≤ divisor m μ ∧ |μ| ≤ divisor m μ ∧ rate m ≤ 2*divisor m μ := by
  have v := twice m
  have := growth_pos
  unfold divisor
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

theorem positive (m : ℕ) (i : D.I) : 0 < divisor m (D.μ i) :=
  growth_pos.trans_le (bounds m (minimum D i)).1

end

/-! ## Uniform fourth-order and time-derivative estimates for every higher power -/

section

open Frequency Evolution Evolution.Frozen
variable {j m : ℕ} {μ : ℝ} (D : JacobiBasis 0)

def price := 16*(1+growth⁻¹)

theorem price_pos : 0 < price := by
  have := growth_pos
  unfold price
  positivity

theorem rate_pos (m : ℕ) : 0 < rate m :=
  (mul_pos (by norm_num) growth_pos).trans_le (twice m)

theorem eig_price (m : ℕ) (q : -growth ≤ μ) : eig μ^4 ≤ price*divisor m μ := by
  have a := growth_pos
  obtain ⟨p,h,_⟩ := bounds m q
  have v : 1 ≤ growth⁻¹*divisor m μ := (le_inv_mul_iff₀ a).mpr (by simpa)
  have e := radius_nn μ
  have s := a.trans_le p
  rw [price,eig]
  rcases le_total (Frequency.radius μ) 1 with t|t
  · have z := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Frequency.radius μ)
      (show 1+Frequency.radius μ ≤ 2 by linarith) 4
    linarith
  have z := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Frequency.radius μ)
    (show 1+Frequency.radius μ ≤ 2*Frequency.radius μ by linarith) 4
  rw [mul_pow,radius_pow] at z
  linarith

def resolve (m : ℕ) (μ : ℝ) (z : ℂ) := z / (divisor m μ : ℂ)

theorem resolve_size (m : ℕ) (q : -growth ≤ μ) (z : ℂ) :
    eig μ^4 * ‖resolve m μ z‖ ≤ price*‖z‖ ∧ ‖(rate m:ℂ) * resolve m μ z‖ ≤ 2*‖z‖ := by
  have s := growth_pos.trans_le (bounds m q).1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rate_pos m).le,resolve,norm_div,
    Complex.norm_real,Real.norm_of_nonneg s.le,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ s,div_le_iff₀ s,mul_right_comm price,mul_right_comm (2:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right (eig_price _ q) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (bounds _ q).2.2 (norm_nonneg _)⟩

theorem resolve_eq (m : ℕ) (q : -growth ≤ μ) (z : ℂ) :
    (rate m:ℂ)*resolve m μ z + (μ:ℂ)*resolve m μ z = z := by
  rw [← add_mul,← Complex.ofReal_add,resolve]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (growth_pos.trans_le (bounds m q).1).ne')

end

/-! ## Resolvent in spectral coordinates at arbitrary Wiener order -/

section

open Frequency Evolution Evolution.Frozen
variable {j m : ℕ} {μ : ℝ} (D : JacobiBasis 0)

variable {f g : ℤ → ℂ} (s : OrderSum wt j f)
  {x : D.I → ℂ}

def modes (m : ℕ) (x : D.I → ℂ) (i : D.I) := resolve m (D.μ i) (x i)

theorem modal_gain (m : ℕ) (h : OrderSum (eig ∘ D.μ) j x) :
    OrderSum (eig ∘ D.μ) (j+4) (modes D m x) ∧
    orderNorm (eig ∘ D.μ) (j+4) (modes D m x) ≤ price*orderNorm (eig ∘ D.μ) j x := by
  have l (i : D.I) : eig (D.μ i) ^ (j+4) * ‖modes D m x i‖ ≤ price*(eig (D.μ i)^j * ‖x i‖) := by
    rw [pow_add,mul_assoc,mul_left_comm price]
    exact mul_le_mul_of_nonneg_left (resolve_size m (minimum D i) _).1 (pow_pos (eig_pos _) _).le
  have t := (show Summable (fun i => eig (D.μ i) ^ j * ‖x i‖) from h).mul_left price
  have b := t.of_nonneg_of_le (fun i => mul_nonneg (pow_pos (eig_pos _) _).le (norm_nonneg _)) l
  exact ⟨b,(b.tsum_le_tsum l t).trans_eq (tsum_mul_left ..)⟩

theorem modal_time (m : ℕ) (h : OrderSum (eig ∘ D.μ) j x) :
    OrderSum (eig ∘ D.μ) j (fun i => (rate m:ℂ)*modes D m x i) ∧
    orderNorm (eig ∘ D.μ) j (fun i => (rate m:ℂ)*modes D m x i) ≤ 2*orderNorm (eig ∘ D.μ) j x := by
  have l (i : D.I) : eig (D.μ i) ^ j * ‖(rate m:ℂ)*modes D m x i‖ ≤
      2*(eig (D.μ i)^j * ‖x i‖) := by
    rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (resolve_size m (minimum D i) _).2 (pow_pos (eig_pos _) _).le
  have t := (show Summable (fun i => eig (D.μ i) ^ j * ‖x i‖) from h).mul_left 2
  have b := t.of_nonneg_of_le (fun i => mul_nonneg (pow_pos (eig_pos _) _).le (norm_nonneg _)) l
  exact ⟨b,(b.tsum_le_tsum l t).trans_eq (tsum_mul_left ..)⟩

theorem zero_band : |(0:ℝ)| ≤ 1 := by norm_num

def solve (m : ℕ) (f : ℤ → ℂ) := synth 0 D.F (modes D m (analyze 0 D.F f))

def speed (m : ℕ) (f : ℤ → ℂ) (n : ℤ) := (rate m:ℂ)*solve D m f n

theorem speed_eq (m : ℕ) (f : ℤ → ℂ) :
    speed D m f = synth 0 D.F (fun i => (rate m:ℂ)*modes D m (analyze 0 D.F f) i) := by
  funext n
  simp only [speed,solve,synth,smul_eq_mul,← tsum_mul_left]
  exact tsum_congr fun i => mul_left_comm _ _ _

end

/-! ## The coefficient equation and estimates back in physical Fourier variables -/

section

open Frequency Evolution Evolution.Frozen
variable {j m : ℕ} {μ : ℝ} (D : JacobiBasis 0)

variable {f g : ℤ → ℂ} (s : OrderSum wt j f)
  {x : D.I → ℂ}

def cost (j : ℕ) :=
  (cellCost jacU jacV (j+4)*price + cellCost jacU jacV j*2) * (2*cellCost jacU jacV j)

theorem cost_pos (j : ℕ) : 0 < cost j := by
  have := price_pos
  have := cost_positive j
  have := cost_positive (j+4)
  unfold cost
  positivity

include s

theorem solve_bound (m : ℕ) :
    OrderSum wt (j+4) (solve D m f) ∧ OrderSum wt j (speed D m f) ∧
    orderNorm wt (j+4) (solve D m f) + orderNorm wt j (speed D m f) ≤
      cost j * orderNorm wt j f := by
  obtain ⟨p,q⟩ := (D.system.analysis zero_band s).2
  obtain ⟨v,r⟩ := modal_gain D m p
  obtain ⟨w,t⟩ := modal_time D m p
  obtain ⟨e,d⟩ := (D.system.synthesis zero_band v).2
  obtain ⟨a,b⟩ := (D.system.synthesis zero_band w).2
  rw [speed_eq]
  refine ⟨e,a,(add_le_add (d.trans (mul_le_mul_of_nonneg_left r (cost_positive _).le))
    (b.trans (mul_le_mul_of_nonneg_left t (cost_positive _).le))).trans ?_⟩
  rw [cost,← mul_assoc,← mul_assoc (cellCost jacU jacV j),← add_mul,mul_assoc _ (2*_)]
  exact mul_le_mul_of_nonneg_left q (add_nonneg
    (mul_nonneg (cost_positive _).le price_pos.le) (mul_nonneg (cost_positive _).le (by norm_num)))

theorem solve_eq (m : ℕ) : speed D m f + jacobi 0 (solve D m f) = f := by
  have p := (D.system.analysis zero_band s).2.1
  have a := (modal_gain D m p).1
  have v := (D.system.synthesis zero_band (modal_time D m p).1).1
  have w := (D.system.synthesis zero_band (spectral_action a).1).1
  rw [speed_eq,solve,jacobi_synth D zero_band a]
  refine Eq.trans ?_ (D.synth_analyze zero_band s)
  funext n
  rw [Pi.add_apply,synth,synth,synth,← (v n).tsum_add (w n)]
  refine tsum_congr fun i => ?_
  rw [← smul_add,smul_eq_mul (D.μ i:ℂ)]
  exact congrArg (fun z : ℂ => cf 0 (D.F i) n • z) (resolve_eq m (minimum D i) _)

end

/-! ## Exact linearity of the response on the absolute-sum domain -/

section

open Frequency Evolution Evolution.Frozen
variable {j m : ℕ} {μ : ℝ} (D : JacobiBasis 0)

variable {f g : ℤ → ℂ} (s : OrderSum wt j f)
  {x : D.I → ℂ}

include s in
theorem solve_sub (m : ℕ) (t : OrderSum wt j g) :
    solve D m (f-g) = solve D m f - solve D m g := by
  obtain ⟨u,v,_⟩ := D.system.analysis zero_band s
  obtain ⟨w,h,_⟩ := D.system.analysis zero_band t
  have a := (D.system.synthesis zero_band (modal_gain D m v).1).1
  have b := (D.system.synthesis zero_band (modal_gain D m h).1).1
  have eq (i : D.I) :
      analyze 0 D.F (f-g) i = analyze 0 D.F f i - analyze 0 D.F g i := by
    rw [analyze,analyze,analyze,← (u i).tsum_sub (w i)]
    exact tsum_congr fun n => smul_sub ..
  funext n
  rw [Pi.sub_apply,solve,solve,solve,synth,synth,synth,← (a n).tsum_sub (b n)]
  exact tsum_congr fun i => by rw [modes,eq,resolve,sub_div,smul_sub]; rfl

include s in
theorem speed_sub (m : ℕ) (t : OrderSum wt j g) :
    speed D m (f-g) = speed D m f - speed D m g := by
  funext n
  rw [speed,solve_sub D s m t,Pi.sub_apply,mul_sub]
  rfl

theorem solve_zero (m : ℕ) : solve D m 0 = 0 := by
  have s : OrderSum wt 0 (0 : ℤ → ℂ) := by simp [OrderSum]
  simpa using solve_sub D s m s

theorem speed_zero (m : ℕ) : speed D m 0 = 0 := by
  funext n
  simp [speed,solve_zero]

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.negative_unique
#print axioms MigrationGeometry.Carrier.Departure.minimum
#print axioms MigrationGeometry.Carrier.Departure.bounds
#print axioms MigrationGeometry.Carrier.Departure.positive
#print axioms MigrationGeometry.Carrier.Departure.eig_price
#print axioms MigrationGeometry.Carrier.Departure.resolve_size
#print axioms MigrationGeometry.Carrier.Departure.resolve_eq
#print axioms MigrationGeometry.Carrier.Departure.modal_gain
#print axioms MigrationGeometry.Carrier.Departure.modal_time
#print axioms MigrationGeometry.Carrier.Departure.speed_eq
#print axioms MigrationGeometry.Carrier.Departure.cost_pos
#print axioms MigrationGeometry.Carrier.Departure.solve_bound
#print axioms MigrationGeometry.Carrier.Departure.solve_eq
#print axioms MigrationGeometry.Carrier.Departure.solve_sub
#print axioms MigrationGeometry.Carrier.Departure.speed_sub
#print axioms MigrationGeometry.Carrier.Departure.solve_zero
