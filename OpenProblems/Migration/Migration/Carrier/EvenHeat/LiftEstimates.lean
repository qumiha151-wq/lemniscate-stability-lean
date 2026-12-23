import Migration.Carrier.EvenHeat.FlatLift

/-! # Global, divided and off-turn lift bounds in (4.10) with the exact exponents -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace EvenHeat

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}
namespace Lift
variable {W H κ : ℝ}

def rise (N : ℝ) := N^(19/100:ℝ)
def length (N : ℝ) := N^(61/100:ℝ)
def width (N : ℝ) := N^(-(39/200:ℝ))
def size (N : ℝ) := N^(-(81/100:ℝ))
def initial (N : ℝ) := height (width N) (size N)

theorem width_pos (p : 0<N) : 0<width N := rpow_pos_of_pos p _
theorem size_pos (p : 0<N) : 0<size N := rpow_pos_of_pos p _

theorem width_sq (p : 0<N) : width N ^ 2 = length N / N := by
  have e : length N / N = N^(61/100:ℝ) / N^(1:ℝ) := by rw [rpow_one,length]
  rw [width,pow_two,←rpow_add p,e,←rpow_sub p]
  norm_num

theorem width_eq (p : 0<N) : width N = Real.sqrt (length N / N) := by
  rw [←width_sq p,sqrt_sq (width_pos p).le]

theorem size_eq (p : 0<N) : size N = rise N / N := by
  have e : rise N / N = N^(19/100:ℝ) / N^(1:ℝ) := by rw [rpow_one,rise]
  rw [e,←rpow_sub p,size]
  norm_num

theorem original (p : 0<N) (q : ℝ) :
    initial N q = rise N / N * χ (N*(1-|cos q|)/length N) := by
  rw [initial,height,size_eq p,argument,width_sq p,div_div_eq_mul_div,mul_comm _ N]

theorem scales (p : 0<N) :
    size N / width N = N^(-(123/200:ℝ)) ∧
    size N / width N^2 = N^(-(42/100:ℝ)) ∧
    size N * width N = N^(-(201/200:ℝ)) := by
  unfold size width
  rw [pow_two,←rpow_add p,←rpow_sub p,←rpow_sub p,←rpow_add p]
  norm_num

theorem admissible (n : 2≤N) (b : 8≤N^(39/200:ℝ)) :
    0<width N ∧ width N≤1/8 ∧ 1≤width N*N := by
  have p : 0<N := by linarith
  refine ⟨width_pos p,?_,?_⟩
  · rw [width,rpow_neg p.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) b
  rw [width,rpow_neg p.le,inv_mul_eq_div,le_div_iff₀ (rpow_pos_of_pos p _),one_mul]
  exact (rpow_le_rpow_of_exponent_le (by linarith : 1≤N)
    (by norm_num : (39/200:ℝ)≤1)).trans_eq (rpow_one N)

theorem eventually : ∀ᶠ N : ℝ in atTop, 2≤N ∧ 8≤N^(39/200:ℝ) :=
  (eventually_ge_atTop _).and ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<39/200)).eventually
    (eventually_ge_atTop _))

end Lift

end

/-! ## All estimates of (4.10) for the lift at their exact rational scales -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open TimeFourier
variable {F : ℝ × ℝ → ℂ} {C R ξ : ℝ}
variable {Z : ℝ} {P : ℕ}
namespace Lift
variable {W H κ : ℝ}
open HeatFourier
variable {J : ℕ}

def price (J k : ℕ) := fee J * amount k
def meanCost := mean_size.choose

theorem price_pos (J k : ℕ) : 0 < price J k := mul_pos (fee_pos J) (amount_pos k)
theorem meanCost_pos : 0 < meanCost := mean_size.choose_spec.1

structure Exact (J k : ℕ) (N α : ℝ) : Prop where
  reg : Regular (initial N)
  average : |mean (initial N)| ≤ meanCost * N^(-(201/200:ℝ))
  height : Records k N α (price J k * N^(-(81/100:ℝ)))
    (field (initial N) J 0 0) (spectrum (initial N) J 0 α (angular 0))
  slope : Records k N α (price J k * N^(-(123/200:ℝ)))
    (field (initial N) J 0 1) (spectrum (initial N) J 0 α (angular 1))
  second : Records k N α (price J k * N^(-(42/100:ℝ)))
    (field (initial N) J 0 2) (spectrum (initial N) J 0 α (angular 2))
  ratio : Records k N α (price J k * N^(-(42/100:ℝ)))
    (divided (initial N) J 0) (spectrum (initial N) J 0 α quotient)
  localized : ∀ (G : ℝ → ℝ) (B : ℝ), Continuous G → 0≤B → Off.Away G B 4 →
    Off.Local (initial N) J k α N (amount k * N^(-(201/200:ℝ)) * B) G

theorem at_scale (n : 2≤N) (b : 8≤N^(39/200:ℝ)) (h : 1≤k) (w : k≤J)
    (a : α∈Set.Icc (0:ℝ) (1/2)) : Exact J k N α := by
  have p : 0<N := by linarith
  obtain ⟨r,v,s⟩ := admissible n b
  have m := mean_size.choose_spec.2 _ r v (size N)
  have g := fields r v n s h w a (size N)
  rw [abs_of_pos (size_pos p)] at m g
  obtain ⟨u,d,c⟩ := scales p
  refine ⟨regular r v _,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,c] at m
    exact m
  · simpa only [initial,price,mul_assoc,size] using g.1.height
  · simpa only [initial,price,mul_assoc,mul_div_assoc,u] using g.1.slope
  · simpa only [initial,price,mul_assoc,mul_div_assoc,d] using g.1.second
  · simpa only [initial,price,mul_assoc,mul_div_assoc,d] using g.1.ratio
  · intro G B f z y
    rw [←c,←mul_assoc]
    exact g.2 G B f z y

end Lift

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.original
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.scales
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.eventually
#print axioms MigrationGeometry.Carrier.EvenHeat.Lift.at_scale
