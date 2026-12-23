import Migration.Carrier.EvenHeat.LiftEstimates

/-! # Redistribution of half the gain and zero averages at every time -/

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
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
def full (u : ℝ → ℝ) : ℝ := (2*π)⁻¹ * ∫ q in (0:ℝ)..2*π, u q

theorem mean_full (c : Continuous u) (p : Function.Periodic u π) : mean u = full u := by
  have a := p.intervalIntegral_add_eq 0 (-(π/2))
  have b := p.intervalIntegral_add_eq π (-(π/2))
  rw [zero_add,show -(π/2)+π=π/2 by ring] at a
  rw [show π+π=2*π by ring,show -(π/2)+π=π/2 by ring] at b
  rw [mean,full,←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 π)
    (c.intervalIntegrable π (2*π)),a,b,mul_inv]
  ring

theorem mean_scale (u : ℝ → ℝ) (x : ℝ) : mean (fun q => x * u q) = x * mean u := by
  rw [mean,mean,intervalIntegral.integral_const_mul,mul_left_comm]

theorem cancel_mode (u : ℝ → ℝ) (J j i : ℕ) (t : ℝ) :
    (∫ q in -(π/2)..π/2, term u J j 0 i t q) = 0 := by
  have e : harmonic i*(π/2)=((i+1:ℕ):ℝ)*π := by rw [harmonic_eq]; push_cast; ring
  simp only [term,angular_zero,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left cos (harmonic_pos i).ne',integral_cos,
    mul_neg,e,sin_neg,sin_nat_mul_pi]
  simp

theorem Regular.cancel (d : Regular u) (J j : ℕ) (t : ℝ) :
    mean (field u J j 0 t) = 0 := by
  have p : -(π/2)≤π/2 := by linarith [pi_pos]
  have h := hasSum_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc (-(π/2)) (π/2)))
    (F:=fun i => term u J j 0 i t) (f:=field u J j 0 t)
    (fun i _ => majorant u J j 0 i)
    (fun i => (show Continuous (term u J j 0 i t) by unfold term angular; fun_prop).aestronglyMeasurable)
    (fun i => ae_of_all _ fun q => term_le _ _ _ _ _ _ _)
    (ae_of_all _ fun _ => d.major J j 0) (integrable_const _)
    (ae_of_all _ fun q => (d.sum J j 0 t q).hasSum)
  simp only [←intervalIntegral.integral_of_le p,cancel_mode] at h
  rw [mean,h.unique hasSum_zero,mul_zero]

end

/-! ## Redistributing one half of a profile over the circle -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
def balanced (u : ℝ → ℝ) (N q : ℝ) := -(2*N)⁻¹ * u q

theorem Regular.balanced_reg (d : Regular u) (N : ℝ) : Regular (balanced u N) :=
  ⟨contDiff_const.mul d.smooth,fun q => by rw [balanced,balanced,d.periodic q],
    fun q => by rw [balanced,balanced,d.even q]⟩

theorem Regular.balanced_terminal (d : Regular u) (N : ℝ) (J : ℕ) (q : ℝ) :
    field (balanced u N) J 0 0 0 q = (full u - u q)/(2*N) := by
  rw [(d.balanced_reg N).terminal,balanced,show mean (balanced u N) = -(2*N)⁻¹ * mean u
    from mean_scale u _,mean_full d.smooth.continuous d.periodic]
  ring

theorem Regular.unit_decay (d : Regular u)
    (b : ∀ q∈Icc (-(π/2)) (π/2), |iteratedDeriv P u q| ≤ A) :
    Decay u 1 (2^P * (2*A)) P := by
  intro i
  have l : mesh 1 i ≤ 2 * harmonic i := by unfold mesh; linarith [harmonic_ge i]
  rw [mul_one]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mesh_pos zero_lt_one i).le l P) (abs_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.bound b i) (by positivity)

theorem Regular.balanced_decay (d : Regular u) (n : 0<N)
    (b : ∀ q∈Icc (-(π/2)) (π/2), |iteratedDeriv P u q| ≤ A) :
    Decay (balanced u N) 1 (2^P * A / N) P := by
  have r (q : ℝ) (w : q∈Icc (-(π/2)) (π/2)) :
      |iteratedDeriv P (balanced u N) q| ≤ (2*N)⁻¹ * A := by
    unfold balanced
    rw [iteratedDeriv_const_mul _ (d.smooth.of_le (WithTop.coe_le_coe.mpr le_top : (P:WithTop ℕ∞)≤∞)).contDiffAt,
      abs_mul,abs_neg,abs_of_pos (by positivity : 0<(2*N)⁻¹)]
    exact mul_le_mul_of_nonneg_left (b q w) (by positivity)
  have g := (d.balanced_reg N).unit_decay r
  rwa [show (2:ℝ)^P * (2*((2*N)⁻¹*A)) = 2^P*A/N by ring] at g

def spreadCost (J k : ℕ) (C : ℝ) := fee J * (2^(2*k+4) * C)

theorem Regular.spread (d : Regular u) (n : 2≤N)
    (b : ∀ q∈Icc (-(π/2)) (π/2), |iteratedDeriv (2*k+4) u q| ≤ B * |l|^3)
    (w : k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Global (balanced u N) k J α N 1 (spreadCost J k B * |l|^3 / N) := by
  have z := (d.balanced_decay (by linarith : 0<N) b).global zero_lt_one n
    (by linarith) w h e
  simpa only [spreadCost,mul_assoc,mul_div_assoc] using z

end

/-! ## The exact terminal contribution of the two even corrections -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
def offset (u : ℝ → ℝ) (N : ℝ) := full u / (2*N) - full (Lift.initial N)

def corrections (u : ℝ → ℝ) (N : ℝ) (J : ℕ) (t q : ℝ) :=
  field (balanced u N) J 0 0 t q + field (Lift.initial N) J 0 0 t q

theorem lift_regular (n : 2≤N) (b : 8≤N^(39/200:ℝ)) : Regular (Lift.initial N) :=
  Lift.regular (Lift.admissible n b).1 (Lift.admissible n b).2.1 _

theorem lift_mean (n : 2≤N) (b : 8≤N^(39/200:ℝ)) :
    |full (Lift.initial N)| ≤ Lift.meanCost * N^(-(201/200:ℝ)) := by
  have d := lift_regular n b
  rw [←mean_full d.smooth.continuous d.periodic]
  exact (Lift.at_scale n b le_rfl le_rfl (α:=0) ⟨le_rfl,by norm_num⟩).average

theorem lift_terminal (n : 2≤N) (b : 8≤N^(39/200:ℝ)) (J : ℕ) (q : ℝ) :
    field (Lift.initial N) J 0 0 0 q = Lift.initial N q - full (Lift.initial N) := by
  have d := lift_regular n b
  rw [d.terminal,mean_full d.smooth.continuous d.periodic]

theorem Regular.pair_terminal (d : Regular u) (n : 2≤N) (b : 8≤N^(39/200:ℝ)) (J : ℕ) (q : ℝ) :
    N⁻¹ * u q + corrections u N J 0 q = offset u N + u q/(2*N) + Lift.initial N q := by
  rw [corrections,d.balanced_terminal,lift_terminal n b,offset]
  ring

theorem Regular.no_mean (d : Regular u) (n : 2≤N) (b : 8≤N^(39/200:ℝ)) (J : ℕ) (t : ℝ) :
    full (field (balanced u N) J 0 0 t) = 0 ∧
      full (field (Lift.initial N) J 0 0 t) = 0 := by
  have g (v : ℝ → ℝ) (a : Regular v) : full (field v J 0 0 t) = 0 := by
    have c : Continuous (field v J 0 0 t) := continuous_iff_continuousAt.mpr fun q =>
      (a.spatial _ _ _ _ q).continuousAt
    rw [←mean_full c (field_periodic _ _ _ _ _),a.cancel]
  exact ⟨g _ (d.balanced_reg N),g _ (lift_regular n b)⟩

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.mean_full
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.cancel
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.balanced_terminal
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.spread
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.pair_terminal
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.no_mean
#print axioms MigrationGeometry.Carrier.EvenHeat.lift_mean
