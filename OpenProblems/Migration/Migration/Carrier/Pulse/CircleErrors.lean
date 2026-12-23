import Migration.Carrier.Pulse.CircleSymmetry

/-! # Global residuals and all fast-time estimates for the reflected pulse -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

def heightError (l N t q : ℝ) :=
  derivWithin (fun u => F.y l N u q) (Iic 0) t + deriv (F.z l N t) q + F.y l N t q -
    2*F.B l N t q*cos q*F.z l N t q / sin q + 2*F.B l N t q*deriv (F.z l N t) q

def massError (l N t q : ℝ) :=
  (∫ u in Iic t, deriv (F.I l N u) q) -
    (F.D l N t q * (sin q^2 + F.z l N t q^2) - sin q^2)

theorem height_error_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.heightError l N t q = F.S.closedHeight F.d l N t (angle q) := by
  have i := turn_ratio b.1
  rw [heightError,(F.z_q a n k b).deriv,F.B_eq a n k b,F.z_eq a n k b,
    Patch.closedHeight]
  unfold y
  have j := (regular b.1).1
  have u := b.2.2.1
  rw [div_eq_div_iff j u] at i
  congr 2
  apply (div_eq_div_iff j u).mpr
  linear_combination 2 * Patch.physicalB F.d l N t (angle q) * F.S.physicalZ l N t (angle q) * i

theorem rate_integrable (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (q : ℝ) :
    IntegrableOn (fun u => deriv (F.I l N u) q) (Iic t) := by
  by_cases b : angle q ∈ F.A.K
  · apply (F.good.toPositive.rate_integrable a n (F.good.side _ b) k).congr_fun
      _ measurableSet_Iic
    exact fun u h => (F.I_q a n ((mem_Iic.mp h).trans k) (F.chart_of_mem b)).deriv.symm
  · have i (u : ℝ) : deriv (F.I l N u) q = 0 :=
      ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
        ((F.A.absent b).mono fun _ e => F.absent_I e l N u)).deriv
    simp only [i]
    exact integrableOn_zero

theorem mass_error_eq (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (b : F.chart q) :
    F.massError l N t q = F.S.massError F.d l N t (angle q) := by
  have w : (∫ u in Iic t, deriv (F.I l N u) q) =
      ∫ u in Iic t, F.S.rate F.d l N (angle q) u := by
    apply setIntegral_congr_fun measurableSet_Iic
    exact fun u h => (F.I_q a n ((mem_Iic.mp h).trans k) b).deriv
  rw [massError,w,F.D_eq a n k b,F.z_eq a n k b,mul_pow,orient_sq,one_mul,
    Patch.massError,sin_angle,sq_abs]

theorem absent_errors (i : angle q ∉ F.A.K) (l N t : ℝ) :
    F.heightError l N t q=0 ∧ F.massError l N t q=0 := by
  have a : (fun u => F.y l N u q) = fun _ => 0 :=
    funext fun u => (F.absent i l N u).1
  have b : deriv (F.z l N t) q=0 :=
    ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ h => F.absent_z h l N t)).deriv
  have c (u : ℝ) : deriv (F.I l N u) q=0 :=
    ((hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ h => F.absent_I h l N u)).deriv
  simp [heightError,massError,D,a,b,c,(F.absent i l N t).1,F.absent_z i,F.absent_B i]

end Family

end

/-! ## All fixed fast-time orders of the two errors uniformly on the entire circle -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

def E (l N q r : ℝ) := F.heightError l N (r/N^2) q
def P (l N q r : ℝ) := F.massError l N (r/N^2) q

theorem active_errors (a : |l|≤F.ε) (n : 1≤N) (h : angle q ∈ F.A.K) :
    EqOn (F.E l N q) (F.S.fastHeight F.d l N (angle q)) (Iic 0) ∧
    EqOn (F.P l N q) (F.S.fastMass F.d l N (angle q)) (Iic 0) := by
  have b := F.chart_of_mem h
  exact ⟨fun _ k => F.height_error_eq a n (div_nonpos_of_nonpos_of_nonneg k (sq_nonneg N)) b,
    fun _ k => F.mass_error_eq a n (div_nonpos_of_nonpos_of_nonneg k (sq_nonneg N)) b⟩

theorem inactive_errors (l N : ℝ) (h : angle q ∉ F.A.K) :
    F.E l N q = (fun _ => 0) ∧ F.P l N q = (fun _ => 0) :=
  ⟨funext fun _ => (F.absent_errors h l N _).1,funext fun _ => (F.absent_errors h l N _).2⟩

theorem all_angles (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε/2 → ∀ N : ℝ, 2≤N → ∀ q : ℝ,
      ContDiffOn ℝ ∞ (F.E l N q) (Iic 0) ∧ ContDiffOn ℝ ∞ (F.P l N q) (Iic 0) ∧
      ∀ r : ℝ, r≤0 →
        |iteratedDerivWithin j (F.E l N q) (Iic 0) r| ≤ C * |l| * N⁻¹ * Real.exp (r/2) ∧
        |iteratedDerivWithin j (F.P l N q) (Iic 0) r| ≤ C * |l| * N⁻¹^2 * Real.exp (r/2) := by
  obtain ⟨C,c,e⟩ := F.good.all_orders j
  refine ⟨C,c,fun l hl N n q => ?_⟩
  by_cases h : angle q ∈ F.A.K
  · obtain ⟨a,b,w⟩ := e l hl N n _ h
    obtain ⟨i,u⟩ := F.active_errors (hl.trans (half_le_self F.good.pos.le))
      (by linarith : 1≤N) h
    refine ⟨a.congr i,b.congr u,fun r hr => ?_⟩
    have k : r∈Iic 0 := hr
    rw [iteratedDerivWithin_congr i k,iteratedDerivWithin_congr u k]
    exact w r hr
  · obtain ⟨i,u⟩ := F.inactive_errors l N h
    rw [i,u]
    refine ⟨contDiffOn_const,contDiffOn_const,fun r _ => ?_⟩
    have v : 0<N := by linarith
    have z : iteratedDerivWithin j (fun _ : ℝ => (0:ℝ)) (Iic 0) = 0 := by
      clear e
      induction j with
      | zero => rw [iteratedDerivWithin_zero]; rfl
      | succ j ih => rw [iteratedDerivWithin_succ,ih]; ext; simp
    rw [z,Pi.zero_apply,abs_zero]
    constructor <;> positivity

end Family

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Family.height_error_eq
#print axioms MigrationGeometry.Carrier.Pulse.Family.rate_integrable
#print axioms MigrationGeometry.Carrier.Pulse.Family.mass_error_eq
#print axioms MigrationGeometry.Carrier.Pulse.Family.absent_errors
#print axioms MigrationGeometry.Carrier.Pulse.Family.all_angles
