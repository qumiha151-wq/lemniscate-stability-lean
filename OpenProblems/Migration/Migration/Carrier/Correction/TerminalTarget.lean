import Migration.Carrier.Correction.CorrectionRadius

/-! # The switch target (4.1)-(4.2) and quantitative embedding from correction estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}

def charge (C : ℝ) (p : ℕ) (N κ : ℝ) (j : ℕ) :=
  if j≤1 then low C p N κ else high C p N κ

theorem charge_add (C D : ℝ) (p : ℕ) (N κ : ℝ) (j : ℕ) :
    charge (C+D) p N κ j = charge C p N κ j + charge D p N κ j := by
  unfold charge high low
  split <;> ring

structure Errors (G : ℝ → ℝ) (C : ℝ) (p : ℕ) (N κ : ℝ) : Prop where
  regular : ContDiff ℝ 2 G
  bound : ∀ j≤2, ∀ q : ℝ, |iteratedDeriv j G q| ≤ charge C p N κ j

theorem Errors.add (a : Errors G C p N κ) (b : Errors R D p N κ) :
    Errors (G+R) (C+D) p N κ := by
  refine ⟨a.regular.add b.regular,fun j h q => ?_⟩
  have w : (j:WithTop ℕ∞) ≤ 2 := by exact_mod_cast h
  rw [iteratedDeriv_add (a.regular.of_le w).contDiffAt (b.regular.of_le w).contDiffAt,charge_add]
  exact (abs_add_le _ _).trans (add_le_add (a.bound _ h _) (b.bound _ h _))

theorem Errors.height (a : Errors G C p N κ) (q : ℝ) : |G q| ≤ low C p N κ := by
  simpa [charge] using a.bound 0 (by decide) q

theorem Errors.slope (a : Errors G C p N κ) (q : ℝ) : |deriv G q| ≤ low C p N κ := by
  simpa [charge] using a.bound 1 (by decide) q

theorem Errors.bend (a : Errors G C p N κ) (q : ℝ) : |iteratedDeriv 2 G q| ≤ high C p N κ := by
  simpa [charge] using a.bound 2 le_rfl q

theorem Errors.split (a : Errors G C p N κ) (w : Room C p N κ) :
    (∀ x y, |G x| + |deriv G y| ≤ base N κ * tol N κ) ∧
    ∀ q, |iteratedDeriv 2 G q| ≤ tol N κ := by
  refine ⟨fun x y => ?_,fun q => (a.bend q).trans w.second⟩
  exact (add_le_add (a.height x) (a.slope y)).trans (by rw [←two_mul]; exact w.small)

end

/-! ## A single uniform bound for the first three derivatives of the exact fast trace -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}

theorem charge_ge (n : 1≤N) (c : 0≤C) (a : admissible κ) (p j : ℕ) :
    C * amplitude N κ / N^2 ≤ charge C p N κ j := by
  have u : low C p N κ ≤ charge C p N κ j := by
    unfold charge
    split
    · exact le_rfl
    · exact low_le_high n c _ _
  apply le_trans _ u
  rw [mul_div_assoc]
  exact mul_le_mul (le_mul_of_one_le_right c (loss_ge n p)) (radius_ge_fast n a)
    (div_nonneg (rpow_pos_of_pos (by linarith : 0<N) _).le (sq_nonneg N))
      (mul_nonneg c (loss_pos n p).le)

theorem fast_constant (F : Pulse.Family) :
    ∃ C : ℝ, 0<C ∧ ∀ j≤2, ∀ l : ℝ, |l|≤F.ε → ∀ N q : ℝ,
      |iteratedDeriv j (rem F N l) q| ≤ C * |l| / N^2 := by
  choose B c r using rem_size F
  obtain ⟨i,_,v⟩ := Finset.exists_max_image (Finset.range 3) B (by simp)
  refine ⟨B i,c i,fun j a l b N q => ?_⟩
  exact (r j l b N q).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v j (Finset.mem_range.mpr (by omega))) (abs_nonneg _))
    (sq_nonneg _))

def fastCost (F : Pulse.Family) := (fast_constant F).choose

theorem fastCost_pos (F : Pulse.Family) : 0<fastCost F := (fast_constant F).choose_spec.1

theorem fast_errors (h : Window F N κ) (p : ℕ) :
    Errors (rem F N (amplitude N κ)) (fastCost F) p N κ := by
  refine ⟨(rem_smooth F h.gain N).of_le (WithTop.coe_le_coe.mpr le_top : ((2:ℕ):WithTop ℕ∞)≤∞),
    fun j b q => ?_⟩
  have r := (fast_constant F).choose_spec.2 j b _ h.gain N q
  rw [abs_of_pos (show 0<amplitude N κ from rpow_pos_of_pos h.pos _)] at r
  exact r.trans (charge_ge (by linarith [h.large]) (fastCost_pos F).le h.power p j)

theorem combined (h : Window F N κ) (b : Errors R C p N κ) :
    Errors (terminalError F N κ R) (fastCost F + C) p N κ :=
  (fast_errors h p).add b

end

/-! ## The terminal target and uniform embeddedness from estimates on a correction -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}

/-- Terminal profile and errors (4.1)-(4.2), stated with independent evaluation angles. -/
structure Target (F : Pulse.Family) (S : Band) (N κ : ℝ) (H G : ℝ → ℝ) : Prop where
  trace : ∀ q, let l := amplitude N κ
    H q = shift F N l + F.gain l q/(2*N) + ripple F N l q +
      Lift.initial N q + S.U (base N κ) (peak N) 0 q + G q
  lower_shift : amplitude N κ^3 / N * (F.A.m₀/24) < shift F N (amplitude N κ)
  upper_shift : shift F N (amplitude N κ) < amplitude N κ^3 / N * (F.A.m₀/8)
  odd_size : ∀ q, |S.U (base N κ) (peak N) 0 q| ≤ 5*base N κ
  lower : ∀ q∈Ioo 0 π, base N κ*sin q ≤ S.U (base N κ) (peak N) 0 q
  tip : deriv (S.U (base N κ) (peak N) 0) 0 = peak N + base N κ
  error : ∀ x y, |G x| + |deriv G y| ≤ base N κ * amplitude N κ ^ (1/8:ℝ)
  second : ∀ q, |iteratedDeriv 2 G q| ≤ amplitude N κ ^ (1/8:ℝ)

def Stable (F : Pulse.Family) (N κ C : ℝ) (p : ℕ) : Prop :=
  ∀ (S : Band) (J : ℕ) (t : ℝ), t≤0 → ∀ R : ℝ → ℝ,
    Function.Periodic R (2*π) → Differentiable ℝ R →
    (∀ q, |deriv R q| ≤ low C p N κ) →
    Embedded (past F S N κ J t + R) (base N κ)

theorem stable (h : Window F N κ) (w : Room C p N κ) : Stable F N κ C p :=
  fun S J _ u _ g d b => h.uniform S J u g d (fun q => (b q).trans w.slope)

theorem eventually_target (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) (c : 0≤C) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, Stable F m κ C p ∧
      (Even m → ∀ S : Band, S.m=count m → ∀ (J : ℕ) (R : ℝ → ℝ),
        Errors R C p m κ → Target F S m κ (past F S m κ J 0 + R) (terminalError F m κ R)) := by
  have d : 0≤fastCost F + C := add_nonneg (fastCost_pos F).le c
  have r : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (eventually_window F a b),r.eventually (room a c p),
    r.eventually (room a d p),r.eventually (shift_bounds F a (by linarith))]
    with m h u v w
  refine ⟨stable h u,fun z S i J R g => ?_⟩
  obtain ⟨e,f⟩ := (combined h g).split v
  obtain ⟨x,y,j⟩ := h.odd_terminal i
  simp only [tol_eq h.pos] at e f
  exact ⟨h.at_switch z S J R,w.2.1,w.2.2,x,y,j,e,f⟩

end

/-! ## The sum of the two suprema in (4.2) -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}
variable {R G : ℝ → ℝ} {S : Band} {t q : ℝ}

/-- Uniform norm on the full angle line, used below only on bounded functions. -/
def uniform (f : ℝ → ℝ) : ℝ := ⨆ q, |f q|

theorem uniform_le {A : ℝ} (e : ∀ q, |G q| ≤ A) : uniform G ≤ A :=
  ciSup_le e

theorem uniform_sum {A : ℝ} (e : ∀ x y, |G x| + |R y| ≤ A) :
    uniform G + uniform R ≤ A := by
  apply le_sub_iff_add_le.mp
  apply uniform_le
  intro x
  rw [le_sub_iff_add_le,add_comm]
  exact le_sub_iff_add_le.mp (uniform_le (fun y => by linarith only [e x y]))

theorem Target.norms {H : ℝ → ℝ} (h : Target F S N κ H G) :
    uniform G + uniform (deriv G) ≤ base N κ * amplitude N κ ^ (1/8:ℝ) ∧
    uniform (iteratedDeriv 2 G) ≤ amplitude N κ ^ (1/8:ℝ) :=
  ⟨uniform_sum h.error,uniform_le h.second⟩

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Errors.add
#print axioms MigrationGeometry.Carrier.Correction.Errors.split
#print axioms MigrationGeometry.Carrier.Correction.fast_errors
#print axioms MigrationGeometry.Carrier.Correction.combined
#print axioms MigrationGeometry.Carrier.Correction.stable
#print axioms MigrationGeometry.Carrier.Correction.eventually_target
#print axioms MigrationGeometry.Carrier.Correction.Target.norms
