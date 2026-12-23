import Migration.Carrier.EvenHeat.CubicShift

/-! # The actual background throughout the past, including its terminal trace and stable embedding -/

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
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters
open SlowHeat
variable {S : Band} {R : ℝ → ℝ} {c : ℝ}

structure Window (N κ : ℝ) : Prop where
  large : 2≤N
  lift : 8≤N^(39/200:ℝ)
  power : admissible κ
  pulse : |amplitude N κ|≤F.ε/2

theorem eventually_window (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ N : ℝ in atTop, Window F N κ := by
  filter_upwards [small F a] with N h
  exact ⟨h.1,h.2.1,⟨a.le,b⟩,(abs_of_pos h.2.2.1).trans_le h.2.2.2⟩

def evenPart (N κ : ℝ) (J : ℕ) (t : ℝ) := core F N (amplitude N κ) J t
def past (S : Band) (N κ : ℝ) (J : ℕ) (t : ℝ) :=
  evenPart F N κ J t + S.U (base N κ) (peak N) t

theorem even_symm (N κ : ℝ) (J : ℕ) (t q : ℝ) : evenPart F N κ J t (-q) = evenPart F N κ J t q :=
  (symm F N (amplitude N κ) J t q).1

theorem even_period (N κ : ℝ) (J : ℕ) (t : ℝ) : Function.Periodic (evenPart F N κ J t) (2*π) := by
  simpa only [evenPart,Nat.cast_ofNat] using (symm F N (amplitude N κ) J t).period.nat_mul 2

variable {F}

theorem Window.pos (h : Window F N κ) : 0<N := by linarith [h.large]

theorem Window.gain (h : Window F N κ) : |amplitude N κ| ≤ F.ε :=
  h.pulse.trans (half_le_self F.good.pos.le)

theorem Window.even_diff (h : Window F N κ) (J : ℕ) (t : ℝ) :
    Differentiable ℝ (evenPart F N κ J t) := by
  have d := (F.y_smooth h.gain (by linarith [h.large] : 1≤N) t).differentiable (by simp)
  have r := (regular F h.gain).balanced_reg N
  have z := lift_regular h.large h.lift
  exact d.add (Differentiable.add (f:=field _ J 0 0 t) (g:=field _ J 0 0 t)
    (fun q => (r.spatial _ _ _ _ q).differentiableAt)
    (fun q => (z.spatial _ _ _ _ q).differentiableAt))

theorem Window.turn (h : Window F N κ) (s : sin q=0) (S : Band) (J : ℕ) (t : ℝ) :
    deriv (past F S N κ J t) q = S.d (base N κ) (peak N) t * cos q := by
  have d := h.even_diff J t
  rw [past,deriv_add (d q) (S.U_q _ _ _ _).differentiableAt,
    even_derivative (even_period _ _ _ _ _) (even_symm _ _ _ _ _) d s,
    (S.U_q _ _ _ _).deriv,zero_add,S.turn s]

end Background

end

/-! ## Quantitative embedding throughout the past with a general slope perturbation -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters
open SlowHeat
variable {S : Band} {R : ℝ → ℝ} {c : ℝ}
variable {F}

structure Embedded (H : ℝ → ℝ) (d : ℝ) : Prop where
  period : Function.Periodic (oval H) (2*π)
  simple : InjOn (oval H) (Ico 0 (2*π))
  immersed : ∀ q, deriv (oval H) q ≠ 0
  margin : 0<d
  separation : ∀ q∈Ioo 0 π, d * sin q ≤ H q - H (-q)

theorem Window.perturbed (h : Window F N κ) (S : Band) (J : ℕ) (u : t≤0)
    (p : Function.Periodic R (2*π)) (d : Differentiable ℝ R)
    (r : ∀ x, |deriv R x|≤c) (w : π*c<2*base N κ) :
    Embedded (past F S N κ J t + R) (2*base N κ-π*c) := by
  obtain ⟨e,g,m,l⟩ := S.simple (peak_pos h.pos).le u (even_symm F N κ J t)
    (even_period F N κ J t) (h.even_diff J t) p d r w
  exact ⟨e,g,m,sub_pos.mpr w,l⟩

theorem Window.embedded (h : Window F N κ) (S : Band) (J : ℕ) (u : t≤0) :
    Embedded (past F S N κ J t) (2*base N κ) := by
  have y := base_pos h.pos κ
  have a := h.perturbed S J u (R:=0) (c:=0) (fun _ => rfl) (differentiable_const 0)
    (fun _ => by simp) (by simpa using (by positivity : 0<2*base N κ))
  simpa using a

theorem Window.turn_at_switch (h : Window F N κ) (S : Band) (J : ℕ) :
    deriv (past F S N κ J 0) 0 = base N κ + peak N ∧
    deriv (past F S N κ J 0) π = -(base N κ + peak N) := by
  rw [h.turn sin_zero,h.turn sin_pi,cos_zero,cos_pi,S.tip,mul_one,mul_neg_one]
  exact ⟨rfl,rfl⟩

theorem Window.odd_size (h : Window F N κ) (a : S.m=count N) (u : t≤0) (q : ℝ) :
    |S.U (base N κ) (peak N) t q| ≤ 5*base N κ := by
  have w : 1≤N := by linarith [h.large]
  have i := base_pos h.pos κ
  have j := relative_size w h.power
  rw [←a] at j
  have m : 0<(S.m:ℝ) := by exact_mod_cast S.pos
  have b := S.U_size (peak_pos h.pos).le u (base N κ) q
  have g := (abs_sub_abs_le_abs_sub _ _).trans b
  rw [abs_mul,abs_of_pos i] at g
  have z : 4*peak N/S.m ≤ 4*base N κ := (div_le_iff₀ m).mpr (by linarith only [j])
  linarith only [g,z,mul_le_of_le_one_right i.le (abs_sin_le_one q)]

end Background

end

/-! ## Separating the nonlinear error in the terminal height and the sheet gap -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
open SlowHeat.Parameters
open SlowHeat
variable {S : Band} {R : ℝ → ℝ} {c : ℝ}

def terminalError (N κ : ℝ) (R : ℝ → ℝ) := rem F N (amplitude N κ) + R

variable {F}

theorem Window.at_switch {m : ℕ} (h : Window F m κ) (v : Even m) (S : Band) (J : ℕ)
    (R : ℝ → ℝ) (q : ℝ) :
    let N : ℝ := m
    let l := amplitude N κ
    (past F S N κ J 0 + R) q = shift F N l + F.gain l q/(2*N) + ripple F N l q +
      Lift.initial N q + S.U (base N κ) (peak N) 0 q + terminalError F N κ R q := by
  simp only [past,Pi.add_apply,evenPart,terminal F v h.gain h.large h.lift,terminalError]
  ring

theorem Window.odd_terminal (h : Window F N κ) (b : S.m=count N) :
    let u := S.U (base N κ) (peak N) 0
    (∀ q, |u q| ≤ 5*base N κ) ∧
      (∀ q∈Ioo 0 π, base N κ*sin q ≤ u q) ∧ deriv u 0 = peak N + base N κ := by
  refine ⟨h.odd_size b le_rfl,fun q i => S.lower (peak_pos h.pos).le le_rfl i _,?_⟩
  rw [(S.ends _ _ _).1,S.tip,add_comm]

theorem Window.uniform (h : Window F N κ) (S : Band) (J : ℕ) (u : t≤0)
    (p : Function.Periodic R (2*π)) (d : Differentiable ℝ R)
    (r : ∀ x, |deriv R x|≤base N κ/π) :
    Embedded (past F S N κ J t + R) (base N κ) := by
  have y := base_pos h.pos κ
  have z : π*(base N κ/π) = base N κ := mul_div_cancel₀ _ pi_pos.ne'
  have a := h.perturbed S J u p d r (by linarith)
  rwa [z,show 2*base N κ - base N κ = base N κ by ring] at a

end Background

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.turn
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.perturbed
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.embedded
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.turn_at_switch
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.at_switch
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.odd_terminal
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.Window.uniform
