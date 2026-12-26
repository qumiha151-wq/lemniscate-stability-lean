import SolitonClassification.Excess.LogarithmicLower

/-! # The equality criterion and passage to absolute error in physical units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

/-- Excess over the signed projection of the return onto the inward axis. -/
def loss (p : Profile) (C : ℝ) := p.length-spanTime p C-(chord p C).re

theorem loss_nonneg (i : spanTime p C≤p.length) : 0≤loss p C :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (chord_le i))

theorem projection_range (f : Narrow p C) :
    |(chord p C).re-2*D|≤5000*D*C^3*mesh p^2 := by
  have a := f.cp
  have u := D_pos
  exact abs_le.mpr ⟨by linarith only [f.chord_projection,show 0≤D*C^3*mesh p^2 by positivity],
    by linarith only [(abs_le.mp f.chord_range).2,Complex.re_le_norm (chord p C)]⟩

namespace Critical
variable (f : Critical P)
include f

theorem projected_length (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => ((P n).length-minLength-loss (P n) C)/gauge (P n)) atTop
      (𝓝 logCoefficient) := by
  have k := quotient_limit (P:=P) (C:=5000*D*C^3) (U:=fun n => (chord (P n) C).re-2*D)
    (V:=fun _ => 0) f.high tendsto_const_nhds (b:=0) (h.mono fun n j => by
      simpa only [zero_mul,sub_zero] using projection_range j)
  have a := (f.span_asymptotic h).add k
  rw [add_zero] at a
  refine a.congr fun n => ?_
  rw [←add_div,loss,minLength]
  ring

theorem attainment (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => ratio (P n)) atTop (𝓝 logCoefficient) ↔
      Tendsto (fun n => loss (P n) C/gauge (P n)) atTop (𝓝 0) := by
  have g := f.projected_length h
  constructor
  · intro t
    have k := t.sub g
    rw [sub_self] at k
    exact k.congr fun n => by rw [ratio,←sub_div,sub_sub_cancel]
  · intro t
    have k := g.add t
    rw [add_zero] at k
    exact k.congr fun n => by rw [ratio,←add_div,sub_add_cancel]

end Critical

end

/-! ## Passing to an absolute length error in the original arclength units -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

def physical (p : Profile) := p.c.period-minLength*p.A

theorem physical_eq (p : Profile) : physical p=p.A*(p.length-minLength) := by
  have k := p.Ap
  unfold physical Profile.length
  field_simp

structure Vanishing (P : ℕ → Profile) : Prop where
  high : Tendsto (fun n => (P n).A) atTop atTop
  absolute : Tendsto (fun n => physical (P n)) atTop (𝓝 0)

theorem small_physical {U : ℕ → ℝ} (i : Tendsto (fun n => (P n).A) atTop atTop)
    (s : Tendsto (fun n => U n/gauge (P n)) atTop (𝓝 b)) :
    Tendsto (fun n => (P n).A*U n) atTop (𝓝 0) := by
  have h := s.mul (physical_zero i)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [i.eventually (eventually_gt_atTop (1:ℝ))] with n k
  have a := gauge_pos k
  field_simp

theorem vanishing_of_ratio (i : Tendsto (fun n => (P n).A) atTop atTop)
    (s : Tendsto (fun n => ratio (P n)) atTop (𝓝 b)) : Vanishing P :=
  ⟨i,(small_physical (U:=fun n => (P n).length-minLength) i s).congr
    (fun _ => (physical_eq _).symm)⟩

namespace Vanishing
variable (f : Vanishing P)
include f

theorem critical : Critical P := by
  refine ⟨f.high,?_⟩
  have k := (f.absolute.mul f.high.inv_tendsto_atTop).add_const minLength
  rw [mul_zero,zero_add] at k
  refine k.congr fun n => ?_
  have r := (P n).Ap
  rw [physical_eq,Pi.inv_apply]
  field_simp
  ring

theorem physical_loss (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => (P n).A*loss (P n) C) atTop (𝓝 0) := by
  have k := f.absolute.sub (small_physical f.high (f.critical.projected_length h))
  rw [sub_zero] at k
  exact k.congr fun n => by rw [physical_eq];ring

end Vanishing

end

/-! ## An upper bound at the logarithmic scale implies absolute convergence -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

theorem vanishing_of_upper (i : Tendsto (fun n => (P n).A) atTop atTop)
    (h : ∀ᶠ n in atTop, ratio (P n)≤b) : Vanishing P := by
  obtain ⟨R,k⟩ := logarithmic_lower coefficient_pos
  have u := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp i
  have v := (physical_zero i).const_mul b
  rw [mul_zero] at v
  refine ⟨i,squeeze_zero' ?_ ?_ v⟩
  · filter_upwards [u.eventually (eventually_ge_atTop R)] with n l
    have m : R≤(P n).H := by rw [←(P n).A_sq];exact l
    rw [physical_eq]
    exact mul_nonneg (P n).Ap.le (sub_nonneg.mpr (by simpa only [zero_mul,add_zero]
      using (k _ m).le))
  · filter_upwards [i.eventually (eventually_gt_atTop (1:ℝ)),h] with n t a
    rw [ratio,div_le_iff₀ (gauge_pos t)] at a
    rw [physical_eq,mul_left_comm b]
    exact mul_le_mul_of_nonneg_left a (P n).Ap.le

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Critical.projected_length
#print axioms ClosedSimilarity.Limits.Excess.Critical.attainment
#print axioms ClosedSimilarity.Limits.Excess.vanishing_of_ratio
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.critical
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.physical_loss
#print axioms ClosedSimilarity.Limits.Excess.vanishing_of_upper
