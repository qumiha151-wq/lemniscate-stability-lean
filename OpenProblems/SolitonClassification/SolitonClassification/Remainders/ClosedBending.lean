import SolitonClassification.Remainders.ClosedArc
import SolitonClassification.Limits.ArcEstimates

/-! # The cubic moment and the finite bending bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
namespace Span
variable (g : Span p C X)
include g

theorem integral (i : e^2=1) {F G : ℝ → ℝ} (v : Continuous F)
    (h : ∀ x, F ((g.side i).time x)=G x) :
    (∫ t in (0:ℝ)..(g.side i).time X,F t)=
      (∫ x in (0:ℝ)..X,G x*(g.side i).r x)/omega0 := by
  let d := g.side i
  have u (x : ℝ) (j : x∈uIcc 0 X) : HasDerivAt d.time (d.r x/omega0) x := by
    rw [uIcc_of_le g.pos.le] at j
    exact Dial.dtime ((g.live i).active j)
  have k := intervalIntegral.integral_comp_mul_deriv u
    (d.r_c.div_const omega0).continuousOn v
  rw [d.time_zero] at k
  rw [←k,←intervalIntegral.integral_div]
  simp only [Function.comp_apply,d,h,mul_div_assoc]

theorem stressIntegral (i : e^2=1) :
    (∫ t in (0:ℝ)..(g.side i).time X,p.slow.w (e*t))=actual (g.side i) 3 X/omega0 := by
  have k := g.integral i (G:=fun x => (g.side i).r x^2)
    (p.slow.w_c.comp (continuous_const.mul continuous_id')) (fun x =>
      (Peak.size p i _).symm.trans ((g.side i).r_sq x).symm)
  simpa only [Function.comp_def,Pi.mul_apply,actual,pow_succ _ 2] using k

theorem stress :
    γ*p.arcStress g.backTime g.outTime =
      D*(actual (g.side p₁) 3 X+actual (g.side m₁) 3 X) := by
  have a := g.stressIntegral p₁
  have b := g.stressIntegral m₁
  simp only [one_mul] at a
  simp only [neg_one_mul,intervalIntegral.integral_comp_neg,neg_zero] at b
  unfold Profile.arcStress backTime outTime
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (p.slow.w_c.intervalIntegrable _ (0:ℝ)) (p.slow.w_c.intervalIntegrable _ _),a,b,
    ←add_div,←Dial.gamma_d]
  rw [mul_comm omega0 D,mul_assoc,mul_div_cancel₀ _ omega0_pos.ne',add_comm]
end Span

end

/-! ## Bending on a full closed period -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

theorem cube (p : Profile) : μ p^3=1/p.H := by
  rw [Excess.mesh_cube,p.A_sq,one_div]

theorem scale_eq (p : Profile) : Limits.mesh p.H=μ p := by
  apply (pow_left_inj₀ (Limits.mesh_pos p.Hp).le (Excess.mesh_pos p).le
    (by decide : (3:ℕ)≠0)).mp
  rw [cube,eq_div_iff p.Hp.ne',mul_comm,mesh_eq p.Hp]

def energyError (C B : ℝ) := 274008*D*C^5+B*(1+π/omega0)

namespace Lap
variable (g : Lap p C X)
include g

theorem total :
    p.arcBending g.backTime g.outTime/p.A^3≤p.energy := by
  rw [←p.arc_period_energy g.backTime,←p.arc_bending_eq,←p.arc_bending_eq]
  exact intervalIntegral.integral_mono_interval le_rfl
    (g.order.1.trans g.order.2).le g.inside
    (Eventually.of_forall fun x => show 0≤(p.slow.K x)^2/2 by positivity)
    (p.slow.density_c.intervalIntegrable ..)

theorem bending (b : 0<B) (h : p.ArcLaw B g.backTime g.outTime) :
    2*D*ideal (axis p) 3 (π/2)≤p.energy+energyError C B*μ p^2 := by
  have w := (abs_le.mp h.bending).1
  rw [g.stress,scale_eq,←cube] at w
  have a := mul_le_mul_of_nonneg_left (g.moments (n:=3) (by decide) le_rfl) D_pos.le
  have e := mul_le_mul_of_nonneg_left g.duration (mul_nonneg b.le (sq_nonneg (μ p)))
  have k := mul_le_mul_of_nonneg_left g.small.le (mul_nonneg b.le (sq_nonneg (μ p)))
  unfold energyError
  linarith only [w,a,e,k,g.total]
end Lap

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Span.stress
#print axioms ClosedSimilarity.Limits.Remainders.scale_eq
#print axioms ClosedSimilarity.Limits.Remainders.Lap.bending
