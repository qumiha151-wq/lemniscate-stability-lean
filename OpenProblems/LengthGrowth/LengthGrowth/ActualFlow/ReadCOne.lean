import LengthGrowth.ActualFlow.ReadSource

/-! Joint C¹ data in space suffice for the measurability of every
second-order term. The fourth derivative will be handled separately. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

open scoped ContDiff
variable {a : Profile} {L b m : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

structure ReadOne (u : ℝ → ℝ → ℝ) : Prop where
  value : Continuous (fun p : ℝ × ℝ => u p.1 p.2)
  slope : Continuous (fun p : ℝ × ℝ => deriv (u p.1) p.2)
  diff : ∀ t, Differentiable ℝ (u t)

namespace ReadOne

theorem second (h : ReadOne u) :
    Measurable (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) :=
  measurable_deriv_with_param (f := fun t => deriv (u t)) h.slope

theorem add (h : ReadOne u) (k : ReadOne v) :
    ReadOne (fun t => u t + v t) := by
  have he (t : ℝ) : deriv (u t + v t) = deriv (u t) + deriv (v t) :=
    funext fun x => ((h.diff t x).hasDerivAt.add (k.diff t x).hasDerivAt).deriv
  refine ⟨h.value.add k.value,?_,fun t => (h.diff t).add (k.diff t)⟩
  simp only [he]
  exact h.slope.add k.slope

theorem sub (h : ReadOne u) (k : ReadOne v) :
    ReadOne (fun t => u t - v t) := by
  have he (t : ℝ) : deriv (u t - v t) = deriv (u t) - deriv (v t) :=
    funext fun x => ((h.diff t x).hasDerivAt.sub (k.diff t x).hasDerivAt).deriv
  refine ⟨h.value.sub k.value,?_,fun t => (h.diff t).sub (k.diff t)⟩
  simp only [he]
  exact h.slope.sub k.slope

theorem dilate (h : ReadOne u) (hm : Continuous m) (hp : ∀ t, 0 < m t) :
    ReadOne (fun t => physical (m t) (u t)) := by
  have he (t x : ℝ) : deriv (physical (m t) (u t)) x = deriv (u t) (x/m t) / m t := by
    have hd := scaled_deriv (hp t) (u t) (x/m t)
    rwa [mul_div_cancel₀ _ (hp t).ne'] at hd
  have hmp : Continuous (fun z : ℝ × ℝ => m z.1) := hm.comp continuous_fst
  have c : Continuous (fun z : ℝ × ℝ => (z.1,z.2/m z.1)) :=
    continuous_fst.prodMk (continuous_snd.div hmp (fun z => (hp z.1).ne'))
  refine ⟨h.value.comp c,?_,fun t => (h.diff t).comp
    (show Differentiable ℝ (fun x : ℝ => x / m t) by fun_prop)⟩
  simp only [he]
  exact (h.slope.comp c).div hmp (fun z => (hp z.1).ne')

theorem profile (a : Profile) : ReadOne (fun _ => a.k) := by
  have hp := (contDiff_infty.mp a.smooth.1 1).continuous_deriv (by norm_num)
  exact ⟨a.smooth.1.continuous.comp continuous_snd,hp.comp continuous_snd,
    fun _ x => (a.dk x).differentiableAt⟩

theorem cut (a : Profile) (hl : Continuous L) (hL : ∀ t, 1 ≤ L t) :
    ReadOne (fun t => truncated a (L t)) := by
  have h₀ := truncated_jet_cont a hl hL 0
  have h₁ := truncated_jet_cont a hl hL 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h₀ h₁
  exact ⟨h₀,h₁,fun t => (truncated_smooth a (L t)).differentiable (by simp)⟩

theorem velocity (h : ReadOne u) :
    Continuous (fun z : ℝ × ℝ => Quarter.G (u z.1) z.2) := by
  exact (h.value.neg.mul h.slope).add
    (moving_integral (f := fun t x => (deriv (u t) x)^2 + (1 - (u t x)^4)/2)
      ((h.slope.pow 2).add ((continuous_const.sub (h.value.pow 4)).div_const _)))

end ReadOne

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadOne.second
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadOne.velocity
