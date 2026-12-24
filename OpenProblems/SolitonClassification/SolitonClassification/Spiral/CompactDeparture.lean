import SolitonClassification.Spiral.InitialSlope
import SolitonClassification.Ray.SymmetricLimit

/-! # Uniform convergence to the linear response and positivity on compact intervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Response

abbrev Space := ℝ × Vector4
def field (p : Space) : Space :=
  let u := p.2
  (0, ![u 1,u 2-p.1^2*u 0^3/2,u 0*u 3-1,1-p.1^2*u 0*u 2])

theorem regular : ContDiff ℝ 1 field := by
  refine contDiff_const.prodMk (contDiff_pi.mpr ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

def actual (w : Arc L A q K) (s : ℝ) : Space :=
  (w.b, ![w.x.k s/w.b,w.x.v s/w.b,F w.x s/w.b,G w.x s])

def limit (s : ℝ) : Space := (0, ![Kernel.H s, Kernel.V s, Kernel.F s, s])

theorem response (b : 0<w.b) : Solves field (actual w) := by
  intro s
  refine (hasDerivAt_const s w.b).prodMk (hasDerivAt_pi.mpr ?_)
  intro i
  fin_cases i
  · exact (w.x.dk s).div_const _
  · apply ((bend w.x s).div_const w.b).congr_deriv
    simp [actual]
    field_simp
  · apply ((dF w.x s).div_const w.b).congr_deriv
    simp [actual]
    field_simp
  · apply (dG w.x s).congr_deriv
    simp [actual]
    field_simp

theorem reference : Solves field limit := by
  intro s
  refine (hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_pi.mpr ?_)
  intro i
  fin_cases i
  · exact Kernel.dH _
  · apply (Kernel.dV s).congr_deriv
    simp [limit]
  · apply (Kernel.dF s).congr_deriv
    simp [limit,mul_comm]
  · apply (hasDerivAt_id' s).congr_deriv
    simp [limit]

theorem start (w : Arc L A q K) :
    actual w 0 = (w.b, ![0,w.c/w.b,0,0]) := by
  have p : Pin w.x 0 := (initial w.b w.c).1
  have r : w.x.v 0=w.c := (initial w.b w.c).2
  simp [actual,F,G,r,p.inflection,p.normal,p.tangent]

end Response

end

/-! ## No extra zero on any fixed initial arclength interval -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Far
variable (e : Far z B) (v : 0<B)
include e v

theorem scaled_initial :
    Tendsto (fun n => Response.actual (z n) 0) atTop (𝓝 (Response.limit 0)) := by
  simp_rw [Response.start,Response.limit,Kernel.H0,Kernel.F0]
  apply e.speed_zero.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact e.slope_limit v
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem scaled (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => Response.actual (z n) (y n)) atTop (𝓝 (Response.limit t)) :=
  Response.reference.limit Response.regular
    ((e.pitch_pos v).mono (fun _ p => Response.response p)) (e.scaled_initial v) h

theorem positive_or_rising (T : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T, 0 < (z n).x.k t ∨ 0 < (z n).x.v t := by
  refine e.uniform isCompact_Icc (fun w t => 0 < w.x.k t ∨ 0 < w.x.v t) ?_
  intro x f s j r _ h
  have g := tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp (f.scaled v h))
  rcases j.1.eq_or_lt with a|b
  · subst s
    have z₀ : Tendsto (fun n => (x n).x.v (r n)/(x n).b) atTop (𝓝 (Kernel.C 1 0)) := g 1
    filter_upwards [z₀.eventually_const_lt Kernel.initial_slope,f.pitch_pos v] with n q i
    exact Or.inr ((div_pos_iff.mp q).resolve_right (fun j => i.not_gt j.2)).1
  · have z₀ : Tendsto (fun n => (x n).x.k (r n)/(x n).b) atTop (𝓝 (Kernel.S 0 s)) := g 0
    filter_upwards [z₀.eventually_const_lt (Kernel.positive b),f.pitch_pos v] with n q i
    exact Or.inl ((div_pos_iff.mp q).resolve_right (fun j => i.not_gt j.2)).1

theorem compact_positive (u : 0≤T) :
    ∀ᶠ n in atTop, 0 < (z n).x.v 0 ∧ ∀ s ∈ Ioc (0:ℝ) T, 0 < (z n).x.k s := by
  filter_upwards [e.positive_or_rising v T] with n g
  let w := z n
  have j : w.x.k 0=0 := (initial _ _).1.inflection
  have r (t) (i : t ∈ Icc 0 T) (k : w.x.k t=0) : 0<w.x.v t :=
    (g t i).resolve_left k.not_gt
  refine ⟨r 0 ⟨le_rfl,u⟩ j,?_⟩
  intro s i
  exact pass_level (fun t _ => (w.x.dk t).continuousAt.continuousWithinAt)
    (fun t l k => ⟨_,r t ⟨l.1,l.2.trans i.2⟩ k,w.x.dk t⟩) i.1 j.ge

end Far

end

/-! ## Uniform convergence of the rescaled curvature, its derivative and the force -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

theorem Far.scaled_uniform (e : Far z B) (v : 0<B) {S : Set ℝ} (k : IsCompact S) :
    TendstoUniformlyOn (fun n => Response.actual (z n)) Response.limit atTop S :=
  Ray.sampled_uniform k Response.reference.cont.continuousOn
    (fun _ i _ _ _ _ h => (e.sub i).scaled v h)

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Response.response
#print axioms ClosedSimilarity.Limits.Spiral.Response.reference
#print axioms ClosedSimilarity.Limits.Spiral.Far.scaled
#print axioms ClosedSimilarity.Limits.Spiral.Far.compact_positive
#print axioms ClosedSimilarity.Limits.Spiral.Far.scaled_uniform
