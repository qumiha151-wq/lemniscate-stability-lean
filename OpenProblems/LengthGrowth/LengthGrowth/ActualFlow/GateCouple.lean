import LengthGrowth.ActualFlow.GateScale
import LengthGrowth.ActualFlow.GateOutput
import LengthGrowth.ActualFlow.GateNorm
import LengthGrowth.ActualFlow.GateResidual

/-! Coupling the actual moving-interval inverse to two initial observations.
There is no inverse problem with an extra initial datum to solve. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Corrector Matching

structure Sensor (R D C : ℝ) (c : ℝ → ℝ) : Prop where
  cont : Continuous c
  size : ∀ x ∈ Icc (0:ℝ) R, |c x| ≤ D
  circle : ∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)

structure Modes (R M N ω η : ℝ) (w v : ℝ → ℝ) : Prop where
  mass : UnitMass R M w
  normalized : Normalized R N v
  fast : FastControl w R M ω η
  slow : Control v R N ω η

structure Controller (a : Profile) (R η H₀ A B C : ℝ) (c w v : ℝ → ℝ) where
  S : Forcing →L[ℝ] Fields
  U : ℝ → Forcing →L[ℝ] (Fin 3 → H)
  F : Targets →L[ℝ] Forcing
  T : Input →L[ℝ] Input
  solve : ∀ g, Regular R a.w η (S g) ∧ Estimate (S g) (H₀ * ‖g‖) ∧ Reference a R g (S g)
  trace : ∀ g, Continuous (fun t => U t g) ∧
    (∀ᵐ t ∂half, ∀ i : Fin 3, U t g i = (S g).1 (Fin.castLE (by decide : 3 ≤ 5) i) t)
  traceBound : ∀ t, ‖U t‖ ≤ H₀
  force : ∀ z, Reads (F z) (fun t x => ((Real.exp (η*t) *
    (z.1 * fastDrift w (fun _ => -a.w) R a.w t x +
      (z.2-C*z.1) * driftTerm v (fun _ => -a.w) R a.w t x) : ℝ) : ℂ))
  scale : Scaled T R A B
  source : ∀ g h, (T (g,h)).1 + F (T (g,h)).2 = g
  target : ∀ g h, observables R c
    (startFn R a.w C w v (U 0 (T (g,h)).1) (T (g,h)).2) = h

variable {a : Profile} {R D M N η H₀ C : ℝ} {w v c : ℝ → ℝ}

theorem controller (hR : 1 ≤ R) (hω : 0 ≤ a.w)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hN : 0 ≤ N) (hH : 0 < H₀)
    (hi : Inverse a η R H₀) (m : Modes R M N a.w η w v) (hc : Sensor R D C c)
    (hl : 2 * price D M N * ((1+D)*H₀) ≤ R) :
    Nonempty (Controller a R η H₀ (price D M N) ((1+D)*H₀) C c w v) := by
  obtain ⟨S,hS⟩ := hi
  obtain ⟨U,hU,ht⟩ := trace_maps hH S (fun g => (hS g).2.1)
  obtain ⟨h₀,h₁⟩ := exact_columns m.mass m.normalized hc.circle a.w
  obtain ⟨P,hP,hp⟩ := measured hR c hc.cont hD hc.size w v m.mass.smooth m.normalized.smooth h₀ h₁
  obtain ⟨q,j,hq,hj,eq,ej⟩ := force_pair hR hω m.mass m.normalized m.fast m.slow
  let F := columns C q j
  have hF : ‖F‖ ≤ price D M N / (R * Real.sqrt R) :=
    price_bound hR hD hM hN (center_bound hR hc.size hc.circle) hq hj
  have hB : ‖P.comp (U 0)‖ ≤ (1+D)*H₀ * Real.sqrt R := by
    refine (P.opNorm_comp_le _).trans ?_
    exact (mul_le_mul hP (hU 0) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨T,hT,he⟩ := scaled_block hR hl _ F hB hF
  refine ⟨S,U,F,T,hS,ht,hU,pair_reads eq ej C,hT,fun g h => (he g h).1,fun g h => ?_⟩
  rw [hp]
  exact (he g h).2

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.controller
