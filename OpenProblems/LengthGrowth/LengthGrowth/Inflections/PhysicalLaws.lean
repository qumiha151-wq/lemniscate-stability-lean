import LengthGrowth.Inflections.PeakAsymptotic

/-! # The simultaneous length, energy and maximum curvature laws -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}


structure EnergyLaws (a : Profile) (b : ℝ) (X Y K V : ℝ → ℝ → ℝ) : Prop where
  integrable : IntegrableOn (fun s => (a.k s)^2-1) (Ioi (0:ℝ))
  offset : ∃ d : ℝ,
    Tendsto (fun t => planeLength (X t) (Y t)/(2*loopScale (t+b)) -
      a.w*Real.log t) atTop (𝓝 d) ∧
    Tendsto (fun t => loopScale (t+b) * bending (K t) (V t) -
      a.w*Real.log t) atTop (𝓝 (d + 2*bendOffset a))
  energy : Tendsto (fun t => dilation t * bending (K t) (V t) /
    Real.log t) atTop (𝓝 a.w)
  product : Tendsto (fun t => 2 * planeLength (X t) (Y t) *
    bending (K t) (V t) / (Real.log t)^2) atTop (𝓝 (4*a.w^2))
  attained : ∀ t, 0 ≤ t → ∃ x, |K t x| = peak (K t)
  maximum : Tendsto (fun t => dilation t * peak (K t)) atTop (𝓝 (peak a.k))
  strict : 7/5 < peak a.k
  core : ∃ s ∈ Icc (0:ℝ) 112, |a.k s| = peak a.k ∧ ∀ x, |a.k x| ≤ |a.k s|

include e h

theorem physical_laws {X Y θ K P S : ℝ → ℝ → ℝ} (hb : 0 ≤ b)
    (hf : FreeLoop X Y θ K P S (relSpeed (physSpeed l) Z)) :
    EnergyLaws a b (restart b X) (restart b Y) (restart b (relabel (physK W) Z))
      (restart b (relSpeed (physSpeed l) Z)) := by
  refine ⟨tail_integrable e,?_,energy_limit e h hb,product_limit e h hb hf,?_,
    peak_limit e h hb,(profile_peak e).1,(profile_peak e).2⟩
  · obtain ⟨d,g,m⟩ := energy_expansion e h hb
    refine ⟨d,g.congr' ?_,m⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have i : planeLength (restart b X t) (restart b Y t) =
        4 * (loopScale (t+b)*l (loopClock (t+b))) := h.length hf (add_nonneg ht hb)
    have p := loopScale_pos (t+b)
    rw [i]
    field_simp
    ring
  intro t ht
  have v := add_nonneg ht hb
  obtain ⟨z,i,g,_⟩ := peak_repr e h v
  let f := W (loopClock (t+b)) 0
  obtain ⟨x,hx⟩ := (labels_change h v).reaches ((arcReflect_periodic f).comp Complex.ofReal) z
  have r : arcReflect f (Z (t+b) x) = arcReflect f z := Complex.ofReal_inj.mp hx
  have p := loopScale_pos (t+b)
  refine ⟨x,?_⟩
  change |(loopScale (t+b))⁻¹ * arcReflect f (Z (t+b) x)| = peak (relabel (physK W) Z (t+b))
  rw [r,arcReflect_eq _ i,abs_mul,abs_of_pos (inv_pos.mpr p)]
  exact (congrArg ((loopScale (t+b))⁻¹ * ·) g.symm).trans (inv_mul_cancel_left₀ p.ne' _)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.physical_laws
