import LengthGrowth.TwoEnds.WaveCurves

/-! # Linearity in both exact readings in the iterated L² space -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

def castWave (z : Targets) (i : ℕ) (t x : ℝ) : ℂ := wave p W z i t x

theorem wave_linear {F : Targets → Forcing} (h : ∀ z, Reads (F z) (castWave p W z i)) :
    ∃ G : Targets →L[ℝ] Forcing, ∀ z, G z = F z := by
  let T : Targets →ₗ[ℝ] Forcing := {
    toFun := F
    map_add' := by
      intro z v
      apply Lp.ext
      filter_upwards [h (z+v),h z,h v,Lp.coeFn_add (F z) (F v)] with t e a b c
      rw [c,Pi.add_apply]
      apply Lp.ext
      filter_upwards [e,a,b,Lp.coeFn_add (F z t) (F v t)] with x r s u w
      rw [w,Pi.add_apply,r,s,u]
      simp only [castWave,wave,Join.modeJet,Prod.fst_add,Prod.snd_add,← Complex.ofReal_add]
      congr 1
      ring
    map_smul' := by
      intro r z
      change F (r • z) = r • F z
      apply Lp.ext
      filter_upwards [h (r • z),h z,Lp.coeFn_smul r (F z)] with t e a c
      rw [c,Pi.smul_apply]
      apply Lp.ext
      filter_upwards [e,a,Lp.coeFn_smul r (F z t)] with x d b w
      rw [w,Pi.smul_apply,d,b,Complex.real_smul]
      simp only [castWave,wave,Join.modeJet,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        ← Complex.ofReal_mul]
      congr 1
      ring }
  exact ⟨LinearMap.toContinuousLinearMap T,fun _ => rfl⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.wave_linear
