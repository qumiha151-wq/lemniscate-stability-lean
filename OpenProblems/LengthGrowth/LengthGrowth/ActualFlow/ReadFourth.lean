import LengthGrowth.ActualFlow.ReadUpper
import LengthGrowth.ActualFlow.ReadTop

/-! The two highest spatial jets satisfy the spatial FTC on each
time slice. Both the fourth jet and the time component have spatial
L² representatives for every evaluation time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Corrector

private theorem weighted_mem {F G : ℝ → ℝ} {f : H} {c : ℝ} (L : ℝ)
    (hc : Continuous G) (he : ∀ᵐ x ∂half, F x = c * (f x).re + G x) :
    MemLp F 2 (endMeasure L) := by
  have sub : endMeasure L ≤ half :=
    Measure.restrict_mono (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  have hf : MemLp (fun x => (f x).re) 2 (endMeasure L) :=
    ((Lp.memLp f).mono_measure sub).re
  apply ((hf.const_mul c).add (read_mem hc L)).ae_eq
  filter_upwards [ae_mono sub he] with x hx using hx.symm

namespace Response

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
  (P : Response a R η C K ρ k w v)

theorem fourth_deriv (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) (t : ℝ) :
    ∀ᵐ x ∂endMeasure (lengthAt R a.w t), HasDerivAt (P.upper g 1 t) (P.fourth g t x) x := by
  have hL := hR.trans (length_min hw R t)
  have sub : endMeasure (lengthAt R a.w t) ≤ half :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [readSlope_ae hL ((P.Y g).1 4 t), ae_mono sub (P.fourth_ae g t)] with x hd hx
  rw [hx]
  exact (hd.const_mul (Real.exp (-η*t))).add (m.mode_deriv C (P.z g) 3 (by decide) t x)

theorem third_ac (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) (t : ℝ) :
    AbsolutelyContinuousOnInterval (P.upper g 1 t) 0 (lengthAt R a.w t) := by
  have hd := m.mode_deriv C (P.z g) 3 (by decide) t
  have hc : ContDiff ℝ 1 (modeJet R a.w C w v (P.z g) 3 t) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [show deriv (modeJet R a.w C w v (P.z g) 3 t) =
        modeJet R a.w C w v (P.z g) 4 t from funext fun x => (hd x).deriv]
    exact (m.mode_cont C (P.z g) 4 le_rfl).uncurry_left t
  have ha := readSlope_ac (hR.trans (length_min hw R t)) ((P.Y g).1 4 t)
  exact (ha.const_mul (Real.exp (-η*t))).add hc.contDiffOn.absolutelyContinuousOnInterval

theorem fourth_mem (m : Modes R M N a.w η w v) (g : Forcing) (t : ℝ) :
    MemLp (P.fourth g t) 2 (endMeasure (lengthAt R a.w t)) :=
  weighted_mem _ ((m.mode_cont C (P.z g) 4 le_rfl).uncurry_left t) (P.fourth_ae g t)

theorem dot_mem (m : Modes R M N a.w η w v) (g : Forcing) (t : ℝ) :
    MemLp (P.dot g t) 2 (endMeasure (lengthAt R a.w t)) :=
  weighted_mem _ ((m.time_cont C (P.z g)).uncurry_left t) (P.dot_ae g t)

#print axioms fourth_deriv
#print axioms third_ac
#print axioms fourth_mem
#print axioms dot_mem

end Response
end LengthGrowth.RotatingFront.Rows.Join
