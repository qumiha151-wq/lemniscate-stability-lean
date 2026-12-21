import LengthGrowth.TwoEnds.PairedSections
import LengthGrowth.ActualFlow.PassSmooth

/-! # Unweighting the time derivative including the sign and moving profile -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

theorem scale (h : unweighted l w f g) (c : ℝ)
    (e : ∀ᵐ t ∂half, ∀ᵐ s ∂endMeasure (lengthAt l w t),
      p t s = c*f t s ∧ q t s = c*g t s) :
    unweighted l w p q := by
  intro z
  let d (t s : ℝ) := (z.dt t s).re * f t s + (z.f (t,s)).re * g t s
  let b (t s : ℝ) := (z.dt t s).re * p t s + (z.f (t,s)).re * q t s
  obtain ⟨hi,ht,he⟩ := h z
  have k : ∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt l w t)) ∧
      (∫ s in Ioc 0 (lengthAt l w t), b t s) =
        c * ∫ s in Ioc 0 (lengthAt l w t), d t s := by
    filter_upwards [hi,e] with t f₁ f₂
    have r : b t =ᵐ[endMeasure (lengthAt l w t)] fun s => c*d t s := by
      filter_upwards [f₂] with s j
      unfold b d
      rw [j.1,j.2]
      ring
    exact ⟨(Integrable.const_mul f₁ c).congr r.symm,
      (integral_congr_ae r).trans (integral_const_mul _ _)⟩
  have u : (fun t => ∫ s in Ioc 0 (lengthAt l w t), b t s) =ᵐ[half]
      fun t => c * ∫ s in Ioc 0 (lengthAt l w t), d t s := k.mono fun _ j => j.2
  refine ⟨k.mono fun _ j => j.1,(ht.const_mul c).congr u.symm,?_⟩
  dsimp only
  exact (integral_congr_ae u).trans ((integral_const_mul _ _).trans
    ((congrArg (c * ·) he).trans (mul_zero c)))

end Weak
namespace Wing
variable (P : Wing l a.w η C)

def dot (x : Sources) (t s : ℝ) :=
  P.timeRow x t s + Cut.motion a (lengthAt l a.w t) s

theorem low_time (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) :
    unweighted l a.w (P.low x 0) (P.timeRow x) := by
  apply Weak.scale (P.domain x).temporal.unweight P.sign
  filter_upwards [P.samples hl hw x] with t h
  obtain ⟨V,d⟩ := h
  filter_upwards [d.reads,ae_restrict_mem measurableSet_Ioc] with s j k
  rw [← (d.values s (Ioc_subset_Icc_self k)).1,
    show V 0 s = P.jet x t s 0 from congrFun j 0]
  exact ⟨mul_assoc _ _ _,mul_assoc _ _ _⟩

theorem background (hl : 1 ≤ l) (hw : 0 ≤ a.w) :
    Continuous (fun z : ℝ × ℝ => Cut.motion a (lengthAt l a.w z.1) z.2) := by
  have k (t : ℝ) := hl.trans (length_min hw l t)
  have r : Continuous (fun z : ℝ × ℝ => Join.rate (lengthAt l a.w z.1) 1 (4*z.2)) :=
    (rate_cont (length_cont l a.w) k 1).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  exact (r.mul ((a.smooth.1.continuous.comp continuous_snd).sub continuous_const)).mul continuous_const

theorem weak (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) :
    unweighted l a.w (P.curvature x) (P.dot x) := by
  have k (t : ℝ) := hl.trans (length_min hw l t)
  have c : Continuous (Function.uncurry (fun t s => truncated a (lengthAt l a.w t) s)) := by
    have j := truncated_jet_cont a (length_cont l a.w) k 0
    simp only [iteratedDeriv_zero] at j
    exact j
  have j := (P.low_time hl hw x).add_smooth (V := fun t s => Cut.motion a (lengthAt l a.w t) s) hl hw c
    (background hl hw) (fun t ht s => motion_deriv a ht (k t) s)
  apply Weak.scale j 1
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    ⟨(add_comm _ _).trans (one_mul _).symm,(one_mul _).symm⟩

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.weak
