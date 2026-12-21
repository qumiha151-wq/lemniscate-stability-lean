import LengthGrowth.TwoEnds.SpaceAddition

/-! # Add weak time equations on the same moving strip -/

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

variable {K : ArmModel a}

variable {Y Z : Fields} {F G U V : Forcing} {L : ℝ → ℝ}

theorem add_reads (F G : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, (F+G) t x = F t x + G t x := by
  filter_upwards [Lp.coeFn_add F G] with t e
  rw [e,Pi.add_apply]
  exact Lp.coeFn_add (F t) (G t)

theorem weak_add (h : WeakOn l w η F U) (k : WeakOn l w η G V) :
    WeakOn l w η (F+G) (U+V) := by
  intro Z
  let B (p q : Forcing) := pairFn η (fun t x => Z.f (t,x)) Z.dt p q
  let I (p q : Forcing) (t : ℝ) := ∫ x in Ioc 0 (lengthAt l w t), B p q t x
  obtain ⟨hi,hu,h₀⟩ := h Z
  obtain ⟨hj,hp,h₁⟩ := k Z
  have hsum : ∀ᵐ t ∂half, IntegrableOn (B (F+G) (U+V) t) (Ioc 0 (lengthAt l w t)) ∧
      I (F+G) (U+V) t = I F U t + I G V t := by
    filter_upwards [hi,hj,add_reads F G,add_reads U V] with t hti htj ht hs
    have sub : volume.restrict (Ioc 0 (lengthAt l w t)) ≤ half :=
      Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    have hb : B (F+G) (U+V) t =ᵐ[volume.restrict (Ioc 0 (lengthAt l w t))]
        B F U t + B G V t := by
      filter_upwards [ae_mono sub ht,ae_mono sub hs] with x hx hy
      rw [Pi.add_apply]
      unfold B pairFn density
      rw [hx,hy]
      ring
    exact ⟨(Integrable.add hti htj).congr hb.symm,(integral_congr_ae hb).trans (integral_add hti htj)⟩
  have hd : I (F+G) (U+V) =ᵐ[half] I F U + I G V := hsum.mono fun _ ht => ht.2
  refine ⟨hsum.mono fun _ ht => ht.1, (hu.add hp).congr hd.symm, ?_⟩
  change (∫ t, I (F+G) (U+V) t ∂half) = 0
  rw [integral_congr_ae hd, integral_add' hu hp, h₀, h₁, add_zero]

theorem regular_add (h : ArmRegular l w η Y) (k : ArmRegular l w η Z) :
    ArmRegular l w η (Y+Z) := by
  refine ⟨?_,?_,?_,weak_add h.temporal k.temporal,
    fun i => support_add (h.spaceSupport i) (k.spaceSupport i),
    support_add h.timeSupport k.timeSupport⟩
  · intro i
    rw [Prod.fst_add,Pi.add_apply,map_add,h.realSpace,k.realSpace]
  · rw [Prod.snd_add,map_add,h.realTime,k.realTime]
  · filter_upwards [h.spatial,k.spatial,section_sum Y.1 Z.1] with t u v e
    rw [Prod.fst_add,e]
    exact section_add u v

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.weak_add
#print axioms LengthGrowth.TwoEnds.Closing.regular_add
