import LengthGrowth.TwoEnds.ArmTime
import LengthGrowth.ActualFlow.JoinReal

/-! # Reality of the operator including the contact term and the Volterra integral -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

theorem ArmModel.preserves (M : ArmModel a) (h : Matching.Front a) (d : Free)
    (hd : ∀ i, realH (d.val i) = d.val i) : realH (M.onArm d) = M.onArm d := by
  change realH (farJet a.w d.val + M.T (lowJet d.val)) = farJet a.w d.val + M.T (lowJet d.val)
  rw [map_add]
  congr 1
  · change realH (-d.val 4 - (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0 - (a.w:ℂ) • d.val 1) =
      -d.val 4 - (5/2:ℂ) • d.val 2 - (2:ℂ) • d.val 0 - (a.w:ℂ) • d.val 1
    rw [show (5/2:ℂ) = ((5/2:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
    simp only [map_sub,map_neg,Complex.coe_smul,map_smul,hd]
  have ht := rep_realH _ _ (d.property 0) 0 le_rfl
  change rep (realH (d.val 0)) (realH (d.val 1)) 0 = _ at ht
  rw [hd,hd] at ht
  change tag (lowJet d.val) = Complex.ofReal (tag (lowJet d.val)).re at ht
  have hp (i : Fin 3) : realH (lowJet d.val i) = lowJet d.val i := hd _
  have hv (i : Fin 3) : ∀ᵐ s ∂half,
      Complex.ofReal (lowJet d.val i s).re = lowJet d.val i s := by
    have h' := realH_ae (lowJet d.val i)
    rw [hp] at h'
    exact h'.symm
  obtain ⟨b,_,hb⟩ := l2_rows (complex_kernel h.localized)
  apply Lp.ext
  filter_upwards [realH_ae (M.T (lowJet d.val)),M.formula (lowJet d.val),
    ae_all_iff.mpr hv,hb] with s hr hf hv hs
  have hi := project_integral (b := fun t => Quarter.integralKernel a.k (s,t))
    ((Lp.memLp (b s)).ae_eq hs) (lowJet d.val 0)
  rw [hp] at hi
  simp only [hr,hf,armDefect,volterraPart,Complex.add_re,Complex.ofReal_add,
    project_mul,hi,ht.symm,hv]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.ArmModel.preserves
