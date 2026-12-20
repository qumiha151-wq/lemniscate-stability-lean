import LengthGrowth.TwoEnds.TraceColumn

/-! # The full compact correction with its Volterra and rank-one parts -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

theorem project_integral {b : ℝ → ℝ} (hb : MemLp (fun t => (b t : ℂ)) 2 half) (f : H) :
    Complex.ofReal (∫ t, (b t : ℂ) * f t ∂half).re =
      ∫ t, (b t : ℂ) * realH f t ∂half := by
  have hi : Integrable (fun t => (b t : ℂ) * f t) half := hb.integrable_mul (Lp.memLp f)
  let P := Complex.ofRealCLM.comp Complex.reCLM
  change P (∫ t, (b t : ℂ) * f t ∂half) = _
  rw [← P.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [realH_ae f] with t ht
  rw [ht]
  exact project_mul _ _

def volterraPart (a : Profile) (g : H) (s : ℝ) :=
  ∫ r, (integralKernel a.k (s,r) : ℂ) * g r ∂half

theorem even_volterra (h : Localized a) : EvenTerm (fun d => volterraPart a (d.val 0)) := by
  obtain ⟨T,c,m⟩ := kernel_compact (complex_kernel h)
  obtain ⟨w,_,r⟩ := l2_rows (complex_kernel h)
  refine ⟨T.comp (Edge.coord 0),c.comp_clm _,⟨‖T‖,norm_nonneg _,fun d => ?_⟩,
    fun d => m _,fun d => ?_⟩
  · exact (T.le_opNorm (d.val 0)).trans
      (mul_le_mul_of_nonneg_left (even_low 0 (by decide) d) (norm_nonneg _))
  change realH (T (d.val 0)) = T (realH (d.val 0))
  apply Lp.ext
  filter_upwards [r,realH_ae (T (d.val 0)),m (d.val 0),m (realH (d.val 0))] with s hs f p q
  rw [f,p,q]
  exact project_integral (b := fun t => integralKernel a.k (s,t))
    ((Lp.memLp (w s)).ae_eq hs) _

def evenDefect (a : Profile) (d : E) (s : ℝ) :=
  evenLocal a d s + volterraPart a (d.val 0) s + traceColumn a d s

theorem even_defect (h : Matching.Front a) : EvenTerm (evenDefect a) :=
  ((even_local h.localized).add (even_volterra h.localized)).add (even_trace h)

theorem farEven_real (w : ℝ) (d : E) : realH (farEven w d) = farEven w (realE d) := by
  change realH (evenA d - (w:ℂ) • d.val 1) = evenA (realE d) - (w:ℂ) • realH (d.val 1)
  rw [map_sub,even_real,Complex.coe_smul,Complex.coe_smul,map_smul]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_volterra
#print axioms LengthGrowth.TwoEnds.even_defect
#print axioms LengthGrowth.TwoEnds.farEven_real
