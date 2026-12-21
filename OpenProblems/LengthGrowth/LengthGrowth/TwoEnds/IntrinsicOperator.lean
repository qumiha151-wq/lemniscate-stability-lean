import LengthGrowth.TwoEnds.TimeCoordinates

/-! # Recovering both jets and evaluating the equation from the whole-line field alone -/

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

abbrev LineJet := Fin 5 → Whole
abbrev LineLow := Fin 3 → Whole

def extract (f : LineJet) : Jet × Jet :=
  (fun i => (lineCoordinates.symm (f i)).1,
    fun i => (-1:ℂ)^i.val • (lineCoordinates.symm (f i)).2)

theorem extract_unite (x y : Jet) : extract (unite x y) = (x,y) := by
  have e (i : Fin 5) : lineCoordinates.symm (unite x y i) = (x i,(-1:ℂ)^i.val • y i) :=
    lineCoordinates.symm_apply_apply (x i,(-1:ℂ)^i.val • y i)
  apply Prod.ext
  · exact funext fun i => congrArg Prod.fst (e i)
  · funext i
    change (-1:ℂ)^i.val • (lineCoordinates.symm (unite x y i)).2 = _
    rw [e,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem unite_extract (f : LineJet) : unite (extract f).1 (extract f).2 = f := by
  funext i
  change splice ((lineCoordinates.symm (f i)).1,(-1:ℂ)^i.val •
    ((-1:ℂ)^i.val • (lineCoordinates.symm (f i)).2)) = _
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  exact lineCoordinates.apply_symm_apply (f i)

def ArmModel.eval (M : ArmModel a) (f : LineJet) := M.line (extract f)

def reconstructed (o : D) (e : E) : LineJet := unite (e.val+o.val) (e.val-o.val)

theorem reconstructed_h4 (o : D) (e : E) :
    WholeH4 (fun i => ⇑(reconstructed o e i)) := unite_iff.mpr (sector_matching e o)

theorem reconstructed_zero (o : D) (e : E) :
    reconstructed o e 0 = sectors (o.val 0,e.val 0) := by
  change splice (_,(-1:ℂ)^0 • _) = _
  rw [pow_zero,one_smul]
  rfl

theorem reconstructed_eval (M : ArmModel a) (h : CenterPair a J K) (o : D) (e : E) :
    M.eval (reconstructed o e) = sectors ((farL a.w+J) o,(farEven a.w+K) e) := by
  rw [ArmModel.eval,reconstructed,extract_unite,diagonal M h]

theorem reconstructed_real {o : D} {e : E}
    (u : ∀ i, realH (o.val i) = o.val i) (v : ∀ i, realH (e.val i) = e.val i)
    (i : Fin 5) : RealLine (reconstructed o e i) := by
  apply (splice_real_iff _).mpr
  change realH (e.val i + o.val i) = e.val i + o.val i ∧
    realH ((-1:ℂ)^i.val • (e.val i - o.val i)) = (-1:ℂ)^i.val • (e.val i - o.val i)
  have z : (-1:ℂ)^i.val = Complex.ofReal ((-1:ℝ)^i.val) := by push_cast; rfl
  simp only [z,Complex.coe_smul,map_add,map_smul,map_sub,u,v,and_self]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.extract_unite
#print axioms LengthGrowth.TwoEnds.unite_extract
#print axioms LengthGrowth.TwoEnds.reconstructed_h4
#print axioms LengthGrowth.TwoEnds.reconstructed_eval
#print axioms LengthGrowth.TwoEnds.reconstructed_real
