import LengthGrowth.TwoEnds.IntrinsicOperator

/-! # Reconstruction as a bounded operator for jets, low traces and time-dependent pairs -/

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

def combineAt (n : ℕ) : (H × H) →L[ℂ] Whole :=
  splice.comp ((ContinuousLinearMap.snd ℂ H H + ContinuousLinearMap.fst ℂ H H).prod
    ((-1:ℂ)^n • (ContinuousLinearMap.snd ℂ H H - ContinuousLinearMap.fst ℂ H H)))

def combineSpace : (D × E) →L[ℂ] LineJet :=
  ContinuousLinearMap.pi fun i => (combineAt i.val).comp
    ((Edge.readJet domain i).prodMap (Edge.readJet evenDomain i))

theorem combineSpace_apply (o : D) (e : E) : combineSpace (o,e) = reconstructed o e := rfl

def combineLow : (LowJet × LowJet) →L[ℂ] LineLow :=
  ContinuousLinearMap.pi fun i => (combineAt i.val).comp ((pick i).prodMap (pick i))

def lowIndex (i : Fin 3) := Fin.castLE (by decide : 3 ≤ 5) i

theorem combineLow_apply (u v : LowJet) (i : Fin 3) :
    combineLow (u,v) i = splice (v i + u i,(-1:ℂ)^i.val • (v i - u i)) := rfl

theorem combineLow_zero (u v : LowJet) : combineLow (u,v) 0 = sectors (u 0,v 0) := by
  rw [combineLow_apply,sectors_apply,show (0 : Fin 3).val = 0 from rfl,pow_zero,one_smul]

theorem combineLow_agrees (o : D) (e : E) (i : Fin 3) :
    combineLow (lowJet o.val,lowJet e.val) i = combineSpace (o,e) (lowIndex i) := rfl

section
variable {V W F : Type} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup F]
    [NormedSpace ℂ V] [NormedSpace ℂ W] [NormedSpace ℂ F]

def mergeTime (L : (V × W) →L[ℂ] F) : (Time V × Time W) →L[ℂ] Time F :=
  (L.compLpL 2 volume).comp (pairTime V W)

theorem mergeTime_ae (L : (V × W) →L[ℂ] F) (p : Time V) (q : Time W) :
    ⇑(mergeTime L (p,q)) =ᵐ[volume] fun t => L (p t,q t) := by
  filter_upwards [L.coeFn_compLp (pairTime V W (p,q)),pairTime_ae p q] with t a b
  exact a.trans (congrArg L b)

end

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.combineSpace_apply
#print axioms LengthGrowth.TwoEnds.combineLow_agrees
#print axioms LengthGrowth.TwoEnds.mergeTime_ae
