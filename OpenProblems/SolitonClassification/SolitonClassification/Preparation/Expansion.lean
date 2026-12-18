import SolitonClassification.Families.Theorem

/-! # Substituting an operator for the last variable -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V
abbrev Row (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  (E × ℝ) [×n]→L[ℝ] ℝ
abbrev Col (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) := (E × Op V) [×n]→L[ℝ] V

def nextRow (P : Row E (n+1)) (y : E × ℝ) : Row E n :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E × ℝ) ℝ P) y

theorem row_le (P : Row E (n+1)) (y : E × ℝ) :
    ‖nextRow P y‖ ≤ ‖P‖ * ‖y‖ := by
  unfold nextRow
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [LinearIsometryEquiv.norm_map]

theorem row_diag (P : Row E (n+1)) (y : E × ℝ) :
    nextRow P y (fun _ => y) = P (fun _ => y) := by
  rw [nextRow,continuousMultilinearCurryLeftEquiv_apply]
  congr 1;funext i;cases i using Fin.cases <;> simp

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def actions : Op V →L[ℝ] Col E V n →L[ℝ] Col E V n :=
  let a : Op V →ₗ[ℝ] Col E V n →ₗ[ℝ] Col E V n :=
    { toFun := fun M =>
        { toFun := fun j => M.compContinuousMultilinearMap j
          map_add' := by intro f g;ext x;exact M.map_add _ _
          map_smul' := by intro c f;ext x;exact M.map_smul c _ }
      map_add' := by intro M N;ext f x;rfl
      map_smul' := by intro c M;ext f x;rfl }
  LinearMap.mkContinuous₂ (E:=Op V) (F:=Col E V n) (G:=Col E V n)
    (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) a 1 (by
    intro M g;rw [one_mul];exact M.norm_compContinuousMultilinearMap_le g)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Split the first slot into its parameter part and its scalar part.
Apply the new operator exactly in the second summand. -/
def layer (T : Row E n →L[ℝ] Col E V n) :
    Row E (n+1) →L[ℝ] (E × Op V) →L[ℝ] Col E V n :=
  let a := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E × ℝ)
    ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let b := (ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E (Op V))
  let c := actions (V:=V) (E:=E) (n:=n)
  (((ContinuousLinearMap.compL ℝ (Row E (n+1)) (Row E n) (Col E V n) T).comp
    (a.flip.comp b)).flip) +
    (ContinuousLinearMap.flip (E:=E × Op V) (F:=Col E V n) (G:=Col E V n)
      (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) (c.comp (ContinuousLinearMap.snd ℝ E (Op V)))).comp (T.comp (a.flip (0,1)))

theorem layer_apply (T : Row E n →L[ℝ] Col E V n) (P : Row E (n+1)) (x : E × Op V) :
    layer T P x = T (nextRow P (x.1,0))+
      x.2.compContinuousMultilinearMap (T (nextRow P (0,1))) := rfl

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.row_le
#print axioms ClosedSimilarity.Preparation.row_diag
#print axioms ClosedSimilarity.Preparation.layer_apply
