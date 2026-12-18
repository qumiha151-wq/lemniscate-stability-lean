import SolitonClassification.Preparation.Expansion

/-! # The exponential norm bound -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev Lin (D B : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := D →L[ℝ] B

def unroll : Lin (E × Op V) (Col E V n) ≃ₗᵢ[ℝ] Col E V (n+1) :=
  (show Col E V (n+1) ≃ₗᵢ[ℝ] Lin (E × Op V) (Col E V n) from
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E × Op V) V).symm

theorem unroll_apply (f : Lin (E × Op V) (Col E V n)) (z : E × Op V) :
    unroll f (fun _ => z)= f z (fun _ => z) := rfl

def start (e : V) : Row E 0 →L[ℝ] Col E V 0 :=
  (continuousMultilinearCurryFin0 ℝ (E × Op V) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((continuousMultilinearCurryFin0 ℝ (E × ℝ) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.smulRight e)

def expand (e : V) : (n : ℕ) → Lin (Row E n) (Col E V n)
  | 0 => start e
  | m+1 =>
    (unroll (E:=E) (V:=V) (n:=m)).toContinuousLinearEquiv.toContinuousLinearMap.comp (layer (expand e m))

theorem start_apply (e : V) (P : Row E 0) (x : Fin 0 → E × Op V) :
    expand e 0 P x = P 0 • e := by
  have j : x=0 := Subsingleton.elim _ _
  rw [j]
  change (continuousMultilinearCurryFin0 ℝ (E × Op V) V)
    ((continuousMultilinearCurryFin0 ℝ (E × Op V) V).symm (P 0 • e))=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem expand_eq (e : V) (P : Row E (n+1)) (z : E × Op V) :
    expand e (n+1) P (fun _ => z) =
    expand e n (nextRow P (z.1,0)) (fun _ => z) +
      z.2 (expand e n (nextRow P (0,1)) (fun _ => z)) := by
  rw [expand]
  change unroll (layer (expand e n) P) (fun _ => z) = _
  rw [unroll_apply]
  change layer (expand e n) P z (fun _ => z) = _
  rw [layer_apply]
  rfl

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem layer_le (T : Lin (Row E n) (Col E V n)) (P : Row E (n+1))
    {B : ℝ} (b : 0 ≤ B) (j : ∀ Q,‖T Q‖ ≤ B * ‖Q‖) (x : E × Op V) :
    ‖layer T P x‖ ≤ (2*B*‖P‖)*‖x‖ := by
  have a : ‖(x.1,(0:ℝ))‖ ≤ ‖x‖ := by
    simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using norm_fst_le x
  have z : ‖((0:E),(1:ℝ))‖ = 1 := by simp [Prod.norm_mk]
  rw [layer_apply]
  refine le_trans (norm_add_le (T (nextRow P (x.1,0))) _) ?_
  have r : ‖nextRow P (x.1,0)‖ ≤ ‖P‖*‖x‖ :=
    (row_le P _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))
  have l : ‖nextRow P (0,1)‖ ≤ ‖P‖ := by simpa only [z,mul_one] using row_le P (0,1)
  calc
    _ ≤ B*(‖P‖*‖x‖) + ‖x‖*(B*‖P‖) := by
      apply add_le_add
      · exact (j _).trans (mul_le_mul_of_nonneg_left r b)
      · refine le_trans (x.2.norm_compContinuousMultilinearMap_le _) ?_
        exact mul_le_mul (norm_snd_le x) ((j _).trans (mul_le_mul_of_nonneg_left l b))
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem expand_bound (e : V) (P : Row E n) :
    ‖expand e n P‖ ≤ 2^n * ‖e‖ * ‖P‖ := by
  induction n with
  | zero =>
    change ‖(continuousMultilinearCurryFin0 ℝ (E × Op V) V).symm
        ((continuousMultilinearCurryFin0 ℝ (E × ℝ) ℝ P) • e)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,norm_smul,LinearIsometryEquiv.norm_map,
      pow_zero,one_mul,mul_comm]
  | succ n ih =>
    rw [expand]
    change ‖(unroll (E:=E) (V:=V) (n:=n)) (layer (expand e n) P)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,pow_succ',mul_assoc (2:ℝ) (2^n)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    exact layer_le _ _ (by positivity) ih

def matrixSeries (e : V) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (E × Op V) V :=
  fun m => expand e m (p m)

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.expand_eq
#print axioms ClosedSimilarity.Preparation.layer_le
#print axioms ClosedSimilarity.Preparation.expand_bound
