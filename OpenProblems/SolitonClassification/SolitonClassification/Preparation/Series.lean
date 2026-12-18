import SolitonClassification.Preparation.Estimate

/-! # Convergence and evaluation on eigenvectors -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

/-- Scalar coefficients on the vertical line. -/
def coeff (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ) :=
  p n (fun _ => (0,1))

theorem coeff_le (n : ℕ) : ‖coeff p n‖ ≤ ‖p n‖ := by
  simpa [coeff,Prod.norm_mk] using (p n).le_opNorm (fun _ => ((0:E),(1:ℝ)))

theorem matrix_radius (e : V) (h : 0<p.radius) : 0<(matrixSeries e p).radius := by
  obtain ⟨r,u,l⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨C,_,z⟩ := p.norm_mul_pow_le_of_lt_radius l
  have b := ENNReal.coe_pos.mp u
  have y : 0 < r/2 := by positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr y)
  apply FormalMultilinearSeries.le_radius_of_bound _ (‖e‖*C)
  intro j
  change ‖expand e j (p j)‖ * _ ≤ _
  rw [NNReal.coe_div,NNReal.coe_ofNat]
  calc
    _ ≤ 2^j*‖e‖*‖p j‖*((r:ℝ)/2)^j :=
      mul_le_mul_of_nonneg_right (expand_bound _ _) (by positivity)
    _ = ‖e‖*(‖p j‖*(r:ℝ)^j) := by rw [div_pow];field_simp
    _ ≤ _ := by gcongr;exact z j

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

def tail (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (m : ℕ) :
    FormalMultilinearSeries ℝ (Op V) (Op V) :=
  FormalMultilinearSeries.ofScalars (Op V) (fun j => coeff p (j+m))

theorem tail_radius (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (h : 0<p.radius) (m : ℕ) : 0<(tail V p m).radius := by
  obtain ⟨r,u,l⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨C,_,z⟩ := p.norm_mul_pow_le_of_lt_radius l
  have h0 : 0 < (r:ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp u)
  apply lt_of_lt_of_le u
  apply FormalMultilinearSeries.le_radius_of_bound _ (C / (r:ℝ)^m)
  intro j
  rw [tail, FormalMultilinearSeries.ofScalars_norm,le_div_iff₀ (by positivity),
      mul_assoc,←pow_add]
  exact (mul_le_mul_of_nonneg_right (coeff_le _) (by positivity)).trans (z _)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem matrix_power (e : V) (M : Op V) (P : Row E n) :
    expand e n P (fun _ => ((0:E),M)) = P (fun _ => (0,1)) • ((M^n) e) := by
  induction n with
  | zero =>
    rw [start_apply,pow_zero,one_apply_eq_self]
    exact congrArg (fun y => P y • e) (Subsingleton.elim _ _)
  | succ n ih =>
    have a : nextRow P (0,0)=0 := by unfold nextRow;exact map_zero _
    rw [expand_eq,a,map_zero]
    simp only [zero_apply,zero_add]
    rw [ih,row_diag,map_smul,pow_succ',mul_apply_eq_comp]

theorem eigenvalue (e : V) (M : Op V) (L : V →L[ℝ] ℝ) (t : ℝ) (m : L e=1)
    (h : ∀ v,L (M v)=t * L v) (x : E) (P : Row E n) :
    L (expand e n P (fun _ => (x,M))) = P (fun _ => (x,t)) := by
  induction n with
  | zero =>
    rw [start_apply,map_smul,m,smul_eq_mul,mul_one]
    exact congrArg P (Subsingleton.elim _ _)
  | succ n ih =>
    rw [expand_eq,map_add,h,ih,ih,←row_diag]
    let z : E × ℝ := (x,t)
    have i : nextRow P z=nextRow P (x,0)+t • nextRow P (0,1) := by
      have q : z=(x,(0:ℝ))+t • ((0:E),1) := by ext <;> simp [z]
      unfold nextRow
      rw [q,map_add,map_smul]
    change _ = nextRow P z (fun _ => z)
    rw [i];rfl

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.coeff_le
#print axioms ClosedSimilarity.Preparation.matrix_radius
#print axioms ClosedSimilarity.Preparation.tail_radius
#print axioms ClosedSimilarity.Preparation.matrix_power
#print axioms ClosedSimilarity.Preparation.eigenvalue
