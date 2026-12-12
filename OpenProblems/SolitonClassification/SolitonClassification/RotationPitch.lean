import SolitonClassification.RotationTriangle

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

theorem integral_symm {l r : ℝ} {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ s in l..r,symmPart l r f s) = ∫ s in l..r,f s := by
  have cr : Continuous (fun s => f (l+r-s)) :=
    cf.comp (continuous_const.sub continuous_id)
  dsimp only [symmPart]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (cf.intervalIntegrable ..) (cr.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left,show l+r-r = l by ring,show l+r-l = r by ring]
  ring

private theorem torque_sq {a b l r : ℝ} {f P Q : ℝ → ℝ} (lr : l ≤ r)
    (cp : Continuous P) (cq : Continuous Q) (shape : ∀ s,f s = -a*P s-b*Q s)
    (torque : (∫ s in l..r,f s*Q s) = 0) :
    (∫ s in l..r,antiPart l r f s ^ 2) + b^2 * (∫ s in l..r,Q s^2) ≤
      a^2 * (∫ s in l..r,antiPart l r P s ^2) - 2*a*b * (∫ s in l..r,P s*symmPart l r Q s) := by
  let e := symmPart l r Q
  let o := antiPart l r P
  let F := antiPart l r f
  let M := symmPart l r (fun s => P s*e s)
  let R := symmPart l r (fun s => Q s^2)
  let T := symmPart l r (fun s => f s*Q s)
  have cf : Continuous f := by
    simp_rw [show f = fun s => -a*P s-b*Q s from funext shape]
    exact (cp.const_mul _).sub (cq.const_mul _)
  have ce : Continuous e := symm_continuous cq
  have co : Continuous o := anti_continuous cp
  have cF : Continuous F := anti_continuous cf
  have cM : Continuous M := symm_continuous (cp.mul ce)
  have cR : Continuous R := symm_continuous (cq.pow 2)
  have cT : Continuous T := symm_continuous (cf.mul cq)
  have mx : (∫ s in l..r,M s) = ∫ s in l..r,P s*e s := integral_symm (cp.mul ce)
  have rx : (∫ s in l..r,R s) = ∫ s in l..r,Q s^2 := integral_symm (cq.pow 2)
  have tx : (∫ s in l..r,T s) = 0 := (integral_symm (cf.mul cq)).trans torque
  have pt (s : ℝ) (_ : s ∈ Icc l r) :
      F s^2 + b^2*R s + 2*b*T s ≤ a^2*o s^2 - 2*a*b*M s := by
    have id : F s^2 + b^2*R s + 2*b*T s + (b*e s)^2 = a^2*o s^2 - 2*a*b*M s := by
      dsimp only [F,R,T,o,M,e,symmPart,antiPart]
      simp only [shape,sub_sub_cancel]
      ring
    linarith only [id,sq_nonneg (b*e s)]
  have iF : IntervalIntegrable (fun s => F s^2) volume l r := (cF.pow 2).intervalIntegrable ..
  have iR : IntervalIntegrable (fun s => b^2*R s) volume l r := (cR.const_mul _).intervalIntegrable ..
  have iT : IntervalIntegrable (fun s => 2*b*T s) volume l r := (cT.const_mul _).intervalIntegrable ..
  have io : IntervalIntegrable (fun s => a^2*o s^2) volume l r := ((co.pow 2).const_mul _).intervalIntegrable ..
  have iM : IntervalIntegrable (fun s => 2*a*b*M s) volume l r := (cM.const_mul _).intervalIntegrable ..
  have h := intervalIntegral.integral_mono_on (μ:=volume) lr ((iF.add iR).add iT) (io.sub iM) pt
  rw [intervalIntegral.integral_add (iF.add iR) iT,intervalIntegral.integral_add iF iR,
    intervalIntegral.integral_sub io iM] at h
  simp only [intervalIntegral.integral_const_mul,mx,rx,tx,mul_zero,add_zero] at h
  exact h

private theorem pitch_algebra {a b F R S M O E V : ℝ}
    (fp : 0 ≤ F) (rp : 0 < R) (ep : 0 ≤ E) (op : 0 ≤ O)
    (balance : F+b^2*R ≤ a^2*O-2*a*b*M)
    (cs : M^2 ≤ S*E) (ratio : S ≤ 2.71^2*R) (tri : E+O ≤ V) :
    F ≤ a^2*2.71^2*V ∧ (V = 0 → b = 0) := by
  have small := cs.trans (mul_le_mul_of_nonneg_right ratio ep)
  have aux : -(2*a*b*M) ≤ b^2*R + a^2*2.71^2*E := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (a*b)),
      sq_nonneg (b^2*R - a^2*2.71^2*E)]
  constructor
  · linarith only [aux,balance,mul_le_mul_of_nonneg_left tri (sq_nonneg a),
      mul_nonneg (sq_nonneg a) op]
  · intro zero
    have z : E = 0 := by linarith only [tri,zero,ep,op]
    have o : O = 0 := by linarith only [tri,zero,ep,op]
    rw [z,mul_zero] at cs
    have m : M = 0 := by nlinarith only [cs]
    rw [o,m] at balance
    by_contra ne
    linarith only [balance,fp,mul_pos (sq_pos_of_ne_zero ne) rp]

/-- Completion of a square using the torque balance. The scalar V
can be any upper bound for the squared support differences. -/
theorem pitch_bound {a b l r V : ℝ} {f P Q : ℝ → ℝ} (lr : l ≤ r)
    (cp : Continuous P) (cq : Continuous Q) (shape : ∀ s,f s = -a*P s-b*Q s)
    (torque : (∫ s in l..r,f s*Q s) = 0) (qp : 0 < ∫ s in l..r,Q s^2)
    (ratio : (∫ s in l..r,P s^2) ≤ 2.71^2 * (∫ s in l..r,Q s^2))
    (tri : (∫ s in l..r,symmPart l r Q s ^2) + (∫ s in l..r,antiPart l r P s ^2) ≤ V) :
    (∫ s in l..r,antiPart l r f s ^2) ≤ a^2*2.71^2*V ∧ (V = 0 → b = 0) := by
  have nn (u : ℝ → ℝ) : 0 ≤ ∫ s in l..r,u s^2 :=
    intervalIntegral.integral_nonneg lr (fun s _ => sq_nonneg _)
  exact pitch_algebra (nn _) qp (nn _) (nn _) (torque_sq lr cp cq shape torque)
    (LowBending.interval_integral_mul_sq_le cp (symm_continuous cq) lr) ratio tri

end ClosedSimilarity.BernAdj.Reflection
#print axioms ClosedSimilarity.BernAdj.Reflection.pitch_bound
