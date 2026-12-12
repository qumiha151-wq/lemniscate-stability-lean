import SolitonClassification.AngleSplit

/-! A local exclusion of finite cycles for return maps close in derivative
to a linear shear. No dimension or invertibility hypothesis is needed. -/

noncomputable section
open Finset
namespace ClosedSimilarity.SlowStress

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

/-- Bound one step around a closed polygon by its largest second difference. -/
theorem cyclic_step_bound (hd : 0 < d) (z : ℕ → E) (hz : Function.Periodic z d)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, ‖(z (i+2)-z (i+1))-(z (i+1)-z i)‖ ≤ B) (i : ℕ) :
    ‖z (i+1)-z i‖ ≤ (d:ℝ)*B := by
  let f (j : ℕ) := z (i+j)
  let u (j : ℕ) := f (j+1) - f j
  have hu (j : ℕ) : ‖u (j+1) - u j‖ ≤ B := by
    simpa only [u,f,Nat.add_assoc] using h (i+j)
  have hh (j : ℕ) : ‖u j - u 0‖ ≤ (j:ℝ)*B := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ ‖u (j+1)-u j‖ + ‖u j-u 0‖ := by
          rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
          exact dist_triangle _ _ _
        _ ≤ B+j*B := add_le_add (hu j) ih
        _ = _ := by push_cast; ring
  have cancel : ∑ j ∈ range d, u j = 0 := by
    rw [show (∑ j ∈ range d, u j) = f d - f 0 from sum_range_sub f d]
    simp only [f,hz i,Nat.add_zero,sub_self]
  have eq : (∑ j ∈ range d, (u 0 - u j)) = (d:ℝ) • u 0 := by
    rw [sum_sub_distrib,cancel,sub_zero,sum_const,card_range,Nat.cast_smul_eq_nsmul]
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have bound : ‖(d:ℝ) • u 0‖ ≤ (d:ℝ)*(d*B) := by
    rw [←eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range d, (d:ℝ)*B := by
        apply sum_le_sum
        intro j hj
        rw [norm_sub_rev]
        exact (hh j).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (mem_range.mp hj).le) hb)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [norm_smul,Real.norm_of_nonneg dp.le] at bound
  simpa only [u,f,Nat.add_zero] using (le_of_mul_le_mul_left bound dp)

/-- A shear has square-zero displacement. The increments of its image of
the cycle therefore have small second differences. Applying the polygon
estimate twice forces all the original increments to vanish. -/
theorem shear_cycle_bound (hd : 0 < d) (z : ℕ → E) (hz : Function.Periodic z d)
    (N : E →L[ℝ] E) (hn : ∀ v, N (N v) = 0)
    {η : ℝ} (he : 0 ≤ η) (gap : (d:ℝ)*(1+d*‖N‖)*η < 1)
    {B : ℝ} (bn : 0 ≤ B)
    (est : ∀ i, ‖(z (i+2)-z (i+1))-(z (i+1)-z i)-N (z (i+1)-z i)‖ ≤
      η*‖z (i+1)-z i‖ + B) (i : ℕ) :
    (1-(d:ℝ)*(1+d*‖N‖)*η)*‖z (i+1)-z i‖ ≤ (d:ℝ)*(1+d*‖N‖)*B := by
  let u (i : ℕ) := z (i+1)-z i
  have hp : Function.Periodic u d := by
    intro i
    simp only [u,show i+d+1=i+1+d by omega,hz (i+1),hz i]
  obtain ⟨m,_,hm⟩ := exists_max_image (range d) (fun j => ‖u j‖) (nonempty_range_iff.mpr hd.ne')
  let M := ‖u m‖
  have mp : 0 ≤ M := norm_nonneg _
  have top (i : ℕ) : ‖u i‖ ≤ M := by
    have eq := hp.nsmul (i/d) (i%d)
    rw [smul_eq_mul,Nat.mul_comm,Nat.mod_add_div] at eq
    rw [eq]
    exact hm _ (mem_range.mpr (Nat.mod_lt _ hd))
  have r (i : ℕ) : ‖u (i+1)-u i-N (u i)‖ ≤ η*M+B :=
    (est i).trans (add_le_add_left (mul_le_mul_of_nonneg_left (top i) he) _)
  have b (i : ℕ) : ‖N (u i)‖ ≤ (d:ℝ)*(‖N‖*(η*M+B)) := by
    have h := cyclic_step_bound hd (fun j => N (z j))
      (fun j => congrArg N (hz j)) (B:=‖N‖*(η*M+B)) (by positivity)
    rw [show N (u i)=N (z (i+1))-N (z i) by simp only [u,map_sub]]
    apply h _ i
    intro j
    have a := (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left (r j) (norm_nonneg _))
    rw [map_sub,hn,sub_zero] at a
    simpa only [u,map_sub] using a
  have big : M ≤ (d:ℝ)*(η*M+B+d*(‖N‖*(η*M+B))) := by
    refine cyclic_step_bound hd z hz (by positivity) ?_ m
    intro i
    exact (norm_le_norm_sub_add _ (N (u i))).trans (add_le_add (r i) (b i))
  exact (mul_le_mul_of_nonneg_left (top i) (sub_nonneg.mpr gap.le)).trans
    (by linarith only [big])

/-- If the derivative on a convex neighborhood differs from the identity
plus a square-zero operator by less than the explicit threshold, a cycle of
the specified length contained in that neighborhood has no distinct points.
An additive error in the return map only moves the cycle by a controlled amount. -/
theorem shear_return_bound (hd : 0 < d) (z : ℕ → E) (hz : Function.Periodic z d)
    (N : E →L[ℝ] E) (hn : ∀ v, N (N v) = 0)
    {η : ℝ} (he : 0 ≤ η) (gap : (d:ℝ)*(1+d*‖N‖)*η < 1)
    {S : Set E} (hs : Convex ℝ S) (inside : ∀ i, z i ∈ S)
    (F : E → E) (df : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (near : ∀ x ∈ S, ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E - N‖ ≤ η)
    {r : ℝ} (rp : 0 ≤ r) (approx : ∀ i, ‖z (i+1)-F (z i)‖ ≤ r) (i : ℕ) :
    (1-(d:ℝ)*(1+d*‖N‖)*η)*‖z (i+1)-z i‖ ≤ (d:ℝ)*(1+d*‖N‖)*(r+r) := by
  apply shear_cycle_bound hd z hz N hn he gap (add_nonneg rp rp) _ i
  intro j
  let g := fun x => F x - x - N x
  have dg (x : E) (h : x ∈ S) : HasFDerivAt g
      (fderiv ℝ F x - ContinuousLinearMap.id ℝ E - N) x :=
    (((df x h).hasFDerivAt).sub (hasFDerivAt_id (𝕜:=ℝ) x)).sub N.hasFDerivAt
  have step : ‖g (z (j+1)) - g (z j)‖ ≤ η * ‖z (j+1)-z j‖ :=
    hs.norm_image_sub_le_of_norm_fderiv_le
      (fun x h => (dg x h).differentiableAt)
      (fun x h => by rw [(dg x h).fderiv]; exact near x h)
      (inside j) (inside (j+1))
  rw [show z (j+2)-z (j+1)-(z (j+1)-z j)-N (z (j+1)-z j) =
      g (z (j+1))-g (z j)+((z (j+2)-F (z (j+1)))-(z (j+1)-F (z j))) by
        simp only [g,map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add step
    ((norm_sub_le _ _).trans (add_le_add (approx (j+1)) (approx j))))

theorem shear_cycle (hd : 0 < d) (z : ℕ → E) (hz : Function.Periodic z d)
    (N : E →L[ℝ] E) (hn : ∀ v, N (N v) = 0)
    {η : ℝ} (he : 0 ≤ η) (gap : (d:ℝ)*(1+d*‖N‖)*η < 1)
    {S : Set E} (hs : Convex ℝ S) (inside : ∀ i, z i ∈ S)
    (F : E → E) (df : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (near : ∀ x ∈ S, ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E - N‖ ≤ η)
    (orbit : ∀ i, z (i+1) = F (z i)) : ∀ i, z (i+1) = z i := by
  intro i
  have h := shear_return_bound hd z hz N hn he gap hs inside F df near
    (r:=0) le_rfl (by intro j; simp [orbit j]) i
  rw [zero_add,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right h (sub_pos.mpr gap)))

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.shear_cycle
