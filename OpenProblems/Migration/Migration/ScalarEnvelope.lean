import Migration.ScalarChain

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem compare_abs {x y δ : ℝ} (h : |y-x| ≤ δ) : |x| ≤ |y| + δ := by
  calc
    |x| = |y-(y-x)| := by rw [sub_sub_cancel]
    _ ≤ |y| + |y-x| := abs_sub ..
    _ ≤ _ := add_le_add_right h _

variable (p : AngularPiece) (d : Datum) {e : ℝ → ℝ} {s δ r : ℝ}

/-- A pointwise bound on the residual controls the log scale, running from
the incoming endpoint S back to any point of the piece. -/
theorem log_envelope (de : ∀ u ∈ Icc 0 p.S, DifferentiableAt ℝ e u)
    (err : ∀ u ∈ Icc 0 p.S, |logRate (p.f u)-deriv e u| ≤ r)
    (hs : s ∈ Icc 0 p.S) :
    |p.logScale d s - e s| ≤ |d.ℓ - e p.S| + r*(p.S-s) := by
  have h := (convex_Icc (0:ℝ) p.S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => p.logScale d u - e u)
    (fun u hu => ((p.dlog d u).sub (de u hu).hasDerivAt).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact err u hu)
    hs (show p.S ∈ Icc (0:ℝ) p.S from ⟨p.size.le,le_rfl⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),scale_end] at h
  exact compare_abs h

/-- Integrated error on just the portion of the piece already traversed. -/
theorem log_envelope_integral (de : ∀ u ∈ Icc 0 p.S, DifferentiableAt ℝ e u)
    (hs : s ∈ Icc 0 p.S)
    (hi : IntervalIntegrable (fun u => logRate (p.f u)-deriv e u) volume s p.S)
    (bound : (∫ u in s..p.S, |logRate (p.f u)-deriv e u|) ≤ δ) :
    |p.logScale d s - e s| ≤ |d.ℓ - e p.S| + δ := by
  have hd (u : ℝ) (hu : u ∈ uIcc s p.S) :
      HasDerivAt (fun y => p.logScale d y - e y) (logRate (p.f u)-deriv e u) u := by
    rw [uIcc_of_le hs.2] at hu
    exact (p.dlog d u).sub (de u ⟨hs.1.trans hu.1,hu.2⟩).hasDerivAt
  have h := (intervalIntegral.abs_integral_le_integral_abs
    (f:=fun u => logRate (p.f u)-deriv e u) (μ:=volume) hs.2).trans bound
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,scale_end] at h
  exact compare_abs h

theorem log_envelope_total (de : ∀ u ∈ Icc 0 p.S, DifferentiableAt ℝ e u)
    (hi : IntervalIntegrable (fun u => logRate (p.f u)-deriv e u) volume 0 p.S)
    (bound : (∫ u in (0:ℝ)..p.S, |logRate (p.f u)-deriv e u|) ≤ δ)
    (hs : s ∈ Icc 0 p.S) :
    |p.logScale d s - e s| ≤ |d.ℓ - e p.S| + δ := by
  apply p.log_envelope_integral d de hs
  · apply hi.mono_set
    rw [uIcc_of_le hs.2,uIcc_of_le p.size.le]
    exact Icc_subset_Icc hs.1 le_rfl
  · exact (intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi.abs).trans bound

section Chain
variable (F : ℕ → AngularPiece) (n : ℕ) {E : ℕ → ℝ → ℝ} {b : ℕ → ℝ}

/-- Reverse induction retains only errors on the current and later indices.
The missing prefix is recorded on the left to avoid subtraction. -/
theorem log_chain_tail (start : E n (F n).S = 0)
    (join : ∀ i < n, E i (F i).S = E (i+1) 0)
    (step : ∀ i ≤ n, ∀ s ∈ Icc 0 (F i).S,
      |(F i).logScale (right F n i) s - E i s| ≤ |(right F n i).ℓ - E i (F i).S| + b i)
    {i : ℕ} (hi : i ≤ n) :
    ∀ s ∈ Icc 0 (F i).S, |(F i).logScale (right F n i) s - E i s| +
      (∑ j ∈ Finset.range i, b j) ≤ ∑ j ∈ Finset.range (n+1), b j := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro s hs
    have h := step n le_rfl s hs
    rw [start,right_end,show seed.ℓ = 0 from rfl,sub_self,abs_zero,zero_add] at h
    rw [Finset.sum_range_succ,add_comm,right_end]
    exact add_le_add_right h _
  | of_succ i hi ih =>
    intro s hs
    have h := step i hi.le s hs
    have seam : (right F n i).ℓ = (F (i+1)).logScale (right F n (i+1)) 0 := by
      rw [right_step F n hi]
      rfl
    rw [seam,join i hi] at h
    have prev := ih 0 ⟨le_rfl,(F (i+1)).size.le⟩
    rw [Finset.sum_range_succ] at prev
    linarith only [h,prev]

theorem log_chain (hb : ∀ i ≤ n, 0 ≤ b i) (start : E n (F n).S = 0)
    (join : ∀ i < n, E i (F i).S = E (i+1) 0)
    (step : ∀ i ≤ n, ∀ s ∈ Icc 0 (F i).S,
      |(F i).logScale (right F n i) s - E i s| ≤ |(right F n i).ℓ - E i (F i).S| + b i)
    {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : u ∈ Icc 0 (F i).S) :
    |(F i).logScale (right F n i) u - E i u| ≤ ∑ j ∈ Finset.range (n+1), b j := by
  have pos : 0 ≤ ∑ j ∈ Finset.range i, b j :=
    Finset.sum_nonneg fun j hj => hb j ((Finset.mem_range.mp hj).le.trans hi)
  exact (le_add_of_nonneg_right pos).trans (log_chain_tail F n start join step hi u hu)

theorem log_chain_uniform (start : E n (F n).S = 0)
    (join : ∀ i < n, E i (F i).S = E (i+1) 0)
    (de : ∀ i ≤ n, ∀ u ∈ Icc 0 (F i).S, DifferentiableAt ℝ (E i) u)
    (err : ∀ i ≤ n, ∀ u ∈ Icc 0 (F i).S, |logRate ((F i).f u)-deriv (E i) u| ≤ b i)
    {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : u ∈ Icc 0 (F i).S) :
    |(F i).logScale (right F n i) u - E i u| ≤
      ∑ j ∈ Finset.range (n+1), b j * (F j).S := by
  have bp (j : ℕ) (hj : j ≤ n) : 0 ≤ b j :=
    (abs_nonneg _).trans (err j hj 0 ⟨le_rfl,(F j).size.le⟩)
  refine log_chain F n (b:=fun j => b j*(F j).S)
    (fun j hj => mul_nonneg (bp j hj) (F j).size.le) start join ?_ hi hu
  intro j hj y hy
  exact ((F j).log_envelope _ (de j hj) (err j hj) hy).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ hy.1) (bp j hj)) _)

theorem log_chain_integral (start : E n (F n).S = 0)
    (join : ∀ i < n, E i (F i).S = E (i+1) 0)
    (de : ∀ i ≤ n, ∀ u ∈ Icc 0 (F i).S, DifferentiableAt ℝ (E i) u)
    (hint : ∀ i ≤ n, IntervalIntegrable
      (fun u => logRate ((F i).f u)-deriv (E i) u) volume 0 (F i).S)
    (err : ∀ i ≤ n, (∫ u in (0:ℝ)..(F i).S, |logRate ((F i).f u)-deriv (E i) u|) ≤ b i)
    {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : u ∈ Icc 0 (F i).S) :
    |(F i).logScale (right F n i) u - E i u| ≤ ∑ j ∈ Finset.range (n+1), b j := by
  have bp (j : ℕ) (hj : j ≤ n) : 0 ≤ b j :=
    le_trans (intervalIntegral.integral_nonneg (F j).size.le (fun _ _ => abs_nonneg _)) (err j hj)
  exact log_chain F n bp start join
    (fun j hj _ hy => (F j).log_envelope_total _ (de j hj) (hint j hj) (err j hj) hy) hi hu

end Chain
end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_envelope
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_envelope_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_envelope_total
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_chain_tail
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_chain
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_chain_uniform
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.log_chain_integral
