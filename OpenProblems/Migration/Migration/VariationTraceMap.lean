import Migration.VariationReadout

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel

variable {h : ℝ}

/-- The uniform majorant is the summable sequence of path norms. -/
theorem dataAt_continuous (x : Spectrum h) :
    Continuous (fun t : Icc (0:ℝ) h => dataAt t x) := by
  let F := fun (n : ℤ) (t : Icc (0:ℝ) h) => (lp.single 1 n (x n t) : Data)
  have series (t : Icc (0:ℝ) h) : HasSum (fun n => F n t) (dataAt t x) :=
    lp.hasSum_single (by norm_num : (1:ENNReal) ≠ ⊤) (dataAt t x)
  have cf (n : ℤ) : Continuous (F n) :=
    (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 1 n).continuous.comp (x n).continuous
  have bound (n : ℤ) (t : Icc (0:ℝ) h) : ‖F n t‖ ≤ ‖x n‖ := by
    dsimp only [F]
    rw [lp.norm_single (by norm_num : 0 < (1:ENNReal))]
    exact (x n).norm_coe_le_norm t
  rw [show (fun t => dataAt t x) = (fun t => ∑' n, F n t) from
    funext fun t => (series t).tsum_eq.symm]
  exact continuous_tsum cf (abs_summable x) bound

/-- Read all native times in the spatial Wiener data norm. -/
def tracePath (x : Spectrum h) : C(Icc (0:ℝ) h, Data) :=
  ⟨fun t => dataAt t x, dataAt_continuous x⟩

@[simp] theorem tracePath_apply (x : Spectrum h) (t : Icc (0:ℝ) h) :
    tracePath x t = dataAt t x := rfl

theorem tracePath_norm (x : Spectrum h) : ‖tracePath x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => dataAt_norm t x

def tracePathL (h : ℝ) : Spectrum h →L[ℝ] C(Icc (0:ℝ) h, Data) :=
  LinearMap.mkContinuous
    { toFun := tracePath
      map_add' := fun x y => ContinuousMap.ext fun t => (dataAtL t).map_add x y
      map_smul' := fun c x => ContinuousMap.ext fun t => (dataAtL t).map_smul c x }
    1 (fun x => (tracePath_norm x).trans_eq (one_mul _).symm)

theorem tracePath_smooth (h : ℝ) : ContDiff ℝ ∞ (tracePath (h:=h)) :=
  (tracePathL h).contDiff

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.tracePath_smooth
#print axioms MigrationGeometry.RestartDuhamel.tracePath_norm
