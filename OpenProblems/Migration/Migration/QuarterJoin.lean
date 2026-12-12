import Migration.QuarterRestartIdentity

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter

private def joinedPath {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (p : Path a) (q : Path b) : Path (a+b) :=
  ⟨fun t => p (projIcc 0 a ha t.val)+q (projIcc 0 b hb (t.val-a))-q ⟨0,le_rfl,hb⟩,
    ((p.continuous.comp (continuous_projIcc.comp continuous_subtype_val)).add
      (q.continuous.comp (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)))).sub continuous_const⟩

def join {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (x : Spectrum a) (y : Spectrum b) : Spectrum (a+b) := by
  refine ⟨fun n => joinedPath ha hb (x n) (y n),memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (((abs_summable x).add (abs_summable y)).add (abs_summable y))
  intro n
  apply (ContinuousMap.norm_le _ (by exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).mpr
  intro t
  exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((x n).norm_coe_le_norm _) ((y n).norm_coe_le_norm _))) ((y n).norm_coe_le_norm _))

theorem join_left {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (x : Spectrum a) (y : Spectrum b) :
    prefixSpectrum (le_add_of_nonneg_right hb) (join ha hb x y)=x := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  change x n (projIcc 0 a ha t.val)+y n (projIcc 0 b hb (t.val-a))-y n ⟨0,le_rfl,hb⟩=_
  rw [projIcc_of_mem ha t.property,projIcc_of_le_left hb (sub_nonpos.mpr t.property.2),add_sub_cancel_right]

theorem join_right {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (x : Spectrum a) (y : Spectrum b)
    (matchAt : slice x ⟨a,ha,le_rfl⟩=slice y ⟨0,le_rfl,hb⟩) :
    windowSpectrum ha (le_refl (a+b)) (join ha hb x y)=y := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  change x n (projIcc 0 a ha (a+t.val))+y n (projIcc 0 b hb (a+t.val-a))-y n ⟨0,le_rfl,hb⟩=_
  rw [projIcc_of_right_le ha (le_add_of_nonneg_right t.property.1),add_sub_cancel_left,projIcc_of_mem hb t.property]
  have e : x n ⟨a,ha,le_rfl⟩=y n ⟨0,le_rfl,hb⟩ := congrArg (fun d : Data => d n) matchAt
  rw [e]
  abel

theorem ext_two_windows {a b : ℝ} (ha : 0≤a) (hb : 0≤b) {u v : Spectrum (a+b)}
    (first : prefixSpectrum (le_add_of_nonneg_right hb) u=prefixSpectrum (le_add_of_nonneg_right hb) v)
    (last : windowSpectrum ha (le_refl (a+b)) u=windowSpectrum ha (le_refl (a+b)) v) : u=v := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  by_cases h : t.val≤a
  · exact congrArg (fun w : Spectrum a => w n ⟨t.val,t.property.1,h⟩) first
  · have ht : t.val-a∈Icc 0 b := ⟨by linarith,by linarith only [t.property.2]⟩
    have eq := congrArg (fun w : Spectrum b => w n ⟨t.val-a,ht⟩) last
    have c : windowTime ha (le_refl (a+b)) ⟨t.val-a,ht⟩=t := Subtype.ext (by change a+(t.val-a)=t.val; ring)
    change u n (windowTime ha _ _) = v n (windowTime ha _ _) at eq
    simpa only [c] using eq

/-- Two consecutive mild solutions with a shared endpoint give one solution
of the original non-autonomous-in-time integral formula on the full slab. -/
theorem join_fixed {a b : ℝ} (ha : 0<a) (hb : 0<b) (d : Data) (x : Spectrum a) (y : Spectrum b)
    (fx : picard ha d x=x) (fy : picard hb (slice x ⟨a,ha.le,le_rfl⟩) y=y) :
    picard (add_pos ha hb) d (join ha.le hb.le x y)=join ha.le hb.le x y := by
  let z := join ha.le hb.le x y
  let w := picard (add_pos ha hb) d z
  have same : slice x ⟨a,ha.le,le_rfl⟩=slice y ⟨0,le_rfl,hb.le⟩ := (initialTrace_of_fixed hb _ fy).symm
  have pre : prefixSpectrum (le_add_of_nonneg_right hb.le) w=x := by
    change prefixSpectrum _ (picard _ d (join _ _ x y))=_
    rw [prefix_picard ha,join_left,fx]
  apply ext_two_windows ha.le hb.le
  · exact pre.trans (join_left ha.le hb.le x y).symm
  · have endEq : slice w ⟨a,ha.le,le_add_of_nonneg_right hb.le⟩=slice x ⟨a,ha.le,le_rfl⟩ :=
      congrArg (fun q : Spectrum a => slice q ⟨a,ha.le,le_rfl⟩) pre
    change windowSpectrum _ _ (picard _ d z)=_
    rw [window_iterate ha.le hb (le_refl (a+b)) (add_pos ha hb) d z]
    change picard hb (slice w _) (windowSpectrum _ _ (join _ _ x y))=windowSpectrum _ _ (join _ _ x y)
    rw [endEq,join_right ha.le hb.le x y same,fy]

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.join_fixed
