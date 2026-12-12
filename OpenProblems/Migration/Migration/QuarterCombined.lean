import Migration.QuarterJoin
import Migration.QuarterFourSteps
import Migration.RestartGlobalUnique

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Quarter

theorem slice_join_left {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : Spectrum a) (y : Spectrum b)
    (u : Icc (0:ℝ) (a+b)) (hu : u.val≤a) :
    slice (join ha.le hb.le x y) u=slice x ⟨u.val,u.property.1,hu⟩ :=
  congrArg (fun z : Spectrum a => slice z ⟨u.val,u.property.1,hu⟩) (join_left ha.le hb.le x y)

theorem slice_join_right {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : Spectrum a) (y : Spectrum b)
    (matchAt : slice x (endTime ha)=slice y (startTime hb))
    (t : Icc (0:ℝ) b) (u : Icc (0:ℝ) (a+b)) (eq : u.val=a+t.val) :
    slice (join ha.le hb.le x y) u=slice y t := by
  have e : u=windowTime ha.le (le_refl (a+b)) t := Subtype.ext eq
  rw [e]
  exact congrArg (fun z : Spectrum b => slice z t) (join_right ha.le hb.le x y matchAt)

/-- Concatenate an arbitrary finite run with the exact outgoing data carried forward. -/
theorem finite_run {h : ℝ} (hh : 0<h) (d : Data) (x : ℕ → Spectrum h)
    (first : picard hh d (x 0)=x 0) (j : ℕ)
    (next : ∀ i, i<j → picard hh (slice (x i) (endTime hh)) (x (i+1))=x (i+1)) :
    ∃ H : ℝ, ∃ hp : 0<H, ∃ z : Spectrum H, H=(j:ℝ)*h+h ∧ picard hp d z=z ∧
      (∀ i : ℕ, i≤j → ∀ (t : Icc (0:ℝ) h) (u : Icc (0:ℝ) H),
        u.val=(i:ℝ)*h+t.val → slice z u=slice (x i) t) ∧
      slice z (endTime hp)=slice (x j) (endTime hh) := by
  induction j with
  | zero =>
    refine ⟨h,hh,x 0,by simp,first,?_,rfl⟩
    intro i hi t u eq
    have : i=0 := by omega
    subst i
    rw [show u=t from Subtype.ext (by simpa using eq)]
  | succ j ih =>
    obtain ⟨H,hp,z,len,fz,seg,last⟩ := ih (fun i hi => next i (by omega))
    have endEq : H=((j+1:ℕ):ℝ)*h := by rw [len,Nat.cast_add,Nat.cast_one]; ring
    have fy : picard hh (slice z (endTime hp)) (x (j+1))=x (j+1) := by
      rw [last]
      exact next j (by omega)
    have e : slice z (endTime hp)=slice (x (j+1)) (startTime hh) :=
      (initialTrace_of_fixed hh _ fy).symm
    refine ⟨H+h,add_pos hp hh,join hp.le hh.le z (x (j+1)),congrArg (·+h) endEq,
      join_fixed hp hh d z _ fz fy,?_,slice_join_right hp hh z _ e _ _ rfl⟩
    intro i hi t u eq
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact slice_join_right hp hh z _ e t u (eq.trans (congrArg (·+t.val) endEq.symm))
    · have ij : (i:ℝ)≤j := by exact_mod_cast (show i≤j by omega)
      have hu : u.val≤H := by
        rw [eq,len]
        exact add_le_add (mul_le_mul_of_nonneg_right ij hh.le) t.property.2
      exact (slice_join_left hp hh z _ u hu).trans (seg i (by omega) t _ eq)

/-- The four local enclosures concern one unique solution on the full slab. -/
theorem combined {h K : ℝ} (hh : 0<h) (hk : 1≤K) (a : ℕ → Spectrum h) (d : Data)
    (validated : FourBounds hh hk a d) :
    ∃ z : Spectrum (4*h), picard (by positivity) d z=z ∧
      (∀ y, picard (show 0<4*h by positivity) d y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Icc (0:ℝ) h) (u : Icc (0:ℝ) (4*h)), u.val=(i:ℝ)*h+t.val →
        ‖encode hk (slice z u-slice (a i) t)‖≤budget (i+1) := by
  obtain ⟨x,first,next,bound,_⟩ := four_steps hh hk a d validated
  obtain ⟨H,hp,z,len,fz,seg,_⟩ := finite_run hh d x first 3 next
  have e : H=4*h := by rw [len]; norm_num; ring
  clear len
  subst H
  refine ⟨z,fz,fun y fy => global_fixed_unique hp d y z fy fz,?_⟩
  intro i hi t u eq
  rw [seg i (by omega) t u eq]
  exact (slice_error hk _ _ _).trans (bound i hi)

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.combined
