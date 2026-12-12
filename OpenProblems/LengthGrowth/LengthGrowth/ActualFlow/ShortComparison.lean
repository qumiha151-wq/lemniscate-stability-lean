import LengthGrowth.ActualFlow.ShortNonlinear
import LengthGrowth.ActualFlow.ShortPassage
import LengthGrowth.ActualFlow.ShortExistence
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

open Budget

/-- The continuous input may be piecewise smooth. Only values and
first derivatives on open pieces enter the local tests. -/
structure Trial where
  Y : ℝ → State
  W : ℝ → Frame
  base : Continuous Y
  frame : Continuous W
  fixed : ∀ v s, Y s 4 + W s v 4 = Y 0 4 + W 0 v 4
  local_test : ∀ i, i < 64 → ∀ s ∈ Ioo (t i) (t (i+1)),
    |Y s 0| ≤ 12/5 ∧ ‖W s‖ ≤ Z i ∧
    ∃ dY dW, HasDerivAt Y dY s ∧ HasDerivAt W dW s ∧ Residual (Y s) dY (W s) dW (eps i)

namespace Trial
variable (p : Trial)

def init (v : V2) := p.Y 0 + p.W 0 v
def path (v : V2) := (exists_global_path (p.init v)).choose
def deviation (v : V2) (s : ℝ) := p.path v s - p.Y s
def err (v : V2) (s : ℝ) := head4 (p.deviation v s - p.W s v)

theorem initial (v : V2) : p.path v 0 = p.init v :=
  (exists_global_path (p.init v)).choose_spec.1

theorem derivative (v : V2) (s : ℝ) :
    HasDerivAt (p.path v) (motion (p.path v s)) s :=
  ((exists_global_path (p.init v)).choose_spec.2 s).1

theorem frequency (v : V2) (s : ℝ) : p.path v s 4 = p.Y s 4 + p.W s v 4 :=
  (((exists_global_path (p.init v)).choose_spec.2 s).2).trans (p.fixed v s).symm

theorem freq_dev (v : V2) (s : ℝ) : p.deviation v s 4 = p.W s v 4 := by
  simp only [deviation, Pi.sub_apply, p.frequency, add_sub_cancel_left]

theorem initial_err (v : V2) : p.err v 0 = 0 := by
  simp [err,deviation,initial,init]

theorem err_cont (v : V2) : Continuous (p.err v) := by
  have cp : Continuous (p.path v) := continuous_iff_continuousAt.mpr fun s =>
    (p.derivative v s).continuousAt
  exact head4.continuous.comp ((cp.sub p.base).sub (p.frame.clm_apply continuous_const))

theorem err_deriv (v : V2) {s : ℝ} {dY : State} {dW : Frame}
    (hy : HasDerivAt p.Y dY s) (hw : HasDerivAt p.W dW s) :
    ∃ u, HasDerivAt (p.err v) u s ∧
      u - lin (p.Y s) (p.err v s) =
        defects (p.Y s) dY (p.W s) dW v + remainder (p.Y s) (p.deviation v s) := by
  have dw : HasDerivAt (fun x => p.W x v) (dW v) s := by
    simpa using hw.clm_apply (hasDerivAt_const s v)
  exact ⟨_,head4.hasFDerivAt.comp_hasDerivAt s (((p.derivative v s).sub hy).sub dw),
    error_identity _ _ _ _ _ _ (p.frequency v s)⟩

theorem deviation_bound (c : Control) {s : ℝ} {i : ℕ} (hi : i < 64)
    (hw : ‖p.W s‖ ≤ Z i) {v : V2} (hv : ‖v‖ ≤ shot)
    (he : c.rho (p.err v s) ≤ D i) : ‖p.deviation v s‖ ≤ radius i :=
  (increment hw (p.freq_dev v s) c).trans
    (add_le_add (mul_le_mul_of_nonneg_left hv (bounds i hi).2.2.2.1) he)

variable {α : ℝ} (H : RealPlanes.Root seedW α) (pre : Prefix H p.Y)
include pre in
theorem individual {v : V2} (hv : ‖v‖ ≤ shot) : Within H (p.err v) 1 := by
  refine passage H pre one_pos _ (p.err_cont v) (p.initial_err v) ?_
  intro i hi s hs he
  rw [mul_one] at he
  rw [mul_one]
  obtain ⟨hk,hW,dY,dW,hy,hw,hr⟩ := p.local_test i hi s hs
  obtain ⟨u,du,eq⟩ := p.err_deriv v hy hw
  refine ⟨u,du,?_⟩
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add (hr.size hv)
    (remainder_bound hk (radius_le hi) (p.deviation_bound _ hi hW hv he)))

theorem pair_bound (c : Control) {s : ℝ} {i : ℕ} (hW : ‖p.W s‖ ≤ Z i) (v u : V2)
    (he : c.rho (p.err v s - p.err u s) ≤ D i * (‖v-u‖/shot)) :
    ‖p.deviation v s - p.deviation u s‖ ≤ radius i * (‖v-u‖/shot) := by
  have hf : (p.deviation v s - p.deviation u s) 4 = p.W s (v-u) 4 := by
    rw [Pi.sub_apply,p.freq_dev,p.freq_dev,map_sub,Pi.sub_apply]
  apply (increment hW hf c).trans
  have eq : head4 (p.deviation v s - p.deviation u s - p.W s (v-u)) =
      p.err v s - p.err u s := by
    simp only [err,map_sub]
    abel
  rw [eq,radius,add_mul,mul_assoc, mul_div_cancel₀ _ shot_pos.ne']
  exact add_le_add le_rfl he

include pre in
theorem difference {v u : V2} (hv : ‖v‖ ≤ shot) (hu : ‖u‖ ≤ shot) (ne : v ≠ u) :
    Within H (fun s => p.err v s - p.err u s) (‖v-u‖/shot) := by
  have hτ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) shot_pos
  refine passage H pre hτ _ ((p.err_cont v).sub (p.err_cont u))
    (by simp only [initial_err,sub_zero]) ?_
  intro i hi s hs he
  obtain ⟨hk,hW,dY,dW,hy,hw,hr⟩ := p.local_test i hi s hs
  have one {z : V2} (hz : ‖z‖ ≤ shot) : ‖p.deviation z s‖ ≤ radius i := by
    apply p.deviation_bound (control H i) hi hW hz
    simpa only [mul_one] using (p.individual H pre hz i hi s (Ioo_subset_Icc_self hs)).le
  obtain ⟨a,da,ea⟩ := p.err_deriv v hy hw
  obtain ⟨b,db,eb⟩ := p.err_deriv u hy hw
  refine ⟨_,da.sub db,?_⟩
  rw [lin_sub,sub_sub_sub_comm,ea,eb,add_sub_add_comm]
  apply (norm_add_le ..).trans
  rw [forcing,add_mul]
  apply add_le_add (hr.lip v u)
  apply (remainder_lip hk (radius_le hi) (one hv) (one hu)).trans
  rw [sq,←mul_assoc, mul_assoc (8 * radius i)]
  exact mul_le_mul_of_nonneg_left (p.pair_bound _ hW v u he)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (one hv)))

end Trial

end LengthGrowth.RotatingFront.Short
