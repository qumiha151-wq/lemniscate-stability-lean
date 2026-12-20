import SolitonClassification.Gap.Height

/-! # Uniform bounds by powers of the local load size. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def Size (n : ℕ) (f : Support → ℝ → ℝ) :=
  ∃ C : ℝ, 0<C ∧ ∀ s t, |f s t| ≤ C*s.height t^n

namespace Size
variable {f g : Support → ℝ → ℝ} {m n : ℕ}

theorem start {C : ℝ} (h : ∀ s t, |f s t|≤C) : Size 0 f := by
  refine ⟨1+|C|,by positivity,fun s t => ?_⟩
  rw [pow_zero,mul_one]
  linarith [(h s t),le_abs_self C]

theorem const (c : ℝ) : Size 0 (fun _ _ => c) := start (C:=|c|) fun _ _ => le_rfl

theorem wave (f : Wave) : Size 0 (fun s => read s.A f) :=
  start (C:=‖f‖) fun s t => by simpa only [read,Real.norm_eq_abs] using at_bound f (s.A.θ t)

theorem x : Size 1 (fun s => s.A.x) :=
  ⟨1,one_pos,fun s t => by rw [pow_one,one_mul];exact s.x_le t⟩

theorem y : Size 1 (fun s => s.A.y) :=
  ⟨1,one_pos,fun s t => by rw [pow_one,one_mul];exact s.y_le t⟩

theorem add (h : Size n f) (i : Size n g) : Size n (fun s t => f s t+g s t) := by
  obtain ⟨C,p,a⟩ := h
  obtain ⟨B,q,b⟩ := i
  refine ⟨C+B,by positivity,fun s t => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (a s t) (b s t)

theorem neg (h : Size n f) : Size n (fun s t => -f s t) := by
  simpa only [Size,abs_neg] using h

theorem sub (h : Size n f) (i : Size n g) : Size n (fun s t => f s t-g s t) := by
  simpa only [sub_eq_add_neg] using h.add i.neg

theorem mul (h : Size m f) (i : Size n g) : Size (m+n) (fun s t => f s t*g s t) := by
  obtain ⟨C,p,a⟩ := h
  obtain ⟨B,q,b⟩ := i
  refine ⟨C*B,by positivity,fun s t => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (a s t) (b s t) (abs_nonneg _) ((abs_nonneg _).trans (a s t))

theorem scale (h : Size n f) (c : ℝ) : Size n (fun s t => c*f s t) := by
  simpa only [zero_add] using (const c).mul h

theorem div (h : Size n f) (c : ℝ) : Size n (fun s t => f s t/c) := by
  simpa only [div_eq_mul_inv,add_zero] using h.mul (const c⁻¹)

theorem sq (h : Size n f) : Size (n+n) (fun s t => f s t^2) := by
  simpa only [pow_two] using h.mul h

theorem raise (h : Size m f) (i : m≤n) : Size n f := by
  obtain ⟨C,p,a⟩ := h
  exact ⟨C,p,fun s t => (a s t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (s.one_height t) i) p.le)⟩

end Size

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.mul
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.wave
