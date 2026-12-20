import LengthGrowth.Inflections.SixRoots

/-! # Simplicity survives every reflection including the joints -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join

def SixSimple (f : ℝ → ℝ) : Prop :=
  (∀ a, (zeros f a 4).ncard = 6) ∧ ∀ x, f x = 0 → deriv f x ≠ 0

theorem Single.simple {f g : ℝ → ℝ} (h : Single f g 1) (v : g 1 = 0)
    (d : ∀ x, HasDerivAt f (g x) x) :
    SixSimple (arcReflect f) := by
  refine ⟨h.reflected_count,?_⟩
  intro z hz
  have dw := arcMirror_deriv (n:=0) (g:=g)
    (fun x _ => (d x).hasDerivWithinAt) (fun _ => h.start) (by simp) (by simp) (fun _ => v) z
  obtain ⟨x,s,e,r⟩ := loop_cell z
  obtain ⟨y,_,p,k⟩ := h.other
  have u : s ≠ 0 := by rcases r.sign with rfl|rfl <;> norm_num
  have w : e ≠ 0 := by rcases r.direction with rfl|rfl <;> norm_num
  rw [arcReflect,r.mirror,pow_zero,one_mul,mul_eq_zero,or_iff_right u] at hz
  have q : g x ≠ 0 := by
    rcases (k x r.mem).mp hz with a|a
    · exact a.symm ▸ h.negative.ne
    exact a.symm ▸ p.ne'
  rw [arcReflect,dw.deriv,r.mirror]
  exact mul_ne_zero u (mul_ne_zero (pow_ne_zero _ w) q)

theorem loop_six {R ω₀ t : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q : ℝ → ℝ → ℝ}
    (h : UnitFlow R ω₀ l W Q) (p : 0 ≤ t) (s : Single (W t 0) (W t 1) 1) :
    SixSimple (loopK W t) := s.simple (h.mode_ends p).2 (h.mode_slope p)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Single.simple
#print axioms LengthGrowth.Inflections.loop_six
