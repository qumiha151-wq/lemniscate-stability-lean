import Migration.DirectFields

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A scalar criterion on the three derivatives of the unmodified
reference. There is no auxiliary field to construct or approximate. -/
structure Pointwise (k : ℝ) (f : ℝ → ℝ) : Prop where
  first : ∀ x, |rootJet k f 1 x| ≤ 7/4
  second : ∀ x, |rootJet k f 2 x| ≤ 3/2
  third : ∀ x, |rootJet k f 3 x| ≤ 5/2
  cap : ∀ x, potential (1/500) (rootJet k f 1 x) (rootJet k f 2 x)
    (rootJet k f 3 x) ≤ 249/250

variable {k : ℝ} {f : ℝ → ℝ}

theorem Pointwise.uniform (p : Pointwise k f) (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) (hk : 0 < k) :
    Nonempty (Uniform k (fun x => iteratedDeriv 1 f x/k)) := by
  let u := ModelField.fromAngle sm per hk 1
  let t := ModelField.fromAngle sm per hk 2
  refine ⟨⟨u,t,ModelField.nullField k,u.offset (1/500),u.paired t,
    ?_,rfl,p.second,p.third,p.first,?_,?_,?_,?_⟩⟩
  · funext x
    change iteratedDeriv 1 f x/k^1 = _
    rw [pow_one]
  · intro x
    change |(0:ℝ)| ≤ 8
    norm_num
  · intro x
    change |5/4*(u.val x)^2+1/500| ≤ 7
    have b := pow_le_pow_left₀ (abs_nonneg _) (p.first x) 2
    rw [sq_abs] at b
    change (u.val x)^2 ≤ _ at b
    rw [abs_of_nonneg (by positivity)]
    linarith only [b]
  · intro x
    change |m01 (u.val x) (t.val x) (5/2*u.val x*t.val x)
        (u.val x*t.val x) (5/4*u.val x^2+1/500) 0| + 1/250 ≤
      m00 (u.val x) (t.val x) (t.val x*t.val x+u.val x*t.grad x) (5/4*u.val x^2+1/500)
    rw [← sq, (diagonal _ _ _ (t.grad x)).2.1,abs_zero,(diagonal (1/500) (u.val x) (t.val x) (t.grad x)).1]
    have c : potential (1/500) (u.val x) (t.val x) (t.grad x) ≤ 249/250 := p.cap x
    linarith only [c]
  · intro x
    change |m01 (u.val x) (t.val x) (5/2*u.val x*t.val x)
        (u.val x*t.val x) (5/4*u.val x^2+1/500) 0| + 1/250 ≤
      m11 (u.val x) 0 (5/4*u.val x^2+1/500) 0
    obtain ⟨_,d,e⟩ := diagonal (1/500) (u.val x) (t.val x) (t.grad x)
    rw [d,e]
    norm_num

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Pointwise.uniform
