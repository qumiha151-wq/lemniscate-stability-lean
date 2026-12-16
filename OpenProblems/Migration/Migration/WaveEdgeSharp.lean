import Migration.WaveEdgeBound

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

def position (p : Base) (v : ℝ → ℂ) := |height p v| / (2*p.δ)
def derivative (p : Base) (v : ℝ → ℂ) := |tilt p v| / (2*p.δ^2)

theorem lower (a : Axes p) (f : Response p) (per : Function.Periodic f.U T)
    (sm : ContDiff ℝ ∞ f.V) :
    position p f.V ≤ max ‖f.U 0‖ ‖f.U Real.pi‖ ∧
    derivative p f.V ≤ max ‖deriv f.U 0‖ ‖deriv f.U Real.pi‖ := by
  have e := forced a f per sm
  have d := p.pos
  constructor
  · rw [position,e.1,abs_mul,abs_neg,abs_of_pos d,div_le_iff₀ (by positivity : 0 < 2*p.δ)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) d.le)
    have l := (Complex.abs_im_le_norm (f.U 0)).trans (le_max_left _ ‖f.U Real.pi‖)
    have r := (Complex.abs_im_le_norm (f.U Real.pi)).trans (le_max_right ‖f.U 0‖ _)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add l r) d.le]
  · rw [derivative,e.2,abs_mul,abs_of_pos (pow_pos d 2),
      div_le_iff₀ (by positivity : 0 < 2*p.δ^2)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    have l := (Complex.abs_re_le_norm (deriv f.U 0)).trans (le_max_left _ ‖deriv f.U Real.pi‖)
    have r := (Complex.abs_re_le_norm (deriv f.U Real.pi)).trans
      (le_max_right ‖deriv f.U 0‖ _)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add l r) (sq_nonneg p.δ)]

theorem upper (l : Load p v K) :
    ∃ f : Response p, Function.Periodic f.U T ∧ f.V = v ∧ ∀ x,
      ‖f.U x‖ ≤ position p v + (C + Real.pi/2)*K ∧
      ‖deriv f.U x‖ ≤ derivative p v + C*K := by
  refine ⟨l.canonical,l.perU,rfl,fun x => ⟨l.upper_U x,?_⟩⟩
  rw [reflection]
  exact l.upper_W x

theorem sharp (l : Load p v K) :
    ∃ f : Response p, Function.Periodic f.U T ∧ f.V = v ∧ ∀ x,
      ‖f.U x‖ ≤ position p v + (C + Real.pi/2)*K ∧
      ‖deriv f.U x‖ ≤ derivative p v + C*K ∧
      ∀ h : Response p, Function.Periodic h.U T → h.V = v →
        position p v ≤ max ‖h.U 0‖ ‖h.U Real.pi‖ ∧
        derivative p v ≤ max ‖deriv h.U 0‖ ‖deriv h.U Real.pi‖ := by
  obtain ⟨f,t,m,b⟩ := upper l
  refine ⟨f,t,m,fun x => ⟨(b x).1,(b x).2,fun h r e => ?_⟩⟩
  rw [← e]
  exact lower l.toAxes h r (e.symm ▸ l.sm)

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.lower
#print axioms MigrationGeometry.Wave.Plane.Tip.upper
#print axioms MigrationGeometry.Wave.Plane.Tip.sharp
