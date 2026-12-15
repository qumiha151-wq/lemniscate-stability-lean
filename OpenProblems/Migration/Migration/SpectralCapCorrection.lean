import Migration.SpectralCapInterval

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def trig (n : ℕ) (x : ℝ) := Real.sin (x+(n:ℝ)*(Real.pi/2))

theorem trig_deriv (n : ℕ) (x : ℝ) : HasDerivAt (trig n) (trig (n+1) x) x := by
  unfold trig
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,Real.sin_add_pi_div_two]
  simpa using ((hasDerivAt_id' x).add_const ((n:ℝ)*(Real.pi/2))).sin

namespace Arc
variable (p : Arc)

def angle (a s x : ℝ) := p.pure s x - a*s*Real.sin x - Real.pi/2
def changeJet (n : ℕ) (a s x : ℝ) := p.row n s x / unit - a*s*trig n x

theorem change_deriv (n : ℕ) (a s x : ℝ) :
    HasDerivAt (p.changeJet n a s) (p.changeJet (n+1) a s x) x :=
  ((p.drow n s x).div_const _).sub ((trig_deriv n x).const_mul _)

theorem actual {n : ℕ} (hn : 0 < n) (a s : ℝ) :
    iteratedDeriv n (p.angle a s) = p.changeJet n a s := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [iteratedDeriv_succ]
    by_cases h : n=0
    · rw [h,iteratedDeriv_zero]
      have y : p.angle a s = fun x => p.changeJet 0 a s x - Real.pi/2 := by
        funext x; simp [angle,pure,changeJet,trig]
      rw [y]
      exact funext fun x => ((p.change_deriv 0 a s x).sub_const _).deriv
    · rw [ih (by omega)]
      exact funext fun x => (p.change_deriv _ a s x).deriv

theorem corrected {a s : ℝ} {n : ℕ} (hn : 0 < n) (hs : s ∈ Icc 0 1) (x : ℝ) :
    |iteratedDeriv n (p.angle a s) x - p.row n s x/unit| ≤ |a| := by
  rw [p.actual hn,changeJet,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) hs.1) (Real.abs_sin_le_one (x+(n:ℝ)*(Real.pi/2)))).trans
    (mul_le_of_le_one_right (abs_nonneg _) hs.2)

theorem uniform {a s d : ℝ} {b c : Factor} {n : ℕ} (hn : 0 < n)
    (o : p.odd) (h : p.accepts b c n = true) (hs : s ∈ Icc 0 1)
    (e : (p.budget b c n:ℝ)/unit + |a| ≤ d) (x : ℝ) :
    |iteratedDeriv n (p.angle a s) x| ≤ d := by
  have b₀ := p.corrected (a:=a) hn hs x
  have r : |p.row n s x/unit| ≤ (p.budget b c n:ℝ)/unit := by
    rw [abs_div,abs_of_pos unit_pos]
    exact div_le_div_of_nonneg_right (p.estimate o h hs x) unit_pos.le
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp b₀).1,(abs_le.mp r).1,e],
    by linarith only [(abs_le.mp b₀).2,(abs_le.mp r).2,e]⟩)

end Arc

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.actual
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.corrected
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.uniform
