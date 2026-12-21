import Migration.Carrier.GapSimilarity

/-! # One rigid placement works for every observation behind the same line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}

def place (r : ℝ) (p : 0 < a) (u : ‖v‖ = 1) : Similarity where
  scale := a
  pos := p
  rot := -Complex.I * conj v
  unit := by rw [norm_mul,Complex.norm_conj,u,norm_neg,Complex.norm_I,mul_one]
  origin := ((a*r:ℝ):ℂ) * Complex.I

theorem downward (z : ℂ) : height (-Complex.I) z = -z.im := by
  simp [height,Complex.mul_re]

theorem place_dir (r : ℝ) (p : 0 < a) (u : ‖v‖ = 1) :
    (place r p u).rot*v = -Complex.I := by
  simp only [place,mul_assoc,Complex.conj_mul',u,Complex.ofReal_one,one_pow,mul_one]

theorem place_line (r : ℝ) (p : 0 < a) (u : ‖v‖ = 1) :
    (place r p u).line v r = 0 := by
  rw [Similarity.line,place_dir,downward]
  simp [place,Complex.mul_im]

theorem Window.horizontal {c : ℝ} (w : Window v r B a X Y) (p : 0 < c) :
    Window (-Complex.I) 0 B (c*a) ((place r p w.unit).curve X) ((place r p w.unit).curve Y) := by
  have k := (place r p w.unit).window w
  rw [place_dir,place_line] at k
  exact k

theorem above_below (w : Window (-Complex.I) 0 B a X Y) (k : Function.Periodic Y (2*π))
    (p : 0 ≤ B) (q : 0 ≤ a) (x : ℝ) :
    0 < (X x).im ∧ (Y x).im < -(B * length X + a) ∧ (Y x).im < 0 := by
  have j := w.all k x
  rw [downward,downward] at j
  have l := mul_nonneg p w.init.length_pos.le
  exact ⟨by linarith [j.1],by linarith [j.2],by linarith [j.2]⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Window.horizontal
#print axioms MigrationGeometry.Carrier.Gap.above_below
