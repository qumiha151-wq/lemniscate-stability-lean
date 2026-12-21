import Migration.Carrier.LimitMargin

/-! # The explicit constants of the height criterion and one common line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {D : ℕ → ℝ → ℂ} {η : ℕ → ℝ} {C : ℝ}

theorem height_separation (h : Start U D C η) (u : ‖v‖ = 1) (w : Continuous V)
    {H : ℝ} (p : 0 < H) (q : 0 < B) (s : top v U ≤ H/8) (t : H ≤ bottom v V)
    (l : length U < drift * H / (16*(1+B))) :
    ∀ᶠ n in atTop, ∀ Y, Continuous Y → Near Y V (H/8) →
      Window v (H/4) B (H/2) (Repeat.normalize n (D n)) Y ∧
      H/2 < gap v (Repeat.normalize n (D n)) Y ∧
      B < gap v (Repeat.normalize n (D n)) Y / length (Repeat.normalize n (D n)) := by
  have a : length U / drift < H / (8*(1+B)) := by
    rw [div_lt_iff₀ drift_pos]
    apply l.trans
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos drift_pos p,mul_pos (mul_pos drift_pos p) q]
  have e : 0 < H/8 := by positivity
  filter_upwards [h.embedded,h.near (half_pos e),h.length.eventually_lt_const a] with n d f k Y c j
  have m := d.length_pos
  have b : B*length (Repeat.normalize n (D n)) < H/8 := by
    rw [lt_div_iff₀ (by positivity)] at k
    linarith
  have z : Window v (H/4) B (H/2) (Repeat.normalize n (D n)) Y :=
    ⟨u,d,c,by linarith [f.top_le u d.reg.continuous h.ref.reg.continuous],
      by linarith [j.bottom_le u c w]⟩
  exact ⟨z,by linarith [z.strict,mul_pos q m],z.ratio (half_pos p).le⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.height_separation
