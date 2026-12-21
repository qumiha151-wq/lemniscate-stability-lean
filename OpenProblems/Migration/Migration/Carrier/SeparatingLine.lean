import Migration.Carrier.PreparedStart

/-! # The intrinsic initial hypothesis and a line with a uniform margin -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}

theorem embedded_iff (p : Function.Periodic X (2*π)) (d : ContDiff ℝ 1 X) :
    Embedded X ↔ (∀ x, deriv X x ≠ 0) ∧ InjOn X (Ico 0 (2*π)) := by
  refine ⟨fun h => ⟨h.regular,by simpa only [zero_add] using h.simple 0⟩,?_⟩
  rintro ⟨s,u⟩
  have f : Chord.Family (fun _ : Unit => X) (fun _ : Unit => deriv X) π :=
    Chord.closed_family (d.continuous.comp continuous_snd)
      ((d.continuous_deriv le_rfl).comp continuous_snd)
      (fun _ x => (d.differentiable (by decide) x).hasDerivAt) (fun _ => s)
      (fun _ => p) (fun _ => u)
  obtain ⟨m,v,w⟩ := f.lower
  refine ⟨p,d,m,v,?_⟩
  simpa only [Chord.Separation,one_mul] using w ()

structure Window (v : ℂ) (r B a : ℝ) (X Y : ℝ → ℂ) : Prop where
  unit : ‖v‖ = 1
  init : Embedded X
  last : Continuous Y
  low : top v X < r
  high : r + B*length X + a < bottom v Y

theorem Window.strict (h : Window v r B a X Y) :
    B * length X + a < gap v X Y := by
  unfold gap
  linarith [h.low,h.high]

theorem Window.ratio (h : Window v r B a X Y) (p : 0 ≤ a) : B < gap v X Y / length X :=
  (lt_div_iff₀ h.init.length_pos).mpr (by linarith [h.strict])

theorem Window.change_last (h : Window v r B a X Y) (j : Continuous V) (e : Near V Y b) :
    Window v r B (a-b) X V :=
  ⟨h.unit,h.init,j,h.low,by linarith [h.high,e.bottom_le h.unit j h.last]⟩

theorem Window.all (h : Window v r B a X Y) (t : Function.Periodic Y (2*π)) (s : ℝ) :
    height v (X s) < r ∧ r + B*length X + a < height v (Y s) := by
  obtain ⟨x,hx,k⟩ := h.init.per.exists_mem_Ico period_pos s 0
  obtain ⟨y,hy,l⟩ := t.exists_mem_Ico period_pos s 0
  rw [zero_add] at hx hy
  rw [k,l]
  exact ⟨((has_top v h.init.reg.continuous).2 x (Ico_subset_Icc_self hx)).trans_lt h.low,
    h.high.trans_le ((has_bottom v h.last).2 y (Ico_subset_Icc_self hy))⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.embedded_iff
#print axioms MigrationGeometry.Carrier.Gap.Window.ratio
#print axioms MigrationGeometry.Carrier.Gap.Window.all
