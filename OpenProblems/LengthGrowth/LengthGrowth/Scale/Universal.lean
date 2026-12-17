import LengthGrowth.Scale.Bounds

/-! Local energy and dissipation at every scale and global energy decay. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

/-- Numerical parameters chosen once, solely from the scalar cutoff. -/
structure Tuning where
  N : ℝ
  a : ℝ
  b : ℝ
  β : ℝ
  cut : CutBound N
  q : Choice a b quiet tiny
  hp : 0 < β
  small : 4*β < 1
  good : 2*overhead N * cost b β < 1 + 2*overhead N

theorem exists_tuning : Nonempty Tuning := by
  obtain ⟨N,f⟩ := cut_bound
  obtain ⟨a,b,q⟩ := choose_scales tiny_pos tiny_le
  obtain ⟨p,hp,hs,hg⟩ := power_exists (C:=2*overhead N) q.b0
  exact ⟨⟨N,a,b,p,f,q,hp,hs,hg⟩⟩

def universal : Tuning := Classical.choice exists_tuning

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem Tuning.window (y : Tuning) :
    Window quiet tiny (overhead y.N) (metricDensity (V:=V)) where
  small := quiet_small
  threshold := tiny_pos
  bands := tiny_le
  cost := y.cut.over
  cont := fun h => h.jointI
  lower := fun h => h.value_test y.cut
  off := by
    intro p _ _ x hx
    rw [← p.read_A] at hx
    exact Data.off_I _ _ ((half_lt_self quiet_pos).trans_le hx)
  rate := by
    intro m _ t h ht
    exact ⟨m.pay t,right h.jointPay t,h.budget ht,h.pay_test ht y.cut⟩

namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem all_scales (y : Tuning) {t R : ℝ} (ht : t ∈ Icc 0 S) (hr : 0 ≤ R) :
    R^y.β * account (m.Ecut y.a) (m.Dcut y.a) t R ≤ (4*m.L 0)^y.β * m.E 0 :=
  y.window.leakage h y.q y.hp y.small y.good ht hr

theorem power_decay (y : Tuning) :
    m.E S ≤ ((((4*m.L 0)^y.β*m.E 0/(√y.a)^y.β)^(6/y.β)*512)/
      ((6/y.β-2)*S)) ^ (6/y.β-2)⁻¹ :=
  y.window.decay h y.q y.hp y.small y.good

end Flow

end

end LengthGrowth.Scale
