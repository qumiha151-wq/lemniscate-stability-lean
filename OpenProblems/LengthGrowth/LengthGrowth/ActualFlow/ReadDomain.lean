import LengthGrowth.ActualFlow.ReadPath
import LengthGrowth.ActualFlow.ReadInitial
import LengthGrowth.ActualFlow.EndSecond

/-! A whole ball of loads, not just the zero iterate, is mapped to the
domain of the length equation. Its radius in the scaled load norm is
independent of R. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

variable {D J δ : ℝ}

def readRadius (D ω η K M N J ρ : ℝ) :=
  min ρ (endRadius D ω η / readCost K M N (3+J))

theorem readRadius_pos {ω : ℝ} (hD : 0 < D) (hw : 0 < ω) (hη : 0 < η)
    (hK : 0 < K) (hM : 0 ≤ M) (hN : 0 ≤ N) (hρ : 0 < ρ) (J : ℝ) :
    0 < readRadius D ω η K M N J ρ := by
  have h := endRadius_pos hD hw hη
  unfold readRadius readCost readFactor
  positivity

structure ReadDomain (a : Profile) (R D η K M N J ρ : ℝ) (k : ℝ → ℝ) : Prop where
  ready : EndReady a R D
  weight : 0 < η
  upper : η ≤ 1/8
  cost : 0 < K
  mass : 0 ≤ M
  circle : 0 ≤ N
  radius : 0 < ρ
  start : |position R k| ≤ readRadius D a.w η K M N J ρ / 2

def readBall (a : Profile) (R D η K M N J ρ : ℝ) (g : Forcing) :=
  Real.sqrt R * ‖g‖ ≤ readRadius D a.w η K M N J ρ / 2

namespace ReadDomain

variable (d : ReadDomain a R D η K M N J ρ k)
include d

theorem long : 1 ≤ R := by linarith [d.ready.start]

theorem pos : 0 < readRadius D a.w η K M N J ρ :=
  readRadius_pos d.ready.control.pos d.ready.speed d.weight d.cost d.mass d.circle d.radius J

theorem bounds (m : Modes R M N a.w η w v) : ReadBounds R M N a.w η w v :=
  ⟨m,d.long,d.ready.speed.le,d.upper,d.mass,d.circle⟩

theorem small {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    smallForce R (R*ρ) g :=
  (uniform_force d.long ρ g).mpr (hg.trans (div_le_div_of_nonneg_right (min_le_left _ _)
    (by norm_num)))

theorem cost_le (hC : |C| ≤ 3+J) : readCost K M N C ≤ readCost K M N (3+J) := by
  have hk := d.cost
  have hn := d.circle
  have he := hC.trans (le_abs_self (3+J))
  unfold readCost readFactor
  gcongr

theorem enters (hC : |C| ≤ 3+J) {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    Real.sqrt R * readAmount R K M N C k g ≤ endRadius D a.w η := by
  have hr : 0 < Real.sqrt R := Real.sqrt_pos.mpr (zero_lt_one.trans_le d.long)
  have hK := d.cost
  have hM := d.mass
  have hN := d.circle
  have hc : 0 < readCost K M N (3+J) := by unfold readCost readFactor; positivity
  rw [readAmount,mul_left_comm, mul_add,mul_div_cancel₀ _ hr.ne']
  refine (mul_le_mul_of_nonneg_right (d.cost_le hC) (by positivity :
    0 ≤ Real.sqrt R * ‖g‖ + |position R k|)).trans ?_
  apply (le_div_iff₀' hc).mp
  refine le_trans ?_ (min_le_right ρ _)
  exact (add_le_add hg d.start).trans_eq (by unfold readRadius; ring)

theorem endPath (P : Response a R η C K (R*ρ) k w v)
    (m : Modes R M N a.w η w v) (hC : |C| ≤ 3+J) {g : Forcing}
    (hg : readBall a R D η K M N J ρ g) :
    EndPath a R η (readAmount R K M N C k g) (P.path g 0) (P.path g 1) :=
  P.end_path (d.bounds m) d.weight g (d.small hg)
    (d.ready.unit ((d.bounds m).nonneg d.cost _ _ _) (d.enters hC hg))

end ReadDomain

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadDomain.enters
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadDomain.endPath
