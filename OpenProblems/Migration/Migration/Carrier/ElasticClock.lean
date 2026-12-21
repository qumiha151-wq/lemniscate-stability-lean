import Migration.Carrier.RestartLaw

/-! # Rescaling time by the fourth power transports the actual normal velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
variable {F : ℝ → ℝ → ℂ} {P Q : (ℝ → ℂ) → ℝ → ℝ}
namespace Similarity
variable (S : Similarity)

def transport (F : ℝ → ℝ → ℂ) (t : ℝ) := S.curve (F (t / S.scale^4))

def Covariant (P Q : (ℝ → ℂ) → ℝ → ℝ) :=
  ∀ X x, Q (S.curve X) x = (S.scale⁻¹)^3 * P X x

theorem free : S.Covariant freeSpeed freeSpeed := by
  intro X x
  rw [freeSpeed,freeSpeed,force,mul_neg]

theorem velocity_scale (w : ℝ) (z : ℂ) :
    S.lin ((1/S.scale^4 : ℝ) • w • z) = ((S.scale⁻¹)^3 * w) • (S.rot*z) := by
  rw [smul_smul,Complex.real_smul,lin,mul_left_comm S.rot,← mul_assoc,
    ← Complex.ofReal_mul,Complex.real_smul]
  have k : S.scale * (1/S.scale^4*w) = (S.scale⁻¹)^3*w := by
    have p := S.pos
    field_simp
  rw [k]

theorem clock (h : NormalLaw P R F) (c : S.Covariant P Q) :
    NormalLaw Q (S.scale^4*R) (S.transport F) := by
  intro t i x
  have p := pow_pos S.pos 4
  have z : t/S.scale^4 ∈ Ioo 0 R :=
    ⟨div_pos i.1 p,(div_lt_iff₀' p).mpr i.2⟩
  have j := (h _ z x).scomp t ((hasDerivAt_id' t).div_const (S.scale^4))
  have k := ((j.const_mul S.rot).const_mul (S.scale:ℂ)).const_add S.origin
  apply k.congr_deriv
  change S.lin _ = Q (S.curve _) _ • Flow.normal (S.curve _) _
  rw [velocity_scale,c,normal]

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.free
#print axioms MigrationGeometry.Carrier.Gap.Similarity.clock
