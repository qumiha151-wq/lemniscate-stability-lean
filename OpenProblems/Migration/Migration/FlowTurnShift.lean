import Migration.FlowTurnBuild

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Profile
variable (p : Profile) (a : ℝ)

def mark := label p.code.h p.code.v (p.z 0)
def centerShift := p.X 0 - p.code.build.X p.mark

theorem parameter : p.code.coord (a+p.mark) = p.z a := by
  rw [show a+p.mark = label p.code.h p.code.v (p.z a) from (p.inverse a).symm,p.code.forward]

theorem moment : p.W a = p.code.build.W (a+p.mark) := by
  change p.W a = p.code.W (p.code.coord (a+p.mark))
  have e : p.code.H (p.z a) = p.h a := (p.affine a).symm
  rw [p.parameter,Code.W,e]
  apply Complex.ext
  · simp only [Code.T,Complex.smul_re,smul_eq_mul,z,h]
    have k := p.up a
    field_simp
  · simp only [Code.T,Complex.smul_im,smul_eq_mul,mul_one,h]

theorem tangent : p.G a = p.code.build.G (a+p.mark) := by
  rw [p.dual,p.code.build.dual,p.moment]

theorem represent : p.X a = p.code.build.X (a+p.mark) + p.centerShift := by
  let f := fun z => p.X z - p.code.build.X (z+p.mark)
  have d (z : ℝ) : HasDerivAt f 0 z := by
    have h := (p.dx z).sub
      ((p.code.build.dx _).scomp z ((hasDerivAt_id' z).add_const p.mark))
    rw [one_smul,← p.tangent,sub_self] at h
    exact h
  have e := is_const_of_deriv_eq_zero
    (show Differentiable ℝ f from fun z => (d z).differentiableAt)
    (fun z => (d z).deriv) a 0
  unfold f at e
  rw [zero_add] at e
  rw [add_comm,← sub_eq_iff_eq_add]
  exact e
end Profile

def Equivalent (p q : Profile) := p.v = q.v ∧ ∃ t : ℝ, ∃ y : ℂ,
  ∀ x, p.X x = q.X (x+t) + y

theorem equivalent_iff (p q : Profile) : Equivalent p q ↔ p.code = q.code := by
  constructor
  · rintro ⟨ev,s,k,e⟩
    have g (x : ℝ) : p.G x = q.G (x+s) := by
      have f := ((q.dx _).scomp x ((hasDerivAt_id' x).add_const s)).add_const k
      rw [one_smul] at f
      exact (p.dx x).unique (f.congr_of_eventuallyEq (Eventually.of_forall e))
    have w : p.W 0 = q.W s := by rw [p.flux,q.flux,g,zero_add]
    have b : p.offset 0 = q.offset 0 := by
      rw [Profile.offset,Profile.h,Profile.z,w,ev]
      change q.h s - q.v * Real.arctan (q.z s) = _
      rw [q.affine s,add_sub_cancel_right]
    unfold Profile.code
    congr
  · intro e
    have v : p.v = q.v := congrArg Code.v e
    refine ⟨v,p.mark-q.mark,p.centerShift-q.centerShift,fun x => ?_⟩
    rw [p.represent x,q.represent (x+(p.mark-q.mark)),e,
      show x+(p.mark-q.mark)+q.mark=x+p.mark by ring]
    abel

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.represent
#print axioms MigrationGeometry.Chart.Turn.equivalent_iff
