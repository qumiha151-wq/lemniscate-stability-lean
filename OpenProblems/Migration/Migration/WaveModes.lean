import Migration.WaveFrame

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem fixed {u : ℝ → ℝ} (h : ∀ x, HasDerivAt u 0 x) (x : ℝ) : u x = u 0 :=
  is_const_of_deriv_eq_zero (show Differentiable ℝ u from fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) x 0

namespace Base
variable (p : Base)

theorem rotate {b h : ℝ → ℝ} (db : ∀ x, HasDerivAt b (p.rate x * h x) x)
    (dh : ∀ x, HasDerivAt h (-p.rate x * b x) x) :
    ∃ r s : ℝ, ∀ z, b z = r * p.cosine z + s * p.sine z := by
  let R := fun x => p.cosine x * b x - p.sine x * h x
  let S := fun x => p.sine x * b x + p.cosine x * h x
  have dr (x : ℝ) : HasDerivAt R 0 x := by
    convert ((p.dc x).mul (db x)).sub ((p.ds x).mul (dh x)) using 1 <;> try rfl
    ring
  have ds (x : ℝ) : HasDerivAt S 0 x := by
    convert ((p.ds x).mul (db x)).add ((p.dc x).mul (dh x)) using 1 <;> try rfl
    ring
  refine ⟨R 0,S 0,fun z => ?_⟩
  rw [← fixed dr z,← fixed ds z]
  unfold R S
  linear_combination -b z * p.unit z

theorem modes (r s : ℝ) (x : ℝ) :
    HasDerivAt (fun z => r * p.cosine z + s * p.sine z)
      (p.rate x * (s*p.cosine x - r*p.sine x)) x := by
  convert ((p.dc x).const_mul r).add ((p.ds x).const_mul s) using 1 <;> try rfl
  ring

theorem modes2 (r s : ℝ) (x : ℝ) :
    HasDerivAt (fun z => s * p.cosine z - r * p.sine z)
      (-p.rate x * (r*p.cosine x + s*p.sine x)) x := by
  convert ((p.dc x).const_mul s).sub ((p.ds x).const_mul r) using 1 <;> try rfl
  ring

end Base

namespace Response
variable {p : Base} (f : Response p)

theorem first_zero (per : Function.Periodic f.U (2*Real.pi)) (hv : ∀ x, f.V x = 0) :
    (∀ x, f.Q x = 0) ∧ ∀ x, f.P x = f.P 0 := by
  have q (x : ℝ) : HasDerivAt f.Q 0 x := by simpa [hv,scal] using f.dQ x
  have a (x : ℝ) : HasDerivAt (fun z => f.P z - f.Q 0 * z) 0 x := by
    have w := (f.dP x).sub ((hasDerivAt_id' x).const_mul (f.Q 0))
    rw [fixed q x,mul_one,sub_self] at w
    exact w
  have e := fixed a (2*Real.pi)
  have pp : f.P (2*Real.pi) = f.P 0 := by
    unfold P
    rw [show 2*Real.pi = 0 + 2*Real.pi by rw [zero_add],p.periodic 0,per 0]
  have q0 : f.Q 0 = 0 := by
    simp only [pp,mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp (show f.Q 0 * (2 * Real.pi) = 0 by linarith)).resolve_right
      (mul_pos (by norm_num) Real.pi_pos).ne'
  exact ⟨fun z => (fixed q z).trans q0,fun z => by simpa [q0] using fixed a z⟩

theorem fundamental (per : Function.Periodic f.U (2*Real.pi)) (hv : ∀ x, f.V x = 0) :
    ∃ r s : ℝ, ∀ z, f.B z = r * p.cosine z + s * p.sine z := by
  let h := fun z => f.L z / (2 * p.δ)
  have u := (f.first_zero per hv).1
  have a := p.pos.ne'
  apply p.rotate (h := h)
  · intro z
    convert f.dB z using 1
    unfold h Base.rate
    field_simp
  · intro z
    have c := f.conservation z
    rw [u,hv,show area (p.G z) 0 = 0 by simp [area],add_zero] at c
    have b := (p.positive z).ne'
    have d : HasDerivAt f.L (deriv f.L z) z := (f.dL z).differentiableAt.hasDerivAt
    convert d.div_const (2 * p.δ) using 1 <;> try rfl
    unfold Base.rate
    field_simp
    linarith only [c]

end Response

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Response.first_zero
#print axioms MigrationGeometry.Wave.Plane.Response.fundamental
