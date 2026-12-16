import Migration.WaveLoad

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Inverse
namespace Response
variable {p : Base} (f : Response p)

def Z (x : ℝ) := f.L x / (2*p.δ)
def C (x : ℝ) := p.cosine x * f.B x - p.sine x * f.Z x
def S (x : ℝ) := p.sine x * f.B x + p.cosine x * f.Z x

theorem periods (per : Function.Periodic f.U T) :
    Function.Periodic f.P T ∧ Function.Periodic f.C T ∧ Function.Periodic f.S T := by
  have b : Function.Periodic f.B T := by
    intro z
    unfold B F
    rw [per z, Inverse.mp p z]
    unfold T
    rw [p.periodic z]
  have e := periodic_rate b f.dB
  have u : Function.Periodic f.Z T := by
    intro z
    have w : f.L (z+T) / p.M z = f.L z / p.M z := by
      simpa only [Inverse.mp p z] using e z
    unfold Z
    rw [(div_left_inj' (p.positive z).ne').mp w]
  refine ⟨?_,?_,?_⟩
  · intro z
    unfold P
    rw [per z]
    unfold T
    rw [p.periodic z]
  · intro z
    unfold C
    rw [cp p z,sp p z,b z,u z]
  · intro z
    unfold S
    rw [cp p z,sp p z,b z,u z]

theorem variation_of_constants (per : Function.Periodic f.U T) (sm : ContDiff ℝ ∞ f.V) :
    f.Q = q p f.V ∧ (∀ z, HasDerivAt f.C (j p f.V z) z) ∧
      (∀ z, HasDerivAt f.S (k p f.V z) z) := by
  have Q := center (smooth_tangent p sm).continuous f.dQ f.dP (f.periods per).1
  have hQ : f.Q = q p f.V := Q
  have db (z : ℝ) : HasDerivAt f.B (p.rate z * f.Z z) z := by
    have a := p.pos.ne'
    convert f.dB z using 1
    unfold Base.rate Z
    field_simp
  have dz (z : ℝ) : HasDerivAt f.Z (-p.rate z * f.B z + y p f.V z) z := by
    have a := p.pos.ne'
    have b := (p.positive z).ne'
    have d : HasDerivAt f.L (deriv f.L z) z := (f.dL z).differentiableAt.hasDerivAt
    convert d.div_const (2*p.δ) using 1 <;> try rfl
    unfold Base.rate Inverse.y normal
    rw [← hQ]
    field_simp
    linarith only [f.conservation z]
  refine ⟨hQ,?_,?_⟩
  · intro z
    convert ((p.dc z).mul (db z)).sub ((p.ds z).mul (dz z)) using 1 <;> try rfl
    unfold j
    ring
  · intro z
    convert ((p.ds z).mul (db z)).add ((p.dc z).mul (dz z)) using 1 <;> try rfl
    unfold k
    ring

theorem required (per : Function.Periodic f.U T) (sm : ContDiff ℝ ∞ f.V) :
    compatible p f.V := by
  obtain ⟨hp,hc,hs⟩ := f.periods per
  obtain ⟨_,dc,ds⟩ := f.variation_of_constants per sm
  exact ⟨test (smooth_tangent p sm).continuous f.dQ (periodic_rate hp f.dP),
    test (smooth_j p sm).continuous dc hc,test (smooth_k p sm).continuous ds hs⟩

end Response

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Response.required
