import Migration.FlowEvolution

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- An algebraic identity independent of any label. Here s,c are sine and
    cosine, z,h are the first two derivatives of the height, g = z+z'',
    j,u,v are the first three entries in the spatial jet of j,
    d,k,r are D and its space and time derivatives. -/
structure Data where
  s : ℝ
  c : ℝ
  z : ℝ
  h : ℝ
  g : ℝ
  j : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  k : ℝ
  r : ℝ

namespace Data
variable (w : Data)

def B := w.d^2
def M := w.s^2 + w.z^2
def K := w.c*w.z - w.s*w.h
def L := 2*w.d*w.k
def slope := -w.B*w.g + w.u*w.K
def grad := w.s*w.c + w.z*w.h
def β := 3/2*w.c*w.j+1/2*w.s*w.u
def βx := (-3*w.s*w.j+4*w.c*w.u+w.s*w.v)/2
def mt := w.r*w.M+2*w.d*w.z*w.slope
def flux := (w.k*w.M+2*w.d*w.grad)*w.β+w.d*w.M*w.βx
def rate := w.β*w.L+w.B*w.s*(w.v-3*w.j)+
    (6*w.B*w.grad*w.L+4*w.B^2*w.z*w.g)/w.M

theorem defect (pos : 0 < w.M) (eq : w.L = w.c*w.j+w.s*w.u) :
    w.M*(2*w.d*w.r-w.rate) = 2*w.d*(w.mt-w.flux) := by
  rw [rate,mul_sub,mul_add (w.M) _ (_/w.M),mul_div_cancel₀ _ pos.ne']
  have h : w.k*w.M*w.β*(2*w.d) = w.M*w.L*w.β := by unfold L; ring
  unfold flux mt
  rw [eq] at h ⊢
  unfold β at h
  unfold slope K βx grad B β
  unfold M at h ⊢
  linear_combination h

theorem iff_rate (pos : 0 < w.M) (a : 0 < w.d) (eq : w.L = w.c*w.j+w.s*w.u) :
    w.mt = w.flux ↔ 2*w.d*w.r = w.rate := by
  have b := w.defect pos eq
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at b
    exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left pos.ne')
  · intro h
    rw [h,sub_self,mul_zero] at b
    exact sub_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_left (by positivity))
end Data

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Data.defect
#print axioms MigrationGeometry.Chart.Data.iff_rate
