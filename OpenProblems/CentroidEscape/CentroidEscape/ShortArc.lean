import CentroidEscape.ShortChain
import CentroidEscape.ShortResidual
import CentroidEscape.MetricResidual

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem step_bounds : 0 < step ∧ step < 5/16 ∧ 24*step < 15/2 := by
  have h := H_range
  unfold step
  constructor
  · linarith
  constructor <;> linarith

def coord (t : ℝ) := t/H-1
theorem zero_coord : coord 0 = -1 := by simp [coord]
theorem last_coord : coord step = 1 := by
  have u : 0 < H := lt_trans (by norm_num) H_range.1
  rw [coord,step,mul_div_cancel_right₀ _ u.ne']
  norm_num

theorem coord_range {t : ℝ} (e : t ∈ Icc 0 step) : |coord t| ≤ 1 := by
  have h : 0 < H := lt_trans (by norm_num) H_range.1
  rw [coord,abs_le]
  have a := div_nonneg e.1 h.le
  have b : t/H ≤ 2 := (div_le_iff₀ h).mpr e.2
  constructor <;> linarith

namespace Segment
variable (p : Segment) {u v : Node} (a : p.Valid u v)

def curve (t : ℝ) := p.pos (coord t)
def velocity (t : ℝ) := p.rate (coord t)

theorem dif (t : ℝ) : HasDerivAt p.curve (p.velocity t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have z : HasDerivAt coord (1/H) t := ((hasDerivAt_id' t).div_const H).sub_const 1
  have c := ((Row.deriv (p i) _).comp t z).div_const (S:ℝ)
  have hn := num_pos.ne'
  have hd := den_pos.ne'
  have hs := s_pos.ne'
  convert c using 1 <;> try rfl
  rw [velocity,rate,H]
  field_simp

theorem margin (i : Fin 7) (ne : i ≠ 6) :
    (limit i : ℝ)/1000 ≤ tubeRadius i-1/1000 := by
  fin_cases i <;> norm_num [limit,tubeRadius] at *
  exact ne rfl

include a
theorem begin_at : p.curve 0 = nodeValue u := by rw [curve,zero_coord,p.left a]
theorem end_at : p.curve step = nodeValue v := by rw [curve,last_coord,p.right a]

theorem box (t : ℝ) (h : t ∈ Icc 0 step) (i : Fin 7) (ne : i ≠ 6) :
    |p.curve t i| ≤ tubeRadius i-1/1000 := by
  have k := (a i).2.2.1.resolve_left ne
  have r : 1000*(Row.bound (p i):ℝ) ≤ (limit i:ℝ)*(S.natAbs:ℝ) := by exact_mod_cast k
  rw [Row.abs_int,abs_of_pos s_pos] at r
  rw [curve,pos,abs_div,abs_of_pos s_pos]
  refine le_trans ((div_le_iff₀ s_pos).mpr ?_) (margin i ne)
  exact (Row.range (p i) (coord_range h)).trans (by linarith only [r])

theorem inner (t : ℝ) (h : t ∈ Icc 0 step) :
    p.curve t ∈ innerWeightedTube := by
  intro i ne
  linarith only [p.box a t h i ne]

theorem defect_step (t : ℝ) (h : t ∈ Icc 0 step) :
    ‖p.velocity t-weightedField (p.curve t)‖ ≤ (1:ℝ)/10^35 :=
  p.error_bound _ (coord_range h) a

end Segment

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Segment.dif
#print axioms CentroidEscape.Short.Segment.inner
#print axioms CentroidEscape.Short.Segment.defect_step
