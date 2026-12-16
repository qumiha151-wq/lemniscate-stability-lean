import CentroidEscape.ShortTables

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Segment
open Pack
variable (p : Segment) (x : ℝ) (i : Fin 7)

theorem map_raw : Represents x (raw lit (fun j => (Row.packed (p j)).1) i)
    (raw (fun z => (z:ℝ)) (fun j => Row.val (p j) x) i) := by
  have t (j : Fin 7) := (Row.represented (p j) x).1
  have l (c : ℤ) := Represents.number (x:=x) c
  fin_cases i
  · exact (l _).mul (t 2)
  · exact (l _).mul (t 3)
  · exact ((l _).mul (t 4)).mul (t 3)
  · exact ((l _).mul (t 4)).mul (t 2)
  · exact (l _).mul (t 5)
  · exact ((l _).mul (((t 0).mul (t 3)).sub ((t 1).mul (t 2)))).sub
      ((((l _).mul (t 4)).mul (t 4)).mul (t 4))
  · exact (l _).mul (t 0)

theorem raw_law :
    raw (fun z => (z:ℝ)) (fun j => Row.val (p j) x) i =
    16*(S:ℝ)^3 * weightedField (p.pos x) i := by
  have h := s_pos.ne'
  fin_cases i <;> simp [raw,weightedField,pos] <;> field_simp <;> ring

theorem packed_error :
    Represents x (p.defect i) ((scale:ℝ)*(p.rate x-weightedField (p.pos x)) i) := by
  have a := ((Represents.number (16*den*S^2)).mul (Row.represented (p i) x).2).sub
    ((Represents.number num).mul (p.map_raw x i))
  rw [p.raw_law] at a
  have hs := s_pos.ne'
  have hn := num_pos.ne'
  convert a using 1 <;> try rfl
  rw [Pi.sub_apply,rate,scale]
  push_cast
  field_simp

theorem small (hx : |x| ≤ 1) (v : p.checked i) :
    |(p.rate x-weightedField (p.pos x)) i| ≤ (1:ℝ)/10^35 := by
  obtain ⟨_,low,h⟩ := v
  have b := Digits.control (p.packed_error x i) low hx 156
  rw [abs_mul,abs_of_pos scale_pos] at b
  have k : (load 156 (p.defect i).value : ℝ) * 10^35 ≤ (scale.natAbs:ℝ) := by exact_mod_cast h
  rw [Row.abs_int,abs_of_pos scale_pos] at k
  apply le_of_mul_le_mul_left _ scale_pos
  exact b.trans (by rw [← mul_div_assoc,mul_one];exact (le_div_iff₀ (by positivity : (0:ℝ)<10^35)).mpr k)

theorem error_bound (hx : |x| ≤ 1) {u v : Node} (a : p.Valid u v) :
    ‖p.rate x-weightedField (p.pos x)‖ ≤ (1:ℝ)/10^35 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^35)).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  exact p.small x i hx (a i).2.2

end Segment

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Segment.packed_error
#print axioms CentroidEscape.Short.Segment.error_bound
