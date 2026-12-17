import CentroidEscape.Intrinsic.Existence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two positive observations in the moving frame. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

def Symmetric (v : Lines) :=
  first v.p = 0 ∧ first v.g = 0 ∧ first v.h = 0
instance (v : Lines) : Decidable (Symmetric v) := by unfold Symmetric; infer_instance

structure Samples (s : Family) : Prop where
  launch : Symmetric s.y ∧ Symmetric s.a ∧ Symmetric s.b ∧ Symmetric s.c
  start : 1351/1000 ≤ draw s.y.f 0
  scale : (99:ℝ)/100 ≤ constant s.y ∧ constant s.y ≤ 999/1000
  observe : ∀ t, wave 1 t = 3/16 →
    191/100 ≤ draw s.y.f t ∧
    1 ≤ draw s.y.g t ∧ draw s.y.g t ≤ 7/5 ∧
    301/1000 ≤ draw s.y.h t ∧ draw s.y.h t ≤ 309/1000

theorem Symmetric.launch {v : Lines} (h : Symmetric v) :
    draw v.p 0 = 0 ∧ draw v.g 0 = 0 ∧ draw v.h 0 = 0 := by
  simp [first_value,h.1,h.2.1,h.2.2]

theorem Bounded.constant_small {v : Lines} (h : Bounded v) : ‖constant v‖ ≤ 10 := by
  have a : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
  rw [constant,norm_eq_abs,abs_div,abs_of_pos a,div_le_iff₀ a]
  exact_mod_cast h.2.2.2.2.2

theorem Bounded.angle_small {v : Lines} (h : Bounded v) (t : ℝ) : ‖draw v.h t‖ ≤ 10 := by
  rw [norm_eq_abs]
  exact h.2.2.2.2.1.bound t

variable {s : Family} {p : Param}

theorem Sound.coeff_range (h : Sound s) (g : Samples s) (hp : ‖p‖ ≤ shot) :
    0 < coeff s p ∧ coeff s p < 1 := by
  have b := s.shift p constant h.left.size.constant_small
    h.mid.size.constant_small h.right.size.constant_small
  rw [←show coeff s p = s.predict p constant from rfl,norm_eq_abs] at b
  unfold shot at hp
  obtain ⟨l,u⟩ := abs_le.mp b
  constructor <;> linarith only [g.scale,l,u,hp]

namespace Paths
variable (z : Paths s)

theorem initial (g : Samples s) (p : Param) :
    z.u p 0 1 = 0 ∧ z.u p 0 3 = 0 ∧ z.angle p 0 = 0 := by
  obtain ⟨y,a,b,c⟩ := g.launch
  rw [z.start,z.angle_start]
  simp [predicted,angleGuess,Family.predict,columns,values,
    y.launch.1,y.launch.2.1,y.launch.2.2,a.launch.1,a.launch.2.1,a.launch.2.2,
    b.launch.1,b.launch.2.1,b.launch.2.2,c.launch.1,c.launch.2.1,c.launch.2.2]

theorem close_to_center (h : Sound s) (hp : ‖p‖ ≤ shot) {t : ℝ} (ht : t ∈ Icc 0 π) :
    |z.u p (clock t) 2 - draw s.y.f t| ≤ tube ∧
    |z.u p (clock t) 3 - draw s.y.g t| ≤ tube ∧
    |z.angle p (clock t) - draw s.y.h t| ≤ tube := by
  have c := z.orbits.offset_size h hp ht
  refine ⟨(coord_four _ 2).trans c,(coord_four _ 3).trans c,?_⟩
  have r : |z.angle p (clock t) - angleGuess s p t| ≤ shot/4 :=
    z.orbits.angle_bound h hp ht
  have a : ‖angleGuess s p t - draw s.y.h t‖ ≤ 3*10*‖p‖ := s.shift p (fun v => draw v.h t)
    (h.left.size.angle_small t) (h.mid.size.angle_small t) (h.right.size.angle_small t)
  rw [norm_eq_abs] at a
  apply (abs_sub_le _ (angleGuess s p t) _).trans
  unfold tube
  linarith only [r,a,hp,shot_pos]

theorem start_bound (h : Sound s) (g : Samples s) (hp : ‖p‖ ≤ shot) :
    27/20 ≤ z.u p 0 2 := by
  have a := (z.close_to_center h hp (left_mem_Icc.mpr pi_pos.le)).1
  rw [clock_zero] at a
  unfold tube shot at a
  linarith only [(abs_le.mp a).1,g.start]

end Paths

end

section

open Real

def horiz (a : FourVec) (t : ℝ) := a 2 * cos t - a 3 * sin t
def vert (a : FourVec) (t : ℝ) := a 2 * sin t + a 3 * cos t

theorem sample_lower {a : FourVec} {t : ℝ}
    (hf : 19/10 ≤ a 2) (hg : 0 ≤ a 3) (hu : a 3 ≤ 141/100)
    (h₀ : 0 ≤ t) (ht : t ≤ 31/100) :
    27/20 ≤ horiz a t := by
  have b : sin (t/2)^2 ≤ (31/200:ℝ)^2 := by
    apply sq_le_sq.mpr
    apply abs_sin_le_abs.trans
    rw [abs_of_nonneg (by linarith : 0 ≤ t/2),abs_of_pos (by norm_num : (0:ℝ) < 31/200)]
    linarith only [ht]
  have c : 95/100 ≤ cos t := by
    have e := cos_two_mul' (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at e
    linarith only [b,e,sin_sq_add_cos_sq (t/2)]
  have p := mul_le_mul hf c (by norm_num) (by linarith only [hf])
  have q := mul_le_mul_of_nonneg_left ((sin_le h₀).trans ht) hg
  unfold horiz
  linarith only [p,q,hu]

theorem Paths.at_second {s : Family} (z : Paths s)
    (h : Sound s) (g : Samples s) {p : Param} (hp : ‖p‖ ≤ shot) :
    27/20 ≤ horiz (z.u p (35*terminal/64)) (z.angle p (35*terminal/64)) := by
  obtain ⟨t,ht,hw⟩ := sample_exists
  obtain ⟨a,b,c,d,e⟩ := g.observe t hw
  obtain ⟨f,r,v⟩ := z.close_to_center h hp ht
  rw [abs_le] at f r v
  unfold tube shot at f r v
  rw [←sample_time hw]
  apply sample_lower <;> linarith only [a,b,c,d,e,f,r,v]

end

end CentroidEscape.Intrinsic
