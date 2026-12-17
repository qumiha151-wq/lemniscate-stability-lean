import LengthGrowth.Scale.Transport

/-! Evolution of the angular moment and removal of the force derivatives. -/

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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Arc.coupleS (p : Arc V) (x : ℝ) := biv (p.F₁ x) (p.T x) - p.spin x
def Motion.turn (m : Motion V) (t x : ℝ) :=
  biv (m.Tt t x) ((m.p t).T x) - (2:ℝ) • (m.p t).spin x

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

theorem ccouple : Continuous p.couple := c_biv h.cF h.cT
theorem cspin : Continuous p.spin := c_biv h.cK h.cF
theorem cspin₁ : Continuous p.spin₁ := c_biv h.cKs h.cF
theorem cspin₂ : Continuous p.spin₂ := h.cSpeed.smul h.cR
theorem ccoupleS : Continuous p.coupleS := (c_biv h.cF₁ h.cT).sub h.cspin

theorem couple_s (x : ℝ) : HasDerivAt p.couple (p.coupleS x) x := by
  apply (d_biv (h.Fs x) (h.Ts x)).congr_deriv
  rw [Arc.coupleS,Arc.spin,biv_swap (p.F x),sub_eq_add_neg]

theorem spin_s (x : ℝ) :
    HasDerivAt p.spin (p.spin₁ x + biv (p.K x) (p.F₁ x)) x :=
  d_biv (h.Ks x) (h.Fs x)

end Curve

namespace Flow
variable [CompleteSpace V] {m : Motion V} {S t : ℝ} (h : Flow m S) (ht : t ∈ Ioo 0 S)
include h ht

theorem turn_s (x : ℝ) : HasDerivAt (m.turn t)
    (m.Rt t x + (2:ℝ) • ((m.p t).spin₂ x - (m.p t).spin₁ x)) x := by
  have g := h.active ht
  apply ((d_biv (h.Tt_s ht x) (g.Ts x)).sub ((g.spin_s x).const_smul (2:ℝ))).congr_deriv
  rw [Motion.Rt,biv_swap (m.Tt t x),h.tangent ht,h.slack ht,Arc.spin₂,Arc.R]
  simp only [map_sub,map_add,map_smul,biv_self,smul_zero]
  module

theorem turn_eq (x : ℝ) :
    m.turn t x = (m.p t).v x • (m.p t).R x - (m.p t).coupleS x -
      (3:ℝ) • (m.p t).spin x := by
  rw [Motion.turn,h.tangent ht,Arc.coupleS,Arc.R]
  simp only [map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,biv_self,smul_zero]
  module

theorem turn_avg {w z r : ℝ → ℝ} (kw : Kernel w z) (kz : Kernel z r) (x : ℝ) :
    avg w (m.Rt t) x - (m.p t).v x • avg z (m.p t).R x =
      avg z ((m.p t).transportR ((m.p t).v x)) x - avg r (m.p t).couple x -
        (3:ℝ) • avg z (m.p t).spin x -
        (2:ℝ) • (avg w (m.p t).spin₂ x-avg w (m.p t).spin₁ x) := by
  let p := m.p t
  have g := h.active ht
  have v : Continuous (fun y => p.v y • p.R y) := (h.gauge ht).cv.smul g.cR
  have b : Continuous (m.turn t) := (c_biv (right h.ctT t) g.cT).sub
    ((continuous_const (y:=(2:ℝ))).smul g.cspin)
  have c : Continuous (fun y => (2:ℝ) • (p.spin₂ y-p.spin₁ y)) :=
    (continuous_const (y:=(2:ℝ))).smul (g.cspin₂.sub g.cspin₁)
  have e := kw.parts b (g:=fun y => m.Rt t y+(2:ℝ) • (p.spin₂ y-p.spin₁ y))
    ((right h.cRt t).add c) (h.turn_s ht) x
  rw [avg_add kw.c (right h.cRt t) c,avg_smul,avg_sub kw.c g.cspin₂ g.cspin₁,
    show m.turn t = fun y => p.v y • p.R y - p.coupleS y - (3:ℝ) • p.spin y
      from funext (h.turn_eq ht),
    avg_sub (f:=fun y => p.v y • p.R y-p.coupleS y) (g:=fun y => (3:ℝ) • p.spin y)
      kz.c (v.sub g.ccoupleS) ((continuous_const (y:=(3:ℝ))).smul g.cspin),
    avg_sub kz.c v g.ccoupleS,avg_smul,kz.parts g.ccouple g.ccoupleS g.couple_s] at e
  rw [(h.gauge ht).weightedR kz.c,eq_sub_of_add_eq e]
  abel

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

omit [CompleteSpace V] in
theorem couple_avg {w : ℝ → ℝ} (b : BoundedWeight w) (x : ℝ) :
    ‖avg w p.couple x‖ ≤ 1200*p.noise x := by
  rw [p.noise_eq,show (1200:ℝ) = 2*600 by norm_num]
  apply avg_l2 (h.cforce x) _ (by norm_num)
  intro u hu
  exact (mul_le_mul (b u hu) (biv_bound (le_refl ‖p.F (x-u)‖) (h.unit (x-u)).le)
    (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

omit [CompleteSpace V] in
theorem spin_avg {w : ℝ → ℝ} (b : Mild w) :
    ‖avg w p.spin x‖ ≤ 256*p.noise x := by
  apply (avg_cs (h.cweighted x) (h.cforce x) _ (c:=128) (by norm_num)).trans
  · rw [← p.noise_eq]
    have k := (p.weight_L x).trans (by linarith only [root_small a] :
      2*√(p.read x).A ≤ 2)
    linarith only [mul_le_mul_of_nonneg_right k (p.noise_nn x)]
  · intro u hu
    exact (mul_le_mul (b u hu) (biv_norm ..) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

theorem spin₁_avg {w : ℝ → ℝ} (b : Mild w) :
    ‖avg w p.spin₁ x‖ ≤ 38400*p.amp x*p.noise x := by
  apply (avg_cs (g:=fun u => √(ρ u)*‖p.Ks (x-u)‖) (c:=128)
    (cρ.sqrt.mul ((h.cKs.comp (continuous_const.sub continuous_id)).norm))
    (h.cforce x) _ (by norm_num)).trans
  · rw [← p.noise_eq]
    linarith only [mul_le_mul_of_nonneg_right (h.ks_weight a) (p.noise_nn x)]
  · intro u hu
    exact (mul_le_mul (b u hu) (biv_norm ..) (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

theorem spin₂_avg {w : ℝ → ℝ} (b : Mild w) :
    ‖avg w p.spin₂ x‖ ≤ 32768*p.amp x*p.noise x := by
  have m := p.amp_nn x
  apply (avg_cs (h.cweighted x) (h.cforce x) _ (c:=16384*p.amp x) (by positivity)).trans
  · rw [← p.noise_eq]
    have k := (p.weight_L x).trans (by linarith only [root_small a] :
      2*√(p.read x).A ≤ 2)
    linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg m (p.noise_nn x))]
  · intro u hu
    exact (mul_le_mul (b u hu)
      (scalar_bound (dot_bound (le_refl ‖p.K (x-u)‖) (le_refl ‖p.F (x-u)‖))
        (biv_bound (h.K_cap a hu) (h.unit (x-u)).le)) (norm_nonneg _)
        (by positivity)).trans (le_of_eq (by ring))

end Curve

namespace Flow
variable {m : Motion V} {S t x : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S) (a : ((m.p t).read x).A ≤ quiet)
include h ht a

theorem turn_bound {w z r : ℝ → ℝ} (kw : Kernel w z) (kz : Kernel z r)
    (iw : Mild w) (iz : Mild z) (ir : BoundedWeight r) :
    ‖avg w (m.Rt t) x - (m.p t).v x • avg z (m.p t).R x‖ ≤
      220000*(m.p t).amp x*(m.p t).noise x := by
  have g := h.active ht
  rw [h.turn_avg ht kw kz]
  apply (dif_bound (dif_bound (dif_bound ((h.gauge ht).R_cost a iz) (g.couple_avg ir x))
    (scalar_bound (le_refl |(3:ℝ)|) (g.spin_avg a iz)))
    (scalar_bound (le_refl |(2:ℝ)|) (dif_bound (g.spin₂_avg a iw) (g.spin₁_avg a iw)))).trans
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 3),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right ((m.p t).amp_one x) ((m.p t).noise_nn x),
    (m.p t).noise_nn x]

theorem Ut_cost : ‖(m.mat t x).U‖ ≤ 220000*(m.p t).amp x*(m.p t).noise x :=
  h.turn_bound ht a kρ kρ₁ mild0 mild1 mild2.cap
theorem Ct_cost : ‖(m.mat t x).C‖ ≤ 220000*(m.p t).amp x*(m.p t).noise x :=
  h.turn_bound ht a kρ₁ kρ₂ mild1 mild2 cap3

end Flow

end

end LengthGrowth.Scale
