import Migration.Stress.Bending

/-! A compact length test and detection of a point on the moving curve. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Window
variable (w : Window) (p : Jet)

def edge (s : ℝ) := p.k s*w.φ s - w.nφ s
def pace (s : ℝ) := p.F s*w.edge p s

end Window

theorem edge_algebra {x u q n a : ℝ} (hu : 0 < u) (h1 : u ≤ 1)
    (hq : 0 ≤ q) (hw : q ≤ u^2) (hn : |n| ≤ a*u^2) :
    (x*q^2-2*q*n)^2 ≤ u^3*(2*(u^3*x^2)+8*a^2*q^2) := by
  have q4 : q^4 ≤ (u^3)^2 := by
    have e : q^2 ≤ u^3 := by
      linarith only [pow_le_pow_left₀ hq hw 2,
        mul_le_mul_of_nonneg_left h1 (pow_pos hu 3).le]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) e 2]
  have b := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at b
  have n2 : n^2 ≤ a^2*u^3 := by
    linarith only [b,mul_le_mul_of_nonneg_left h1 (show 0 ≤ a^2*u^3 by positivity)]
  linarith only [sq_nonneg (x*q^2+2*q*n),mul_le_mul_of_nonneg_left q4 (sq_nonneg x),
    mul_le_mul_of_nonneg_left n2 (sq_nonneg q)]

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem W_le (s : ℝ) : w.W s ≤ 1 :=
  pow_le_one₀ (h.u_pos s).le (h.unit s).2

theorem compare {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ s in (0:ℝ)..L, w.W s*f s^2) ≤ ∫ s in (0:ℝ)..L, f s^2 := by
  exact intervalIntegral.integral_mono_on h.pos.le
    ((h.cW.mul (cf.pow 2)).intervalIntegrable ..) ((cf.pow 2).intervalIntegrable ..)
    (fun s _ => mul_le_of_le_one_left (sq_nonneg _) (h.W_le s))

theorem Z_le : w.Z p L ≤ p.diss L := h.compare p.cF
theorem P_le : w.P p L ≤ p.energy L := div_le_div_of_nonneg_right (h.compare p.ck) (by norm_num)

theorem cpace : Continuous (w.pace p) :=
  p.cF.mul ((p.ck.mul h.cφ).sub ((h.cQ.const_mul _).mul h.cn))

theorem edge_sq (s : ℝ) :
    w.edge p s^2 ≤ w.W s*(2*(w.W s*p.k s^2)+8*a^2*w.φ s) := by
  have hq : w.Q s ≤ w.u s^2 :=
    max_le (by nlinarith only [sq_nonneg (w.u s-1/2)]) (sq_nonneg _)
  exact edge_algebra (h.u_pos s) (h.unit s).2 (le_max_right ..) hq (h.dn s)

theorem speed (s c : ℝ) :
    c*w.pace p s ≤ w.W s*p.F s^2/4 + c^2*(2*(w.W s*p.k s^2)+8*a^2*w.φ s) := by
  apply le_of_mul_le_mul_left _ (h.W_pos s)
  unfold Window.pace
  linarith only [mul_le_mul_of_nonneg_left (h.edge_sq s) (sq_nonneg c),
    sq_nonneg (w.W s*p.F s-2*c*w.edge p s)]

/-- A length test valid for every choice of coefficient c. -/
theorem pace_bound (c : ℝ) :
    c*(∫ s in (0:ℝ)..L, w.pace p s) ≤
      w.Z p L/4+c^2*(4*w.P p L+8*a^2*w.J L) := by
  let e := fun s => w.W s*p.k s^2
  let d := fun s => w.W s*p.F s^2
  let g := fun s => 2*e s+8*a^2*w.φ s
  have ce : Continuous e := h.cW.mul (p.ck.pow 2)
  have cd : Continuous d := h.cW.mul (p.cF.pow 2)
  have cg : Continuous g := (ce.const_mul _).add (h.cφ.const_mul _)
  have q := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun s => c*w.pace p s) (g:=fun s => d s/4+c^2*g s)
    h.pos.le ((h.cpace.const_mul _).intervalIntegrable ..)
    (((cd.div_const _).add (cg.const_mul _)).intervalIntegrable ..)
    (fun s _ => h.speed s c)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((cd.div_const 4).intervalIntegrable ..)
      ((cg.const_mul (c^2)).intervalIntegrable ..),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at q
  unfold g at q
  rw [intervalIntegral.integral_add ((ce.const_mul 2).intervalIntegrable ..)
      ((h.cφ.const_mul (8*a^2)).intervalIntegrable ..),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at q
  unfold e d at q
  unfold Window.P Window.J Window.Z
  linarith only [q]

end Valid

end

section

open Real MeasureTheory
open scoped Interval

namespace Loop
variable {p : Jet} {L : ℝ} (h : Loop p L)
include h

theorem bend_length : 2*π^2 ≤ p.energy L*L := by
  let g := fun s => (p.k s:ℂ)*p.N s
  have cg : Continuous g := (Complex.continuous_ofReal.comp p.ck).mul p.cN
  have z := periodic_wirtinger h.pos p.T g h.frame p.T_deriv cg h.closes
  have q : (fun s => ‖g s‖^2) = (fun s => p.k s^2) := by
    funext s
    simp [g,p.N_unit,sq_abs]
  rw [q] at z
  simp only [p.T_unit,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at z
  apply le_of_mul_le_mul_left _ h.pos
  unfold Jet.energy
  linarith only [z]

theorem EL : 1 ≤ p.energy L*L := by
  linarith only [h.bend_length,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 2]

end Loop

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem inside {x s : ℝ} (hx : w.u x = 1)
    (hs : s ∈ Icc x (x+1/(2*a))) : 2/3 ≤ w.u s := by
  have a0 := h.scale
  have e : s-x ≤ 1/(2*a) := by linarith only [hs.2]
  rw [le_div_iff₀ (by positivity)] at e
  have q := h.stays hs.1
  rw [hx] at q
  linarith only [q,mul_le_mul_of_nonneg_right e (h.u_pos s).le]

theorem long_touch {x : ℝ} (hx : w.u x = 1) (e : 1/(2*a) ≤ L) :
    1 ≤ 72*a*w.J L := by
  have a0 := h.scale
  let l := 1/(2*a)
  have lp : 0 < l := by unfold l; positivity
  have per : Function.Periodic w.φ L := by
    intro s
    rw [Window.φ,Window.φ,Window.Q,Window.Q,h.pu s]
  have q := intervalIntegral.integral_mono_on (μ:=volume)
    (le_add_of_nonneg_right (a:=x) lp.le)
    ((continuous_const (y:=(1:ℝ)/36)).intervalIntegrable ..)
    (h.cφ.intervalIntegrable ..) (by
      intro s hs
      have r : 1/6 ≤ w.Q s := (show 1/6 ≤ w.u s-1/2 by
        linarith only [h.inside hx hs]).trans (le_max_left ..)
      exact (show (1:ℝ)/36 ≤ (1/6)^2 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) r 2))
  rw [intervalIntegral.integral_const,smul_eq_mul] at q
  have b := q.trans (portion_le h.cφ per (fun s => sq_nonneg (w.Q s)) lp.le e)
  have z : l*(2*a) = 1 := div_mul_cancel₀ _ (by positivity)
  unfold Window.J
  linarith only [mul_le_mul_of_nonneg_left b a0.le,z]

theorem short_touch {x : ℝ} (hx : w.u x = 1) (e : L ≤ 1/(2*a)) :
    a/4 ≤ w.P p L := by
  have a0 := h.scale
  have el := h.toLoop.EL
  have z : a ≤ p.energy L/2 := by
    apply le_of_mul_le_mul_right _ h.pos
    rw [le_div_iff₀ (by positivity)] at e
    linarith only [el,e]
  have pk : Function.Periodic (fun s => p.k s^2) L :=
    fun s => congrArg (· ^ 2) (h.period s)
  have l' : L ≤ 1/(a*w.u x) := by
    rw [hx,mul_one]
    exact e.trans (one_div_le_one_div_of_le a0 (by linarith))
  have b := h.portion p.ck h.period h.pos.le le_rfl l'
  rw [hx,pk.intervalIntegral_add_eq x 0,zero_add] at b
  unfold Window.P
  unfold Jet.energy at z
  linarith only [z,b]

theorem touch {x : ℝ} (hx : w.u x = 1) :
    a/4 ≤ w.P p L ∨ 1 ≤ 72*a*w.J L := by
  rcases le_total L (1/(2*a)) with e|e
  · exact Or.inl (h.short_touch hx e)
  · exact Or.inr (h.long_touch hx e)

theorem detects {x : ℝ} (hx : w.u x = 1) : a ≤ 72*w.Y p L a := by
  have ap := h.scale
  unfold Window.Y
  rcases h.touch hx with q|q
  · linarith only [q,ap,mul_nonneg (sq_nonneg a) h.J_nn]
  · linarith only [mul_le_mul_of_nonneg_left q ap.le,h.P_nn]

end Valid

end

end MigrationGeometry.Stress
