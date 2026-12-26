import SolitonClassification.Remainders.SupportRadiusBounds
import SolitonClassification.Radius.Contact

/-! # Local contact with a prescribed stress near a maximum of the load -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Radius.Parameters}

structure LocalWindow (z : Orbit a b) (p : Parameters) (H x : ℝ) : Prop where
  a_nn : 0 ≤ a
  one : 1 ≤ H
  cap : ∀ s, |s-x|≤8*p.T*H → size z s ≤ H
  load : ∀ s, z.R s ≤ 1
  equal : z.R x = 1
  hypothesis : (a+|b|)*H ≤ p.d

namespace LocalWindow
variable (g : LocalWindow z p H x)
include g

theorem sum : a+|b| ≤ p.d :=
  (le_mul_of_one_le_right (add_nonneg g.a_nn (abs_nonneg _)) g.one).trans g.hypothesis

theorem a_d : a ≤ p.d := by linarith [g.sum,abs_nonneg b]
theorem b_d : |b| ≤ p.d := by linarith [g.sum,g.a_nn]

theorem F (s) : |z.F s| ≤ 1 := by
  have j := g.load s
  unfold Orbit.R at j
  nlinarith [sq_abs (z.F s),sq_nonneg (z.G s)]

theorem G (s) : |z.G s| ≤ 1 := by
  have j := g.load s
  unfold Orbit.R at j
  nlinarith [sq_abs (z.G s),sq_nonneg (z.F s)]

theorem rate (s) : |2*(a*z.G s-b*z.F s)| ≤ 2*(a+|b|) := by
  have j := product_bound (le_refl |a|) (g.G s)
  have k := product_bound (le_refl |b|) (g.F s)
  rw [abs_of_nonneg g.a_nn] at j
  rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
  linarith [abs_sub (a*z.G s) (b*z.F s)]
end LocalWindow

theorem LocalWindow.close (g : LocalWindow z p H x) (l : |s-x| ≤ 6*p.T*H) : 1/2 ≤ z.R s := by
  have v := (oscillate z.dR g.rate s x).trans (mul_le_mul_of_nonneg_left l
    (mul_nonneg zero_le_two (add_nonneg g.a_nn (abs_nonneg _))))
  rw [g.equal,abs_le] at v
  linarith [v.1,mul_le_mul_of_nonneg_left g.hypothesis p.tp.le,p.td,p.tiny]

end

/-! ## Localize the point selection by clipping the stress -/

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Radius.Parameters}

theorem LocalWindow.cones (g : LocalWindow z p H x) :
    ∃ h t, h = max 1 (size z t) ∧ Patch z p h x ∧ Patch z p h t := by
  have v : 0 < 4*p.T := mul_pos (by norm_num) p.tp
  have H₀ := zero_le_one.trans g.one
  let w (y : ℝ) := min (size z y) H
  have u : 0≤p.T*H := mul_nonneg p.tp.le H₀
  have cw : Continuous w := (size_cont z).min continuous_const
  obtain ⟨t,s,j⟩ := penalized cw (fun y => le_min (size_nn z y) H₀)
    (fun y => min_le_right _ _) x v
  have d : |t-x|≤4*p.T*H := s.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) v.le)
  have bs : size z t≤H := g.cap t (by linarith only [d,u])
  have y (a : ℝ) (i : |a-x|≤8*p.T*H) :
      4*p.T*size z a-|a-x| ≤ 4*p.T*size z t-|t-x| := by
    have m := j a
    simp only [w,min_eq_left bs,min_eq_left (g.cap _ i)] at m
    exact m
  let h := max 1 (size z t)
  have k : h ≤ H := max_le g.one bs
  have e : 1 ≤ h := le_max_left _ _
  have l : size z t ≤ h := le_max_right _ _
  have r := mul_le_mul_of_nonneg_left l v.le
  have m : a*h ≤ p.d := by
    apply le_trans _ g.hypothesis
    nlinarith [mul_le_mul_of_nonneg_left k g.a_nn,
      mul_nonneg (abs_nonneg b) (show 0 ≤ H by linarith)]
  have v' := mul_le_mul_of_nonneg_left k v.le
  have f : H ≤ p.T*H := le_mul_of_one_le_left (by linarith) p.long
  have q : 0 ≤ 4*p.T*H := mul_nonneg v.le (by linarith)
  refine ⟨h,t,rfl,⟨e,g.a_nn,m,g.b_d,fun s _ => g.load s,?_,?_⟩,⟨e,g.a_nn,m,g.b_d,fun s _ => g.load s,?_,?_⟩⟩
  · intro w u
    apply le_of_mul_le_mul_left _ v
    linarith [y w (by linarith),abs_nonneg (t-x)]
  · intro w u
    apply g.close
    linarith
  · intro w u
    apply le_of_mul_le_mul_left _ v
    linarith [y w (by linarith [abs_sub_le w t x]),abs_sub_le w t x]
  · intro w u
    apply g.close
    linarith [abs_sub_le w t x]

theorem local_contact (q : 0<a) (h : 1≤H) (l : ∀ s, z.R s≤1) (e : z.R x=1)
    (d : (a+|b|)*H≤constants.d) :
    ∃ y, |y-x|≤8*constants.T*H ∧ H<size z y := by
  by_contra! cap
  have u := contact_at_max q l e
  let g : LocalWindow z constants H x := ⟨q.le,h,cap,l,e,d⟩
  obtain ⟨r,t,i,j,k⟩ := g.cones
  exact j.no_contact (k.moderate i) u

end

/-! ## Recover the geometric radius at a maximum of the load -/

section
open Pitch Radius Exponential
variable {a b s t x y w H C h c δ M : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

theorem circuit_radius (p : Circuit) (u : p.a^2+p.b^2=1) (t : ℝ) :
    ‖p.slow.Y t‖^2=p.z.R (p.A*t)/p.H := by
  change ‖p.Y t‖^2=_
  rw [Circuit.Y,norm_div,norm_mul,generator_unit u,p.unit,mul_one,div_one,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re,Circuit.tangential,Circuit.F,Orbit.R]
  rw [←p.A_sq]
  ring

def Farthest (p : Circuit) (x : ℝ) := ∀ s, p.z.R s≤p.z.R x

theorem position_size (p : Circuit) (x : ℝ) : D*‖position p x‖=‖p.slow.Y x‖ := by
  rw [position,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos,
    mul_div_cancel₀ _ D_pos.ne']

namespace Farthest
variable (f : Farthest p x)
include f

theorem bound (u : p.a^2+p.b^2=1) (s : ℝ) :
    ‖position p s‖≤‖position p (x/p.A)‖ := by
  apply le_of_mul_le_mul_left _ D_pos
  rw [position_size,position_size]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [circuit_radius p u,circuit_radius p u,mul_div_cancel₀ _ p.Ap.ne']
  exact div_le_div_of_nonneg_right (f _) p.Hp.le

theorem low (l : Large p δ C) :
    1≤‖position p (x/p.A)‖+axisError C*δ^2 := by
  obtain ⟨s,r⟩ := l.lower
  rcases le_total ‖position p s‖ 1 with i|i
  · nlinarith only [r,f.bound l.unit s,i,norm_nonneg (position p s)]
  have q := l.large
  exact (i.trans (f.bound l.unit s)).trans
    (le_add_of_nonneg_right (by unfold axisError;positivity))
end Farthest

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.LocalWindow.close
#print axioms ClosedSimilarity.Limits.Remainders.LocalWindow.cones
#print axioms ClosedSimilarity.Limits.Remainders.local_contact
#print axioms ClosedSimilarity.Limits.Remainders.circuit_radius
#print axioms ClosedSimilarity.Limits.Remainders.Farthest.low
