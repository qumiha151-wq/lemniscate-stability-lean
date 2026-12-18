import SolitonClassification.Radius.Selection

/-! # Two signed currents suppress the scaled dilation current on the selected window. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

def test (z : Orbit a b) (p : Parameters) (h σ t : ℝ) :=
  σ*(z.k t*z.F t)-p.K*h*z.D t
def rate (z : Orbit a b) (p : Parameters) (h σ t : ℝ) :=
  σ*(2*z.D t+(b*z.k t+3*z.v t*z.F t))-p.K*h*(a*z.u t-z.F t^2)

theorem test_deriv (z : Orbit a b) (p : Parameters) (h σ t) :
    HasDerivAt (test z p h σ) (rate z p h σ t) t := by
  apply ((((z.dk t).mul (z.dF t)).const_mul σ).sub
    ((z.dD t).const_mul (p.K*h))).congr_deriv
  unfold rate Orbit.D Orbit.u
  ring

namespace Spot
variable (g : Spot z p h t) {σ : ℝ} (e : |σ| ≤ 1)
include g e

theorem test_bound : |test z p h σ t| ≤ 8*p.K*h^2 := by
  have v := product_bound e g.force_product
  have i := g.one
  have k := p.kp
  have w : |p.K*h| ≤ p.K*h := (abs_of_pos (by positivity)).le
  apply (abs_sub _ _).trans
  have r := product_bound w g.coarse
  linarith [mul_le_mul_of_nonneg_left i (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_right k (sq_nonneg h)]

theorem test_rate : 2*σ*z.D t-p.e*h/2 ≤ rate z p h σ t := by
  have v := (abs_le.mp (product_bound e g.signed_error)).1
  have u := g.one
  have k := p.kp
  have o := mul_le_mul_of_nonneg_left g.au (show 0 ≤ p.K*h by positivity)
  have j := mul_le_mul_of_nonneg_right p.kd (show 0 ≤ h by linarith)
  unfold rate
  linarith [mul_pos p.ep (show 0 < h by linarith)]
end Spot

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Patch
variable (g : Patch z p h t)
include g

theorem hp : 0 < h := zero_lt_one.trans_le g.one

theorem segment {l r : ℝ} (w : r-l=p.T*h)
    (k : ∀ y ∈ Icc l r, |y-t| ≤ 4*p.T*h) {σ : ℝ} (e : |σ| ≤ 1) :
    ∃ u ∈ Ioo l r, 2*σ*z.D u ≤ p.e*h ∧
      z.D u-z.D l ≤ p.e*h/4 ∧ z.D r-z.D u ≤ p.e*h/4 := by
  have a : l < r := sub_pos.mp (w.symm ▸ mul_pos p.tp g.hp)
  obtain ⟨v,i,d⟩ := secant (test_deriv z p h σ) a
  have j := (g.spot (k v (Ioo_subset_Icc_self i))).test_rate e
  have y := ((g.spot (k r (right_mem_Icc.mpr a.le))).test_bound e)
  have x := ((g.spot (k l (left_mem_Icc.mpr a.le))).test_bound e)
  have p0 := g.hp
  have e0 := p.ep
  have t0 := p.tp
  have q (u v) (b : l ≤ u) (c : u ≤ v) (f : v ≤ r) : z.D v-z.D u ≤ p.e*h/4 := by
    have g1 := growth z.dD c (q:=2*p.d) (fun s h1 =>
      (g.spot (k s ⟨b.trans h1.1,h1.2.trans f⟩)).derivative)
    linarith [mul_le_mul_of_nonneg_right p.td p0.le,
      mul_le_mul_of_nonneg_left (show v-u ≤ p.T*h by linarith) p.dp.le,
      mul_pos e0 p0]
  refine ⟨v,i,?_,q _ _ le_rfl i.1.le i.2.le,q _ _ i.1.le i.2.le le_rfl⟩
  rw [w] at d
  apply le_of_mul_le_mul_right _ (mul_pos t0 p0)
  linarith [(abs_le.mp y).2,(abs_le.mp x).1,mul_le_mul_of_nonneg_right j (mul_pos t0 p0).le,
    mul_le_mul_of_nonneg_right p.distance (sq_nonneg h),
    mul_pos (zero_lt_one.trans_le p.kp) (sq_pos_of_pos p0)]

end Patch

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Patch
variable (g : Patch z p h t)
include g

theorem current {v} (j : |v-t| ≤ h) : |z.D v| ≤ p.e*h := by
  have k : h ≤ p.T*h := le_mul_of_one_le_left g.hp.le p.long
  have u := abs_le.mp j
  have p0 := g.hp
  have d : ∀ s ∈ Icc (v-p.T*h) (v+p.T*h), |s-t| ≤ 4*p.T*h := by
    intro s m;rw [abs_le]
    constructor <;> linarith [m.1,m.2]
  obtain ⟨x,_,e,_,a⟩ := g.segment (show v-(v-p.T*h) = p.T*h by ring)
    (fun s m => d s ⟨m.1,by linarith [m.2]⟩) (show |(1:ℝ)| ≤ 1 by norm_num)
  obtain ⟨y,_,c,b,_⟩ := g.segment (show v+p.T*h-v = p.T*h by ring)
    (fun s m => d s ⟨by linarith [m.1],m.2⟩) (show |(-1:ℝ)| ≤ 1 by norm_num)
  rw [abs_le];constructor <;> linarith [mul_pos p.ep p0]

theorem local_spot (j : |s-t| ≤ h) : Spot z p h s := by
  apply g.spot
  linarith [le_mul_of_one_le_left g.hp.le p.long,g.hp]

omit g in
theorem forward {s} (u : s ∈ Icc t (t+h/100)) : |s-t| ≤ h := by
  rw [abs_le];constructor <;> linarith [u.1,u.2]

theorem persistent (u : s ∈ Icc t (t+h/100)) (b : h = size z t) : h^2/2 ≤ z.S s := by
  have j := oscillation z.dS u.1 (q:=4*h) (fun r k =>
    (g.local_spot (forward ⟨k.1,k.2.trans u.2⟩)).s_deriv)
  have m : h^2=z.S t := b.symm ▸ size_sq z t
  nlinarith [(abs_le.mp j).1,u.2,g.hp]

end Patch

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Patch
variable (g : Patch z p h t)
include g

theorem product {s} (w : |s-t| ≤ h) :
    |z.u s*z.G s| ≤ h/100+2*h*|z.F s| := by
  have m := g.local_spot w
  have e := abs_le.mp (g.current w)
  have k := abs_le.mp (product_bound m.small_b m.k)
  have r := abs_le.mp (product_bound m.v (le_refl |z.F s|))
  unfold Orbit.D at e
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right p.tiny g.hp.le,
    mul_le_mul_of_nonneg_right p.di g.hp.le,g.hp]

theorem square {s} (w : |s-t| ≤ h) :
    z.u s^2 ≤ h^2/100+24*h^2*z.F s^2 := by
  have m := g.local_spot w
  have u := g.product w
  have j : (z.u s*z.G s)^2 ≤ h^2/5000+8*h^2*z.F s^2 := by
    have k := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at k
    have a := sq_nonneg (h/100-2*h*|z.F s|)
    rw [sub_sq,mul_pow,sq_abs] at a
    rw [add_sq,mul_pow (2*h),sq_abs] at k
    linarith
  have f := g.away s w
  unfold Orbit.R at f
  have v := pow_le_pow_left₀ m.u.1 m.u.2 2
  linarith [mul_le_mul_of_nonneg_left f (sq_nonneg (z.u s)),
    mul_le_mul_of_nonneg_right v (sq_nonneg (z.F s)),sq_nonneg h]

end Patch

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.Spot.test_rate
#print axioms ClosedSimilarity.Radius.Spot.test_bound
#print axioms ClosedSimilarity.Radius.Patch.segment
#print axioms ClosedSimilarity.Radius.Patch.current
#print axioms ClosedSimilarity.Radius.Patch.persistent
#print axioms ClosedSimilarity.Radius.Patch.square
