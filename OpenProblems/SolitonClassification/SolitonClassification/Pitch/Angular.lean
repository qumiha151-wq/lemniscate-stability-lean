import SolitonClassification.Pitch.Maximum

/-! # Persistent stress versus angular drift -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem stress_rate (s) :
    w*(2*z.v s*z.F s) - 10^10*(a*z.u s-z.F s^2) ≥ -w^2/10^9 := by
  have j := sq_nonneg (w*z.v s+10^10*z.F s)
  have h : z.v s^2 ≤ 1 := by nlinarith [n.v_le s,abs_nonneg (z.v s),sq_abs (z.v s)]
  have m := mul_le_mul_of_nonneg_left h (sq_nonneg w)
  have t := r.rel
  have k := mul_le_of_le_one_right r.dil (n.u_le s)
  norm_num at t j ⊢
  linarith only [j,m,t,k,sq_nonneg w,sq_nonneg (z.F s)]

/-- The peak of stress persists for a long interval measured in rotation
units. The product formulation keeps the estimate regular at small rates. -/
theorem plateau {x} (e : z.S x = 1) {s} (l : x ≤ s) (p : w*(s-x) ≤ 10^6) :
    1/2 ≤ z.S s := by
  have v := growth (fun t => ((z.dD t).const_mul (10^10)).sub
    ((z.dS t).const_mul w)) l (q:=w^2/10^9) (fun t _ => by linarith [stress_rate n r t])
  simp only [Pi.sub_apply,e] at v
  have j := (abs_le.mp (small_current n r s)).1
  have k := (abs_le.mp (small_current n r x)).2
  apply le_of_mul_le_mul_left _ r.pos
  linarith [mul_le_mul_of_nonneg_left p r.pos.le,r.pos]

def clock (z : Orbit a b) (w s : ℝ) :=
  w^2*(z.k s*z.v s)-1000*z.D s

def tick (z : Orbit a b) (w s : ℝ) :=
  w^2*(z.S s-3*z.u s^2+z.k s*z.F s)-1000*(a*z.u s-z.F s^2)

omit n r in
theorem dclock (z : Orbit a b) (w t) : HasDerivAt (z.clock w) (z.tick w t) t :=
  ((z.dKv t).const_mul (w^2)).sub ((z.dD t).const_mul 1000)

theorem clock_bound (s) : |z.clock w s| ≤ 21*w := by
  have k := product_bound (show |w^2| ≤ 10*w by rw [abs_of_nonneg (sq_nonneg _)];exact r.linear)
    (n.kv s)
  rw [clock]
  apply (abs_sub _ _).trans
  rw [abs_mul 1000,abs_of_pos (by norm_num : (0:ℝ)<1000)]
  linarith [small_current n r s,r.pos]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem tick_lower {s} (p : 1/2 ≤ z.S s) :
    w^2/4 - 3*w^2*z.u s + z.F s^2 ≤ z.tick w s := by
  have i : 0 ≤ z.u s := Normalized.u_nn _ _
  have q : z.u s^2 ≤ z.u s := by nlinarith [n.u_le s]
  have e : -(1/8+8*z.F s^2) ≤ z.k s*z.F s := by
    nlinarith [sq_nonneg (z.k s+8*z.F s),n.k2 s,sq_nonneg (z.F s)]
  have h := r.rel
  norm_num at h
  have j := mul_le_mul_of_nonneg_left (show 3*z.u s^2 - z.S s - z.k s*z.F s ≤
     3*z.u s-3/8+8*z.F s^2 by linarith) (sq_nonneg w)
  unfold tick
  linarith only [j,mul_le_mul_of_nonneg_right r.w2 (sq_nonneg (z.F s)),h,
    mul_le_of_le_one_right r.dil (n.u_le s),sq_nonneg w,sq_nonneg (z.F s)]

theorem section_window {x y : ℝ} (l : w*(y-x) = 1000)
    (p : ∀ t ∈ Icc x y, 1/2 ≤ z.S t) :
    ∃ s ∈ Ioo x y, 1/20 ≤ z.u s ∧ |z.F s| ≤ 2*w := by
  have j : x < y := by
    apply sub_pos.mp
    exact pos_of_mul_pos_right (show 0 < w*(y-x) by linarith) r.pos.le
  obtain ⟨s,m,k⟩ := secant (z.dclock w) j
  have c : z.tick w s ≤ w^2/10 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr j)
    linarith [(abs_le.mp (clock_bound n r y)).2,(abs_le.mp (clock_bound n r x)).1,
      congrArg (fun a => w*a) l,r.pos]
  have a := tick_lower n r (p s (Ioo_subset_Icc_self m))
  refine ⟨s,m,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos r.pos)
    linarith [sq_nonneg (z.F s)]
  nlinarith [mul_le_mul_of_nonneg_left (n.u_le s) (sq_nonneg w),sq_abs (z.F s),r.pos]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
structure Anchor (z : Orbit a b) (w t : ℝ) : Prop where
  F : |z.F t| ≤ 2*w
  G : |z.G t| ≤ 460*w

theorem point {x y : ℝ} (l : w*(y-x) = 1000)
    (p : ∀ t ∈ Icc x y, 1/2 ≤ z.S t) :
    ∃ s ∈ Ioo x y, z.Anchor w s := by
  obtain ⟨s,h,j,e⟩ := section_window n r l p
  refine ⟨s,h,e,?_⟩
  have m : |z.u s*z.G s| ≤ 23*w := by
    have d := (abs_le.mp (small_current n r s))
    have v := abs_le.mp (product_bound (n.v_le s) e)
    have k := abs_le.mp (product_bound r.b_lin (n.k_le s))
    unfold D at d
    rw [abs_le]
    constructor <;> linarith [r.pos]
  rw [abs_mul,abs_of_pos (show 0 < z.u s by linarith)] at m
  linarith [mul_le_mul_of_nonneg_right j (abs_nonneg (z.G s))]

omit n r in
theorem point_R {s} (h : z.Anchor w s) :
    z.R s ≤ (500*w)^2 := by
  have j : z.F s^2 ≤ (2*w)^2 := by nlinarith [h.F,sq_abs (z.F s),abs_nonneg (z.F s)]
  have k : z.G s^2 ≤ (460*w)^2 := by nlinarith [h.G,sq_abs (z.G s),abs_nonneg (z.G s)]
  unfold R
  nlinarith [sq_nonneg w]

theorem point_C {s} (h : z.Anchor w s) :
    |z.C s| ≤ 500*w := by
  have i : |z.u s| ≤ 1 := by rw [abs_of_nonneg (Normalized.u_nn _ _)];exact n.u_le _
  have k := abs_le.mp (product_bound i h.F)
  have q := abs_le.mp (product_bound (n.v_le s) h.G)
  have t := abs_le.mp (product_bound (show |a| ≤ w by rw [abs_of_nonneg r.dil];exact r.a_le)
    (n.k_le s))
  rw [C,abs_le]
  constructor <;> linarith [r.pos]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
omit n in
theorem radius_step {s t} (u : z.R s ≤ z.R t) :
    |2*(a*z.G s-b*z.F s)| ≤ 4*w^2*Real.sqrt (z.R t) := by
  have p : 0 ≤ z.R t := by unfold R;positivity
  have l : z.G s^2 ≤ z.R t := (le_add_of_nonneg_left (sq_nonneg _)).trans u
  have m : z.F s^2 ≤ z.R t := (le_add_of_nonneg_right (sq_nonneg _)).trans u
  have j : |z.G s| ≤ Real.sqrt (z.R t) := by
    nlinarith [sq_abs (z.G s),Real.sq_sqrt p,Real.sqrt_nonneg (z.R t)]
  have k : |z.F s| ≤ Real.sqrt (z.R t) := by
    nlinarith [sq_abs (z.F s),Real.sq_sqrt p,Real.sqrt_nonneg (z.R t)]
  have e := abs_le.mp (product_bound (show |a| ≤ w^2 by rw [abs_of_nonneg r.dil];exact r.vs) j)
  have g := abs_le.mp (product_bound r.rot.le k)
  rw [abs_le]
  constructor <;> linarith

omit n in
theorem inner_bound {x y} (p : z.Anchor w x) (a : x ≤ y)
    (l : w*(y-x) ≤ 10^6) : ∀ t ∈ Icc x y, |z.G t| ≤ 10^7*w := by
  obtain ⟨s,m,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr a)
    (cont z.dR).continuousOn
  have j := growth z.dR m.1 (q:=4*w^2*Real.sqrt (z.R s))
    (fun t h => (le_abs_self _).trans (radius_step r (e ⟨h.1,h.2.trans m.2⟩)))
  let U := Real.sqrt (z.R s)
  have q : 0 ≤ z.R s := by unfold R;positivity
  have g : U^2 = z.R s := Real.sq_sqrt q
  have v : 0 ≤ U := Real.sqrt_nonneg _
  have k : w*(s-x) ≤ 10^6 := by nlinarith [r.pos,m.2]
  have A : U ≤ 10^7*w := by
    have b := mul_le_mul_of_nonneg_left k (show 0 ≤ 4*w*U from by have := r.pos;positivity)
    have d := point_R p
    change z.R s-z.R x ≤ 4*w^2*U*(s-x) at j
    by_contra! y
    nlinarith [mul_pos (sub_pos.mpr y) r.pos, sq_nonneg (U-10^7*w)]
  intro t h
  have u : z.G t^2 ≤ z.R s := (le_add_of_nonneg_left (sq_nonneg _)).trans (e h)
  nlinarith [sq_abs (z.G t),r.pos]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
def angular (z : Orbit a b) (w s : ℝ) :=
  z.C s+10^17*z.D s-z.clock w s/3
def angularRate (z : Orbit a b) (w s : ℝ) :=
  -b*z.u s+z.F s*z.G s+10^17*(a*z.u s-z.F s^2)-z.tick w s/3

omit n r in
theorem angular_deriv (z : Orbit a b) (w s : ℝ) :
    HasDerivAt (z.angular w) (z.angularRate w s) s :=
  ((z.dC s).add ((z.dD s).const_mul (10^17))).sub ((z.dclock w s).div_const 3)

theorem anchor_value {s} (p : z.Anchor w s) :
    |z.angular w s| ≤ 520*w := by
  have i := abs_le.mp (point_C n r p)
  have j := abs_le.mp (small_current n r s)
  have k := abs_le.mp (clock_bound n r s)
  rw [angular,abs_le]
  constructor <;> linarith [r.pos]

omit n r in
theorem mix_le {F G w : ℝ} (e : |G| ≤ 10^7*w) :
    F*G ≤ 10^17*F^2+w^2/1000 := by
  have v := (abs_le.mp (product_bound (le_refl |F|) e)).2
  have j := sq_nonneg (w-10^10*|F|)
  rw [sub_sq,mul_pow,sq_abs] at j
  norm_num at v j ⊢
  linarith [sq_nonneg F,sq_nonneg w]

theorem decreases (p : b = w^2) {s} (h : 1/2 ≤ z.S s) (m : |z.G s| ≤ 10^7*w) :
    z.angularRate w s ≤ -w^2/16 := by
  have u := tick_lower n r h
  have k := mul_le_of_le_one_right r.dil (n.u_le s)
  have l := r.rel
  have y := mix_le (F:=z.F s) m
  rw [angularRate]
  norm_num at k l y ⊢
  linarith only [u,k,l,y,sq_nonneg w,sq_nonneg (z.F s),congrArg (fun t => t*z.u s) p]

theorem short (p : b = w^2) {x y} (j : x ≤ y) (k : w*(y-x) ≤ 10^6)
    (h : ∀ s ∈ Icc x y, 1/2 ≤ z.S s) (u : z.Anchor w x) (v : z.Anchor w y) :
    w*(y-x) ≤ 20000 := by
  have i := growth (z.angular_deriv w) j (fun s l => decreases n r p (h s l) (inner_bound r u j k s l))
  apply le_of_mul_le_mul_left _ r.pos
  linarith [(abs_le.mp (anchor_value n r u)).2,(abs_le.mp (anchor_value n r v)).1,r.pos]

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b w : ℝ} {z : Orbit a b} (n : z.Normalized) (r : Regime a b w)
include n r
theorem positive_impossible (p : b = w^2) : False := by
  obtain ⟨s,e⟩ := n.attains
  let t := fun x : ℝ => s+x/w
  have k (x : ℝ) : w*(t x-s)=x := by unfold t;have := r.pos.ne';field_simp;ring
  have v (x y) (q : x < y) : t x < t y :=
    add_lt_add_right (div_lt_div_of_pos_right q r.pos) _
  have w0 : s < t 1000 := by simpa [t] using v 0 1000 (by norm_num)
  have w1 := v 1000 999000 (by norm_num)
  have w2 := v 999000 1000000 (by norm_num)
  have d (u) (l : s ≤ u) (i : u ≤ t 1000000) : 1/2 ≤ z.S u := by
    apply plateau n r e l
    linarith [k 1000000,mul_le_mul_of_nonneg_left i r.pos.le]
  obtain ⟨x,h,a⟩ := point n r (k 1000) (fun u i => d u i.1 (i.2.trans (w1.trans w2).le))
  obtain ⟨y,j,b⟩ := point n r (show w*(t 1000000-t 999000) = 1000 by
    linarith [k 1000000,k 999000]) (fun u i => d u ((w0.trans w1).le.trans i.1) i.2)
  have g := short n r p ((h.2.trans w1).trans j.1).le (by
    linarith [mul_lt_mul_of_pos_left h.1 r.pos,mul_lt_mul_of_pos_left j.2 r.pos,k 1000000])
    (fun u i => d u (h.1.le.trans i.1) (i.2.trans j.2.le)) a b
  linarith [mul_lt_mul_of_pos_left h.2 r.pos,mul_lt_mul_of_pos_left j.1 r.pos,k 1000,k 999000]

theorem impossible : False := by
  rcases le_total 0 b with g|g
  · exact positive_impossible n r ((abs_of_nonneg g).symm.trans r.rot)
  · exact positive_impossible n.backward r.neg ((abs_of_nonpos g).symm.trans r.rot)

omit r in
theorem relative_rotation (p : 0 ≤ a) : |b| ≤ 10^128*a := by
  by_contra! t
  obtain ⟨w,g⟩ := Regime.start n p t
  exact impossible n g

end Orbit

end ClosedSimilarity.Pitch

#print axioms ClosedSimilarity.Pitch.Orbit.plateau
#print axioms ClosedSimilarity.Pitch.Orbit.clock_bound
#print axioms ClosedSimilarity.Pitch.Orbit.section_window
#print axioms ClosedSimilarity.Pitch.Orbit.point
#print axioms ClosedSimilarity.Pitch.Orbit.point_C
#print axioms ClosedSimilarity.Pitch.Orbit.inner_bound
#print axioms ClosedSimilarity.Pitch.Orbit.decreases
#print axioms ClosedSimilarity.Pitch.Orbit.short
#print axioms ClosedSimilarity.Pitch.Orbit.relative_rotation
