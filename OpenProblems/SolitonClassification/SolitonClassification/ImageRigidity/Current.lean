import SolitonClassification.HillReturn.Theorem

/-! # A local displacement bound and the rotation rate -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b L : ℝ} {c : Curve}

/-- Radial square and the quartic defining the standard Bernoulli image. -/
def radius (c : Curve) (s : ℝ) := c.x s ^ 2 + c.y s ^ 2
def quartic (c : Curve) (s : ℝ) := radius c s ^ 2 - 2*(c.x s ^ 2 - c.y s ^ 2)
def confined (c : Curve) (δ : ℝ) := ∀ s, |quartic c s| ≤ δ

theorem radius_id (h : c.Profile b) (s) :
    c.normal s ^ 2 + c.tangential s ^ 2 = radius c s := by
  unfold normal tangential radius
  linear_combination (c.x s ^ 2 + c.y s ^ 2) * h.unit s

theorem dradius (h : c.Profile b) (s) :
    HasDerivAt (radius c) (2*c.tangential s) s := by
  apply (((h.dx s).pow 2).add ((h.dy s).pow 2)).congr_deriv
  unfold tangential
  ring

theorem disk {δ} (m : confined c δ) (d : δ ≤ 1) (s) : radius c s ≤ 4 := by
  have u := (abs_le.mp (m s)).2.trans d
  rw [quartic] at u
  unfold radius at *
  nlinarith [sq_nonneg (c.y s)]

theorem radius_nn (c : Curve) (s) : 0 ≤ radius c s := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem square_le {x y a : ℝ} (h : x^2+y^2 ≤ a^2) (p : 0 ≤ a) :
    |x| ≤ a ∧ |y| ≤ a := by
  constructor
  · nlinarith [sq_abs x,sq_nonneg y]
  · nlinarith [sq_abs y,sq_nonneg x]

theorem unit_le (h : c.Profile b) (s) : |c.A s| ≤ 1 ∧ |c.B s| ≤ 1 :=
  square_le (by rw [h.unit];norm_num) zero_le_one

theorem disk_le (h : c.Profile b) (m : ∀ x, radius c x ≤ 4) (s) :
    |c.normal s| ≤ 2 ∧ |c.tangential s| ≤ 2 :=
  square_le (by rw [radius_id h]; linarith [m s]) zero_le_two

theorem repeated (h : c.Profile b) (p : Function.Periodic c.position L) :
    Function.Periodic c.k L ∧ Function.Periodic c.v L ∧
    Function.Periodic c.normal L ∧ Function.Periodic c.tangential L := by
  have q := (h.state_period p).2.2
  have z (s) := Curve.recover c s
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_⟩
  all_goals have w := z (s+L); rw [q s] at w
  · exact w.1.symm.trans (z s).1
  · exact w.2.1.symm.trans (z s).2.1
  · exact w.2.2.1.symm.trans (z s).2.2.1
  · exact w.2.2.2.symm.trans (z s).2.2.2

theorem peak {f : ℝ → ℝ} (hf : Continuous f) (p : Function.Periodic f L) (l : 0 < L) :
    ∃ s, ∀ t, f t ≤ f s := by
  obtain ⟨s,_,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l.le) hf.continuousOn
  refine ⟨s,fun t => ?_⟩
  have d := Int.floor_le (t/L)
  have e := Int.lt_floor_add_one (t/L)
  have j : t + (-⌊t/L⌋) • L ∈ Icc 0 L := by
    rw [zsmul_eq_mul, Int.cast_neg]
    exact ⟨by linarith [(le_div_iff₀ l).mp d],by linarith [(div_lt_iff₀ l).mp e]⟩
  exact (p.zsmul (-⌊t/L⌋) t) ▸ u j

theorem secant {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {s t : ℝ} (l : s < t) :
    ∃ x ∈ Ioo s t, f t - f s = f' x * (t-s) := by
  have a : Differentiable ℝ f := fun x => (h x).differentiableAt
  obtain ⟨x,hx,k⟩ := exists_deriv_eq_slope f l a.continuous.continuousOn a.differentiableOn
  rw [(h x).deriv] at k
  exact ⟨x,hx,((eq_div_iff (sub_pos.mpr l).ne').mp k).symm⟩

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b L : ℝ} {c : Curve}

/-- Pair the two Euclidean moment identities against the dilation and
the negative of the rotation. Their mixed terms cancel. -/
def current (c : Curve) (b s : ℝ) :=
  (c.normal s-b*c.tangential s)*c.v s +
  (c.tangential s+b*c.normal s)*c.k s^2/2 + b*c.k s

def density (c : Curve) (b s : ℝ) :=
  c.k s^2/2 + 15/8*((b*c.tangential s)^2 - c.normal s^2)

theorem current_deriv (h : c.Profile b) (s) :
    HasDerivAt (current c b) (density c b s) s := by
  apply (((((h.dN s).sub ((h.dT s).const_mul b)).mul (h.equation s)).add
    ((((h.dT s).add ((h.dN s).const_mul b)).mul ((h.dk s).pow 2)).div_const 2)).add
    ((h.dk s).const_mul b)).congr_deriv
  unfold density
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  ring

theorem current_period (h : c.Profile b) (p : Function.Periodic c.position L) :
    Function.Periodic (current c b) L := by
  obtain ⟨g,a,e,t⟩ := repeated h p
  intro s
  simp only [current,g s,a s,e s,t s]

theorem current_peak (h : c.Profile b) (p : c.closes) :
    ∃ s, ∀ t, current c b t ≤ current c b s := by
  obtain ⟨L,l,e⟩ := p
  exact peak (continuous_iff_continuousAt.mpr (fun s => (current_deriv h s).continuousAt))
    (current_period h e) l

theorem cost (h : c.Profile b) (m : ∀ s, radius c s ≤ 4) (s) :
    c.k s ^ 2/2+(b*c.tangential s)^2 ≤ density c b s + 15/2 := by
  unfold density
  nlinarith [radius_id h s,m s,sq_nonneg (c.tangential s),sq_nonneg (b*c.tangential s)]

theorem from_peak {f g F G : ℝ → ℝ} {s t r q : ℝ} (l : s ≤ t)
    (d : ∀ x, HasDerivAt f (g x) x) (D : ∀ x, HasDerivAt F (G x) x)
    (p : F t ≤ F s) (b : 0 ≤ r) (u : ∀ x, |g x| ≤ r*G x + q) :
    |f t - f s| ≤ q*(t-s) := by
  rcases l.eq_or_lt with e|a
  · subst t; simp
  obtain ⟨x,_,k⟩ := secant (fun x => (d x).sub ((D x).const_mul r)) a
  obtain ⟨y,_,j⟩ := secant (fun y => (d y).neg.sub ((D y).const_mul r)) a
  simp only [Pi.sub_apply,Pi.neg_apply] at k j
  have v := mul_le_mul_of_nonneg_left p b
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (abs_le.mp (u y)).1 (sub_nonneg.mpr l)]
  · linarith [mul_le_mul_of_nonneg_right (abs_le.mp (u x)).2 (sub_nonneg.mpr l)]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b L : ℝ} {c : Curve}

theorem tangent_cost (h : c.Profile b) (m : ∀ s, radius c s ≤ 4)
    (s) {x : ℝ} (q : |x| ≤ 1) :
    |c.k s*x| ≤ 1*density c b s+8 := by
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) q).trans
  nlinarith [sq_nonneg (|c.k s|-1),sq_abs (c.k s),cost h m s,sq_nonneg (b*c.tangential s)]

theorem radial_cost (h : c.Profile b) (m : ∀ s, radius c s ≤ 4) (s) :
    |(|b| *(2*c.tangential s))| ≤ 1*density c b s+9 := by
  rw [abs_mul,abs_abs,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  have w := sq_nonneg (|b*c.tangential s|-1)
  rw [sub_sq,sq_abs,abs_mul] at w
  nlinarith [cost h m s,sq_nonneg (c.k s)]

theorem motion {f g : ℝ → ℝ} {s : ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (a : 1/2 ≤ |g s|) (v : ∀ t ∈ Icc s (s+1/32), |g t - g s| ≤ 1/4) :
    1/128 ≤ |f (s+1/32) - f s| := by
  obtain ⟨x,w,k⟩ := secant d (by linarith : s < s+1/32)
  have y := abs_le.mp (v x (Ioo_subset_Icc_self w))
  rw [k,abs_mul,abs_of_pos (show 0 < s+1/32-s by linarith),show s+1/32-s=1/32 by ring]
  rcases le_abs.mp a with l|l
  · linarith [le_abs_self (g x)]
  · linarith [neg_le_abs (g x)]

/-- Every closed profile in this disk contains a nondegenerate short arc
on which radial drift is inversely proportional to the angular speed. -/
theorem arc (h : c.Profile b) (m : ∀ s, radius c s ≤ 4) (e : c.closes) :
    ∃ s, (1/128 ≤ |c.x (s+1/32) - c.x s| ∨ 1/128 ≤ |c.y (s+1/32) - c.y s|) ∧
      ∀ t ∈ Icc s (s+1/32), |b| *|radius c t-radius c s| ≤ 1 := by
  obtain ⟨s,p⟩ := current_peak h e
  refine ⟨s,?_,?_⟩
  · by_cases k : 1/2 ≤ |c.A s|
    · left
      apply motion h.dx k
      intro t a
      apply (from_peak a.1 h.dA (current_deriv h) (p t) zero_le_one (q:=8) ?_).trans
      · linarith [a.2]
      intro u
      rw [neg_mul,abs_neg]
      exact tangent_cost h m u (unit_le h u).2
    · right
      have j : 1/2 ≤ |c.B s| := by nlinarith [h.unit s,sq_abs (c.A s),sq_abs (c.B s),abs_nonneg (c.A s),abs_nonneg (c.B s)]
      apply motion h.dy j
      intro t a
      apply (from_peak a.1 h.dB (current_deriv h) (p t) zero_le_one
        (fun u => tangent_cost h m u (unit_le h u).1)).trans
      linarith [a.2]
  intro t a
  have z := from_peak a.1 (fun x => (dradius h x).const_mul |b|)
    (current_deriv h) (p t) zero_le_one (radial_cost h m)
  rw [← mul_sub,abs_mul,abs_abs] at z
  linarith [a.2]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve
variable {b L : ℝ} {c : Curve}

theorem short_move {f : ℝ → ℝ} {s t : ℝ} (h : Continuous f) (p : s ≤ t)
    (w : ∀ z ∈ Icc s t, |f z^2-f s^2| ≤ 3/1000000) : |f t - f s| < 1/128 := by
  have mid : (f t+f s)/2 ∈ f '' Icc s t := by
    rcases le_total (f s) (f t) with a|a
    · exact intermediate_value_Icc p h.continuousOn ⟨by linarith,by linarith⟩
    · exact intermediate_value_Icc' p h.continuousOn ⟨by linarith,by linarith⟩
  obtain ⟨z,k,e⟩ := mid
  have i := (abs_le.mp (w z k)).1
  rw [e] at i
  have j := (abs_le.mp (w t (right_mem_Icc.mpr p))).2
  nlinarith [sq_abs (f t-f s)]

theorem change_sq {s t} (m : confined c (1/1000000))
    (g : |radius c t-radius c s| ≤ 1/1000000) :
    |c.x t^2-c.x s^2| ≤ 3/1000000 ∧ |c.y t^2-c.y s^2| ≤ 3/1000000 := by
  have d := disk m (by norm_num)
  have u := abs_le.mp g
  have w := (mul_le_mul_of_nonneg_right u.1 (add_nonneg (radius_nn c t) (radius_nn c s)))
  have q := (mul_le_mul_of_nonneg_right u.2 (add_nonneg (radius_nn c t) (radius_nn c s)))
  have a := abs_le.mp (m t)
  have e := abs_le.mp (m s)
  have dt := d t
  have ds := d s
  unfold quartic at a e
  unfold radius at *
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem bounded_rotation (h : c.Profile b) (m : confined c (1/1000000)) (p : c.closes) :
    |b| < 1000000 := by
  by_contra! l
  obtain ⟨s,q,u⟩ := arc h (disk m (by norm_num)) p
  have r (t) (a : t ∈ Icc s (s+1/32)) : |radius c t-radius c s| ≤ 1/1000000 := by
    linarith [u t a,mul_le_mul_of_nonneg_right l (abs_nonneg (radius c t-radius c s))]
  rcases q with k|k
  · have v : Continuous c.x := continuous_iff_continuousAt.mpr (fun t => (h.dx t).continuousAt)
    exact k.not_gt (short_move v (by linarith) (fun t a => (change_sq m (r t a)).1))
  · have v : Continuous c.y := continuous_iff_continuousAt.mpr (fun t => (h.dy t).continuousAt)
    exact k.not_gt (short_move v (by linarith) (fun t a => (change_sq m (r t a)).2))

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.repeated
#print axioms ClosedSimilarity.ImageRigidity.peak
#print axioms ClosedSimilarity.ImageRigidity.secant
#print axioms ClosedSimilarity.ImageRigidity.current_deriv
#print axioms ClosedSimilarity.ImageRigidity.from_peak
#print axioms ClosedSimilarity.ImageRigidity.arc
#print axioms ClosedSimilarity.ImageRigidity.bounded_rotation
