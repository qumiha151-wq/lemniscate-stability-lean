import SolitonClassification.Radius.Contact

/-! # A corrected current on a stress plateau gives the converse estimate. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

structure Bounded (z : Orbit a b) (r : ℝ) : Prop where
  normalized : z.Normalized
  dilation : 0 < a
  positive : 0 < r
  cap : ∀ s, z.R s ≤ r^2

namespace Bounded
variable {r : ℝ} (w : Bounded z r)
include w

theorem F (s) : |z.F s| ≤ r := by
  have h := w.cap s;unfold Orbit.R at h
  nlinarith [sq_abs (z.F s),w.positive,sq_nonneg (z.G s)]
theorem G (s) : |z.G s| ≤ r := by
  have h := w.cap s;unfold Orbit.R at h
  nlinarith [sq_abs (z.G s),w.positive,sq_nonneg (z.F s)]
theorem coeff : a ≤ 2*r ∧ |b| ≤ 2*r := by
  obtain ⟨s,t⟩ := peak (cont z.dG) z.pG z.pos
  obtain ⟨x,y⟩ := peak (cont z.dF) z.pF z.pos
  have g : IsLocalMax z.G s := Eventually.of_forall t
  have e : IsLocalMax z.F x := Eventually.of_forall y
  have a0 := g.hasDerivAt_eq_zero (z.dG s)
  have b0 := e.hasDerivAt_eq_zero (z.dF x)
  exact ⟨by linarith [(abs_le.mp (product_bound (w.normalized.k_le s) (w.F s))).2],
    (sub_eq_zero.mp b0) ▸ product_bound (w.normalized.k_le x) (w.G x)⟩

theorem keep {s x} (v : z.S x = 1) (e : s ∈ Icc x (x+1/(4*r))) :
    1/2 ≤ z.S s := by
  have k := oscillation z.dS e.1 (q:=2*r) (fun t _ => by
    rw [mul_assoc,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith [product_bound (w.normalized.v_le t) (w.F t)])
  have j : 4*r*(s-x) ≤ 1 :=
    (le_div_iff₀' (by linarith [w.positive] : 0 < 4*r)).mp (by linarith [e.2])
  linarith [(abs_le.mp k).1]
end Bounded

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

def moment (z : Orbit a b) (s) := z.D s+a/3*(z.k s*z.v s)
def step (z : Orbit a b) (s) := a*z.u s-z.F s^2+
  a/3*(z.S s-3*z.u s^2+z.k s*z.F s)
theorem moment_deriv (z : Orbit a b) (s) : HasDerivAt (moment z) (step z s) s :=
  (z.dD s).add ((z.dKv s).const_mul (a/3))

namespace Bounded
variable {r : ℝ} (w : Bounded z r)
include w

theorem work_le (s) : |moment z s| ≤ 8*r := by
  have h := w.normalized
  have l : |z.u s| ≤ 1 := by rw [abs_of_nonneg (Orbit.Normalized.u_nn z s)];exact h.u_le s
  have p := abs_le.mp (product_bound l (w.G s))
  have q := abs_le.mp (product_bound (h.v_le s) (w.F s))
  have j := abs_le.mp (product_bound w.coeff.2 (h.k_le s))
  have k := abs_le.mp (product_bound (show |a| ≤ 2*r by rw [abs_of_pos w.dilation];exact w.coeff.1)
    (h.kv s))
  rw [moment,Orbit.D,abs_le]
  constructor <;> linarith [w.positive]

theorem work_ge {s} (r0 : r ≤ 1/8) (p : 1/2 ≤ z.S s) : a/12-r^2 ≤ step z s := by
  have g : z.F s^2 ≤ r^2 := (le_add_of_nonneg_right (sq_nonneg _)).trans (w.cap s)
  have k := (abs_le.mp (product_bound (w.normalized.k_le s) (w.F s))).1
  have h : z.u s^2 ≤ z.u s := by
    nlinarith [w.normalized.u_le s,Orbit.Normalized.u_nn z s]
  have q : 1/4 ≤ 3*z.u s+z.S s-3*z.u s^2+z.k s*z.F s := by linarith
  unfold step
  linarith [mul_le_mul_of_nonneg_left q w.dilation.le]
end Bounded

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem Bounded.lower {r : ℝ} (w : Bounded z r) : a ≤ 780*r^2 := by
  by_cases u : r ≤ 1/8
  · obtain ⟨s,h⟩ := w.normalized.attains
    have q : 0 < 4*r := by linarith [w.positive]
    let v := s+1/(4*r)
    have t : s < v := lt_add_of_pos_right _ (one_div_pos.mpr q)
    obtain ⟨x,l,e⟩ := secant (moment_deriv z) t
    have k := w.work_ge u (w.keep h (Ioo_subset_Icc_self l))
    have d : v-s=1/(4*r) := by unfold v;ring
    rw [d,mul_one_div] at e
    have i := (eq_div_iff q.ne').mp e
    have j : moment z v-moment z s ≤ 16*r := by
      linarith [(abs_le.mp (w.work_le v)).2,(abs_le.mp (w.work_le s)).1]
    linarith [mul_le_mul_of_nonneg_right j q.le]
  nlinarith [w.coeff.1,sq_nonneg (r-1/8)]

theorem lower_unit (nn : 0 < a) (w : z.Normalized) (m : ∀ t, z.R t ≤ z.R x) :
    a ≤ 780*z.R x := by
  have p := positive_load nn m
  have u := Real.sq_sqrt p.le
  have b : Bounded z (Real.sqrt (z.R x)) :=
    ⟨w,nn,Real.sqrt_pos.mpr p,fun s => (m s).trans_eq u.symm⟩
  simpa only [u] using b.lower

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem stress_upper (nn : 0 < a) (m : ∀ t, z.R t ≤ z.R x) (s) :
    a*size z s ≤ 780*z.R x := by
  obtain ⟨c,p,n⟩ := z.choose_scale
  have k (y) : (z.rescale c p).R y ≤ (z.rescale c p).R (x/c) := by
    rw [scaled_load,scaled_load,mul_div_cancel₀ _ p.ne']
    exact mul_le_mul_of_nonneg_left (m _) (pow_pos p 6).le
  have g := lower_unit (mul_pos (pow_pos p 4) nn) n k
  rw [scaled_load,mul_div_cancel₀ _ p.ne'] at g
  have d : size (z.rescale c p) (s/c) ≤ 1 := by
    nlinarith [size_sq (z.rescale c p) (s/c),n.le (s/c)]
  rw [scaled_size,mul_div_cancel₀ _ p.ne'] at d
  apply le_of_mul_le_mul_left _ (pow_pos p 6)
  linarith [mul_le_mul_of_nonneg_left d (mul_pos (pow_pos p 4) nn).le]

/-- A universal two-sided estimate for the force coordinates of any
nonconstant periodic orbit. It is invariant under arbitrary rescaling. -/
theorem comparable (nn : 0 < a) (m : ∀ u, z.R u ≤ z.R x) (k : ∀ u, size z u ≤ size z t) :
    a*size z t ≤ 780*z.R x ∧ constants.d^3*z.R x ≤ 8*(a+|b|)*size z t :=
  ⟨stress_upper nn m t,force_upper nn k x⟩

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.Bounded.coeff
#print axioms ClosedSimilarity.Radius.Bounded.keep
#print axioms ClosedSimilarity.Radius.Bounded.work_ge
#print axioms ClosedSimilarity.Radius.Bounded.lower
#print axioms ClosedSimilarity.Radius.lower_unit
#print axioms ClosedSimilarity.Radius.comparable
