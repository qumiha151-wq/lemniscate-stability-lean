import SolitonClassification.ImageRigidity.Contact

/-! # The maximal ellipse and the two-pair bound -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

open Physical Curve Bernoulli
variable {Z : ℝ → Point} {s t b : ℝ} {c : Curve}

theorem span_bound :
    ∃ η > 0, ∀ ⦃Z s t⦄, law 0 Z → inside η Z → Passage Z s t → span s t ≤ 4*P := by
  obtain ⟨η,r,k⟩ := prepare one_pos
  refine ⟨η,r,?_⟩
  intro Z s t h u l
  have z := l.move
  obtain ⟨a,_,_⟩ := k 0 (translated Z s) (h.shift s) (fun x => u (s+x))
  obtain ⟨C,m⟩ := a.based z.positive z.start.1
  have y := C.shape
  rw [m] at y
  have w : t-s = C.S P := z.endpoint y.1 y.2.2.2.2 y.2.2.2.1
  obtain ⟨x,_,e⟩ := secant C.ds pos
  have j : (nu 0 (translated Z s (C.S x)))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (a.nu_pos _)]
    linarith [a.low (C.S x)]
  unfold span
  linarith [mul_le_mul_of_nonneg_right j pos.le]

theorem large_radius (h : c.Profile b) (p : c.closes) (m : inside 1 c.support) :
    ∃ s, 1/9 ≤ radius c s := by
  obtain ⟨L,l,e⟩ := p
  have q := (repeated h e).2.2.2
  obtain ⟨s,v⟩ := peak (continuous_iff_continuousAt.mpr
    (fun x => (h.dT x).continuousAt)) q l
  have t : IsLocalMax c.tangential s := Eventually.of_forall v
  have r := t.hasDerivAt_eq_zero (h.dT s)
  have k : c.k s ^ 2 ≤ 9 := by
    rw [←(recover c s).1,mul_pow,amplitude,div_pow,mul_pow,root_sq]
    linarith [(energy_bounds (m s)).2.2]
  have y : (c.k s*c.normal s)^2 = 1 := by rw [show c.k s*c.normal s = -1 by linarith];norm_num
  rw [mul_pow] at y
  refine ⟨s,?_⟩
  linarith [mul_le_mul_of_nonneg_right k (sq_nonneg (c.normal s)),
    radius_id h s,sq_nonneg (c.tangential s)]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve Physical Real

def ellipse (p : ℝ × ℝ) := p.1^2+2*p.2^2
def major (p : ℝ × ℝ) := p.2^2 < p.1^2

variable {c : Curve} {s t b : ℝ}

theorem ellipse_peak (h : c.Profile b) (p : c.closes)
    (u : inside 1 c.support) (m : confined c Jet.tol) :
    ∃ s, major (c.position s) ∧ ∀ x, ellipse (c.position x) ≤ ellipse (c.position s) := by
  obtain ⟨t,y⟩ := large_radius h p u
  obtain ⟨L,l,q⟩ := p
  have a : Continuous c.x := continuous_iff_continuousAt.mpr fun s => (h.dx s).continuousAt
  have d : Continuous c.y := continuous_iff_continuousAt.mpr fun s => (h.dy s).continuousAt
  have w : Continuous (fun s => ellipse (c.position s)) := by unfold ellipse position;fun_prop
  obtain ⟨s,k⟩ := peak w (fun r => congrArg ellipse (q r)) l
  refine ⟨s,?_,k⟩
  have e := k t
  simp only [ellipse,position] at e
  have z : 1/18 ≤ radius c s := by
    unfold radius at *
    linarith [sq_nonneg (c.x s),sq_nonneg (c.y t)]
  have i := (abs_le.mp (m s)).2
  unfold Jet.tol quartic at i
  simp only [major,position]
  nlinarith

theorem ellipse_pair (p : ℝ × ℝ) (a : ℝ) :
    ellipse (rotate a p) + ellipse (rotate (-a) p) - 2*ellipse p =
      2*sin a^2*(p.1^2-p.2^2) := by
  simp only [ellipse,rotate,sin_neg,cos_neg]
  linear_combination 2*(p.1^2+2*p.2^2)*cos_sq_add_sin_sq a

theorem ellipse_angle {p : ℝ × ℝ} {a : ℝ} (v : major p)
    (j : ellipse (rotate a p) ≤ ellipse p)
    (k : ellipse (rotate (-a) p) ≤ ellipse p) : aligned (2*a) := by
  have w : 2*sin a^2*(p.1^2-p.2^2) ≤ 0 := by
    rw [←ellipse_pair]; linarith
  have m : sin a^2 ≤ 0 := by
    have q : 0 < p.1^2-p.2^2 := sub_pos.mpr v
    linarith [nonpos_of_mul_nonpos_left w q]
  apply (cos_eq_one_iff _).mp
  rw [cos_two_mul]
  linarith [sq_nonneg (sin a),cos_sq_add_sin_sq a]

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve Physical Real
variable {c : Curve} {s t : ℝ}

theorem after_pair (h : c.Profile 0) (p : Passage c.support s t) (x) :
    c.position (x+span s t) = rotate (alpha c.support s t) (c.position x) := by
  obtain ⟨a,m⟩ := h.drawn
  have z := angle_multiple h.original p x a 1
  rw [Nat.cast_one,one_mul,one_mul] at z
  have d := congrArg (fun f : Curve => f.position (x+span s t)) m
  have e := congrArg (fun f : Curve => f.position x) m
  change c.position (x+span s t) = (draw c.support a).position (x+span s t) at d
  change c.position x = (draw c.support a).position x at e
  rw [d,e,rotated,rotated,←rotate_sum,←eq_add_of_sub_eq z]
  simp only [coords,p.period h.original x]

theorem before_pair (h : c.Profile 0) (p : Passage c.support s t) (x) :
    c.position (x-span s t) = rotate (-alpha c.support s t) (c.position x) := by
  have e := after_pair h p (x-span s t)
  rw [sub_add_cancel] at e
  conv_rhs => rw [e,←rotate_sum,neg_add_cancel]
  simp [rotate]

theorem two_pairs (h : c.Profile 0) (e : c.closes) (p : Passage c.support s t)
    (u : inside 1 c.support) (m : confined c Jet.tol) :
    Function.Periodic c.position (2*span s t) := by
  obtain ⟨x,d,r⟩ := ellipse_peak h e u m
  have i := r (x+span s t)
  have j := r (x-span s t)
  rw [after_pair h p] at i
  rw [before_pair h p] at j
  have q := ellipse_angle d i j
  apply (h.period_iff p (mul_pos two_pos p.span_pos).le).mpr
  exact ⟨2,by norm_num,by simpa only [Nat.cast_ofNat] using q⟩

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

open Curve Physical Bernoulli

theorem smaller {a d : ℝ} {Z} (p : inside a Z) (h : a ≤ d) : inside d Z :=
  fun s => (p s).trans_le h

/-- Isolation by a scalar error on positions only. No tangent controls
or a priori upper bounds on period or on angular velocity appear. -/
theorem quartic_isolation :
    ∃ δ > 0, ∀ ⦃c : Curve⦄ ⦃b⦄, c.Profile b → c.closes → confined c δ →
      b = 0 ∧ c.bernoulli := by
  obtain ⟨d,p,v⟩ := Curve.capped (mul_pos (by norm_num : (0:ℝ) < 8) Bernoulli.pos)
  obtain ⟨r,a,f⟩ := span_bound
  obtain ⟨j,m,_,e,_⟩ := local_classification
  let η := min (min d r) (min j 1)
  have l : 0 < η := lt_min (lt_min p a) (lt_min m one_pos)
  obtain ⟨ε,k,u⟩ := recover_support l
  refine ⟨min ε Jet.tol,lt_min k (by unfold Jet.tol;norm_num),?_⟩
  intro c b h g i
  have t := u h g (fun s => (i s).trans (min_le_left _ _))
  have y : inside (min d r) c.support := smaller t (min_le_left _ _)
  have z : inside (min j 1) c.support := smaller t (min_le_right _ _)
  obtain ⟨w,s,x,n⟩ := e h (smaller z (min_le_left _ _))
  subst b
  have o := f h.original (smaller y (min_le_right _ _)) n.passage
  have q := two_pairs h g n.passage (smaller z (min_le_right _ _))
    (fun s => (i s).trans (min_le_right _ _))
  exact v h (smaller y (min_le_left _ _)) (mul_pos two_pos n.passage.span_pos) (by linarith) q

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.span_bound
#print axioms ClosedSimilarity.ImageRigidity.large_radius
#print axioms ClosedSimilarity.ImageRigidity.ellipse_peak
#print axioms ClosedSimilarity.ImageRigidity.ellipse_angle
#print axioms ClosedSimilarity.ImageRigidity.two_pairs
#print axioms ClosedSimilarity.ImageRigidity.quartic_isolation
