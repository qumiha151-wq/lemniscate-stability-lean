import SolitonClassification.Decay.Weight

/-! # An extremum argument on an arbitrary periodic superlevel set. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m

theorem k_small : w*|z.k s| ≤ z.h s^2*z.Y s := by
  linarith [mul_le_mul_of_nonneg_left (z.k_le s) z.wp.le,
    mul_le_mul_of_nonneg_right m.first m.hp.le,
    mul_le_mul_of_nonneg_left (z.hY s) (sq_nonneg (z.h s)),mul_pos z.wp m.hp]
theorem D_bound : |z.D s| ≤ 3*z.h s^2*z.Y s := by
  have l : |w*z.k s| ≤ z.h s^2*z.Y s := by rw [abs_mul,abs_of_pos z.wp];exact m.k_small
  rw [D,mul_assoc]
  apply (abs_sub _ _).trans
  linarith [z.A_le s,product_bound z.t_le l]
theorem C_bound : |z.C s| ≤ 3*z.h s^2*z.Y s := by
  have l : |w*z.k s| ≤ z.h s^2*z.Y s := by rw [abs_mul,abs_of_pos z.wp];exact m.k_small
  rw [C,mul_assoc]
  apply (abs_sub _ _).trans
  linarith [z.E_le s,product_bound z.a_le l]

theorem angular_bound : |z.angular s| ≤ 7*z.h s*z.Y s := by
  rw [angular,abs_div,abs_of_pos m.hp,div_le_iff₀ m.hp]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  have e : |w*z.M s| ≤ z.h s^2*z.Y s := m.perturbation _ _
  linarith [product_bound z.t_le m.D_bound,product_bound z.a_le m.C_bound]
end Zone

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m

theorem Q_bound : |z.Q s| ≤ 4*z.h s*z.Y s := by
  have i : |w*α*z.V s/(3*z.h s^2)| ≤ z.h s^2*z.Y s := by
    rw [abs_div,abs_of_pos (by have := m.hp;positivity : 0 < 3*z.h s^2),
      div_le_iff₀ (by have := m.hp;positivity : 0 < 3*z.h s^2)]
    have j := product_bound (product_bound (le_refl |w|) z.a_le) (z.V_le s)
    rw [abs_of_pos z.wp] at j
    linarith [mul_le_mul_of_nonneg_right m.first (pow_pos m.hp 3).le,
      mul_le_mul_of_nonneg_left (z.hY s) (pow_pos m.hp 4).le,mul_pos z.wp (pow_pos m.hp 3)]
  rw [Q,abs_div,abs_of_pos m.hp,div_le_iff₀ m.hp]
  apply (abs_add_le _ _).trans
  linarith [m.D_bound]

theorem W_bound : |z.W s| ≤ 8*z.h s*z.Y s := by
  have v : |θ/100| ≤ 1/100 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)]
    linarith [z.t_le]
  apply (abs_sub _ _).trans
  linarith [m.angular_bound,product_bound v m.Q_bound,mul_pos m.hp m.yp]
end Zone

theorem boundary (m : z.Scale τ) (e : z.h s=τ) :
    |z.total τ s| ≤ 10*τ*Radius.B^2 := by
  have q : |z.adjust τ s| ≤ 2*Radius.B^2 := by
    have v := product_bound (z.weight_bound s) (z.angle_le τ s)
    unfold adjust
    linarith [pow_le_pow_left₀ (z.Ynn s) (z.YB s) 2]
  have l := (m.zone e.ge).W_bound
  rw [e] at l
  have d : z.Y s ≤ Radius.B^2 := (z.YB s).trans (by nlinarith [Radius.B_large])
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos m.pos]
  linarith [mul_le_mul_of_nonneg_left q m.pos.le,mul_le_mul_of_nonneg_left d m.pos.le]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

/-- A bound at the edge of a periodic superlevel set propagates to
its interior if the derivative of the test has no zero there. -/
theorem edge {L τ B x : ℝ} {h f f' : ℝ → ℝ}
    (p : 0 < L) (u : Continuous h) (r : Function.Periodic h L) (q : Function.Periodic f L)
    (d : ∀ s, τ ≤ h s → HasDerivAt f (f' s) s) (v : ∀ s, τ < h s → f' s ≠ 0)
    (c : ∀ s, h s = τ → f s ≤ B) (l : τ ≤ h x) : f x ≤ B := by
  let S := Icc 0 L ∩ {s | τ ≤ h s}
  have a : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const u)
  have localize (s) (i : τ ≤ h s) : ∃ t ∈ S, f s = f t := by
    have y : Function.Periodic (fun z => (h z,f z)) L := fun z => Prod.ext (r z) (q z)
    obtain ⟨t,m,j⟩ := y.exists_mem_Ico p s 0
    rw [zero_add] at m
    exact ⟨t,⟨Ico_subset_Icc_self m,i.trans_eq (congrArg Prod.fst j)⟩,congrArg Prod.snd j⟩
  obtain ⟨t,b,_⟩ := localize x l
  have k : ContinuousOn f S := fun y i => (d y i.2).continuousAt.continuousWithinAt
  obtain ⟨y,i,j⟩ := a.exists_isMaxOn (nonempty_of_mem b) k
  have e (s) (m : τ ≤ h s) : f s ≤ f y := by
    obtain ⟨t,i,h⟩ := localize s m
    exact h.trans_le (j i)
  have g : h y=τ := by
    by_contra hh
    have z : τ < h y := lt_of_le_of_ne i.2 (Ne.symm hh)
    have w : IsLocalMax f y := by
      filter_upwards [u.continuousAt.eventually (lt_mem_nhds z)] with s b
      exact e s (le_of_lt b)
    exact v y z (w.hasDerivAt_eq_zero (d y i.2))
  exact (e x l).trans (c y g)

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

namespace Scale
variable {z : Track w α θ} (m : z.Scale τ)
include m
theorem envelope (l : τ ≤ z.h s) : |z.total τ s| ≤ 10*τ*Radius.B^2 := by
  have d (x) (h : τ ≤ z.h x) := z.dtotal m.pos (m.zone h).hp
  have j (x) (h : τ < z.h x) := (m.strict h.le).ne
  rw [abs_le]
  constructor
  · apply neg_le.mp
    exact edge z.pos z.hcont z.ph (f:=fun y => -z.total τ y)
      (f':=fun y => -z.totalRate τ y) (fun y => by simp only [z.total_periodic τ y])
      (fun y a => (d y a).neg) (fun y a => neg_ne_zero.mpr (j y a))
      (fun y a => (neg_le_abs _).trans (z.boundary m a)) l
  exact edge z.pos z.hcont z.ph (z.total_periodic τ) d j
    (fun y a => (le_abs_self _).trans (z.boundary m a)) l
end Scale

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem stress_speed (s) : |w*(2*z.v s*z.F s)| ≤ 2*w*Radius.B := by
  have l : |z.v s| ≤ 1 := (z.v_le s).trans (pow_le_one₀ (z.hnn s) (z.h1 s))
  have v := product_bound l ((z.F_le s).trans (z.YB s))
  rw [mul_assoc 2,abs_mul,abs_of_pos z.wp,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left v z.wp.le]

theorem plateau (i : z.S s = 1) (l : t ∈ Icc s (s+1/(4*w*Radius.B))) :
    1/2 ≤ z.h t := by
  have q : 0 < 4*w*Radius.B := by have := z.wp;have := Radius.B_pos;positivity
  have k := oscillation z.dS l.1 (q:=2*w*Radius.B) (fun y _ => z.stress_speed y)
  have e : (t-s)*(4*w*Radius.B) ≤ 1 := (le_div_iff₀ q).mp (by linarith [l.2])
  have u : 1/2 ≤ z.h t^4 := by rw [z.h4];linarith [(abs_le.mp k).1]
  by_contra! m
  linarith [pow_le_pow_left₀ (z.hnn t) m.le 4]

namespace Scale
variable {z : Track w α θ} (m : z.Scale τ)
include m

theorem loss (i : z.S s = 1) :
    g α θ ≤ 160*τ*Radius.B^3 := by
  let t := s+1/(4*w*Radius.B)
  have q : 0 < 4*w*Radius.B := by have := z.wp;have := Radius.B_pos;positivity
  have l : s < t := lt_add_of_pos_right _ (one_div_pos.mpr q)
  have r (y) (h : y ∈ Icc s t) : τ ≤ z.h y := by linarith [m.one,z.plateau i h]
  have a : DifferentiableOn ℝ (z.total τ) (Icc s t) := fun y h =>
    (z.dtotal m.pos (m.zone (r y h)).hp).differentiableAt.differentiableWithinAt
  obtain ⟨y,h,d⟩ := exists_deriv_eq_slope (z.total τ) l a.continuousOn
    (a.mono Ioo_subset_Icc_self)
  have c := Ioo_subset_Icc_self h
  have v := r y c
  rw [(z.dtotal m.pos (m.zone v).hp).deriv,show t-s=1/(4*w*Radius.B) by unfold t;ring,
    one_div,div_inv_eq_mul] at d
  have o := (abs_le.mp (m.envelope (r s (left_mem_Icc.mpr l.le)))).2
  have n := (abs_le.mp (m.envelope (r t (right_mem_Icc.mpr l.le)))).1
  apply le_of_mul_le_mul_left _ z.wp
  linarith [m.decrease v,mul_le_mul_of_nonneg_left (z.plateau i c) (mul_pos z.wp z.gp).le,
    mul_le_mul_of_nonneg_right (sub_le_sub o n) q.le]
end Scale

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.Track.Zone.angular_bound
#print axioms ClosedSimilarity.Decay.Track.Zone.W_bound
#print axioms ClosedSimilarity.Decay.Track.boundary
#print axioms ClosedSimilarity.Decay.edge
#print axioms ClosedSimilarity.Decay.Track.Scale.envelope
#print axioms ClosedSimilarity.Decay.Track.plateau
#print axioms ClosedSimilarity.Decay.Track.Scale.loss
