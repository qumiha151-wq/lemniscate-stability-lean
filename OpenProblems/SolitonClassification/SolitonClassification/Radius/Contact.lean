import SolitonClassification.Radius.Current

/-! # Large and small local stresses at contact. Homogeneity converts exclusion to a force bound. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

def gain (z : Orbit a b) (h t : ℝ) := z.k t*z.v t-100*h^2*z.D t
def drift (z : Orbit a b) (h t : ℝ) :=
  z.S t-3*z.u t^2+z.k t*z.F t - 100*h^2*(a*z.u t-z.F t^2)

theorem dgain (z : Orbit a b) (h t) :
    HasDerivAt (gain z h) (drift z h t) t :=
  (z.dKv t).sub ((z.dD t).const_mul (100*h^2))

namespace Patch
variable (g : Patch z p h t)
include g

theorem gain_bound (e : |s-t| ≤ h) : |gain z h s| ≤ 4*h^2+h^3/10^8 := by
  apply (abs_sub _ _).trans
  have k := (g.local_spot e).Kv_bound
  have d := product_bound (show |100*h^2| ≤ 100*h^2 by rw [abs_of_nonneg (by positivity)]) (g.current e)
  have r := g.hp
  linarith [mul_le_mul_of_nonneg_right p.tiny (show 0 ≤ h^3 by positivity),pow_pos r 3]

theorem growing (e : s ∈ Icc t (t+h/100)) (q : h = size z t) (l : 10000 ≤ h) :
    h^2/4 ≤ drift z h s := by
  have w := forward e
  have m := g.local_spot w
  have i := g.square w
  have k := g.persistent e q
  have a := mul_le_mul_of_nonneg_left m.au (sq_nonneg h)
  unfold drift
  linarith [(abs_le.mp m.force_product).1,mul_le_mul_of_nonneg_right p.di (sq_nonneg h),
    mul_le_mul_of_nonneg_right l g.hp.le,mul_nonneg (sq_nonneg h) (sq_nonneg (z.F s)),sq_nonneg h]

end Patch

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Patch
variable (g : Patch z p h t)
include g

theorem cannot_grow (q : h = size z t) : h < 10000 := by
  by_contra! l
  obtain ⟨s,k,e⟩ := secant (dgain z h) (show t<t+h/100 by linarith)
  have d := g.growing (Ioo_subset_Icc_self k) q l
  have a := g.gain_bound (s:=t) (by simp [g.hp.le])
  have b := g.gain_bound (s:=t+h/100) (forward (right_mem_Icc.mpr (by linarith)))
  linarith [(abs_le.mp a).1,(abs_le.mp b).2,mul_le_mul_of_nonneg_right d g.hp.le,
    mul_le_mul_of_nonneg_right l (sq_nonneg h),pow_pos g.hp 3]

theorem moderate (q : h = max 1 (size z t)) : h < 10000 := by
  rcases le_total 1 (size z t) with l|l
  · exact g.cannot_grow (q.trans (max_eq_right l))
  · rw [q,max_eq_left l];norm_num

end Patch

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

namespace Patch
variable (g : Patch z p h t)
include g

theorem low_range (m : h < 10000) (l : s ∈ Icc t (t+p.θ/10^5)) :
    |s-t| ≤ h ∧ |z.F s-z.F t| ≤ p.θ/2 := by
  have f (y) (u : y ∈ Icc t (t+p.θ/10^5)) : |y-t| ≤ h := by
    rw [abs_le]; constructor <;> linarith [u.1,u.2,g.one,p.small]
  refine ⟨f s l,?_⟩
  have i := oscillation z.dF l.1 (q:=30000) (by
    intro x v
    have j := g.local_spot (f x ⟨v.1,v.2.trans l.2⟩)
    exact (abs_sub _ _).trans (by linarith [product_bound j.k j.G,j.small_b,p.one]))
  linarith [l.2,p.pos]

theorem low_drop (m : h < 10000) (v : p.θ ≤ |z.F t|) (l : s ∈ Icc t (t+p.θ/10^5)) :
    a*z.u s-z.F s^2 ≤ -p.θ^2/8 := by
  obtain ⟨w,d⟩ := g.low_range m l
  have q : p.θ/2 ≤ |z.F s| := by
    have i := abs_sub (z.F s) (z.F s-z.F t)
    rw [sub_sub_cancel] at i
    linarith
  have k : p.θ^3 ≤ p.θ^2 := by
    linarith [mul_le_mul_of_nonneg_left p.small (sq_nonneg p.θ)]
  nlinarith [p.contact,p.ds,(g.local_spot w).au,p.pos,sq_abs (z.F s),sq_nonneg p.θ]

end Patch

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem Patch.no_contact (g : Patch z p h t) (m : h < 10000) (v : p.θ ≤ |z.F t|) : False := by
  have l : t ≤ t+p.θ/10^5 := by linarith [p.pos]
  have u := growth z.dD l (fun s j => g.low_drop m v j)
  have k := (g.low_range m (right_mem_Icc.mpr l)).1
  have i := (abs_le.mp (g.current k)).1
  have j := (abs_le.mp (g.current (v:=t) (by simp [g.hp.le]))).2
  linarith [mul_lt_mul_of_pos_left m p.ep,p.contact,p.ep]

theorem Small.impossible (g : Small z p H x) : False := by
  obtain ⟨h,t,d,r,k⟩ := g.cones
  exact r.no_contact (k.moderate d) g.large

theorem load_stress (nn : 0 ≤ a) (cap : ∀ s, size z s ≤ H)
    (u : ∀ s, z.R s ≤ 1) (e : z.R x = 1) (v : p.θ ≤ |z.F x|) :
    p.d < (a+|b|)*max 1 H := by
  by_contra! d
  have k : Small z p (max 1 H) x :=
    ⟨nn,le_max_left _ _,fun s => (cap s).trans (le_max_right _ _),u,e,v,d⟩
  exact k.impossible

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem curvature_data (cap : ∀ s, size z s ≤ H) (s) : z.k s^2 ≤ 2*H := by
  have q := size_sq z s
  have w := Orbit.Normalized.u_nn z s
  unfold Orbit.S Orbit.u at q
  nlinarith [size_nn z s,cap s,sq_nonneg (z.v s),sq_nonneg (z.k s)]

theorem load_peak (z : Orbit a b) : ∃ x, ∀ s, z.R s ≤ z.R x :=
  peak (cont z.dR) (fun y => by simp only [Orbit.R,z.pF y,z.pG y]) z.pos

theorem coefficients (cap : ∀ s, size z s ≤ H) (u : ∀ s, z.R s ≤ 1) :
    (a+|b|)^2 ≤ 8*H := by
  obtain ⟨s,t⟩ := peak (cont z.dG) z.pG z.pos
  obtain ⟨x,y⟩ := peak (cont z.dF) z.pF z.pos
  have g : IsLocalMax z.G s := Eventually.of_forall t
  have e : IsLocalMax z.F x := Eventually.of_forall y
  have a0 := g.hasDerivAt_eq_zero (z.dG s)
  have b0 := e.hasDerivAt_eq_zero (z.dF x)
  have p : z.F s^2 ≤ 1 := (le_add_of_nonneg_right (sq_nonneg _)).trans (u s)
  have q : z.G x^2 ≤ 1 := (le_add_of_nonneg_left (sq_nonneg _)).trans (u x)
  have d : a^2 ≤ 2*H := by
    rw [sub_eq_zero.mp a0,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) p).trans (curvature_data cap s)
  have r : b^2 ≤ 2*H := by
    rw [←sub_eq_zero.mp b0,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) q).trans (curvature_data cap x)
  nlinarith [sq_abs b,sq_nonneg (a-|b|)]

theorem at_peak (nn : 0 ≤ a) (cap : ∀ s, size z s ≤ H)
    (u : ∀ s, z.R s ≤ 1) (e : z.R x = 1) (v : p.θ ≤ |z.F x|) :
    p.d^3 ≤ 8*(a+|b|)*H := by
  have d := load_stress nn cap u e v
  have h := p.dp
  have j := add_nonneg nn (abs_nonneg b)
  have i := coefficients cap u
  rcases le_total 1 H with l|l
  · rw [max_eq_right l] at d
    have q := pow_le_one₀ (n:=2) h.le p.one
    linarith [mul_le_mul_of_nonneg_left q h.le]
  rw [max_eq_left l,mul_one] at d
  linarith [pow_le_pow_left₀ h.le d.le 3,mul_le_mul_of_nonneg_left i j]

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

def constants := Parameters.choose (1/(1+10^128)) (by positivity) (by norm_num)

theorem contact_at_max (nn : 0 < a) (u : ∀ s, z.R s ≤ 1) (e : z.R x = 1) :
    constants.θ ≤ |z.F x| := by
  have t : IsLocalMax z.R x := Eventually.of_forall (fun s => (u s).trans_eq e.symm)
  have y := t.hasDerivAt_eq_zero (z.dR x)
  have j : a*z.G x = b*z.F x := by linarith
  have k := congrArg abs j
  rw [abs_mul,abs_mul,abs_of_pos nn] at k
  have m : |z.G x| ≤ 10^128*|z.F x| := by
    apply le_of_mul_le_mul_left _ nn
    linarith [mul_le_mul_of_nonneg_right (z.pitch nn.le) (abs_nonneg (z.F x))]
  have f : 1 ≤ |z.F x|+|z.G x| := by
    unfold Orbit.R at e
    nlinarith [sq_abs (z.F x),sq_abs (z.G x),abs_nonneg (z.F x),abs_nonneg (z.G x)]
  change 1/(1+10^128) ≤ |z.F x|
  rw [div_le_iff₀ (by positivity : 0 < (1:ℝ)+10^128)]
  linarith

theorem positive_load (nn : 0 < a) (m : ∀ s, z.R s ≤ z.R x) : 0 < z.R x := by
  obtain ⟨s,v⟩ := peak (cont z.dG) z.pG z.pos
  have p : IsLocalMax z.G s := Eventually.of_forall v
  have d := p.hasDerivAt_eq_zero (z.dG s)
  have t : z.F s ≠ 0 := by intro j;rw [j] at d;linarith
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero t) (sq_nonneg _)).trans_le (m s)

theorem normalize {y : ℝ} (h : 0 < y) : ∃ c > 0, c^6*y=1 := by
  have a : 1 ≤ max 1 y⁻¹ := le_max_left _ _
  have k := pow_le_pow_right₀ a (show (1:ℕ) ≤ 6 by norm_num)
  rw [pow_one] at k
  obtain ⟨c,p,q⟩ := intermediate_value_Icc (a:=(0:ℝ)) (b:=max 1 y⁻¹)
    (by linarith) (f:=fun u => u^6) (by fun_prop)
    (show y⁻¹ ∈ Icc ((0:ℝ)^6) ((max 1 y⁻¹)^6) from
      ⟨by rw [zero_pow (by decide : (6:ℕ)≠0)];positivity,(le_max_right _ _).trans k⟩)
  change c^6=y⁻¹ at q
  refine ⟨c,lt_of_le_of_ne p.1 ?_,by rw [q,inv_mul_cancel₀ h.ne']⟩
  intro j
  subst c
  norm_num at q
  linarith

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem scaled_size (z : Orbit a b) (c : ℝ) (u : 0 < c) (s) :
    size (z.rescale c u) s = c^2*size z (c*s) := by
  apply (pow_left_inj₀ (size_nn _ _) (mul_nonneg (sq_nonneg _) (size_nn _ _))
    (by decide : (2:ℕ) ≠ 0)).mp
  rw [size_sq,mul_pow,size_sq,Orbit.rescale_S]
  ring

theorem scaled_load (z : Orbit a b) (c : ℝ) (u : 0 < c) (s) :
    (z.rescale c u).R s = c^6*z.R (c*s) := by
  simp only [Orbit.R,Orbit.rescale]
  ring

theorem force_upper (nn : 0 < a) (cap : ∀ s, size z s ≤ H) (s : ℝ) :
    constants.d^3*z.R s ≤ 8*(a+|b|)*H := by
  obtain ⟨x,m⟩ := load_peak z
  obtain ⟨c,u,e⟩ := normalize (positive_load nn m)
  have q (t) : (z.rescale c u).R t ≤ 1 := by
    rw [scaled_load]
    exact (mul_le_mul_of_nonneg_left (m _) (by positivity : 0 ≤ c^6)).trans_eq e
  have v (t) : size (z.rescale c u) t ≤ c^2*H := by
    rw [scaled_size];exact mul_le_mul_of_nonneg_left (cap _) (sq_nonneg _)
  have l : (z.rescale c u).R (x/c) = 1 := by rw [scaled_load,mul_div_cancel₀ _ u.ne',e]
  have r := mul_pos (pow_pos u 4) nn
  have d := at_peak r.le v q l (contact_at_max r q l)
  rw [abs_mul,abs_of_pos (pow_pos u 4)] at d
  apply le_of_mul_le_mul_left _ (pow_pos u 6)
  have g := mul_le_mul_of_nonneg_left (q (s/c)) (pow_pos constants.dp 3).le
  rw [scaled_load,mul_div_cancel₀ _ u.ne'] at g
  linarith

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.Patch.growing
#print axioms ClosedSimilarity.Radius.Patch.moderate
#print axioms ClosedSimilarity.Radius.Patch.low_drop
#print axioms ClosedSimilarity.Radius.Small.impossible
#print axioms ClosedSimilarity.Radius.load_stress
#print axioms ClosedSimilarity.Radius.at_peak
#print axioms ClosedSimilarity.Radius.contact_at_max
#print axioms ClosedSimilarity.Radius.normalize
#print axioms ClosedSimilarity.Radius.force_upper
