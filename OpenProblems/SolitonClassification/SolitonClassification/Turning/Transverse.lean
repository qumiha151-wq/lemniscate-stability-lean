import SolitonClassification.Turning.Shape

/-! # Transversality controls the direction of crossing -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem nonlinearity {u : ℝ} (p : -1.38 ≤ u) : 0.72*u-u^3/2 ≤ 0.34 := by
  linarith only [p,mul_nonneg (sq_nonneg (u-0.693)) (show 0 ≤ u+1.386 by linarith)]

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem differential {s : ℝ} (p : |s| ≤ 0.55) (h : k s=0)
    (t : ℝ) (i : t ∈ Icc (0:ℝ) 1.1) :
    cubic 1.1 t*(a (s+t)+(-1)*a (s-t)) ≤
      cubic 1.1 t*(residual k a (s+t)+(-1)*residual k a (s-t))+0.68*cubic 1.1 t := by
  have q := z.sides p h i.1 i.2
  rw [mul_comm (0.68:ℝ),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (cub_pos (by norm_num) i.1)
  unfold residual force
  linarith only [nonlinearity q.1,nonlinearity q.2]

theorem correction {s : ℝ} (p : |s| ≤ 0.55) (h : k s=0) :
    sample 1.1 (-1) (cubic 1.1) a s ≤ 6.62 := by
  have c := z.ca
  have r := residual_c z.ck c
  have u := cc 1.1
  have i : Continuous (fun t =>
      cubic 1.1 t*(a (s+t)+(-1)*a (s-t))) := by fun_prop
  have j : Continuous (fun t =>
      cubic 1.1 t*(residual k a (s+t)+(-1)*residual k a (s-t))) := by fun_prop
  have d := u.const_mul (0.68:ℝ)
  have e := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1.1)
    (i.intervalIntegrable _ _) ((j.fun_add d).intervalIntegrable _ _) (z.differential p h)
  rw [intervalIntegral.integral_add (j.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (0.68:ℝ),cubic_area] at e
  have f := (abs_le.mp (z.long_stress s)).2
  unfold sample at f ⊢
  linarith only [e,f]

end Near

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Uniform transversality at every zero in the first window. -/
theorem Near.cross {k v a : ℝ → ℝ} (z : Near k v a) {s : ℝ}
    (p : |s| ≤ 0.55) (h : k s=0) : 0.01 < v s := by
  have i := z.odd_window 1.1 s
  linarith only [z.long_lower s p,z.correction p h,i]

theorem raw_flip (f : ℝ → ℝ) : raw (fun t => -f t) = raw f := by
  unfold raw; simp only [neg_sq]

theorem period_shift {k : ℝ → ℝ} (p : Function.Periodic k tau) (s : ℝ) :
    Function.Periodic (fun t => k (t+s)) tau := by
  intro t;dsimp only;rw [add_right_comm,p (t+s)]

theorem deriv_shift {k v : ℝ → ℝ} (d : ∀ t, HasDerivAt k (v t) t) (s t : ℝ) :
    HasDerivAt (fun x => k (x+s)) (v (t+s)) t := by
  apply ((d (t+s)).comp t ((hasDerivAt_id' t).add_const s)).congr_deriv
  ring

theorem Jet.shift {k v a : ℝ → ℝ} (z : Jet k v a) (s : ℝ) :
    Jet (fun t => k (t+s)) (fun t => v (t+s)) (fun t => a (t+s)) :=
  ⟨period_shift z.pk s,deriv_shift z.dk s,deriv_shift z.dv s,
    z.ca.comp (continuous_id'.add continuous_const)⟩

theorem Jet.flip {k v a : ℝ → ℝ} (z : Jet k v a) :
    Jet (fun t => -k t) (fun t => -v t) (fun t => -a t) :=
  ⟨z.pk.comp Neg.neg,fun t => (z.dk t).neg,fun t => (z.dv t).neg,z.ca.neg⟩

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem opposite : Near (fun t => -k (t+π)) (fun t => -v (t+π)) (fun t => -a (t+π)) := by
  refine ⟨(z.toJet.shift π).flip,?_,?_⟩
  · have e : (fun t => -k (t+π)-wave t)=(fun t => -(k (t+π)-wave (t+π))) := by
      funext t; rw [wave_pi];ring
    rw [e,raw_flip (fun t => k (t+π)-wave (t+π)),raw_shift z.jet.pk π]
    exact z.fit
  · have e : residual (fun t => -k (t+π)) (fun t => -a (t+π))=
        fun t => -residual k a (t+π) := by
      funext t;unfold residual force;ring
    rw [e,raw_flip (fun t => residual k a (t+π)),raw_shift z.pr]
    exact z.stress

theorem down {s : ℝ} (p : |s-π| ≤ 0.55) (h : k s=0) : v s < -0.01 := by
  have r := z.opposite.cross p (by simp only [sub_add_cancel,h,neg_zero])
  rw [sub_add_cancel] at r
  linarith

end Near

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem directed {f : ℝ → ℝ} {x y : ℝ} (c : Continuous f)
    (u : ∀ t ∈ Icc x y, f t=0 → 0 < deriv f t)
    (lt : x < y) (px : 0 ≤ f x) : 0 < f y := by
  obtain ⟨a,xa,ay,pa⟩ : ∃ a, x ≤ a ∧ a < y ∧ 0 < f a := by
    rcases px.eq_or_lt with e|e
    · have p := eventually_nhdsWithin_sign_eq_of_deriv_pos
        (u x (left_mem_Icc.mpr lt.le) e.symm) e.symm
      have i : ∀ᶠ t in 𝓝[>] x,t ∈ Ioo x y := Ioo_mem_nhdsGT lt
      obtain ⟨t,h,b⟩ := (i.and (p.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t,h.1.le,h.2,sign_eq_one_iff.mp (b.trans (sign_eq_one_iff.mpr (sub_pos.mpr h.1)))⟩
    · exact ⟨x,le_rfl,lt,e⟩
  by_contra! py
  let Z := Icc a y ∩ {t | f t=0}
  have k : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  have n : Z.Nonempty := by
    obtain ⟨t,h,b⟩ := intermediate_value_Icc' ay.le c.continuousOn
      (show (0:ℝ) ∈ Icc (f y) (f a) from ⟨py,pa.le⟩)
    exact ⟨t,h,b⟩
  obtain ⟨m,⟨⟨am,my⟩,z⟩,low⟩ := k.exists_isLeast n
  change f m=0 at z
  have r : a < m := lt_of_le_of_ne am (by rintro rfl;linarith)
  have p := eventually_nhdsWithin_sign_eq_of_deriv_pos (u m ⟨xa.trans am,my⟩ z) z
  have i : ∀ᶠ t in 𝓝[<] m,t ∈ Ioo a m := Ioo_mem_nhdsLT r
  obtain ⟨t,h,b⟩ := (i.and (p.filter_mono nhdsWithin_le_nhds)).exists
  have q := sign_eq_neg_one_iff.mp (b.trans (sign_eq_neg_one_iff.mpr (sub_neg.mpr h.2)))
  obtain ⟨w,hw,zw⟩ := intermediate_value_Icc' h.1.le c.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f a) from ⟨q.le,pa.le⟩)
  exact (hw.2.trans_lt h.2).not_ge (low (show w ∈ Z from ⟨⟨hw.1,hw.2.trans (h.2.le.trans my)⟩,zw⟩))

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

structure Mark (k v : ℝ → ℝ) (s : ℝ) : Prop where
  loc : s ∈ Ioo (-0.55) 0.55
  zero : k s=0
  slope : 0.01 < v s
  left : ∀ t, -0.55 ≤ t → t < s → k t < 0
  right : ∀ t, s < t → t ≤ 0.55 → 0 < k t

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem from_zero {x y : ℝ} (l : -0.55 ≤ x) (r : y ≤ 0.55)
    (lt : x < y) (h : 0 ≤ k x) : 0 < k y := by
  apply directed z.ck _ lt h
  intro t i e
  rw [(z.dk t).deriv]
  exact lt_trans (by norm_num) (z.cross (abs_le.mpr ⟨l.trans i.1,i.2.trans r⟩) e)

theorem mark : ∃ l, Mark k v l := by
  have p : k (-0.55) < 0 := by
    have h := (abs_le.mp (z.point (-0.55))).2
    rw [wave_neg] at h
    linarith only [strong_mark,h]
  have q := z.plateau_plus (t:=0.55) le_rfl (by linarith [pi_gt_three])
  obtain ⟨s,i,e⟩ := intermediate_value_Icc (by norm_num : (-0.55:ℝ) ≤ 0.55) z.ck.continuousOn
    (show (0:ℝ) ∈ Icc (k (-0.55)) (k 0.55) from ⟨p.le,q.le⟩)
  have l := lt_of_le_of_ne i.1 (by rintro rfl;linarith)
  have r := lt_of_le_of_ne i.2 (by rintro rfl;linarith)
  refine ⟨s,⟨⟨l,r⟩,e,z.cross (abs_le.mpr i) e,?_,?_⟩⟩
  · intro t a b
    by_contra! h
    exact e.not_gt (z.from_zero a i.2 b h)
  · intro t a b
    exact z.from_zero i.1 b a e.ge

end Near

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.nonlinearity
#print axioms ClosedSimilarity.Turning.Near.correction
#print axioms ClosedSimilarity.Turning.Near.cross
#print axioms ClosedSimilarity.Turning.Jet.shift
#print axioms ClosedSimilarity.Turning.Jet.flip
#print axioms ClosedSimilarity.Turning.Near.opposite
#print axioms ClosedSimilarity.Turning.Near.down
#print axioms ClosedSimilarity.Turning.directed
#print axioms ClosedSimilarity.Turning.Near.mark
