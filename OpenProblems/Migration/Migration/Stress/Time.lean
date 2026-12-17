import Migration.Stress.Closed

/-! Time primitives and a rational barrier for quadratic growth. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

theorem endpoint_le {a b : ℝ} {G : ℝ → ℝ} (hab : a ≤ b)
    (cg : ContinuousOn G (Icc a b))
    (dg : ∀ t ∈ Ioo a b, ∃ v ≤ (0:ℝ), HasDerivAt G v t) :
    G b ≤ G a := by
  have anti : AntitoneOn G (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) cg
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,_,d⟩ := dg x hx
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,hv,d⟩ := dg x hx
      rwa [d.deriv]
  exact anti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- Scalar comparison for a time primitive. There is no assumption about
differentiability of the maximizer. The velocity v is allowed to be negative. -/
theorem cubic_primitive {a b : ℝ} {E G : ℝ → ℝ} (hab : a ≤ b)
    (ce : ContinuousOn E (Icc a b)) (cg : ContinuousOn G (Icc a b))
    (d : ∀ t ∈ Ioo a b, ∃ D v : ℝ, HasDerivAt E (-D) t ∧ HasDerivAt G v t ∧
      0 ≤ E t*D ∧ v^3 ≤ 24*E t*D) :
    (G b-G a)^3 ≤ 12*(b-a)^2*(E a^2-E b^2) := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  have est (c : ℝ) (hc : 0 ≤ c) :
      3*c^2*(G b-G a) ≤ 2*c^3*(b-a)+12*(E a^2-E b^2) := by
    let H := fun t => 3*c^2*G t - 2*c^3*t + 12*(E t)^2
    have ch : ContinuousOn H (Icc a b) := ((continuousOn_const.mul cg).sub
      (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul (ce.pow 2))
    have hh := endpoint_le hab ch (by
      intro t ht
      obtain ⟨D,v,e,g,nn,u⟩ := d t ht
      refine ⟨3*c^2*v - 2*c^3 + 12*(2*E t*(-D)),?_,?_⟩
      · rcases le_total v 0 with hv|hv
        · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hv,
            pow_nonneg hc 3,nn]
        · linarith only [u,mul_nonneg (sq_nonneg (v-c)) (show 0 ≤ v+2*c by positivity)]
      · apply (((g.const_mul (3*c^2)).sub ((hasDerivAt_id t).const_mul (2*c^3))).add
          ((e.pow 2).const_mul 12)).congr_deriv
        norm_num)
    unfold H at hh
    linarith only [hh]
  rcases le_or_gt (G b-G a) 0 with lo | lo
  · have w := est 0 le_rfl
    have e : 0 ≤ E a^2-E b^2 := by linarith only [w]
    exact (show (G b-G a)^3 ≤ 0 by
      rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) lo).trans (by positivity)
  have dt := sub_pos.mpr h
  have u := est ((G b-G a)/(b-a)) (by positivity)
  field_simp at u
  linarith only [u]

/-- Application to arbitrary smooth families with the free energy law. -/
theorem integrated_peak {a b : ℝ} {p : ℝ → Jet} {L : ℝ → ℝ} {y : ℝ → ℝ} (hab : a ≤ b)
    (hl : ∀ t ∈ Ioo a b, Loop (p t) (L t))
    (ce : ContinuousOn (fun t => (p t).energy (L t)) (Icc a b))
    (de : ∀ t ∈ Ioo a b, HasDerivAt (fun u => (p u).energy (L u)) (-(p t).diss (L t)) t)
    (cy : Continuous y)
    (hy : ∀ t ∈ Ioo a b, ∃ s, y t ≤ (p t).k s ^ 2) :
    (∫ t in a..b, y t)^3 ≤ 12*(b-a)^2*((p a).energy (L a)^2-(p b).energy (L b)^2) := by
  let G := fun t => ∫ u in a..t, y u
  have dg (t : ℝ) : HasDerivAt G (y t) t :=
    intervalIntegral.integral_hasDerivAt_right (cy.intervalIntegrable ..)
      (cy.stronglyMeasurableAtFilter _ _) cy.continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have u := cubic_primitive hab ce cg.continuousOn (by
    intro t ht
    obtain ⟨s,hs⟩ := hy t ht
    have z := hl t ht
    refine ⟨(p t).diss (L t),y t,de t ht,dg t,mul_nonneg z.E z.D,?_⟩
    have h := z.closed s
    rw [show |(p t).k s|^6=(|(p t).k s|^2)^3 by ring,sq_abs] at h
    rcases le_total 0 (y t) with w | w
    · exact (pow_le_pow_left₀ w hs 3).trans h
    · exact (show y t^3 ≤ 0 by
        rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) w).trans
        ((pow_nonneg (sq_nonneg _) 3).trans h))
  simpa only [G,intervalIntegral.integral_same,sub_zero] using u

end

section

open Real MeasureTheory
open scoped Interval

/-- A short-time Riccati estimate with the exact pole of a rational
upper barrier. Only interior derivatives are used. -/
theorem rational_barrier {S A B : ℝ} {Y : ℝ → ℝ}
    (hs : 0 ≤ S) (ha : 0 < A) (hb : 0 ≤ B)
    (cy : ContinuousOn Y (Icc 0 S)) (ny : ∀ t ∈ Icc 0 S, 0 ≤ Y t)
    (dy : ∀ t ∈ Ioo 0 S, ∃ v, HasDerivAt Y v t ∧ v ≤ (A+B*Y t)*Y t)
    (ts : A*S ≤ 1) :
    (1-(A+B*Y 0)*S)*Y S ≤ Y 0 := by
  have pos (t : ℝ) (ht : t ∈ Icc 0 S) : 0 < A+B*Y t :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb (ny t ht))
  let Z := fun t => (1-A*t)*(Y t/(A+B*Y t))
  have cz : ContinuousOn Z (Icc 0 S) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      (cy.div (continuousOn_const.add (continuousOn_const.mul cy)) (fun t ht => (pos t ht).ne'))
  have dz (t : ℝ) (ht : t ∈ Ioo 0 S) : ∃ v ≤ 0, HasDerivAt Z v t := by
    obtain ⟨v,d,h⟩ := dy t ht
    have n := ny t (Ioo_subset_Icc_self ht)
    have e := pos t (Ioo_subset_Icc_self ht)
    have f : 0 ≤ 1-A*t := by linarith only [ts,mul_le_mul_of_nonneg_left ht.2.le ha.le]
    have d1 := d.div ((d.const_mul B).const_add A) e.ne'
    have d2 := (((hasDerivAt_id t).const_mul A).const_sub 1).mul d1
    refine ⟨_,?_,d2⟩
    simp only [id_eq,mul_one,Pi.div_apply]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ A*(1-A*t) by positivity),
      show 0 ≤ A^2*t*Y t*(A+B*Y t) from mul_nonneg (mul_nonneg
        (mul_nonneg (sq_nonneg _) ht.1.le) n) e.le]
  have h := endpoint_le hs cz dz
  unfold Z at h
  have p := pos S ⟨hs,le_rfl⟩
  have q := pos 0 ⟨le_rfl,hs⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ p q] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

theorem double_initial {S A B : ℝ} {Y : ℝ → ℝ}
    (hs : 0 ≤ S) (ha : 0 < A) (hb : 0 ≤ B)
    (cy : ContinuousOn Y (Icc 0 S)) (ny : ∀ t ∈ Icc 0 S, 0 ≤ Y t)
    (dy : ∀ t ∈ Ioo 0 S, ∃ v, HasDerivAt Y v t ∧ v ≤ (A+B*Y t)*Y t)
    (sm : 2*(A+B*Y 0)*S ≤ 1) : Y S ≤ 2*Y 0 := by
  have ts : A*S ≤ 1 := by
    linarith only [sm,mul_nonneg (mul_nonneg hb (ny _ ⟨le_rfl,hs⟩)) hs]
  have q := rational_barrier hs ha hb cy ny dy ts
  linarith only [q,mul_le_mul_of_nonneg_right sm (ny _ ⟨hs,le_rfl⟩)]

end

end MigrationGeometry.Stress
