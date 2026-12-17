import Migration.Stress.Propagation

/-! Control of the distance at both time scales. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Balance
variable {x : Track} {S a : ℝ} (h : Balance x S a)
include h

theorem dp_u {t : ℝ} (ht : t ∈ Icc 0 S) {c : ℝ} (hc : 0 < c) :
    -x.D t+c*x.pace t ≤ (4*c^2+8*c*a^2)*x.U c t := by
  have z := h.slice t ht
  have q : c*x.pace t ≤ x.Z t/4 + c^2*(4*x.P t+8*a^2*x.J t) := z.pace_bound _
  have d : x.Z t ≤ x.D t := z.Z_le
  have e : x.P t ≤ x.E t := z.P_le
  have n : 0 ≤ x.E t := z.E
  have j : 0 ≤ x.J t := z.J_nn
  have dn : 0 ≤ x.D t := z.D
  unfold Track.U
  linarith only [q,d,dn,mul_le_mul_of_nonneg_left e (sq_nonneg c),
    show 0 ≤ c*a^2*x.E t by positivity,show 0 ≤ c^3*x.J t by positivity]

theorem u_bound {c : ℝ} (hc : 0 < c) (small : 2*(4*c^2+8*c*a^2)*S ≤ 1) :
    x.U c S ≤ 2*x.U c 0 := by
  have cu : ContinuousOn (x.U c) (Icc 0 S) := h.cE.add (continuousOn_const.mul h.cJ)
  have q (t : ℝ) (ht : t ∈ Ioo 0 S) : ∃ v, HasDerivAt (x.U c) v t ∧
      v ≤ (4*c^2+8*c*a^2+0*x.U c t)*x.U c t := by
    rw [zero_mul,add_zero]
    exact ⟨_,(h.dE t ht).add ((h.dJ t ht).const_mul _),h.dp_u (Ioo_subset_Icc_self ht) hc⟩
  exact double_initial h.dur.le (by positivity) le_rfl cu
    (fun t ht => add_nonneg (h.slice t ht).E (mul_nonneg hc.le (h.slice t ht).J_nn)) q
    (by simpa only [zero_mul,add_zero] using small)

omit h in
theorem empty (q : ∀ s, (x.w 0).u s ≤ 1/2) : x.J 0 = 0 := by
  have z : (x.w 0).φ = fun _ => 0 := by
    funext s
    rw [Window.φ,Window.Q,max_eq_right (sub_nonpos.mpr (q s))]
    norm_num
  simp [Track.J,Window.J,z]

/-- The regime where the initial distance is comparable with the
fourth-order length scale or smaller. -/
theorem near_contact (large : 1 ≤ 100000*S*a^4) (empty : x.J 0 = 0)
    {s : ℝ} (hit : (x.w S).u s = 1) : 1 ≤ 2000000*S*a^3*x.E 0 := by
  let c := 1/(1024*S*a^2)
  have sp := h.dur
  have ap := h.scale
  have hc : 0 < c := by dsimp [c]; positivity
  have eq : c*(1024*S*a^2) = 1 := div_mul_cancel₀ _ (by positivity)
  have small : 2*(4*c^2+8*c*a^2)*S ≤ 1 := by
    have f : c ≤ 100*a^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 1024*S*a^2 by positivity)
      linarith only [large,eq,show 0 ≤ S*a^4 by positivity]
    linarith only [eq,mul_le_mul_of_nonneg_left f (mul_pos hc sp).le]
  have u := h.u_bound hc small
  unfold Track.U at u
  rw [empty] at u
  have e : 0 ≤ x.E S := h.last.E
  have j : 0 ≤ x.J S := h.last.J_nn
  have g : 0 ≤ x.E 0 := h.first.E
  rcases h.last.touch hit with z|z
  · have les : a/4 ≤ x.E S := z.trans h.last.P_le
    have f : a ≤ 8*x.E 0 := by linarith only [les,u,mul_nonneg hc.le j]
    linarith only [large,mul_le_mul_of_nonneg_left f (show 0 ≤ S*a^3 by positivity),
      show 0 ≤ S*a^3*x.E 0 by positivity]
  · have f : c*x.J S ≤ 2*x.E 0 := by linarith only [u,e]
    have y := mul_le_mul_of_nonneg_left f (show 0 ≤ 1024*S*a^2 by positivity)
    have k : x.J S ≤ 2048*S*a^2*x.E 0 := by
      linarith only [y,congrArg (fun t => t*x.J S) eq]
    change 1 ≤ 72*a*x.J S at z
    linarith only [z,mul_le_mul_of_nonneg_left k ap.le,show 0 ≤ S*a^3*x.E 0 by positivity]

end Balance

end

section

open Real MeasureTheory
open scoped Interval

namespace Balance
variable {x : Track} {S a : ℝ} (h : Balance x S a)
include h

theorem initial_drop {r : ℝ} (hr : 2 ≤ a*r)
    (far : ∀ s, (a*r)*(x.w 0).u s ≤ 1) :
    x.J 0 = 0 ∧ (a*r)^3*x.P 0 ≤ x.E 0 := by
  have h0 := h.first
  have d (s : ℝ) : (x.w 0).u s ≤ 1/2 := by
    linarith only [far s,mul_le_mul_of_nonneg_right hr (h0.u_pos s).le]
  refine ⟨empty d,?_⟩
  let k := (x.p 0).k
  let f := fun s => (x.w 0).W s*k s^2
  have ck : Continuous (fun s => k s^2) := (x.p 0).ck.pow 2
  have cf : Continuous f := h0.cW.mul ck
  have q := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun s => (a*r)^3*f s) (g:=fun s => k s^2) h0.pos.le
    ((cf.const_mul _).intervalIntegrable ..) (ck.intervalIntegrable ..) (by
      intro s _
      have z := pow_le_pow_left₀ (mul_nonneg (by linarith only [hr] : 0 ≤ a*r) (h0.u_pos s).le)
        (far s) 3
      unfold f Window.W
      linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg (k s))])
  rw [intervalIntegral.integral_const_mul] at q
  unfold f k at q
  unfold Track.P Track.E Window.P Jet.energy
  linarith only [q]

theorem far_contact {r : ℝ} (hr : 2 ≤ a*r)
    (far : ∀ s, (a*r)*(x.w 0).u s ≤ 1)
    (ts : 100000*S*a^4 = 1) {s : ℝ} (hit : (x.w S).u s = 1) :
    r^3 < 16000000*S*x.E 0 := by
  obtain ⟨j,e⟩ := h.initial_drop hr far
  have b : a < 160*x.Y a 0 := by
    by_contra! q
    exact (h.no_contact ts.le q s).ne hit
  unfold Track.Y at b
  rw [j] at b
  have sp := h.dur
  have z := mul_lt_mul_of_pos_left b (show 0 < (a*r)^3 from pow_pos (by linarith only [hr]) 3)
  have t : a^4*r^3 < 160*x.E 0 := by linarith only [z,e]
  linarith only [mul_lt_mul_of_pos_left t sp,congrArg (fun u => u*r^3) ts]

end Balance

/-- Compare the time scale with the initial distance. The hypotheses
are supplied below by the family of radial weights about any final point. -/
theorem radius_test {S E r : ℝ} (hs : 0 < S) (hr : 0 < r)
    (test : ∀ a : ℝ, 0 < a → ∃ x : Track, Balance x S a ∧ x.E 0 = E ∧
      (∀ s, (a*r)*(x.w 0).u s ≤ 1) ∧ (∃ s, (x.w S).u s = 1)) :
    r^3 ≤ 16000000*S*E := by
  let b := Real.sqrt (Real.sqrt (1/(100000*S)))
  have bp : 0 < b := by dsimp [b]; positivity
  have eq : 100000*S*b^4 = 1 := by
    rw [show b^4=(b^2)^2 by ring]
    unfold b
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  rcases le_total 2 (b*r) with f | f
  · obtain ⟨x,h,e,q,s,u⟩ := test b bp
    rw [← e]
    exact (h.far_contact f q eq u).le
  let a := 2/r
  have ap : 0 < a := by dsimp [a]; positivity
  have e : a*r = 2 := div_mul_cancel₀ _ hr.ne'
  have ab : b ≤ a := (le_div_iff₀ hr).mpr f
  obtain ⟨x,h,d,q,s,u⟩ := test a ap
  have large : 1 ≤ 100000*S*a^4 :=
    eq.symm.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le ab 4) (by positivity))
  have z := h.near_contact large (h.initial_drop e.symm.le q).1 u
  rw [d] at z
  have v := mul_le_mul_of_nonneg_right z (pow_pos hr 3).le
  have g := congrArg (fun y => 2000000*S*E*(y^3)) e
  linarith only [v,g]

end

end MigrationGeometry.Stress
