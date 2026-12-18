import SolitonClassification.Paired.Rigidity

/-! # Zero turning and weak curvature signs -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

open RadialTurns

/-- A straight interval forces the whole support state to be that
of a line, contradicting the period of its tangential component. -/
theorem no_flat {α b L l r : ℝ} (z : PeriodicSupportProfile α b L)
    (lp : 0 < L) (lr : l < r) (k : ∀ s ∈ Ioo l r,z.k s=0) : False := by
  have v := flat (g:=z.v) (fun s _ => z.dk s) k
  have d := flat (g:=fun s => -z.k s^3/2-α*z.p s-b*z.q s) (fun s _ => z.dv s) v
  have i (s : ℝ) (hs : s ∈ Ioo l r) : -α*z.p s-b*z.q s=0 := by
    have h := d s hs
    rw [k s hs] at h
    linarith only [h]
  have g := flat (f:=fun s => -α*z.p s-b*z.q s)
    (g:=fun s => -α*(-z.k s*z.q s)-b*(1+z.k s*z.p s))
    (fun s _ => ((z.dp s).const_mul (-α)).sub ((z.dq s).const_mul b)) i
  obtain ⟨t,lt,tr⟩ := exists_between lr
  have h : t ∈ Ioo l r := ⟨lt,tr⟩
  have e : b=0 := by simpa [k t h] using g t h
  subst b
  have hk := k t h
  have hv := v t h
  have hp : z.p t=0 := by
    have a : -α*z.p t=0 := by simpa using i t h
    exact (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr (z.dilation_pos lp).ne')
  let line : ℝ → State := fun s => ![0,0,0,s-t+z.q t]
  have ds (s : ℝ) : HasDerivAt line (field α 0 (line s)) s := by
    apply hasDerivAt_pi.mpr
    intro x
    fin_cases x <;> simp only [line,field,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
      first | simpa using (hasDerivAt_const s (0:ℝ)) | simpa using ((hasDerivAt_id s).sub_const t).add_const (z.q t)
  have initial : state z t=line t := by ext x;fin_cases x <;> simp [state,line,hk,hv,hp]
  have w := congrFun (congrFun (state_unique (state_deriv z) ds initial) (t+L)) 3
  change z.q (t+L)=t+L-t+z.q t at w
  rw [z.periodic_q t] at w
  linarith

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- Only weak inequalities are required on the two open intervals.
Their lengths are free and the endpoints need not be marked zeros. -/
structure TwoArcs (k : ℝ → ℝ) (L l r : ℝ) : Prop where
  lr : l < r
  rl : r < l+L
  up : ∀ s ∈ Ioo l r,0 ≤ k s
  down : ∀ s ∈ Ioo r (l+L),k s ≤ 0

structure Circuit {α b L : ℝ} (z : PeriodicSupportProfile α b L) (l r : ℝ) : Prop
    extends TwoArcs z.k L l r where
  closed : (∫ s in (0:ℝ)..L,z.k s)=0
  cap : L*(∫ s in (0:ℝ)..L,z.k s^2) ≤ 36*π

def angle {α b L : ℝ} (z : PeriodicSupportProfile α b L) (l s : ℝ) :=
  ∫ t in l..s,z.k t

theorem dangle {α b L : ℝ} (z : PeriodicSupportProfile α b L) (l s : ℝ) :
    HasDerivAt (angle z l) (z.k s) s :=
  intervalIntegral.integral_hasDerivAt_right (z.continuous_k.intervalIntegrable _ _)
    (z.continuous_k.stronglyMeasurableAtFilter _ _) z.continuous_k.continuousAt

theorem cangle {α b L : ℝ} (z : PeriodicSupportProfile α b L) (l : ℝ) :
    Continuous (angle z l) :=
  continuous_iff_continuousAt.mpr fun s => (dangle z l s).continuousAt

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem lp : 0 < L := by linarith [h.lr,h.rl]

theorem up_closed : ∀ s ∈ Icc l r, 0 ≤ z.k s := by
  intro s hs
  rw [←closure_Ioo h.lr.ne] at hs
  exact closure_minimal (s:=Ioo l r) (fun {x} hx => h.up x hx)
    (isClosed_le continuous_const z.continuous_k) hs

theorem down_closed : ∀ s ∈ Icc r (l+L), z.k s ≤ 0 := by
  intro s hs
  rw [←closure_Ioo h.rl.ne] at hs
  exact closure_minimal (s:=Ioo r (l+L)) (fun {x} hx => h.down x hx)
    (isClosed_le z.continuous_k continuous_const) hs

theorem kl : z.k l=0 := by
  have j := h.down_closed _ (right_mem_Icc.mpr h.rl.le)
  rw [z.periodic_k] at j
  exact j.antisymm (h.up_closed _ (left_mem_Icc.mpr h.lr.le))

theorem kr : z.k r=0 :=
  (h.down_closed _ (left_mem_Icc.mpr h.rl.le)).antisymm
    (h.up_closed _ (right_mem_Icc.mpr h.lr.le))

omit h in
theorem start (z : PeriodicSupportProfile α b L) (l : ℝ) : angle z l l=0 :=
  intervalIntegral.integral_same

theorem finish : angle z l (l+L)=0 := by
  have t := z.periodic_k.intervalIntegral_add_eq l 0
  rw [zero_add,h.closed] at t
  exact t

omit h in
theorem split_energy (z : PeriodicSupportProfile α b L) (l r : ℝ) :
    (∫ s in l..r,z.k s^2)+(∫ s in r..(l+L),z.k s^2)=(∫ s in (0:ℝ)..L,z.k s^2) := by
  have g : Function.Periodic (fun s => z.k s^2) L := fun s => by simp [z.periodic_k s]
  have c : Continuous (fun s => z.k s^2) := z.continuous_k.pow 2
  rw [intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  simpa only [zero_add] using g.intervalIntegral_add_eq l 0

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem no_plateau {α b L u v : ℝ} (z : PeriodicSupportProfile α b L)
    (p : 0 < L) {f : ℝ → ℝ} (df : ∀ s, HasDerivAt f (z.k s) s ∨ HasDerivAt f (-z.k s) s)
    (m : MonotoneOn f (Icc u v)) : StrictMonoOn f (Icc u v) := by
  intro x hx y hy t
  apply (m hx hy t.le).lt_of_ne
  intro e
  apply no_flat z p t
  intro s hs
  have g : f =ᶠ[𝓝 s] fun _ => f x := by
    filter_upwards [isOpen_Ioo.eventually_mem hs] with a ha
    have i : a ∈ Icc u v := ⟨hx.1.trans ha.1.le,ha.2.le.trans hy.2⟩
    exact (m i hy ha.2.le).trans_eq e.symm |>.antisymm (m hx i ha.1.le)
  have k := (hasDerivAt_const s (f x)).congr_of_eventuallyEq g
  rcases df s with d|d
  · exact d.unique k
  simpa using d.unique k

namespace Circuit
variable {α b L l r : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem climbing : StrictMonoOn (angle z l) (Icc l r) := by
  apply no_plateau z h.lp (fun s => Or.inl (dangle z l s))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cangle z l).continuousOn
    (fun s _ => (dangle z l s).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro s hs
  rw [(dangle z l s).deriv]
  exact h.up s hs

theorem descending : StrictAntiOn (angle z l) (Icc r (l+L)) := by
  have t : StrictMonoOn (fun s => -angle z l s) (Icc r (l+L)) := by
    apply no_plateau z h.lp (fun s => Or.inr (dangle z l s).neg)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cangle z l).neg.continuousOn
      (fun s _ => (dangle z l s).neg.differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dangle z l s).neg.deriv]
    exact neg_nonneg.mpr (h.down s hs)
  exact fun _ hx _ hy j => neg_lt_neg_iff.mp (t hx hy j)

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem turn_pos : 0 < angle z l r := by
  rw [←start z l]
  exact h.climbing (left_mem_Icc.mpr h.lr.le) (right_mem_Icc.mpr h.lr.le) h.lr

theorem first_inside (hs : s ∈ Ioo l r) : angle z l s ∈ Ioo 0 (angle z l r) := by
  rw [←start z l]
  exact ⟨h.climbing (left_mem_Icc.mpr h.lr.le) (Ioo_subset_Icc_self hs) hs.1,
    h.climbing (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr h.lr.le) hs.2⟩

theorem second_inside (hs : s ∈ Ioo r (l+L)) : angle z l s ∈ Ioo 0 (angle z l r) := by
  rw [←h.finish]
  exact ⟨h.descending (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr h.rl.le) hs.2,
    h.descending (left_mem_Icc.mpr h.rl.le) (Ioo_subset_Icc_self hs) hs.1⟩

theorem cos_close (t : ℝ) : (∫ s in l..(l+L),cos (angle z l s-t))=0 := by
  let f (s : ℝ) := angle z l s-t
  let X (s : ℝ) := z.q s*cos (f s)-z.p s*sin (f s)
  have i (s : ℝ) : HasDerivAt f (z.k s) s := (dangle z l s).sub_const t
  have j (s : ℝ) : HasDerivAt X (cos (f s)) s := by
    apply (((z.dq s).mul (i s).cos).sub ((z.dp s).mul (i s).sin)).congr_deriv
    ring
  have c : Continuous (fun s => cos (f s)) := continuous_cos.comp ((cangle z l).sub continuous_const)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=l) (b:=l+L)
    (fun s _ => j s) (c.intervalIntegrable _ _)
  simpa [X,f,h.finish,start,z.periodic_p l,z.periodic_q l] using e

end Circuit

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.no_flat
#print axioms ClosedSimilarity.Paired.dangle
#print axioms ClosedSimilarity.Paired.cangle
#print axioms ClosedSimilarity.Paired.Circuit.lp
#print axioms ClosedSimilarity.Paired.Circuit.kl
#print axioms ClosedSimilarity.Paired.Circuit.kr
#print axioms ClosedSimilarity.Paired.Circuit.finish
#print axioms ClosedSimilarity.Paired.Circuit.split_energy
#print axioms ClosedSimilarity.Paired.no_plateau
#print axioms ClosedSimilarity.Paired.Circuit.climbing
#print axioms ClosedSimilarity.Paired.Circuit.descending
#print axioms ClosedSimilarity.Paired.Circuit.turn_pos
#print axioms ClosedSimilarity.Paired.Circuit.first_inside
#print axioms ClosedSimilarity.Paired.Circuit.second_inside
#print axioms ClosedSimilarity.Paired.Circuit.cos_close
