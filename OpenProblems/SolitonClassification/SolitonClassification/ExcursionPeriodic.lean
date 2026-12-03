import SolitonClassification.ExcursionLocal
import SolitonClassification.ThreeQuarterTrapping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.ExcursionWindow

/-- Correcting a periodic density preserves its period, including when its
first primitive has a nonzero increment over a period. -/
theorem correction_periodic {A : ℝ→ℝ} {L : ℝ} (ca : Continuous A) (per : Function.Periodic A L) :
    Function.Periodic (correction A) L := by
  let P:=primitive A
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun t =>
    (ca.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  have shift (t : ℝ) : P (t+L)=P t+P L := by
    simpa [P,primitive] using per.intervalIntegral_add_eq_add 0 t (fun a b=>ca.intervalIntegrable a b)
  have rep (s : ℝ) : correction A s=(∫t in s-1..s+1,P t)/2-P s := by
    unfold correction
    rw [show primitive (primitive A) (s+1)-primitive (primitive A) (s-1) =
          ∫t in s-1..s+1,P t from intervalIntegral.integral_interval_sub_left
            (cp.intervalIntegrable ..) (cp.intervalIntegrable ..)]
  intro s
  rw [rep,rep,show s+L-1=s-1+L by ring,show s+L+1=s+1+L by ring,
      ←intervalIntegral.integral_comp_add_right,shift]
  simp only [shift]
  rw [intervalIntegral.integral_add (cp.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem periodic_monotone_eq {G : ℝ→ℝ} {L : ℝ} (per : Function.Periodic G L)
    (pos : 0<L) (mono : Monotone G) (s : ℝ) : G s=G 0 := by
  obtain ⟨t,ht,eq⟩:=per.exists_mem_Ico pos s 0
  have low := mono ht.1
  have high := mono ht.2.le
  have wrap := per 0
  linarith

/-- Zero cost on a genuinely periodic orbit follows from the corrected
derivative and its two-sided local expenditure bound. -/
theorem periodic_cost_zero {x e G : ℝ→ℝ} {L : ℝ} (period : 0<L)
    (cx : Continuous x) (ce : Continuous e)
    (px : Function.Periodic x L) (pe : Function.Periodic e L) (pg : Function.Periodic G L)
    (lo : ∀s,-751/1000≤x s) (dg : ∀s,HasDerivAt G ((e s)^2+potential (x s)) s)
    (window : ∀s,x s < -3/4 → 1/125 < ∫t in s-1..s+1,cost (x t) (e t)) :
    ∀s,cost (x s) (e s)=0 := by
  let A:=fun t=> cost (x t) (e t)
  let Z:=fun r=>G r+(4/5)*correction A r
  have ca : Continuous A := by dsimp [A,cost];fun_prop
  have pa : Function.Periodic A L := fun t=>by simp only [A,px t,pe t]
  have per : Function.Periodic Z L := fun t=>by simp only [Z,pg t,correction_periodic ca pa t]
  have bound (t : ℝ) : A t/5≤deriv Z t := corrected_derivative cx ce lo dg window t
  have nn (t : ℝ) : 0≤A t := by dsimp [A,cost];positivity
  have mono : Monotone Z := by
    apply monotone_of_deriv_nonneg (fun t=>
      ((dg t).add ((correction_deriv ca t).const_mul (4/5))).differentiableAt)
    intro t
    change 0≤deriv Z t
    linarith only [bound t,nn t]
  have eq : Z=fun _=>Z 0 := funext (periodic_monotone_eq per period mono)
  intro s
  have h:=bound s
  rw [eq,deriv_const] at h
  exact le_antisymm (by linarith only [h]) (nn s)

/-- Under the normalized curvature bound, the local window controls the
actual periodic support profile through the signed circle criterion. -/
theorem periodic_rigidity_of_windows {b L c : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hL : 0<L) (hc : c^4=2) (lo : ∀s,-751/1000≤u.k s/c)
    (window : ∀s,u.k s/c < -3/4 → 1/125 < ∫t in s-1..s+1,
      cost (u.k t/c) (c*u.force t-(u.k t/c+1)/2)) :
    ∀s,ThreeQuarter.point u s=ThreeQuarter.equilibrium c := by
  let x:=fun s=>u.k s/c
  let e:=fun s=>c*u.force s-(x s+1)/2
  let G:=fun s=>ThreeQuarter.potential b c (ThreeQuarter.point u s)
  have cx : Continuous x:=u.continuous_k.div_const c
  have ce : Continuous e:=(u.continuous_force.const_mul c).sub ((cx.add continuous_const).div_const 2)
  have px : Function.Periodic x L:=fun t=>by simp only [x,u.periodic_k t]
  have pe : Function.Periodic e L:=fun t=>by
    simp only [e,PeriodicSupportProfile.force,u.periodic_p t,u.periodic_q t,px t]
  have pg : Function.Periodic G L:=fun t=>by
    simp only [G,ThreeQuarter.point,u.periodic_k t,u.periodic_v t,u.periodic_p t,u.periodic_q t]
  have dg (s : ℝ) : HasDerivAt G ((e s)^2+potential (x s)) s :=
    ThreeQuarter.potential_derivative u hc s
  have zero:=periodic_cost_zero hL cx ce px pe pg lo dg window
  have side (s : ℝ) : -(3/4)≤u.k s/c := by
    by_contra! bad
    have h:=window s (by linarith only [bad])
    change 1/125<∫t in s-1..s+1,cost (x t) (e t) at h
    simp only [zero,intervalIntegral.integral_zero] at h
    norm_num at h
  have mono:=ThreeQuarter.monotone_on_halfspace u hc side
  have level:=periodic_monotone_eq pg hL mono
  intro s
  apply ThreeQuarter.flat_segment (A:=G 0) u hc (show s-1<s+1 by linarith)
    (fun t _=>side t) (fun t _=>level t) s
  constructor <;> linarith

/-- If a genuine periodic support profile stays on one side of the 0.751
threshold relative to either signed circle curvature, its whole state is
the equilibrium of precisely that signed centered circle. -/
theorem periodic_halfspace {b L c : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hL : 0<L) (hc : c^4=2) (lo : ∀s,-751/1000≤u.k s/c) :
    ∀s,ThreeQuarter.point u s=ThreeQuarter.equilibrium c := by
  have nz : c≠0 := by rintro rfl;norm_num at hc
  have sq : (c^2)^2=2 := by nlinarith only [hc]
  have cp := sq_nonneg c
  have alo : 7/5≤c^2 := by
    by_contra! small
    nlinarith only [sq,mul_self_lt_mul_self cp small]
  have ahi : c^2≤3/2 := by nlinarith only [sq,cp,sq_nonneg (c^2-3/2)]
  let x:=fun s=>u.k s/c
  let d:=fun s=>u.v s/c
  let j:=fun s=>(-(u.k s)^3/2-1*u.p s-b*u.q s)/c
  let e:=fun s=>c*u.force s-(x s+1)/2
  have cx : Continuous x:=u.continuous_k.div_const c
  have cj : Continuous j:=((((u.continuous_k.pow 3).neg.div_const 2).sub
    (u.continuous_p.const_mul 1)).sub (u.continuous_q.const_mul b)).div_const c
  have ce : Continuous e:=(u.continuous_force.const_mul c).sub ((cx.add continuous_const).div_const 2)
  apply periodic_rigidity_of_windows u hL hc lo
  intro s hs
  apply local_window (x:=x) (d:=d) (j:=j) (e:=e) (α:=c^2)
    (fun t=>(u.dk t).div_const c) (fun t=>(u.dv t).div_const c) cj ce _ alo ahi lo hs
  intro t
  dsimp only [j,x,e,H,PeriodicSupportProfile.force]
  have cubic : (u.k t/c)^3 = c*(u.k t)^3/2 := by
    field_simp [nz]
    linear_combination -(u.k t)^3 * hc
  rw [cubic]
  field_simp [nz]
  ring

theorem periodic_two_excursions {b L c : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hL : 0<L) (hc : c^4=2) (pos : 0<c)
    (nc : ¬∃k,k^4=2 ∧ ∀s,ThreeQuarter.point u s=ThreeQuarter.equilibrium k) :
    (∃s,u.k s < -(751/1000)*c) ∧ (∃s,(751/1000)*c < u.k s) := by
  constructor
  · by_contra! h
    exact nc ⟨c,hc,periodic_halfspace u hL hc (fun s=>(le_div_iff₀ pos).mpr (by linarith [h s]))⟩
  · by_contra! h
    have hn : (-c)^4=2:=by rw [show (-c)^4=c^4 by ring,hc]
    exact nc ⟨-c,hn,periodic_halfspace u hL hn
      (fun s=>(le_div_iff_of_neg (neg_lt_zero.mpr pos)).mpr (by linarith [h s]))⟩

/-- Both explicit signed bounds, with no auxiliary choice of a fourth root. -/
theorem closed_signed_excursions {b L : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hL : 0<L) (nc : ¬∃k,k^4=2 ∧ ∀s,ThreeQuarter.point u s=ThreeQuarter.equilibrium k) :
    (∃s,u.k s < -(751/1000)*Real.sqrt (Real.sqrt 2)) ∧
    (∃s,(751/1000)*Real.sqrt (Real.sqrt 2) < u.k s) := by
  apply periodic_two_excursions u hL _ (by positivity) nc
  rw [show (Real.sqrt (Real.sqrt 2))^4=((Real.sqrt (Real.sqrt 2))^2)^2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]

end ClosedSimilarity.ExcursionWindow
#print axioms ClosedSimilarity.ExcursionWindow.periodic_halfspace
#print axioms ClosedSimilarity.ExcursionWindow.periodic_two_excursions
#print axioms ClosedSimilarity.ExcursionWindow.closed_signed_excursions
