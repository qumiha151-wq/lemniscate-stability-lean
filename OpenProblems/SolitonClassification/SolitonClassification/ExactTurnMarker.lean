import SolitonClassification.ExactTurnComparison

noncomputable section
open Set Filter SignType
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile
open RadialTurns

private theorem exact_joint_simple {a L:ℝ} (z:PeriodicSupportProfile a 0 L) (len:0<L) {t:ℝ}
    (hk:z.k t=0) (hp:z.p t=0) : z.v t≠0 := by
  intro hv
  let straight:ℝ→State:=fun s=>![0,0,0,s-t+z.q t]
  have ds (s:ℝ) : HasDerivAt straight (field a 0 (straight s)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp only [straight,field,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
      first | simpa using (hasDerivAt_const s (0:ℝ)) | simpa using ((hasDerivAt_id s).sub_const t).add_const (z.q t)
  have same:state z t=straight t:=by ext i;fin_cases i <;> simp [state,straight,hk,hv,hp]
  have diff:=congrFun (congrFun (state_unique (state_deriv z) ds same) (t+L)) 3
  change z.q (t+L)=t+L-t+z.q t at diff
  rw [z.periodic_q t] at diff
  linarith

private theorem exact_constant_segment {f : ℝ → ℝ} {l r s d c : ℝ} (df : HasDerivAt f d s)
    (same : ∀ t ∈ Ioo l r, f t = c) (hs : s ∈ Ioo l r) : d = 0 := by
  apply df.unique
  apply (hasDerivAt_const s c).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact same t ht

private theorem exact_no_plateau {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L) (kn : ∀ s ∈ Ioo l r, 0 ≤ z.k s)
    {θ : ℝ → ℝ} (dt : ∀ s, HasDerivAt θ (z.k s) s) : StrictMonoOn θ (Icc l r) := by
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have m : MonotoneOn θ (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) ct.continuousOn
      (fun s _ => (dt s).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dt s).deriv]
    exact kn s hs
  intro x hx y hy xy
  apply lt_of_le_of_ne (m hx hy xy.le)
  intro eq
  have sub : Ioo x y ⊆ Ioo l r := Ioo_subset_Ioo hx.1 hy.2
  have flat (s : ℝ) (hs : s ∈ Ioo x y) : θ s = θ x := by
    have mem := Ioo_subset_Icc_self (sub hs)
    exact le_antisymm ((m mem hy hs.2.le).trans_eq eq.symm) (m hx mem hs.1.le)
  have k0 (s : ℝ) (hs : s ∈ Ioo x y) : z.k s = 0 := exact_constant_segment (dt s) flat hs
  have v0 (s : ℝ) (hs : s ∈ Ioo x y) : z.v s = 0 := exact_constant_segment (z.dk s) k0 hs
  obtain ⟨s,hx',hy'⟩ := exists_between xy
  have hs : s ∈ Ioo x y := ⟨hx',hy'⟩
  have w0 := exact_constant_segment (z.dv s) v0 hs
  have ps : z.p s = 0 := by
    simp only [k0 s hs] at w0
    have h : a * z.p s = 0 := by linarith only [w0]
    exact (mul_eq_zero.mp h).resolve_left ha.ne'
  exact exact_joint_simple z hL (k0 s hs) ps (v0 s hs)


open ExactTurn

/-- An exact-turn arc between force-free curvature zeros determines a
centered, calibrated inflection. The two endpoints are not assumed to
have equal positions or vanishing tangential support. -/
theorem centered_exact_turn {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L) (lr : l < r)
    (kl : z.k l = 0) (kr : z.k r = 0) (fl : z.force l = 0) (fr : z.force r = 0)
    (kn : ∀ s ∈ Ioo l r, 0 ≤ z.k s)
    (turn : (∫ s in l..r,z.k s) = 3 * Real.pi / 2) :
    z.p l = 0 ∧ z.q l = 0 ∧ z.v l ^ 2 = 6 * a / 5 := by
  let θ := fun s => ∫ t in l..s,z.k t
  have dt (s : ℝ) : HasDerivAt θ (z.k s) s := intervalIntegral.integral_hasDerivAt_right
    (z.continuous_k.intervalIntegrable l s) z.continuous_k.stronglyMeasurable.stronglyMeasurableAtFilter
    z.continuous_k.continuousAt
  have sm := z.exact_no_plateau ha hL kn dt
  let p := Real.sqrt (6*a/5)
  have hp : 0 < p := by dsimp only [p]; positivity
  have rate : p ^ 2 = 6*a/5 := Real.sq_sqrt (by positivity)
  let x := fun s => 2 * θ s / 3
  have dx (s : ℝ) : HasDerivAt x (2 * z.k s / 3) s := ((dt s).const_mul 2).div_const 3
  have start : θ l = 0 := by simp [θ]
  have stop : θ r = 3 * Real.pi / 2 := turn
  have xi (s : ℝ) (hs : s ∈ Ioo l r) : x s ∈ Ioo (0:ℝ) Real.pi := by
    have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
    dsimp only [x]
    exact ⟨by linarith,by linarith⟩
  have eq := equal_turn_rigidity z x ha hp rate lr dx (by simp [x,start])
    (by dsimp only [x]; rw [stop]; ring) xi kl kr fl fr kn
  have kp (s : ℝ) (hs : s ∈ Ioo l r) : 0 < z.k s := by
    rw [(eq s hs).1]
    exact K_pos hp (xi s hs)
  have cubic (s : ℝ) (hs : s ∈ Ioo l r) : z.force s = 5 / 18 * z.k s ^ 3 := by
    rw [(eq s hs).1,(eq s hs).2,FB]
  have pl : z.p l = 0 := by
    simp [force] at fl
    exact fl.resolve_left ha.ne'
  let D := fun s => z.force s - 5/18 * z.k s ^ 3
  let E := fun s => a * z.q s - 5/6 * z.k s * z.v s
  have dD (s : ℝ) : HasDerivAt D (z.k s * E s) s := by
    apply ((((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0)).sub
      (((z.dk s).pow 3).const_mul (5/18))).congr_deriv
    simp only [E]; ring
  have Dz (s : ℝ) (hs : s ∈ Ioo l r) : D s = 0 := sub_eq_zero.mpr (cubic s hs)
  have Ez (s : ℝ) (hs : s ∈ Ioo l r) : E s = 0 :=
    (mul_eq_zero.mp (exact_constant_segment (dD s) Dz hs)).resolve_left (kp s hs).ne'
  have ce : Continuous E := (z.continuous_q.const_mul _).sub ((z.continuous_k.const_mul _).mul z.continuous_v)
  have all := (isClosed_eq ce (continuous_const (y := (0:ℝ)))).closure_subset_iff.mpr
    (show Ioo l r ⊆ {t | E t = 0} from fun _ h => Ez _ h)
  rw [closure_Ioo lr.ne] at all
  have hl : E l = 0 := all (left_mem_Icc.mpr lr.le)
  simp [E,kl] at hl
  exact ⟨pl,hl.resolve_left ha.ne',z.cubic_segment_endpoint lr kl kp cubic⟩

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_exact_turn
