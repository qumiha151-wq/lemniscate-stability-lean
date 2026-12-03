import SolitonClassification.ThreeQuarterTrapping
import SolitonClassification.SupportCutoff

noncomputable section
open Set Filter Metric
open scoped NNReal Topology
open SolitonClassification.Rotating (exists_unique_global_bounded_flow)
open ClosedSimilarity.GlobalSupport (clipped clipped_norm clipped_eq clipped_lip)
namespace ClosedSimilarity.ThreeQuarter
set_option backward.isDefEq.respectTransparency false

def field (b : ℝ) (z : State) : State := ![z 1,-z 0^3/2-z 2-b*z 3,-z 0*z 3,1+z 0*z 2]

theorem point_derivative {b L : ℝ} (u : PeriodicSupportProfile 1 b L) (t : ℝ) :
    HasDerivAt (point u) (field b (point u t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact u.dk t
  · change HasDerivAt u.v (-(u.k t)^3/2-u.p t-b*u.q t) t
    simpa only [one_mul] using u.dv t
  · exact u.dp t
  · exact u.dq t

def fromPhysical {b : ℝ} (f : ℝ→State) (df : ∀s,HasDerivAt f (field b (f s)) s) :
    PeriodicSupportProfile 1 b 0 where
  k s:=f s 0
  v s:=f s 1
  p s:=f s 2
  q s:=f s 3
  dk s:=hasDerivAt_pi.mp (df s) 0
  dv s:=by rw [one_mul];exact hasDerivAt_pi.mp (df s) 1
  dp s:=hasDerivAt_pi.mp (df s) 2
  dq s:=hasDerivAt_pi.mp (df s) 3
  periodic_k s:=by simp
  periodic_v s:=by simp
  periodic_p s:=by simp
  periodic_q s:=by simp

theorem point_fromPhysical {b : ℝ} {f : ℝ→State} (df : ∀s,HasDerivAt f (field b (f s)) s) (t : ℝ) :
    point (fromPhysical f df) t=f t := by funext i;fin_cases i <;> rfl

private theorem extension (b R : ℝ) (hr : 0≤R) :
    ∃(g : State→State) (K M : ℝ≥0),LipschitzWith K g ∧ (∀x,‖g x‖≤M) ∧
      ∀x,‖x‖≤R → g x=field b x := by
  have smooth : ContDiff ℝ 1 (field b) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [field] <;> fun_prop
  let g := fun x=>field b (clipped R x)
  have mem (x : State) : clipped R x∈closedBall (0:State) R := by
    simpa only [mem_closedBall_iff_norm,sub_zero] using clipped_norm hr x
  obtain ⟨K,hK⟩:=smooth.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall (0:State) R) (isCompact_closedBall (0:State) R)
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:State) R).exists_bound_of_continuousOn smooth.continuous.continuousOn
  refine ⟨g,K,⟨max M 0,le_max_right _ _⟩,?_,fun x=>(hM _ (mem x)).trans (le_max_left _ _),fun x hx=>by simp [g,clipped_eq hx]⟩
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h:=lipschitzOnWith_iff_norm_sub_le.mp hK (mem x) (mem y)
  have q:=lipschitzWith_iff_norm_sub_le.mp (clipped_lip R) x y
  simp only [NNReal.coe_one,one_mul] at q
  exact h.trans (mul_le_mul_of_nonneg_left q K.coe_nonneg)

private theorem initial_continuous {g : State→State} {K : ℝ≥0} (lip : LipschitzWith K g)
    {φ : State→ℝ→State} (init : ∀x,φ x 0=x) (df : ∀x t,HasDerivAt (φ x) (g (φ x t)) t) (t : ℝ) :
    Continuous (fun x=>φ x t) := by
  let B : ℝ≥0 := ‖t‖₊*K
  have lh : LipschitzWith B (fun x=>t • g x) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [←smul_sub,norm_smul]
    simpa [B,mul_assoc] using (mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp lip x y) (norm_nonneg t))
  have d (x : State) (s : ℝ) : HasDerivAt (fun r=>φ x (r*t)) (t • g (φ x (s*t))) s := by
    simpa only [id_eq,one_mul,Function.comp_def] using (df x (s*t)).scomp s ((hasDerivAt_id s).mul_const t)
  apply LipschitzWith.continuous (K:=⟨Real.exp (B:ℝ),(Real.exp_pos _).le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (φ x t) (φ y t)≤Real.exp (B:ℝ)*dist x y
  have hh:=dist_le_of_trajectories_ODE (v:=fun _=>fun x=>t • g x) (K:=B) (fun _=>lh)
    (fun r _=>(d x r).continuousAt.continuousWithinAt) (fun r _=>(d x r).hasDerivWithinAt)
    (fun r _=>(d y r).continuousAt.continuousWithinAt) (fun r _=>(d y r).hasDerivWithinAt)
    (a:=0) (b:=1) (δ:=dist x y) (by simpa only [zero_mul,init] using (le_rfl : dist x y≤dist x y)) 1 (by norm_num)
  simpa only [one_mul,sub_zero,mul_one,mul_comm] using hh

/-- Every point in the closure of the range of an actual norm-bounded whole-line
solution is on a whole-line solution whose values remain in that same closure. -/
theorem closure_realized {b R : ℝ} {f : ℝ→State} (df : ∀s,HasDerivAt f (field b (f s)) s)
    (bound : ∀s,‖f s‖≤R) : ∀w∈closure (range f),∃u : PeriodicSupportProfile 1 b 0,
      point u 0=w ∧ ∀t,point u t∈closure (range f) := by
  obtain ⟨g,K,M,lip,bd,idg⟩:=extension b R ((norm_nonneg (f 0)).trans (bound 0))
  have cap : closure (range f)⊆closedBall (0:State) R := by
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨s,rfl⟩
    simpa only [mem_closedBall_iff_norm,sub_zero] using bound s
  let φ (x:State) := (exists_unique_global_bounded_flow lip bd x).exists.choose
  have init (x:State) : φ x 0=x := (exists_unique_global_bounded_flow lip bd x).exists.choose_spec.1
  have flow (x:State) (t:ℝ) : HasDerivAt (φ x) (g (φ x t)) t := (exists_unique_global_bounded_flow lip bd x).exists.choose_spec.2 t
  have shift (s t : ℝ) : φ (f s) t=f (s+t) := by
    have de (r:ℝ) : HasDerivAt (fun a=>f (s+a)) (g (f (s+r))) r := by
      rw [idg _ (bound _)]
      simpa [Function.comp_def] using (df (s+r)).scomp r ((hasDerivAt_id r).const_add s)
    have eq : φ (f s)=(fun a=>f (s+a)) := (exists_unique_global_bounded_flow lip bd (f s)).unique
      ⟨init (f s),flow (f s)⟩ ⟨by simp,de⟩
    exact congrFun eq t
  intro w hw
  have inside (t:ℝ) : φ w t∈closure (range f) := by
    have map : MapsTo (fun x=>φ x t) (range f) (range f) := by
      rintro _ ⟨s,rfl⟩;exact ⟨s+t,(shift s t).symm⟩
    exact map.closure (initial_continuous lip init flow t) hw
  have physical (t:ℝ) : HasDerivAt (φ w) (field b (φ w t)) t := by
    rw [←idg _ (by simpa only [mem_closedBall_iff_norm,sub_zero] using cap (inside t))]
    exact flow w t
  refine ⟨fromPhysical (φ w) physical,(point_fromPhysical physical 0).trans (init w),?_⟩
  intro t
  rw [point_fromPhysical]
  exact inside t

/-- A single actual bounded whole-line solution confined to the signed
three-quarter curvature half-space is the oriented circular equilibrium. -/
theorem complete_halfspace {b c R : ℝ} {f : ℝ→State} (hc : c^4=2)
    (df : ∀s,HasDerivAt f (field b (f s)) s) (bound : ∀s,‖f s‖≤R)
    (side : ∀s,-(3/4)≤f s 0/c) : ∀s,f s=equilibrium c := by
  have cap : closure (range f)⊆closedBall (0:State) R := by
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨s,rfl⟩;simpa only [mem_closedBall_iff_norm,sub_zero] using bound s
  have half : closure (range f)⊆{x : State | -(3/4)≤x 0/c} := by
    have ct : Continuous (fun x:State=>x 0/c) := by fun_prop
    apply closure_minimal _ (isClosed_le (continuous_const : Continuous (fun _:State=>-(3/4:ℝ))) ct)
    rintro _ ⟨s,rfl⟩;exact side s
  have comp:=(isCompact_closedBall (0:State) R).of_isClosed_subset isClosed_closure cap
  exact fun s=>compact_physical_halfspace comp hc (fun _ h=>half h) (closure_realized df bound) (f s) (subset_closure ⟨s,rfl⟩)

#print axioms complete_halfspace
end ClosedSimilarity.ThreeQuarter
