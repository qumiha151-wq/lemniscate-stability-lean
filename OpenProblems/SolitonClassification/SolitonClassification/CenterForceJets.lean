import SolitonClassification.RadialTurnReflection

noncomputable section
open Filter Set
namespace ClosedSimilarity.PeriodicSupportProfile
variable {a b L:ℝ} (z:PeriodicSupportProfile a b L)

def turnSupport (s:ℝ) := a*z.q s-b*z.p s
private theorem hH (s:ℝ) : HasDerivAt z.turnSupport (a-z.k s*z.force s) s := by
  apply (((z.dq s).const_mul a).sub ((z.dp s).const_mul b)).congr_deriv
  dsimp [force];ring
private theorem hF (s:ℝ) : HasDerivAt z.force (z.k s*z.turnSupport s-b) s := by
  apply (((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul b)).congr_deriv
  dsimp [turnSupport];ring
private theorem hF2 (s:ℝ) : HasDerivAt (deriv z.force)
    (z.v s*z.turnSupport s+z.k s*(a-z.k s*z.force s)) s := by
  rw [show deriv z.force=(fun t=>z.k t*z.turnSupport t-b) from funext (fun t=>(z.hF t).deriv)]
  exact (((z.dk s).mul (z.hH s)).sub_const b).congr_deriv (by ring)

/-- At a visit to the generator center all force derivatives through
third order are determined by the pitch and the curvature initial data. -/
theorem force_center_jet {s:ℝ} (hp:z.p s=0) (hq:z.q s=0) :
    deriv z.force s= -b ∧ deriv (deriv z.force) s=a*z.k s ∧
      deriv (deriv (deriv z.force)) s=2*a*z.v s+b*(z.k s)^2 := by
  have df2 : deriv (deriv z.force)=(fun t=>z.v t*z.turnSupport t+z.k t*(a-z.k t*z.force t)) :=
    funext (fun t=>(z.hF2 t).deriv)
  have d:=(((z.dv s).mul (z.hH s)).add ((z.dk s).mul (((z.dk s).mul (z.hF s)).const_sub a))).deriv
  simp only [Pi.add_def,Pi.mul_def] at d
  refine ⟨by rw [(z.hF s).deriv];simp [turnSupport,hp,hq],by rw [(z.hF2 s).deriv];simp [turnSupport,force,hp,hq,mul_comm],?_⟩
  rw [df2,d]
  simp [turnSupport,force,hp,hq]
  ring

open RadialTurns
private def central (x:State) : State := ![-x 0,x 1,-x 2,-x 3]

/-- An inflection at the generator center determines a global reversing
symmetry of the support trajectory, also in the presence of angular speed. -/
theorem centered_inflection_reflection (t:ℝ) (hk:z.k t=0) (hp:z.p t=0) (hq:z.q t=0) (s:ℝ) :
    z.k (2*t-s)= -z.k s ∧ z.v (2*t-s)=z.v s ∧
    z.p (2*t-s)= -z.p s ∧ z.q (2*t-s)= -z.q s := by
  let g:=fun r=>central (state z (2*t-r))
  have dg (r:ℝ) : HasDerivAt g (field a b (g r)) r := by
    have hc:HasDerivAt (fun h:ℝ=>2*t-h) (-1) r := by convert! (hasDerivAt_id r).const_sub (2*t) using 1
    have dz:=(state_deriv z (2*t-r)).scomp r hc
    simp only [Function.comp_def,neg_one_smul] at dz
    have ds:=hasDerivAt_pi.mp dz
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! (ds 0).neg using 1
      simp [g,central,field]
    · convert! ds 1 using 1
      simp [g,central,field]
      ring
    · convert! (ds 2).neg using 1
      simp [g,central,field]
    · convert! (ds 3).neg using 1
      simp [g,central,field]
  have same:g t=state z t:=by ext i;fin_cases i <;> simp [g,central,state,show 2*t-t=t by ring,hk,hp,hq]
  have e:=congrFun (state_unique dg (state_deriv z) same) s
  exact ⟨neg_eq_iff_eq_neg.mp (congrFun e 0),congrFun e 1,neg_eq_iff_eq_neg.mp (congrFun e 2),
    neg_eq_iff_eq_neg.mp (congrFun e 3)⟩

theorem centered_pure_inflection_simple (u:PeriodicSupportProfile a 0 L) (pos:0<L) {s:ℝ}
    (hk:u.k s=0) (hp:u.p s=0) (hq:u.q s=0) : u.v s≠0 := by
  intro hv
  let straight:ℝ→State:=fun t=>![0,0,0,t-s]
  have ds (t:ℝ) : HasDerivAt straight (field a 0 (straight t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp only [straight,field,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
      first | simpa using (hasDerivAt_const t (0:ℝ)) | simpa using (hasDerivAt_id t).sub_const s
  have same:state u s=straight s:=by ext i;fin_cases i <;> simp [state,straight,hk,hv,hp,hq]
  have e:=congrFun (congrFun (state_unique (state_deriv u) ds same) (s+L)) 3
  change u.q (s+L)=s+L-s at e
  rw [u.periodic_q s,hq] at e
  linarith

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.force_center_jet
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_inflection_reflection
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_pure_inflection_simple
