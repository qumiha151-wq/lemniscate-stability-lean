import SolitonClassification.RadialTurnJets
import SolitonClassification.ReflectedMarker

noncomputable section
open Filter Set
open scoped Topology
namespace ClosedSimilarity.RadialTurns
set_option backward.isDefEq.respectTransparency false

abbrev State := Fin 4 → ℝ
def field (a b : ℝ) (z : State) : State :=
  ![z 1,-(z 0)^3/2-a*z 2-b*z 3,-z 0*z 3,1+z 0*z 2]
def state {a b L : ℝ} (u : PeriodicSupportProfile a b L) (s : ℝ) : State :=
  ![u.k s,u.v s,u.p s,u.q s]

theorem state_deriv {a b L : ℝ} (u : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt (state u) (field a b (state u s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact u.dk s
  · exact u.dv s
  · exact u.dp s
  · exact u.dq s

theorem state_unique {a b : ℝ} {f g : ℝ→State}
    (df : ∀s,HasDerivAt f (field a b (f s)) s)
    (dg : ∀s,HasDerivAt g (field a b (g s)) s) {t : ℝ} (same : f t=g t) : f=g := by
  have smooth : ContDiff ℝ 1 (field a b) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [field] <;> fun_prop
  have cf:=continuous_iff_continuousAt.mpr fun s=>(df s).continuousAt
  have cg:=continuous_iff_continuousAt.mpr fun s=>(dg s).continuousAt
  let E:={s|f s=g s}
  have closed : IsClosed E := isClosed_eq cf cg
  have op : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : f x=g x := hx
    obtain ⟨K,V,hV,hK⟩ := (smooth.contDiffAt (x:=f x)).exists_lipschitzOnWith
    have fv : ∀ᶠ s in 𝓝 x,f s∈V := cf.continuousAt hV
    have gv : ∀ᶠ s in 𝓝 x,g s∈V := cg.continuousAt (h ▸ hV)
    exact ODE_solution_unique_of_eventually (v:=fun _=>field a b) (s:=fun _=>V)
      (Eventually.of_forall fun _=>hK) (fv.mono fun s hs=>⟨df s,hs⟩)
      (gv.mono fun s hs=>⟨dg s,hs⟩) h
  have allE:=(show IsClopen E from ⟨closed,op⟩).eq_univ ⟨t,same⟩
  exact funext fun x=>(show x∈E from allE.symm ▸ mem_univ x)

private def axial (z : State) : State := ![z 0,-z 1,z 2,-z 3]

theorem pure_turn_reflection {a L : ℝ} (u : PeriodicSupportProfile a 0 L) (t : ℝ)
    (v0 : u.v t=0) (q0 : u.q t=0) (s : ℝ) :
    u.k (2*t-s)=u.k s ∧ u.v (2*t-s)= -u.v s ∧
    u.p (2*t-s)=u.p s ∧ u.q (2*t-s)= -u.q s := by
  let g:=fun r=>axial (state u (2*t-r))
  have dg (r : ℝ) : HasDerivAt g (field a 0 (g r)) r := by
    have hc : HasDerivAt (fun h : ℝ=>2*t-h) (-1) r := by
      convert! (hasDerivAt_id r).const_sub (2*t) using 1
    have dz:=(state_deriv u (2*t-r)).scomp r hc
    simp only [Function.comp_def,neg_one_smul] at dz
    have d:=hasDerivAt_pi.mp dz
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [g,axial,field] using d 0
    · convert! (d 1).neg using 1
      simp [g,axial,field]
    · simpa [g,axial,field] using d 2
    · convert! (d 3).neg using 1
      simp [g,axial,field]
  have same : g t=state u t := by
    ext i
    fin_cases i <;> simp [g,axial,state,show 2*t-t=t by ring,v0,q0]
  have eq:=congrFun (state_unique dg (state_deriv u) same) s
  exact ⟨congrFun eq 0,neg_eq_iff_eq_neg.mp (congrFun eq 1),congrFun eq 2,
    neg_eq_iff_eq_neg.mp (congrFun eq 3)⟩

theorem flat_equilibrium {a b L : ℝ} (u : PeriodicSupportProfile a b L) (t : ℝ)
    (hq : u.q t=0) (hv : u.v t=0) (hm : 1+u.k t*u.p t=0)
    (hd : -(u.k t)^3/2-a*u.p t=0) : ∀s,state u s=state u t := by
  have equilibrium : field a b (state u t)=0 := by
    ext i
    fin_cases i <;> simp [field,state,hq,hv,hm,hd]
  have cc (s : ℝ) : HasDerivAt (fun _ : ℝ=>state u t) (field a b (state u t)) s := by
    rw [equilibrium]
    exact hasDerivAt_const s _
  exact congrFun (state_unique (state_deriv u) cc (t:=t) rfl)

#print axioms pure_turn_reflection
#print axioms flat_equilibrium
end ClosedSimilarity.RadialTurns
