import SolitonClassification.CurvatureJetParameters
import SolitonClassification.RadialTurnReflection

noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.ScalarReconstruction
set_option backward.isDefEq.respectTransparency false

private theorem constant_near {x y t : ℝ} {f : ℝ→ℝ} {c : ℝ}
    (h : ∀s∈Ioo x y,f s=c) (ht : t∈Ioo x y) : f=ᶠ[𝓝 t] fun _=>c := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact h z hz

/-- Constant curvature on any open subinterval extends to the whole physical
trajectory. Zero curvature gives a line; nonzero curvature gives a circle. -/
theorem physical_constant_arc {a b L x y c : ℝ} (u : PeriodicSupportProfile a b L)
    (dilate : 0<a) (xy : x<y) (arc : ∀s∈Ioo x y,u.k s=c) : ∀s,u.k s=c := by
  obtain ⟨t,xt,ty⟩:=exists_between xy
  have ht : t∈Ioo x y := ⟨xt,ty⟩
  have vz (s : ℝ) (hs : s∈Ioo x y) : u.v s=0 :=
    (u.dk s).unique ((hasDerivAt_const s c).congr_of_eventuallyEq (constant_near arc hs))
  have vdz (s : ℝ) (hs : s∈Ioo x y) : -(u.k s)^3/2-a*u.p s-b*u.q s=0 :=
    (u.dv s).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq (constant_near vz hs))
  have fc (s : ℝ) (hs : s∈Ioo x y) : force u.k s=c^3/2 := by
    rw [force_eq_profileForce u]
    dsimp only [PeriodicSupportProfile.force]
    have e:=vdz s hs
    rw [arc s hs] at e
    linarith
  have fz (s : ℝ) (hs : s∈Ioo x y) : deriv (force u.k) s=0 :=
    ((hasDerivAt_const s (c^3/2)).congr_of_eventuallyEq (constant_near fc hs)).deriv
  by_cases zero : c=0
  · subst c
    have df:=(force_hasDerivAt_of_profile u t).deriv
    have spin : b=0 := by
      rw [fz t ht,arc t ht,zero_mul,zero_sub] at df
      linarith
    subst b
    have pz : u.p t=0 := by
      have e:=vdz t ht
      rw [arc t ht] at e
      have ap : a*u.p t=0 := by linarith
      exact (mul_eq_zero.mp ap).resolve_left dilate.ne'
    let line (s : ℝ) : RadialTurns.State := ![0,0,0,u.q t+(s-t)]
    have dl (s : ℝ) : HasDerivAt line (RadialTurns.field a 0 (line s)) s := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [line,RadialTurns.field] using hasDerivAt_const s (0:ℝ)
      · simpa [line,RadialTurns.field] using hasDerivAt_const s (0:ℝ)
      · simpa [line,RadialTurns.field] using hasDerivAt_const s (0:ℝ)
      · convert! ((hasDerivAt_id s).sub_const t).const_add (u.q t) using 1
        simp [line,RadialTurns.field]
    have same : RadialTurns.state u t=line t := by
      ext i
      fin_cases i <;> simp [RadialTurns.state,line,arc t ht,vz t ht,pz]
    intro s
    exact congrFun (congrFun (RadialTurns.state_unique (RadialTurns.state_deriv u) dl same) s) 0
  · have nrm : a^2+b^2≠0 := by positivity
    have pp (s : ℝ) (hs : s∈Ioo x y) :
        u.p s=(-a*(c^3/2)-b*b/c)/(a^2+b^2) := by
      have kn : u.k s≠0 := (arc s hs) ▸ zero
      simpa only [arc s hs,fc s hs,fz s hs,zero_add] using (physical_support_at_measurement u s kn nrm).1
    have qq (s : ℝ) (hs : s∈Ioo x y) :
        u.q s=(-b*(c^3/2)+a*b/c)/(a^2+b^2) := by
      have kn : u.k s≠0 := (arc s hs) ▸ zero
      simpa only [arc s hs,fc s hs,fz s hs,zero_add] using (physical_support_at_measurement u s kn nrm).2
    have states (s : ℝ) (hs : s∈Ioo x y) : RadialTurns.state u s=RadialTurns.state u t := by
      ext i
      fin_cases i <;> simp [RadialTurns.state,arc s hs,arc t ht,vz s hs,vz t ht,pp s hs,pp t ht,qq s hs,qq t ht]
    have near : RadialTurns.state u=ᶠ[𝓝 t] fun _=>RadialTurns.state u t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      exact states z hz
    have field0:=(RadialTurns.state_deriv u t).unique ((hasDerivAt_const t (RadialTurns.state u t)).congr_of_eventuallyEq near)
    have dc (s : ℝ) : HasDerivAt (fun _ : ℝ=>RadialTurns.state u t)
        (RadialTurns.field a b (RadialTurns.state u t)) s := by
      rw [field0]
      exact hasDerivAt_const s _
    intro s
    exact (congrFun (congrFun (RadialTurns.state_unique (RadialTurns.state_deriv u) dc (t:=t) rfl) s) 0).trans (arc t ht)

theorem physical_regular_point_in_every_interval {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (dilate : 0<a) (non : ∃s t,u.k s≠u.k t) {x y : ℝ} (xy : x<y) :
    ∃s∈Ioo x y,rateDet u.k s≠0 := by
  have varies : ∃s∈Ioo x y,∃t∈Ioo x y,u.k s≠u.k t := by
    by_contra! same
    obtain ⟨w,xw,wy⟩:=exists_between xy
    have all:=physical_constant_arc u dilate xy (fun r hr=>same r hr w ⟨xw,wy⟩)
    obtain ⟨s,t,ne⟩:=non
    exact ne ((all s).trans (all t).symm)
  obtain ⟨s,hs,nz,_⟩:=physical_rates_from_arc u varies
  exact ⟨s,hs,nz⟩

#print axioms physical_constant_arc
#print axioms physical_regular_point_in_every_interval
end ClosedSimilarity.ScalarReconstruction
