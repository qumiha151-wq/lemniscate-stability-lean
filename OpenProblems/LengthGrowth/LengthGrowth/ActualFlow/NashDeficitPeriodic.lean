import LengthGrowth.ActualFlow.NashDeficitFlux
import LengthGrowth.ActualFlow.NashPeriodicMoments

/-! On a full period the signed flux estimate controls the deficit in the
two-sign Cauchy inequality. The period starts at a zero found by Rolle. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.BendingSublevel

/-- A nonzero periodic function of mean zero has strictly positive sign
moments and a mass deficit controlled from below by its derivative energy. -/
theorem periodic_nash_deficit {P : ℝ} (hP : 0<P) {u v : ℝ→ℝ}
    (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (avg : (∫s in 0..P,u s)=0) (var : 0<∫s in 0..P,u s^2) :
    let V:=∫s in 0..P,(max (u s) 0)^2
    let W:=∫s in 0..P,(max (-u s) 0)^2
    let M:=∫s in 0..P,max (u s) 0
    0<V ∧ 0<W ∧ 0<M ∧
    (V+W)^2/M^2 ≤ (∫s in 0..P,v s^2)*(P-M^2*(1/V+1/W)) := by
  let V:=∫s in 0..P,(max (u s) 0)^2
  let W:=∫s in 0..P,(max (-u s) 0)^2
  let M:=∫s in 0..P,max (u s) 0
  obtain ⟨total,mass,nash⟩:=periodic_nash_pair hP du cv pu pv avg var
  have vw : 0<V+W:=var.trans_eq total
  have cubes : 0<V^3+W^3 := by
    linarith only [pow_pos vw 3,mul_nonneg vw.le (sq_nonneg (V-W))]
  have mp : 0<M := by
    have mn : 0≤M:=intervalIntegral.integral_nonneg_of_forall hP.le (fun s=>le_max_right _ _)
    apply lt_of_le_of_ne mn
    intro m
    change (16*Real.pi^2/27)*(V^3+W^3)≤M^4*(∫s in 0..P,v s^2) at nash
    rw [←m] at nash
    norm_num at nash
    exact (not_le.mpr (by positivity)) nash
  have prod : 0<V*W:=pos_of_mul_pos_right
    ((mul_pos (sq_pos_of_pos mp) vw).trans_le mass) hP.le
  have vp : 0<V:=pos_of_mul_pos_left prod
    (intervalIntegral.integral_nonneg_of_forall hP.le (fun s=>sq_nonneg _))
  have wp : 0<W:=pos_of_mul_pos_right prod vp.le
  refine ⟨vp,wp,mp,?_⟩
  have cu:=continuous_iff_continuousAt.mpr (fun s=>(du s).continuousAt)
  have neg : (∫s in 0..P,max (-u s) 0)=M := by
    have diff (s : ℝ) : u s=max (u s) 0-max (-u s) 0 := by
      rcases le_total (u s) 0 with h|h
      · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    have eq : (∫s in 0..P,u s)=M-(∫s in 0..P,max (-u s) 0) := by
      calc _ = ∫s in 0..P,max (u s) 0-max (-u s) 0 :=
              intervalIntegral.integral_congr (fun s _=>diff s)
           _ = _ := intervalIntegral.integral_sub
              ((cu.max continuous_const).intervalIntegrable ..)
              ((cu.neg.max continuous_const).intervalIntegrable ..)
    exact (sub_eq_zero.mp (eq.symm.trans avg)).symm
  let G:=fun x=>∫s in 0..x,u s
  have dg (s : ℝ) : HasDerivAt G (u s) s:=intervalIntegral.integral_hasDerivAt_right
    (cu.intervalIntegrable 0 s) cu.stronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt
  have cg:=continuous_iff_continuousAt.mpr (fun s=>(dg s).continuousAt)
  obtain ⟨z,_,hz⟩:=exists_hasDerivAt_eq_zero hP cg.continuousOn (by simp [G,avg]) (fun s _=>dg s)
  have shift (f:ℝ→ℝ) (per:Function.Periodic f P) :
      (∫s in z..z+P,f s)=∫s in 0..P,f s := by
    simpa only [zero_add] using per.intervalIntegral_add_eq z 0
  have flux:=nash_deficit_flux (show z≤z+P by linarith) du cv hz ((pu z).trans hz) mp vp wp
    (shift _ (fun s=>congrArg (fun x:ℝ=>max x 0) (pu s)))
    ((shift _ (fun s=>congrArg (fun x:ℝ=>max (-x) 0) (pu s))).trans neg)
    (shift _ (fun s=>congrArg (fun x:ℝ=>(max x 0)^2) (pu s)))
    (shift _ (fun s=>congrArg (fun x:ℝ=>(max (-x) 0)^2) (pu s)))
  rw [shift _ (fun s=>congrArg (fun x:ℝ=>x^2) (pv s)),add_sub_cancel_left] at flux
  exact flux

end LengthGrowth.BendingSublevel
end

#print axioms LengthGrowth.BendingSublevel.periodic_nash_deficit
