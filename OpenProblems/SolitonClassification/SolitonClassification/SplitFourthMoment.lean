import SolitonClassification.LowBendingMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ClosedSimilarity.LowBending.BendingSublevel

private theorem posSquare_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hl|he|hr
  · rw [max_eq_right hl.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy using by simp [max_eq_right hy.le]
  · subst x
    simp only [max_self,mul_zero]
    have l : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem
      · intro y hy; simp [max_eq_right (show y≤0 from hy)]
      · exact (show (0:ℝ)≤0 from le_rfl)
    have r : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) 0 (Ici 0) 0 := by
      have sq : HasDerivAt (fun y : ℝ => y^2) 0 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
      apply sq.hasDerivWithinAt.congr_of_mem
      · intro y hy; simp [max_eq_left (show 0≤y from hy)]
      · exact (show (0:ℝ)≤0 from le_rfl)
    have all : Iic (0:ℝ) ∪ Ici 0 = univ := by ext y; simp
    simpa only [all,hasDerivWithinAt_univ] using l.union r
  · rw [max_eq_left hr.le]
    have sq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
    apply sq.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy using by simp [max_eq_left hy.le]

private theorem fourth_flux {a b : ℝ} {u v : ℝ → ℝ}
    (cu : Continuous u) (cv : Continuous v)
    (d2 : ∀s, HasDerivAt (fun x => u x^2) (2*u s*v s) s)
    (ua : u a=0) (ub : u b=0) :
    ∃H : ℝ → ℝ, Continuous H ∧
      (∫ s in a..b,u s^4) = -2*(∫ s in a..b,H s*u s*v s) ∧
      (∫ s in a..b,(H s*u s)^2) = (∫ s in a..b,u s^2)^3/12 := by
  let V := ∫ s in a..b,u s^2
  let H := fun x => (∫ s in a..x,u s^2)-V/2
  have cg := cu.pow 2
  have dh (s : ℝ) : HasDerivAt H (u s^2) s :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a s)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).sub_const _
  have ch := continuous_iff_continuousAt.mpr (fun s => (dh s).continuousAt)
  have ha : H a = -V/2 := by simp [H,neg_div]
  have hb : H b = V/2 := by dsimp only [H];change V-V/2=V/2;ring
  refine ⟨H,ch,?_,?_⟩
  · have dp (s : ℝ) : HasDerivAt (fun x => H x*u x^2) (u s^4+2*(H s*u s*v s)) s := by
      apply ((dh s).mul (d2 s)).congr_deriv
      ring
    have cf := (ch.mul cu).mul cv
    have ex := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
      (fun s _ => dp s) (((cu.pow 4).add (cf.const_mul 2)).intervalIntegrable a b)
    rw [ua,ub,intervalIntegral.integral_add (f:=fun s=>u s^4) (g:=fun s=>2*(H s*u s*v s)) ((cu.pow 4).intervalIntegrable a b)
      ((cf.const_mul 2).intervalIntegrable a b),intervalIntegral.integral_const_mul] at ex
    linarith only [ex]
  · have dc (s : ℝ) : HasDerivAt (fun x => (H x)^3/3) ((H s*u s)^2) s := by
      apply (((dh s).pow 3).div_const 3).congr_deriv
      dsimp
      ring
    have ex := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
      (fun s _ => dc s) (((ch.mul cu).pow 2).intervalIntegrable a b)
    rw [ex,ha,hb]
    change (V/2)^3/3-(-V/2)^3/3=V^3/12
    ring

/-- The two sign masses enter with separate third powers, even across nonsimple zeros. -/
theorem split_fourth_zero_endpoints {a b : ℝ} (hab : a≤b) {u v : ℝ → ℝ}
    (du : ∀s, HasDerivAt u (v s) s) (cv : Continuous v) (ua : u a=0) (ub : u b=0) :
    3*(∫s in a..b,u s^4)^2 ≤
    ((∫s in a..b,(max (u s) 0)^2)^3+(∫s in a..b,(max (-u s) 0)^2)^3)*(∫s in a..b,v s^2) := by
  let p := fun s => max (u s) 0
  let n := fun s => max (-u s) 0
  have cu := continuous_iff_continuousAt.mpr (fun s => (du s).continuousAt)
  have cp : Continuous p := cu.max continuous_const
  have cn : Continuous n := cu.neg.max continuous_const
  have dp (s : ℝ) : HasDerivAt (fun x => p x^2) (2*p s*v s) s :=
    (posSquare_deriv (u s)).comp s (du s)
  have dn (s : ℝ) : HasDerivAt (fun x => n x^2) (2*n s*(-v s)) s := by
    have df : HasDerivAt (fun x=> -u x) (-v s) s := (du s).neg
    exact (posSquare_deriv (-u s)).comp s df
  obtain ⟨A,cA,fA,sA⟩ := fourth_flux (a:=a) (b:=b) cp cv dp (by simp [p,ua]) (by simp [p,ub])
  obtain ⟨B,cB,fB,sB⟩ := fourth_flux (a:=a) (b:=b) cn cv.neg dn (by simp [n,ua]) (by simp [n,ub])
  change (∫s in a..b,n s^4)= -2*(∫s in a..b,B s*n s*(-v s)) at fB
  let w := fun s => A s*p s-B s*n s
  have cw : Continuous w := (cA.mul cp).sub (cB.mul cn)
  have split (s) : u s^4=p s^4+n s^4 := by
    by_cases h : 0≤u s
    · simp [p,n,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [p,n,max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))];ring
  have sa (s) : w s^2=(A s*p s)^2+(B s*n s)^2 := by
    by_cases h : 0≤u s
    · simp [w,n,max_eq_right (neg_nonpos.mpr h)]
    · simp [w,p,max_eq_right (le_of_not_ge h)]
  have flux (s) : w s*v s=(A s*p s*v s)+(B s*n s*(-v s)) := by dsimp [w];ring
  have h1 : (∫s in a..b,u s^4)= -2*(∫s in a..b,w s*v s) := by
    simp_rw [split,flux]
    rw [intervalIntegral.integral_add (f:=fun s=>p s^4) (g:=fun s=>n s^4) ((cp.pow 4).intervalIntegrable ..) ((cn.pow 4).intervalIntegrable ..),
      intervalIntegral.integral_add (f:=fun s=>A s*p s*v s) (g:=fun s=>B s*n s*(-v s)) (((cA.mul cp).mul cv).intervalIntegrable ..)
      (((cB.mul cn).mul cv.neg).intervalIntegrable ..)]
    linarith only [fA,fB]
  have h2 : (∫s in a..b,w s^2)=((∫s in a..b,p s^2)^3+(∫s in a..b,n s^2)^3)/12 := by
    simp_rw [sa]
    rw [intervalIntegral.integral_add (f:=fun s=>(A s*p s)^2) (g:=fun s=>(B s*n s)^2) (((cA.mul cp).pow 2).intervalIntegrable ..)
      (((cB.mul cn).pow 2).intervalIntegrable ..),sA,sB]
    ring
  have cs := interval_integral_mul_sq_le cw cv hab
  rw [h2] at cs
  rw [h1]
  change 3*(-2*(∫s in a..b,w s*v s))^2≤
    ((∫s in a..b,p s^2)^3+(∫s in a..b,n s^2)^3)*(∫s in a..b,v s^2)
  linarith only [cs]

/-- Intrinsic split fourth-moment inequality for any continuously differentiable
mean-zero periodic real function. No choice of zero is part of the input. -/
theorem periodic_split_fourth {P : ℝ} (hP : 0<P) {u v : ℝ → ℝ}
    (du : ∀s, HasDerivAt u (v s) s) (cv : Continuous v)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (avg : (∫ s in 0..P,u s)=0) :
    3*(∫s in 0..P,u s^4)^2 ≤
    ((∫s in 0..P,(max (u s) 0)^2)^3+(∫s in 0..P,(max (-u s) 0)^2)^3)*(∫s in 0..P,v s^2) := by
  let G := fun x => ∫s in 0..x,u s
  have cu := continuous_iff_continuousAt.mpr (fun s => (du s).continuousAt)
  have dg (s : ℝ) : HasDerivAt G (u s) s := intervalIntegral.integral_hasDerivAt_right
    (cu.intervalIntegrable 0 s) cu.stronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt
  have cg := continuous_iff_continuousAt.mpr (fun s => (dg s).continuousAt)
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_zero hP cg.continuousOn (by simp [G,avg]) (fun s _ => dg s)
  have bound := split_fourth_zero_endpoints (show z≤z+P by linarith) du cv hz ((pu z).trans hz)
  have shift (f : ℝ → ℝ) (pf : Function.Periodic f P) :
      (∫s in z..z+P,f s)=∫s in 0..P,f s := by simpa only [zero_add] using pf.intervalIntegral_add_eq z 0
  rwa [shift _ (fun s => congrArg (fun x => x^4) (pu s)),
    shift _ (fun s => congrArg (fun x => (max x 0)^2) (pu s)),
    shift _ (fun s => congrArg (fun x => (max (-x) 0)^2) (pu s)),
    shift _ (fun s => congrArg (fun x => x^2) (pv s))] at bound

end ClosedSimilarity.LowBending.BendingSublevel
#print axioms ClosedSimilarity.LowBending.BendingSublevel.periodic_split_fourth
