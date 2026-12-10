import SolitonClassification.SharpNashPair

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.BendingSublevel

private theorem sign_mass_bound {a b V W M : ℝ} (hab : a≤b) (pos : 0<V+W)
    {p n : ℝ → ℝ} (cp : Continuous p) (cn : Continuous n) (dis : ∀s,p s*n s=0)
    (pm : (∫s in a..b,p s)=M) (nm : (∫s in a..b,n s)=M)
    (pv : (∫s in a..b,p s^2)=V) (nv : (∫s in a..b,n s^2)=W) :
    M^2*(V+W)≤(b-a)*(V*W) := by
  let f:=fun s=>W*p s+V*n s
  have cf : Continuous f := (cp.const_mul W).add (cn.const_mul V)
  have avg : (∫s in a..b,f s)=(V+W)*M := by
    dsimp only [f]
    rw [intervalIntegral.integral_add (f:=fun s=>W*p s) (g:=fun s=>V*n s)
      ((cp.const_mul W).intervalIntegrable ..) ((cn.const_mul V).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,pm,nm]
    ring
  have point (s : ℝ) : f s^2=W^2*p s^2+V^2*n s^2 := by
    dsimp only [f]
    linear_combination 2*W*V*(dis s)
  have sq : (∫s in a..b,f s^2)=V*W*(V+W) := by
    simp_rw [point]
    rw [intervalIntegral.integral_add (f:=fun s=>W^2*p s^2) (g:=fun s=>V^2*n s^2)
      (((cp.pow 2).const_mul _).intervalIntegrable ..) (((cn.pow 2).const_mul _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,pv,nv]
    ring
  have cs:=interval_integral_mul_sq_le (f:=fun _ : ℝ=>1) continuous_const cf hab
  have cs' : (∫s in a..b,f s)^2≤(b-a)*(∫s in a..b,f s^2) := by simpa using cs
  rw [avg,sq] at cs'
  apply le_of_mul_le_mul_right (a:=V+W) _ pos
  linarith only [cs']

private theorem split_nash_interval {a b : ℝ} (hab : a≤b) {u v : ℝ → ℝ}
    (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (ua : u a=0) (ub : u b=0) (avg : (∫s in a..b,u s)=0) (var : 0<∫s in a..b,u s^2) :
    let V:=∫s in a..b,(max (u s) 0)^2
    let W:=∫s in a..b,(max (-u s) 0)^2
    let M:=∫s in a..b,max (u s) 0
    (∫s in a..b,u s^2)=V+W ∧ M^2*(V+W)≤(b-a)*(V*W) ∧
    (16*Real.pi^2/27)*(V^3+W^3)≤M^4*(∫s in a..b,v s^2) := by
  let p:=fun s=>max (u s) 0
  let n:=fun s=>max (-u s) 0
  let V:=∫s in a..b,p s^2
  let W:=∫s in a..b,n s^2
  let M:=∫s in a..b,p s
  have cu:=continuous_iff_continuousAt.mpr (fun s=>(du s).continuousAt)
  have cp : Continuous p:=cu.max continuous_const
  have cn : Continuous n:=cu.neg.max continuous_const
  have dis (s : ℝ) : p s*n s=0 := by
    rcases le_total (u s) 0 with q|q
    · simp [p,max_eq_right q]
    · simp [n,max_eq_right (neg_nonpos.mpr q)]
  have diff (s : ℝ) : u s=p s-n s := by
    rcases le_total (u s) 0 with q|q
    · simp [p,n,max_eq_right q,max_eq_left (neg_nonneg.mpr q)]
    · simp [p,n,max_eq_left q,max_eq_right (neg_nonpos.mpr q)]
  have ss (s : ℝ) : u s^2=p s^2+n s^2 := by
    calc u s^2=(p s-n s)^2 := congrArg (fun x:ℝ=>x^2) (diff s)
         _ = _ := by linear_combination -2*(dis s)
  have total : (∫s in a..b,u s^2)=V+W := by
    simp_rw [ss]
    exact intervalIntegral.integral_add ((cp.pow 2).intervalIntegrable ..) ((cn.pow 2).intervalIntegrable ..)
  have eqm : (∫s in a..b,n s)=M := by
    have id : (∫s in a..b,u s)=(∫s in a..b,p s)-(∫s in a..b,n s) := by
      calc _ = ∫s in a..b,p s-n s := intervalIntegral.integral_congr (fun s _=>diff s)
           _ = _ := intervalIntegral.integral_sub (cp.intervalIntegrable ..) (cn.intervalIntegrable ..)
    change (∫s in a..b,n s)=(∫s in a..b,p s)
    linarith only [id,avg]
  obtain ⟨z,hz,top⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cu.continuousOn
  obtain ⟨t,ht,bot⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cu.neg.continuousOn
  let H:=u z
  let K:=-u t
  have htop (s : ℝ) (hs : s∈Icc a b) : u s≤H:=top hs
  have hbot (s : ℝ) (hs : s∈Icc a b) : -u s≤K:=bot hs
  have hn : 0≤H := by simpa only [ua] using htop a ⟨le_rfl,hab⟩
  have kn : 0≤K := by simpa only [ua,neg_zero] using hbot a ⟨le_rfl,hab⟩
  have sqBound {g : ℝ→ℝ} {B : ℝ} (cg : Continuous g) (nn : ∀s,0≤g s)
      (ce : ∀s∈Icc a b,g s≤B) :
      (∫s in a..b,g s^2)≤B*(∫s in a..b,g s) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab ((cg.pow 2).intervalIntegrable ..) ((cg.const_mul _).intervalIntegrable ..)
    intro s hs
    change g s^2≤B*g s
    nlinarith only [mul_nonneg (nn s) (sub_nonneg.mpr (ce s hs))]
  have high : V≤H*M:=sqBound cp (fun s=>le_max_right _ _)
    (fun s hs=>max_le (htop s hs) hn)
  have low := sqBound cn (fun s=>le_max_right _ _) (fun s hs=>max_le (hbot s hs) kn)
  rw [eqm] at low
  change W≤K*M at low
  have vw : 0<V+W := total ▸ var
  have mn : 0<M:=by
    by_contra! h
    linarith only [vw,high,low,mul_nonpos_of_nonneg_of_nonpos hn h,mul_nonpos_of_nonneg_of_nonpos kn h]
  have posSq {g : ℝ→ℝ} (cg : Continuous g) (mass : (∫s in a..b,g s)=M) :
      0<∫s in a..b,g s^2 := by
    have cs:=interval_integral_mul_sq_le (f:=fun _ : ℝ=>1) continuous_const cg hab
    have cs' : M^2≤(b-a)*(∫s in a..b,g s^2) := by simpa [mass] using cs
    exact pos_of_mul_pos_right ((sq_pos_of_pos mn).trans_le cs') (sub_nonneg.mpr hab)
  have vp : 0<V := posSq cp rfl
  have wp : 0<W := posSq cn eqm
  have hp:=pos_of_mul_pos_left (vp.trans_le high) mn.le
  have kp:=pos_of_mul_pos_left (wp.trans_le low) mn.le
  exact ⟨total,sign_mass_bound hab vw cp cn dis rfl eqm rfl rfl,
    nash_pair_of_peaks hz ht hp kp du cv ua ub rfl rfl htop hbot rfl eqm vp wp⟩

/-- Real periodic, sharp two-sign Nash and disjoint-support mass inequalities,
stated entirely in terms of the function and its derivative. -/
theorem periodic_nash_pair {P : ℝ} (hP : 0<P) {u v : ℝ→ℝ}
    (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (avg : (∫s in 0..P,u s)=0) (var : 0<∫s in 0..P,u s^2) :
    let V:=∫s in 0..P,(max (u s) 0)^2
    let W:=∫s in 0..P,(max (-u s) 0)^2
    let M:=∫s in 0..P,max (u s) 0
    (∫s in 0..P,u s^2)=V+W ∧ M^2*(V+W)≤P*(V*W) ∧
    (16*Real.pi^2/27)*(V^3+W^3)≤M^4*(∫s in 0..P,v s^2) := by
  let G:=fun x=>∫s in 0..x,u s
  have cu:=continuous_iff_continuousAt.mpr (fun s=>(du s).continuousAt)
  have dg(s : ℝ) : HasDerivAt G (u s) s:=intervalIntegral.integral_hasDerivAt_right
    (cu.intervalIntegrable 0 s) cu.stronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt
  have cg:=continuous_iff_continuousAt.mpr (fun s=>(dg s).continuousAt)
  obtain ⟨z,_,hz⟩:=exists_hasDerivAt_eq_zero hP cg.continuousOn (by simp [G,avg]) (fun s _=>dg s)
  have shift (f:ℝ→ℝ) (per:Function.Periodic f P) :
      (∫s in z..z+P,f s)=∫s in 0..P,f s := by simpa only [zero_add] using per.intervalIntegral_add_eq z 0
  have su:=shift (fun s=>u s^2) (fun s=>congrArg (fun x:ℝ=>x^2) (pu s))
  have r:=split_nash_interval (show z≤z+P by linarith) du cv hz ((pu z).trans hz)
    ((shift _ pu).trans avg) (su.symm ▸ var)
  dsimp only at r ⊢
  rwa [su,shift _ (fun s=>congrArg (fun x:ℝ=>(max x 0)^2) (pu s)),
    shift _ (fun s=>congrArg (fun x:ℝ=>(max (-x) 0)^2) (pu s)),
    shift _ (fun s=>congrArg (fun x:ℝ=>max x 0) (pu s)),
    shift _ (fun s=>congrArg (fun x:ℝ=>x^2) (pv s)),add_sub_cancel_left] at r

end ClosedSimilarity.LowBending.BendingSublevel
#print axioms ClosedSimilarity.LowBending.BendingSublevel.periodic_nash_pair
