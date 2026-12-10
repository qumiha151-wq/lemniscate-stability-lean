import LengthGrowth.ActualFlow.DefectFlowSublevel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

namespace LengthGrowth.NashConstants
theorem nash_peak (t : ℝ) : 0≤t^4-(256/27)*(t-1) := by
  have id : t^4-(256/27)*(t-1)=(t-4/3)^2*((t+4/3)^2+32/9) := by ring
  rw [id]
  positivity

end LengthGrowth.NashConstants

section
namespace LengthGrowth.NashConstants

/-- A sharper joint-test coefficient over the full variance ratio interval. -/
theorem joint_test_sixty_one {t s : ℝ} (ht : 0≤t) (cap : t≤2)
    (mass : s^2=(1+t)*(9+t)) :
    (1+t)*(3-t+s)≤6+(178/25)*t := by
  have diff : 0≤1700+1384*t-1100*t^2 := by
    nlinarith only [ht,sub_nonneg.mpr cap,mul_nonneg ht (sub_nonneg.mpr cap)]
  have square : ((1+t)*s)^2≤(3+(128/25)*t+t^2)^2 := by
    rw [mul_pow,mass]
    nlinarith only [mul_nonneg ht diff]
  have upper := le_of_sq_le_sq square (show 0≤3+(128/25)*t+t^2 by positivity)
  linarith only [upper]

theorem scaled_sixty_one {P V X : ℝ} (hp : 0≤P) (hv : 0≤V) (cap : V≤2*P)
    (h : X^2≤(P+V)^3*(9*P+V)) : X≤3*P^2+(128/25)*P*V+V^2 := by
  have dk : 0≤1700*P^2+1384*P*V-1100*V^2 := by
    nlinarith only [mul_nonneg hp hv,mul_nonneg hp (sub_nonneg.mpr cap),mul_nonneg hv (sub_nonneg.mpr cap)]
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg hp hv) dk])

/-- Homogeneous passage from the two real-function inequalities to the
dimensionless Nash and fourth-moment relation. -/
theorem combine_sign_moments {L V Q A B M I : ℝ}
    (l : 0<L) (v : 0<V) (q : 0≤Q) (a : 0≤A) (b : 0≤B)
    (total : V=A+B) (mass : M^2*V≤L*(A*B))
    (gn : 3*I^2≤(A^3+B^3)*Q)
    (nh : (16*Real.pi^2/27)*(A^3+B^3)≤M^4*Q) :
    3*(L*I/V^2)^2+4*Real.pi*(L*I/V^2)≤L^2*Q/V := by
  let T:=A*B
  have tp : 0≤T:=mul_nonneg a b
  have ms : (M^2*V)^2≤(L*T)^2 := sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg l.le tp))
    (mul_nonneg (sq_nonneg M) v.le)) mass
  have bandSq : (4*Real.pi*V*I)^2≤(3*Q*L*T)^2 := by
    calc
      _ ≤ (16*Real.pi^2/3)*V^2*((A^3+B^3)*Q) := by
        nlinarith only [mul_le_mul_of_nonneg_left gn (show 0≤16*Real.pi^2*V^2 by positivity)]
      _ ≤ 9*V^2*M^4*Q^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right nh (show 0≤9*V^2*Q by positivity)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ms (show 0≤9*Q^2 by positivity)]
  have band := le_of_sq_le_sq bandSq (by positivity)
  have comb : 3*L*I^2+4*Real.pi*I*V^2≤L*V^3*Q := by
    have ex : V^3=A^3+B^3+3*V*T := by dsimp only [T];rw [total];ring
    nlinarith only [mul_le_mul_of_nonneg_right band v.le,mul_le_mul_of_nonneg_left gn l.le,
      congrArg (fun x:ℝ=>L*x*Q) ex]
  apply le_of_mul_le_mul_right (a:=V^4) _ (pow_pos v 4)
  calc
    _ = L*(3*L*I^2+4*Real.pi*I*V^2) := by field_simp
    _ ≤ L*(L*V^3*Q) := mul_le_mul_of_nonneg_left comb l.le
    _ = _ := by field_simp

/-- At the explicit comparison-curve energy the two interpolation estimates
alone contradict a nonnegative rate, without a Fourier closure assumption. -/
theorem no_first_band_needed {d q z : ℝ} (hz : 0≤z)
    (cap : d≤(37069/5000)*Real.pi^2)
    (fourth : 2*(q+(61/50)*(4*Real.pi^2))≤d*z)
    (nash : 3*z^2+4*Real.pi*z≤q) : False := by
  have piBound : (37069/5000)*Real.pi<233/10 := by linarith only [Real.pi_lt_d4]
  have dBound : d≤(233/10)*Real.pi := by
    linarith only [cap,mul_le_mul_of_nonneg_right piBound.le Real.pi_pos.le]
  nlinarith only [fourth,nash,mul_le_mul_of_nonneg_right dBound hz,
    sq_nonneg (z-(51/40)*Real.pi),sq_pos_of_pos Real.pi_pos]

end LengthGrowth.NashConstants
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace LengthGrowth.BendingSublevel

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

end LengthGrowth.BendingSublevel
end

section
open MeasureTheory Set
namespace LengthGrowth.BendingSublevel

private def nashWeight (H x : ℝ) := Real.sqrt (max x 0*(H-max x 0))

private theorem weight_cont (H : ℝ) : Continuous (nashWeight H) := by unfold nashWeight;fun_prop

private theorem semicircle_area {H : ℝ} (hp : 0<H) :
    (∫x in 0..H,nashWeight H x)=Real.pi*H^2/8 := by
  let c := 2/H
  have cp : 0<c := by dsimp [c];positivity
  have endpt : c*H+(-1)=1 := by dsimp [c];field_simp;ring
  have point (x : ℝ) (hx : x∈uIcc (0:ℝ) H) :
      nashWeight H x=(H/2)*Real.sqrt (1-(c*x+(-1))^2) := by
    rw [uIcc_of_le hp.le] at hx
    have rad : x*(H-x)=(H/2)^2*(1-(c*x+(-1))^2) := by dsimp [c];field_simp;ring
    rw [nashWeight,max_eq_left hx.1,rad,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0≤H/2)]
  calc
    _ = ∫x in 0..H,(H/2)*Real.sqrt (1-(c*x+(-1))^2) := intervalIntegral.integral_congr point
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add (f:=fun x=>Real.sqrt (1-x^2)) cp.ne' (-1),
        endpt,mul_zero,zero_add,integral_sqrt_one_sub_sq,smul_eq_mul]
      dsimp [c]
      field_simp
      ring

/-- A continuous Cauchy test for one sign lobe, with sharp semicircle
constant. Its support is disjoint from the corresponding opposite-sign test. -/
theorem positive_nash_direction {a b z H : ℝ} (hz : z∈Icc a b) (hp : 0<H)
    {u v : ℝ → ℝ} (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (ua : u a=0) (ub : u b=0) (peak : u z=H) (cap : ∀s∈Icc a b,u s≤H) :
    ∃w : ℝ → ℝ, Continuous w ∧ (∀s,u s≤0 → w s=0) ∧
    (∫s in a..b,w s*v s)=Real.pi*H^2/4 ∧
    (∫s in a..b,w s^2)=H*(∫s in a..b,max (u s) 0)-(∫s in a..b,(max (u s) 0)^2) := by
  let h := nashWeight H
  let p := fun s=>max (u s) 0
  let w := fun s=>if s≤z then h (u s) else -(h (u s))
  let G := fun x=>∫y in 0..x,h y
  have cu := continuous_iff_continuousAt.mpr (fun s=>(du s).continuousAt)
  have ch : Continuous h := weight_cont H
  have cp : Continuous p := cu.max continuous_const
  have hmax : h (u z)=0 := by simp [peak,h,nashWeight,max_eq_left hp.le]
  have cw : Continuous w := by
    apply Continuous.if_le (ch.comp cu) (ch.comp cu).neg continuous_id continuous_const
    intro s hs
    change s=z at hs
    rw [hs];simp [hmax]
  refine ⟨w,cw,?_,?_,?_⟩
  · intro s hs
    have h0 : h (u s)=0 := by simp [h,nashWeight,max_eq_right hs]
    simp [w,h0]
  · have dG (x : ℝ) : HasDerivAt G (h x) x := intervalIntegral.integral_hasDerivAt_right
      (ch.intervalIntegrable 0 x) ch.stronglyMeasurable.stronglyMeasurableAtFilter ch.continuousAt
    have dc (s : ℝ) : HasDerivAt (fun x=>G (u x)) (h (u s)*v s) s := (dG (u s)).comp s (du s)
    have ci := (ch.comp cu).mul cv
    have int (x y : ℝ) : (∫s in x..y,h (u s)*v s)=G (u y)-G (u x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dc s) (ci.intervalIntegrable ..)
    have first : (∫s in a..z,w s*v s)=(∫s in a..z,h (u s)*v s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz.1] at hs
      simp [w,hs.2]
    have second : (∫s in z..b,w s*v s)= -(∫s in z..b,h (u s)*v s) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hz.2] at hs
      rcases eq_or_lt_of_le hs.1 with he|hl
      · subst s;simp [w,hmax]
      · simp [w,not_le.mpr hl]
    rw [←intervalIntegral.integral_add_adjacent_intervals (f:=fun s=>w s*v s) ((cw.mul cv).intervalIntegrable a z)
      ((cw.mul cv).intervalIntegrable z b),first,second,int,int,ua,ub,peak]
    have area : G H=Real.pi*H^2/8 := semicircle_area hp
    have gz : G 0=0 := by simp [G]
    rw [area,gz]
    ring
  · have point (s : ℝ) (hs : s∈uIcc a b) : w s^2=H*p s-p s^2 := by
      rw [uIcc_of_le (le_trans hz.1 hz.2)] at hs
      have lo : 0≤p s := le_max_right _ _
      have hi : p s≤H := max_le (cap s hs) hp.le
      have square : h (u s)^2=p s*(H-p s) :=
        Real.sq_sqrt (mul_nonneg lo (sub_nonneg.mpr hi))
      by_cases le : s≤z <;> simp [w,le,square] <;> ring
    calc
      _ = ∫s in a..b,H*p s-p s^2 := intervalIntegral.integral_congr point
      _ = _ := by
        rw [intervalIntegral.integral_sub (f:=fun s=>H*p s) (g:=fun s=>p s^2)
          ((cp.const_mul H).intervalIntegrable ..) ((cp.pow 2).intervalIntegrable ..),
          intervalIntegral.integral_const_mul]

end LengthGrowth.BendingSublevel
end

section
open MeasureTheory Set
namespace LengthGrowth.BendingSublevel

private theorem nash_two_directions {a b : ℝ} (hab : a≤b) {v p n : ℝ → ℝ}
    (cv : Continuous v) (cp : Continuous p) (cn : Continuous n)
    (disjoint : ∀s,p s*n s=0) {A B V W : ℝ}
    (pa : (∫s in a..b,p s*v s)=A) (na : (∫s in a..b,n s*v s)=B)
    (ps : (∫s in a..b,p s^2)=V) (ns : (∫s in a..b,n s^2)=W)
    (vp : 0<V) (wp : 0<W) :
    A^2/V+B^2/W≤∫s in a..b,v s^2 := by
  let r:=A/V
  let t:=B/W
  have point (s : ℝ) : (v s-r*p s-t*n s)^2 =
      v s^2+(-2*r)*(p s*v s)+(-2*t)*(n s*v s)+r^2*p s^2+t^2*n s^2 := by
    linear_combination 2*r*t*(disjoint s)
  have non := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hab
    (fun s=>sq_nonneg (v s-r*p s-t*n s))
  simp_rw [point] at non
  simp (disch := (apply Continuous.intervalIntegrable;fun_prop)) only
    [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,ps,ns,pa,na] at non
  have rr : r*V=A := by dsimp [r];field_simp
  have tt : t*W=B := by dsimp [t];field_simp
  have i1 : A^2/V=r*A := by dsimp [r];ring
  have i2 : B^2/W=t*B := by dsimp [t];ring
  rw [i1,i2]
  linarith only [non,congrArg (fun y:ℝ=>r*y) rr,congrArg (fun y:ℝ=>t*y) tt]

private theorem nash_lobe_ratio {H M V N : ℝ} (hp : 0<H) (vp : 0<V)
    (np : 0<N) (nn : N=H*M-V) :
    (16*Real.pi^2/27)*V^3 ≤ ((Real.pi*H^2/4)^2/N)*M^4 := by
  have peak := LengthGrowth.NashConstants.nash_peak (H*M/V)
  have raw : (256:ℝ)*V^3*(H*M-V)≤27*(H*M)^4 := by
    field_simp [vp.ne'] at peak
    nlinarith only [peak]
  have scaled:=mul_le_mul_of_nonneg_left raw (sq_nonneg Real.pi)
  rw [←nn] at scaled
  calc
    _ ≤ ((Real.pi*H^2/4)^2*M^4)/N := (le_div_iff₀ np).mpr (by linarith only [scaled])
    _ = _ := by field_simp

/-- Sharp signed Nash estimate with a common L¹ mass. Each sign may have
several connected components; the two maxima need not occur in a prescribed order. -/
theorem nash_pair_of_peaks {a b z w H K M : ℝ}
    (hz : z∈Icc a b) (hw : w∈Icc a b) (hp : 0<H) (kp : 0<K)
    {u v : ℝ → ℝ} (du : ∀s,HasDerivAt u (v s) s) (cv : Continuous v)
    (ua : u a=0) (ub : u b=0)
    (peak : u z=H) (trough : -u w=K)
    (cap : ∀s∈Icc a b,u s≤H) (base : ∀s∈Icc a b,-u s≤K)
    (mp : (∫s in a..b,max (u s) 0)=M) (mn : (∫s in a..b,max (-u s) 0)=M)
    (vp : 0<(∫s in a..b,(max (u s) 0)^2)) (vn : 0<(∫s in a..b,(max (-u s) 0)^2)) :
    (16*Real.pi^2/27)*((∫s in a..b,(max (u s) 0)^2)^3+(∫s in a..b,(max (-u s) 0)^2)^3)
      ≤ M^4*(∫s in a..b,v s^2) := by
  let V:=∫s in a..b,(max (u s) 0)^2
  let W:=∫s in a..b,(max (-u s) 0)^2
  let P:=H*M-V
  let N:=K*M-W
  have hab := le_trans hz.1 hz.2
  obtain ⟨p,cp,supp,pa,ps⟩:=positive_nash_direction hz hp du cv ua ub peak cap
  have dm (s : ℝ) : HasDerivAt (fun x=> -u x) (-v s) s := (du s).neg
  obtain ⟨n,cn,sunn,na,ns⟩:=positive_nash_direction hw kp dm cv.neg
    (by simp [ua]) (by simp [ub]) trough base
  rw [mp] at ps
  rw [mn] at ns
  change (∫s in a..b,p s^2)=P at ps
  change (∫s in a..b,n s^2)=N at ns
  change (∫s in a..b,n s*(-v s))=Real.pi*K^2/4 at na
  let n' := fun s=> -n s
  have negA : (∫s in a..b,n' s*v s)=Real.pi*K^2/4 := by simpa only [n',neg_mul,mul_neg] using na
  have negS : (∫s in a..b,n' s^2)=N := by simpa only [n',neg_sq] using ns
  have disjoint (s : ℝ) : p s*n' s=0 := by
    rcases le_total (u s) 0 with h|h
    · rw [supp s h,zero_mul]
    · have hn:=sunn s (neg_nonpos.mpr h)
      simp [n',hn]
  have pp : 0<P := by
    have c:=interval_integral_mul_sq_le cp cv hab
    rw [pa,ps] at c
    exact pos_of_mul_pos_left ((sq_pos_of_pos (by positivity)).trans_le c) (by
      exact intervalIntegral.integral_nonneg_of_forall hab (fun s=>sq_nonneg (v s)))
  have np : 0<N := by
    have c:=interval_integral_mul_sq_le cn.neg cv hab
    change (∫s in a..b,n' s*v s)^2≤(∫s in a..b,n' s^2)*(∫s in a..b,v s^2) at c
    rw [negA,negS] at c
    exact pos_of_mul_pos_left ((sq_pos_of_pos (by positivity)).trans_le c) (by
      exact intervalIntegral.integral_nonneg_of_forall hab (fun s=>sq_nonneg (v s)))
  have proj:=nash_two_directions hab cv cp cn.neg disjoint pa negA ps negS pp np
  have plus:=nash_lobe_ratio hp vp pp (show P=H*M-V from rfl)
  have minus:=nash_lobe_ratio kp vn np (show N=K*M-W from rfl)
  change (16*Real.pi^2/27)*(V^3+W^3)≤M^4*(∫s in a..b,v s^2)
  linarith only [plus,minus,mul_le_mul_of_nonneg_right proj (show 0≤M^4 by positivity)]

end LengthGrowth.BendingSublevel
end

section
open MeasureTheory Set
namespace LengthGrowth.BendingSublevel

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

end LengthGrowth.BendingSublevel
end

#print axioms LengthGrowth.BendingSublevel.periodic_nash_pair
