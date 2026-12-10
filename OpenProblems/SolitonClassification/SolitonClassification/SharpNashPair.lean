import SolitonClassification.SharpNashLobe
import SolitonClassification.OneTurnThreshold

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.BendingSublevel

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
  have peak := ClosedSimilarity.OneTurnThreshold.nash_peak (H*M/V)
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

end ClosedSimilarity.LowBending.BendingSublevel
#print axioms ClosedSimilarity.LowBending.BendingSublevel.nash_pair_of_peaks
