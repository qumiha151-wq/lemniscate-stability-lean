import SolitonClassification.ThreeQuarterCurvature

noncomputable section
open Set Filter MeasureTheory
namespace ClosedSimilarity.MeanCurvatureBarrier

def threshold : ℝ := 693/800
def alpha : ℝ := 22/25
def beta : ℝ := 101/200
def root : ℝ := 42389/32320
def weight : ℝ := 1712566057/5171200000
def gain : ℝ := 2941747/827392000000
def density (x y : ℝ) := (y-alpha*x-beta)^2+2*beta*(x+threshold)*(x-root)^2

theorem density_nonneg {x : ℝ} (hx : -threshold≤x) (y : ℝ) : 0≤density x y := by
  apply add_nonneg (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (by norm_num [beta]) (by linarith)) (sq_nonneg _)

theorem identity (x y : ℝ) :
    y^2-x^2+2*alpha*(1-x*y)-2*beta*(y-x^3) =
      density x y-weight*x+gain := by
  dsimp [density,weight,gain,alpha,beta,root,threshold]
  ring

def stress (b c : ℝ) (w : ThreeQuarter.State) :=
  -c^2*(w 1*w 2+w 0^2/2*w 3+b*(w 1*w 3-w 0^2/2*w 2-w 0))+
    2*alpha*(w 3-b*w 2)-2*beta*c*w 1

theorem stress_derivative {b L c : ℝ} (u : PeriodicSupportProfile 1 b L) (hc : c^4=2) (t : ℝ) :
    HasDerivAt (fun s=>stress b c (ThreeQuarter.point u s))
      (density (u.k t/c) (c*u.force t)-weight*(u.k t/c)+gain) t := by
  let k:=u.k t
  let F:=u.force t
  have nz : c≠0 := by rintro rfl;norm_num at hc
  have h2 : c^2*k^2/2=(k/c)^2 := by
    field_simp [nz]
    linear_combination k^2*hc
  have h3 : c*k^3/2=(k/c)^3 := by
    field_simp [nz]
    linear_combination k^3*hc
  have hn : k/c*(c*F)=k*F := by field_simp
  have eqn : c^2*(F^2-k^2/2)+2*alpha*(1-k*F)-2*beta*c*(F-k^3/2)=
      density (k/c) (c*F)-weight*(k/c)+gain := by
    rw [←identity,hn,←h2,←h3]
    ring
  have stressPart:=((u.dilationStress_hasDerivAt t).add ((u.rotationStress_hasDerivAt t).const_mul b)).const_mul (-c^2)
  have supportPart:=((u.dq t).sub ((u.dp t).const_mul b)).const_mul (2*alpha)
  have full:=(stressPart.add supportPart).sub ((u.dv t).const_mul (2*beta*c))
  convert! full using 1
  rw [← eqn]
  dsimp [k,F,PeriodicSupportProfile.force]
  ring

/-- Curvature integral on every real segment that stays above the threshold. -/
theorem segment {b L c s t : ℝ} (u : PeriodicSupportProfile 1 b L) (hc : c^4=2)
    (hst : s≤t) (side : ∀r∈Icc s t,-threshold≤u.k r/c) :
    gain*(t-s) ≤ stress b c (ThreeQuarter.point u t)-stress b c (ThreeQuarter.point u s)
      +weight*(∫r in s..t,u.k r/c) := by
  let x:=fun r=>u.k r/c
  let J:=fun r=>stress b c (ThreeQuarter.point u r)
  let G:=fun r=>J r + weight*(∫q in s..r,x q)-gain*r
  have cx : Continuous x:=u.continuous_k.div_const c
  have cd : Continuous (fun r=>density (x r) (c*u.force r)) := by
    have cf : Continuous u.force := u.continuous_force
    unfold density
    fun_prop
  have dg (r : ℝ) : HasDerivAt G (density (x r) (c*u.force r)) r := by
    have h:=((stress_derivative u hc r).add ((cx.integral_hasStrictDerivAt s r).hasDerivAt.const_mul weight)).sub
      ((hasDerivAt_id r).const_mul gain)
    convert! h using 1
    dsimp [x]
    ring
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=t)
    (fun r _=>dg r) (cd.intervalIntegrable ..)
  have nn:=intervalIntegral.integral_nonneg (μ:=volume) hst (fun r hr=>density_nonneg (side r hr) (c*u.force r))
  rw [eqn] at nn
  dsimp only [G,J,x] at nn
  rw [intervalIntegral.integral_same] at nn
  linarith

theorem periodic_excursion {b L c : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hc : c^4=2) (hL : 0<L) (mean : (∫r in 0..L,u.k r/c) ≤ 0) :
    ∃ r ∈ Icc 0 L, u.k r/c < -threshold := by
  by_contra! side
  have h:=segment u hc hL.le side
  have endpt : ThreeQuarter.point u L=ThreeQuarter.point u 0 := by
    have p (r : ℝ) : ThreeQuarter.point u (r+L)=ThreeQuarter.point u r := by
      simp only [ThreeQuarter.point,u.periodic_k r,u.periodic_v r,u.periodic_p r,u.periodic_q r]
    simpa only [zero_add] using p 0
  rw [endpt,sub_self,zero_add,sub_zero] at h
  have hn:=mul_nonpos_of_nonneg_of_nonpos (by norm_num [weight] : 0≤weight) mean
  exact (not_lt_of_ge (h.trans hn)) (mul_pos (by norm_num [gain]) hL)

theorem zero_turn_two_excursions {b L c : ℝ} (u : PeriodicSupportProfile 1 b L)
    (hc : c^4=2) (hL : 0<L) (pc : 0<c) (turn : (∫r in 0..L,u.k r)=0) :
    (∃r∈Icc 0 L,u.k r < -(693/800)*c) ∧ (∃r∈Icc 0 L,(693/800)*c < u.k r) := by
  have z (d : ℝ) : (∫r in 0..L,u.k r/d)≤0 := by rw [intervalIntegral.integral_div,turn,zero_div]
  obtain ⟨r,hr,lo⟩:=periodic_excursion u hc hL (z c)
  have neg : (-c)^4=2 := by rw [show (-c)^4=c^4 by ring,hc]
  obtain ⟨s,hs,hi⟩:=periodic_excursion u neg hL (z (-c))
  refine ⟨⟨r,hr,(div_lt_iff₀ pc).mp lo⟩,s,hs,?_⟩
  have h : -threshold*(-c)<u.k s := (div_lt_iff_of_neg (neg_lt_zero.mpr pc)).mp hi
  simpa [threshold] using h

#print axioms segment
#print axioms zero_turn_two_excursions
end ClosedSimilarity.MeanCurvatureBarrier
