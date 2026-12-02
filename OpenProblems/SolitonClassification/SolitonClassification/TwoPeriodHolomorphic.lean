import SolitonClassification.PeriodicStripOscillation
import SolitonClassification.StripHolomorphicRigidity
import SolitonClassification.StripResidual

noncomputable section
open Complex Metric Set
open ClosedSimilarity.MeromorphicCurvature
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.CurvatureStrip

private theorem im_gap {w z:ℂ} : |w.im|≤|z.im|+dist w z := by
  have e := Complex.abs_im_le_norm (w-z)
  rw [sub_im] at e
  rw [dist_eq_norm]
  calc |w.im|=|z.im+(w.im-z.im)| := by ring_nf
       _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right e _)

/-- A holomorphic strip of half-width two arclength periods forces constant
curvature for a closed physical support profile. -/
theorem holomorphic_two_periods_constant_of_residual {a b:ℝ} (c:ClosedUnitFrenetCurve)
    (p:PeriodicSupportProfile a b c.period) (hk:p.k=c.k)
    {f:ℂ→ℂ} (af:AnalyticOnNhd ℂ f (strip (2*c.period)))
    (rep:∀t:ℝ,f (t:ℂ)=(p.k t:ℂ))
    (law:∀z∈strip (2*c.period),ordinaryResidual a b f z=0) :
    ∃K:ℝ,∀s,p.k s=K := by
  by_contra hn
  let L:=c.period
  let r:ℝ:=19*L/20
  have lp : 0<L := c.period_pos
  have rp : 0<r := by dsimp only [r]; positivity
  have ltL : r<L := by dsimp only [r];linarith only [lp]
  obtain ⟨M,m0,bd,x,hx,y,hy,osc⟩ := profile_oscillation p lp hn
  obtain ⟨base,ac,bc⟩:=profile_scales c p hk hn m0 bd
  have mp : 0<M := pos_of_mul_pos_right (zero_lt_one.trans_le base) lp.le
  have ac' : ‖(a:ℂ)‖≤M^4 := by simpa using ac
  have bc' : ‖(b:ℂ)‖≤L*M^5 := by simpa using bc
  have axis (s:ℝ) : (s:ℂ)∈strip (2*c.period) := by simpa [strip] using (by linarith : 0<2*c.period)
  have inside (s:ℝ) {w z:ℂ} (hw:w∈closedBall (s:ℂ) r) (hz:z∈closedBall w L) :
      z∈strip (2*c.period) := by
    have wi := im_gap (w:=w) (z:=(s:ℂ))
    simp only [ofReal_im,abs_zero,zero_add] at wi
    have zi := im_gap (w:=z) (z:=w)
    change dist w (s:ℂ)≤r at hw
    change dist z w≤L at hz
    change |z.im|<2*L
    linarith
  let h := fun (n:ℕ) (s:ℝ)=>iteratedDeriv n f (s:ℂ)
  have an (n:ℕ) (s:ℝ) : AnalyticAt ℂ (iteratedDeriv n f) (s:ℂ) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using af _ (axis s)
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have der (n:ℕ) (s:ℝ) : HasDerivAt (h n) (h (n+1) s) s := by
    simpa only [h,iteratedDeriv_succ] using (an n s).differentiableAt.hasDerivAt.comp_ofReal
  have periodic (n:ℕ) : Function.Periodic (h n) L := by
    induction n with
    | zero =>
      intro s
      simp only [h,iteratedDeriv_zero,rep]
      exact congrArg ((↑):ℝ→ℂ) (p.periodic_k s)
    | succ n ih =>
      have eq : h (n+1)=deriv (h n) := funext fun s=>(der n s).deriv.symm
      rw [eq]
      intro s
      rw [←deriv_comp_add_const (h n) L s,show (fun x=>h n (x+L))=h n from funext ih]
  let B := 1920*M/r^5
  have sup (s:ℝ) : ‖h 5 s‖≤B := by
    have incl : closedBall (s:ℂ) r⊆strip (2*c.period) :=
      fun w hw=>inside s hw (mem_closedBall_self lp.le)
    have perDisk (w:ℂ) (hw:w∈sphere (s:ℂ) r) : ‖f w‖≤16*M := by
      have sub : closedBall w L⊆strip (2*c.period) := fun _ hz=>inside s (sphere_subset_closedBall hw) hz
      have e := RamifiedBounded.closed_period_disk_curvature_bound lp m0 base ac' bc'
        (af.mono sub) (fun z hz=>law z (sub (ball_subset_closedBall hz)))
      apply le_of_mul_le_mul_left (a:=L) _ lp
      linarith only [e]
    have val := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 5 rp
      (af.differentiableOn.diffContOnCl_ball incl) perDisk
    change ‖iteratedDeriv 5 f (s:ℂ)‖≤1920*M/r^5
    convert val using 1
    norm_num [Nat.factorial]
    ring
  have e := fifth_periodic_oscillation lp h der (fun n=>by simpa using periodic n 0)
    (fun s _=>sup s) hx hy
  have mag : M≤‖h 0 y-h 0 x‖ := by simpa only [h,iteratedDeriv_zero,rep,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using osc
  have sm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 mag 2) (by norm_num : (0:ℝ)≤4)).trans e
  dsimp only [B,r] at sm
  field_simp [lp.ne'] at sm
  nlinarith only [sm,mul_pos (pow_pos lp 10) (sq_pos_of_pos mp)]

/-- The stress equation on the strip follows from the actual real curvature
trace, so holomorphic extension alone supplies the analytic hypothesis. -/
theorem holomorphic_two_periods_constant {a b:ℝ} (c:ClosedUnitFrenetCurve)
    (p:PeriodicSupportProfile a b c.period) (hk:p.k=c.k)
    {f:ℂ→ℂ} (af:AnalyticOnNhd ℂ f (strip (2*c.period)))
    (rep:∀s:ℝ,f (s:ℂ)=(p.k s:ℂ)) : ∃K:ℝ,∀s,p.k s=K := by
  have hh : 0<2*c.period := mul_pos (by norm_num) c.period_pos
  have axis (s:ℝ) := af (s:ℂ) (by simpa [strip] using hh)
  have mer : MeromorphicOn f (strip (2*c.period)) := fun z hz=>(af z hz).meromorphicAt
  exact holomorphic_two_periods_constant_of_residual c p hk af rep (fun z hz=>
    strip_residual_eq_zero p hh mer axis rep hz (af z hz))

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.holomorphic_two_periods_constant
