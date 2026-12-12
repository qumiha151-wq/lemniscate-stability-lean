import LengthGrowth.ActualFlow.RadiusPacking

/-! A lower bound for the loss in the two-sign L¹ to L² estimate.
The argument uses the total variation of a single scalar primitive and
allows the two prescribed levels to occur in either order. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace LengthGrowth.BendingSublevel

-- The positive-square derivative used in NashPeriodicMoments.
private theorem flux_pos_square (x : ℝ) :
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

private theorem flux_level {a b M A : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (cu : Continuous u) (ua : u a = 0) (mp : 0 < M) (ap : 0 < A)
    (pos : (∫ s in a..b,max (u s) 0) = M)
    (p2 : (∫ s in a..b,(max (u s) 0)^2) = A) :
    ∃ x ∈ Icc a b,u x = A/M := by
  let p := fun s => max (u s) 0
  have cp : Continuous p := cu.max continuous_const
  obtain ⟨z,hz,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cp.continuousOn
  have cap : (∫ s in a..b,p s^2) ≤ ∫ s in a..b,p z * p s := by
    apply intervalIntegral.integral_mono_on hab ((cp.pow 2).intervalIntegrable ..)
      ((cp.const_mul _).intervalIntegrable ..)
    intro s hs
    rw [sq]
    exact mul_le_mul_of_nonneg_right (peak hs) (le_max_right ..)
  rw [intervalIntegral.integral_const_mul] at cap
  change (∫ s in a..b,p s) = M at pos
  change (∫ s in a..b,p s^2) = A at p2
  rw [pos,p2] at cap
  have high : A/M ≤ u z := by
    have e := (div_le_iff₀ mp).mpr cap
    exact (le_max_iff.mp e).resolve_right (not_le.mpr (div_pos ap mp))
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hz.1 cu.continuousOn
    (show A/M ∈ Icc (u a) (u z) from ⟨ua.le.trans (div_pos ap mp).le,high⟩)
  exact ⟨x,⟨hx.1,hx.2.trans hz.2⟩,eq⟩

private theorem flux_variation {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {F f : ℝ → ℝ} (cf : Continuous f) (df : ∀ s, HasDerivAt F (f s) s)
    (same : F a = F b) :
    2*(F x-F y) ≤ ∫ s in a..b,|f s| := by
  have piece (l r : ℝ) (lr : l ≤ r) :
      F r-F l ≤ (∫ s in l..r,|f s|) ∧ F l-F r ≤ (∫ s in l..r,|f s|) := by
    have i : IntervalIntegrable f volume l r := cf.intervalIntegrable ..
    have j : IntervalIntegrable (fun s => |f s|) volume l r := cf.abs.intervalIntegrable ..
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc l r) => df s) i
    have lo := intervalIntegral.integral_mono_on lr i j (fun s _ => le_abs_self (f s))
    have hi : (∫ s in l..r,-f s) ≤ ∫ s in l..r,|f s| :=
      intervalIntegral.integral_mono_on lr i.neg j (fun s _ => neg_le_abs (f s))
    rw [intervalIntegral.integral_neg] at hi
    exact ⟨by linarith only [lo,h],by linarith only [hi,h]⟩
  have sum (l m r : ℝ) :
      (∫ s in l..m,|f s|)+(∫ s in m..r,|f s|) = ∫ s in l..r,|f s| :=
    intervalIntegral.integral_add_adjacent_intervals (cf.abs.intervalIntegrable ..)
      (cf.abs.intervalIntegrable ..)
  rcases le_total x y with le|le
  · linarith only [same,(piece a x hx.1).1,(piece x y le).2,(piece y b hy.2).1,
      sum a x y,sum a y b]
  · linarith only [same,(piece a y hy.1).2,(piece y x le).1,(piece x b hx.2).2,
      sum a y x,sum a x b]

private theorem flux_correction {a b M A : ℝ} {p : ℝ → ℝ}
    (cp : Continuous p) (ap : 0 < A) (m : (∫ s in a..b,p s) = M)
    (sq : (∫ s in a..b,p s^2) = A) :
    (∫ s in a..b,(M/A)^2*p s^2 - 2*(M/A)*p s) = -(M^2/A) := by
  have i : IntervalIntegrable (fun s => (M/A)^2*p s^2) volume a b :=
    ((cp.pow 2).const_mul _).intervalIntegrable ..
  have j : IntervalIntegrable (fun s => 2*(M/A)*p s) volume a b :=
    (cp.const_mul _).intervalIntegrable ..
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sq,m]
  field_simp
  ring

private theorem flux_square {a b M A N : ℝ} {p n : ℝ → ℝ}
    (cp : Continuous p) (cn : Continuous n) (disjoint : ∀ s,p s*n s = 0)
    (ap : 0 < A) (np : 0 < N)
    (pos : (∫ s in a..b,p s) = M) (neg : (∫ s in a..b,n s) = M)
    (p2 : (∫ s in a..b,p s^2) = A) (n2 : (∫ s in a..b,n s^2) = N) :
    (∫ s in a..b,(1-M/A*p s-M/N*n s)^2) = b-a-M^2*(1/A+1/N) := by
  let X := fun s => (M/A)^2*p s^2 - 2*(M/A)*p s
  let Y := fun s => (M/N)^2*n s^2 - 2*(M/N)*n s
  have cx : Continuous X := ((cp.pow 2).const_mul _).sub (cp.const_mul _)
  have cy : Continuous Y := ((cn.pow 2).const_mul _).sub (cn.const_mul _)
  have id (s : ℝ) : (1-M/A*p s-M/N*n s)^2 = 1 + X s + Y s := by
    dsimp only [X,Y]
    linear_combination 2*(M/A)*(M/N)*disjoint s
  have ix := cx.intervalIntegrable (μ:=volume) a b
  have iy := cy.intervalIntegrable (μ:=volume) a b
  have ic : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  have e : (∫ s in a..b,X s) = -(M^2/A) := flux_correction cp ap pos p2
  have f : (∫ s in a..b,Y s) = -(M^2/N) := flux_correction cn np neg n2
  simp_rw [id]
  rw [intervalIntegral.integral_add (ic.add ix) iy,intervalIntegral.integral_add ic ix,
    intervalIntegral.integral_const,smul_eq_mul,e,f]
  ring

/-- The combined deficit in the sign-mass bound controls derivative energy.
This requires two zero endpoints but no frequency assumption. -/
theorem nash_deficit_flux {a b M A N : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (du : ∀ s, HasDerivAt u (v s) s) (cv : Continuous v) (ua : u a = 0) (ub : u b = 0)
    (mp : 0 < M) (ap : 0 < A) (np : 0 < N)
    (pos : (∫ s in a..b,max (u s) 0) = M) (neg : (∫ s in a..b,max (-u s) 0) = M)
    (p2 : (∫ s in a..b,(max (u s) 0)^2) = A) (n2 : (∫ s in a..b,(max (-u s) 0)^2) = N) :
    (A+N)^2/M^2 ≤ (∫ s in a..b,v s^2)*(b-a-M^2*(1/A+1/N)) := by
  let p := fun s => max (u s) 0
  let n := fun s => max (-u s) 0
  let g := fun s => 1-M/A*p s-M/N*n s
  let F := fun s => u s-(M/A/2)*p s^2+(M/N/2)*n s^2
  have cu := continuous_iff_continuousAt.mpr (fun s => (du s).continuousAt)
  have cp : Continuous p := cu.max continuous_const
  have cn : Continuous n := cu.neg.max continuous_const
  have cg : Continuous g := (continuous_const.sub (cp.const_mul _)).sub (cn.const_mul _)
  have disjoint (s : ℝ) : p s*n s = 0 := by
    rcases le_total (u s) 0 with h|h
    · simp [p,max_eq_right h]
    · simp [n,max_eq_right (neg_nonpos.mpr h)]
  have dF (s : ℝ) : HasDerivAt F (v s*g s) s := by
    have dp : HasDerivAt (fun t => p t^2) (2*p s*v s) s :=
      (flux_pos_square (u s)).comp s (du s)
    have df : HasDerivAt (fun x => -u x) (-v s) s := (du s).neg
    have dn : HasDerivAt (fun t => n t^2) (2*n s*(-v s)) s := by
      exact (flux_pos_square (-u s)).comp s df
    apply (((du s).sub (dp.const_mul (M/A/2))).add (dn.const_mul (M/N/2))).congr_deriv
    dsimp only [g];ring
  have same : F a = F b := by simp [F,p,n,ua,ub]
  obtain ⟨x,hx,ux⟩ := flux_level hab cu ua mp ap pos p2
  obtain ⟨y,hy,uy⟩ := flux_level (u:=fun t => -u t) hab cu.neg (by simp [ua]) mp np neg n2
  have fx : F x = A/M/2 := by
    have xp := div_pos ap mp
    simp only [F,p,n,ux,max_eq_left xp.le,max_eq_right (neg_nonpos.mpr xp.le)]
    field_simp
    ring
  have fy : F y = -(N/M/2) := by
    have yp := div_pos np mp
    have uy' : u y = -(N/M) := by linarith only [uy]
    simp only [F,p,n,uy',neg_neg,max_eq_left yp.le,max_eq_right (neg_nonpos.mpr yp.le)]
    field_simp
    ring
  have lower : (A+N)/M ≤ ∫ s in a..b, |v s| * |g s| := by
    have var := flux_variation (F:=F) (f:=fun s => v s*g s) hx hy (cv.mul cg) dF same
    simp only [fx,fy,abs_mul] at var
    rw [add_div]
    linarith only [var]
  have cs := interval_integral_mul_sq_le cv.abs cg.abs hab
  simp only [sq_abs] at cs
  have gs : (∫ s in a..b,g s^2) = b-a-M^2*(1/A+1/N) :=
    flux_square cp cn disjoint ap np pos neg p2 n2
  rw [gs] at cs
  rw [←div_pow]
  exact (pow_le_pow_left₀ (by positivity) lower 2).trans cs

end LengthGrowth.BendingSublevel
#print axioms LengthGrowth.BendingSublevel.nash_deficit_flux
