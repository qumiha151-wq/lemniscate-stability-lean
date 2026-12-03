import SolitonClassification.PhysicalJetRows

noncomputable section
open Set
namespace ClosedSimilarity.JetSampling
set_option backward.isDefEq.respectTransparency false
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

theorem physical_row (s : ℝ) {i : ℕ} (hi : i≤4) :
    loadRow (sample u s) i=a*squareRow (sample u s) i+b*sample u s (i+1) := by
  interval_cases i
  · exact measurement0 u s
  · exact measurement1 u s
  · exact measurement2 u s
  · exact measurement3 u s
  · exact measurement4 u s

private theorem straight_line (s : ℝ) (hk : u.k s=0) (hv : u.v s=0) (hp : u.p s=0)
    (spin : b=0) : ∀t,u.k t=0 := by
  subst b
  let line (t : ℝ) : RadialTurns.State := ![0,0,0,u.q s+(t-s)]
  have dl (t : ℝ) : HasDerivAt line (RadialTurns.field a 0 (line t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [line,RadialTurns.field] using hasDerivAt_const t (0:ℝ)
    · simpa [line,RadialTurns.field] using hasDerivAt_const t (0:ℝ)
    · simpa [line,RadialTurns.field] using hasDerivAt_const t (0:ℝ)
    · convert! ((hasDerivAt_id t).sub_const s).const_add (u.q s) using 1
      simp [line,RadialTurns.field]
  have same : RadialTurns.state u s=line s := by
    ext i
    fin_cases i <;> simp [line,RadialTurns.state,hk,hv,hp]
  exact fun t=>congrFun (congrFun (RadialTurns.state_unique (RadialTurns.state_deriv u) dl same) t) 0

theorem constant_of_four_zero_jets (pos : 0<a) (s : ℝ)
    (h0 : sample u s 0=0) (h1 : sample u s 1=0)
    (h2 : sample u s 2=0) (h3 : sample u s 3=0) : ∀t,u.k t=0 := by
  have k0 : u.k s=0 := h0
  have v0 : u.v s=0 := by simpa only [sample,eval1,coordinate1] using h1
  simp only [sample,eval3,coordinate3,k0,v0] at h3
  have b0 : b=0 := by linarith
  simp only [sample,eval2,coordinate2,k0,b0] at h2
  have ax : a*u.p s=0 := by linarith
  exact straight_line u s k0 v0 ((mul_eq_zero.mp ax).resolve_left pos.ne') b0

theorem constant_of_nonzero_flat_curvature (pos : 0<a) (s : ℝ)
    (nonzero : sample u s 0≠0) (v0 : sample u s 1=0) (k2 : sample u s 2=0)
    (k3 : sample u s 3=0) (k4 : sample u s 4=0) : ∀t,u.k t=u.k s := by
  have kn : u.k s≠0 := nonzero
  have vz : u.v s=0 := by simpa only [sample,eval1,coordinate1] using v0
  have row:=measurement0 u s
  simp only [squareRow,loadRow,v0,k2,k3,k4] at row
  rw [show sample u s 0=u.k s from rfl] at row
  have aeq : a=(u.k s)^4/2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-(u.k s)^4/2)*u.k s^2=0 from by
      linear_combination -row)).resolve_right (pow_ne_zero 2 kn)
  simp only [sample,eval2,coordinate2] at k2
  simp only [sample,eval3,coordinate3,vz] at k3
  have m1 : a*(1+u.k s*u.p s)+b*(u.k s*u.q s)=0 := by
    linear_combination aeq-u.k s*k2
  have m2 : -b*(1+u.k s*u.p s)+a*(u.k s*u.q s)=0 := by linear_combination k3
  have nr : a^2+b^2≠0 := by positivity
  have kp : 1+u.k s*u.p s=0 :=
    (mul_eq_zero.mp (show (a^2+b^2)*(1+u.k s*u.p s)=0 from by
      linear_combination a*m1-b*m2)).resolve_left nr
  have kq : u.k s*u.q s=0 :=
    (mul_eq_zero.mp (show (a^2+b^2)*(u.k s*u.q s)=0 from by
      linear_combination b*m1+a*m2)).resolve_left nr
  have q0:=(mul_eq_zero.mp kq).resolve_left kn
  have d : -(u.k s)^3/2-a*u.p s=0 := by
    rw [q0] at k2
    linear_combination k2
  exact fun t=>congrFun (RadialTurns.flat_equilibrium u s q0 vz kp d t) 0

/-- A nonconstant physical curvature has two independent measurement rows
among the first five at every point of nonzero curvature. -/
theorem riccati_rows_force_circle (pos : 0<a) (s : ℝ) (c : ℝ)
    (kn : sample u s 0≠0) (rows : ∀i≤4,sample u s (i+1)=c*squareRow (sample u s) i) :
    ∀t,u.k t=u.k s := by
  let z:=sample u s
  have r0 : z 1=c*z 0^2 := rows 0 (by decide)
  have r1 : z 2=2*c^2*z 0^3 := by
    have h:=rows 1 (by decide)
    change z 2=c*squareRow z 1 at h
    rw [squareRow,r0] at h
    linear_combination h
  have r2 : z 3=6*c^3*z 0^4 := by
    have h:=rows 2 (by decide)
    change z 3=c*squareRow z 2 at h
    rw [squareRow,r0,r1] at h
    linear_combination h
  have r3 : z 4=24*c^4*z 0^5 := by
    have h:=rows 3 (by decide)
    change z 4=c*squareRow z 3 at h
    rw [squareRow,r0,r1,r2] at h
    linear_combination h
  have r4 : z 5=120*c^5*z 0^6 := by
    have h:=rows 4 (by decide)
    change z 5=c*squareRow z 4 at h
    rw [squareRow,r0,r1,r2,r3] at h
    linear_combination h
  let G:=(1+9*c^2)*(2*c^2+1/2)
  have gp : 0<G := by dsimp [G]; positivity
  have e0:=measurement0 u s
  change loadRow z 0=a*squareRow z 0+b*z 1 at e0
  simp only [loadRow,squareRow,r0,r1,r2,r3] at e0
  have h0 : G*z 0^6=(a+c*b)*z 0^2 := by dsimp [G]; linear_combination e0
  have e1:=measurement1 u s
  change loadRow z 1=a*squareRow z 1+b*z 2 at e1
  simp only [loadRow,squareRow,r0,r1,r2,r4] at e1
  have h1 : 6*G*c*z 0^7=2*(a+c*b)*c*z 0^3 := by dsimp [G]; linear_combination e1
  have prod : (4*G*z 0^8)*c=0 := by linear_combination z 0*h1-2*c*z 0^2*h0
  have nz : 4*G*z 0^8≠0 := mul_ne_zero (mul_ne_zero (by norm_num) gp.ne') (pow_ne_zero 8 kn)
  have cz:=(mul_eq_zero.mp prod).resolve_left nz
  apply constant_of_nonzero_flat_curvature u pos s kn
  · simpa only [cz,zero_mul] using r0
  · simpa [cz] using r1
  · simpa [cz] using r2
  · simpa [cz] using r3

#print axioms riccati_rows_force_circle
end ClosedSimilarity.JetSampling
