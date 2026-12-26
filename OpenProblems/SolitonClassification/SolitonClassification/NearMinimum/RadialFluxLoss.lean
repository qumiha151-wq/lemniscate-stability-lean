import SolitonClassification.NearMinimum.HalfCycleScale

/-! # The radial projection deficit from a single flux identity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

def project (β : ℝ) (z : ℂ) := (z*conj (unitDir β)).re

theorem dir_re (β : ℝ) : (unitDir β).re=cos β := by simp [unitDir,Complex.exp_re]
theorem dir_im (β : ℝ) : (unitDir β).im=sin β := by simp [unitDir,Complex.exp_im]

theorem project_le (β : ℝ) (z : ℂ) : project β z≤‖z‖ := by
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul,RCLike.norm_conj,unit_norm,mul_one]

theorem project_T (f : Shot) (β s : ℝ) : project β (f.T s)=cos (f.θ s-β) := by
  simp [project,Complex.mul_re,Shot.T,dir_re,dir_im,Real.cos_sub]

theorem project_d (f : Shot) (β s : ℝ) :
    HasDerivAt (fun t => project β (f.X t)) (cos (f.θ s-β)) s := by
  rw [←project_T]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((f.dX s).mul_const (conj (unitDir β)))

theorem flux_cost (f : Shot) (β : ℝ) (p : 0≤U) (h : ∀ s∈Icc 0 U, |f.k s|≤1/2) :
    U-project β (f.X U)+2*f.flux β U≤ -project β (f.X 0)+2*f.flux β 0 := by
  have e := falls (f:=fun t => t-project β (f.X t)+2*f.flux β t) p (by
    intro s i
    refine ⟨_,((hasDerivAt_id' s).sub (project_d f β s)).add ((f.dflux β s).const_mul 2),?_⟩
    linarith only [Shot.loss_lower (h _ i) (f.v s) (f.θ s-β),
      one_sub_sq_div_two_le_cos (x:=f.θ s-β),sq_nonneg (f.v s)])
  rwa [zero_sub] at e

end Pure

end

/-! ## The initial flight contributes only a bearing error and an inverse scale -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

theorem start_cost (f : Shot) (β : ℝ) (i : |f.F 0|≤1) (j : |f.k 0|≤1/2) :
    -project β (f.X 0)+2*f.flux β 0≤5* |β| := by
  have a : project β (f.X 0)= -f.F 0*sin β := by
    simp [project,Shot.X,f.G0,Shot.T,f.θ0,dir_re,Complex.mul_re,dir_im]
  have k : |f.bend 0|≤2 := by
    have t := abs_sub (f.F 0) (f.k 0^3/2)
    rw [abs_div,abs_pow] at t
    unfold Shot.bend
    linarith only [t,pow_le_pow_left₀ (abs_nonneg _) j 3,i]
  have b : f.flux β 0= -β*f.bend 0 := by simp [Shot.flux,f.θ0,f.v0,f.G0]
  have w := mul_le_mul i (abs_sin_le_abs (x:=β)) (abs_nonneg _) zero_le_one
  rw [←abs_mul] at w
  have z := mul_le_mul_of_nonneg_left k (abs_nonneg β)
  rw [←abs_mul] at z
  rw [a,b]
  linarith only [(abs_le.mp w).2,(abs_le.mp z).1]

namespace Branch
variable (p : Branch L q c)

theorem front :
    (p.z.R/2)^3-project p.z.β (p.z.x.X ((p.z.R/2)^3))≤5* |p.z.β|+4/p.z.R := by
  have a := p.z.passage.mark
  have k := p.z.passage.large.twice
  have j : 0<L := by linarith only [a.start]
  have w := p.z.pos
  obtain ⟨h,u⟩ := a.quiet p.scale (M:=p.z.R/2) (by linarith) (by linarith)
  have d := flux_cost p.z.x p.z.β (by positivity : 0≤(p.z.R/2)^3) (by
    intro s i
    rcases le_total s (L^3) with l|l
    · exact p.initial _ ⟨i.1,l⟩
    exact h _ ⟨l,i.2⟩)
  have b := start_cost _ p.z.β p.z.passage.initial (p.initial 0 ⟨le_rfl,by positivity⟩)
  have e : p.z.x.flux p.z.β ((p.z.R/2)^3)=
      -(p.z.x.k ((p.z.R/2)^3)*p.z.x.v ((p.z.R/2)^3)) := by
    simp [Shot.flux,Run.β,Shot.bearing]
  rw [e] at d
  rw [show 1/(p.z.R/2)=2/p.z.R by ring] at u
  rw [show 4/p.z.R=2*(2/p.z.R) by ring]
  linarith only [d,b,u]

end Branch
end Pure

end

/-! ## A sharper integral barrier on the outer half of the radial flight -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

def reserve (L R r : ℝ) :=
  6/R*(1+fade r R-fade L r)+r^3*middleLoss L R

def charge (L R r : ℝ) :=
  6/R*r^3*(fade L r+fade r R)+3*r^2*middleLoss L R

theorem reserve_d (L R r : ℝ) : HasDerivAt (reserve L R) (charge L R r) r := by
  apply (((((fade_left r R).const_add 1).sub (fade_right L r)).const_mul (6/R)).add
    (((hasDerivAt_id' r).pow 3).mul_const (middleLoss L R))).congr_deriv
  simp [charge]
  ring

theorem reserve_in (b : 1000≤L) (j : 2*L≤R) : 0≤reserve L R (R/2) := by
  have x : 0<R := by linarith
  have t : 0≤1+fade (R/2) R-fade L (R/2) :=
    by linarith only [fade_pos (R/2) R,fade_le (by linarith : 0≤L) (by linarith : L≤R/2)]
  exact add_nonneg (mul_nonneg (by positivity) t)
    (mul_nonneg (by positivity) (middle_pos _ _).le)

theorem middle_sharp (b : 1000≤L) (j : 2*L≤R) :
    R^4*middleLoss L R≤32*L^4 := by
  have a := fade_power b (show L≤R/2 by linarith)
  have x := fade_far (by linarith : 0≤R/2) (by linarith : 2*(R/2)≤R)
  have y : 1≤L^4 := one_le_pow₀ (by linarith)
  unfold middleLoss
  linarith only [a,x,y]

theorem reserve_out (b : 1000≤L) (j : 2*L≤R) :
    reserve L R R≤(12+32*L^4)/R := by
  have p : 0<R := by linarith
  unfold reserve
  rw [fade_self]
  field_simp
  linarith only [middle_sharp b j,fade_pos L R]

theorem charge_bound (a : 0<R) (k : R/2≤r) :
    3*r^2*(fade L r+fade r R+middleLoss L R)≤charge L R r := by
  have m := add_pos (fade_pos L r) (fade_pos r R)
  have c : 3*r^2≤6/R*r^3 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg r)]
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right c m.le]

end Pure

end

/-! ## Loss of projection over the second half of the flight -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

theorem one_minus (f : Shot) (β s : ℝ) :
    1-cos (f.θ s-β)≤‖f.T s-unitDir β‖ := by
  have a := project_le β (unitDir β-f.T s)
  rw [←project_T,norm_sub_rev]
  have k : project β (unitDir β)=1 := by
    rw [project,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm,one_pow];simp
  rw [project,sub_mul,Complex.sub_re] at a
  rw [←k]
  exact a

def deficitAt (f : Shot) (β r : ℝ) := r^3-project β (f.X (r^3))

theorem deficit_d (f : Shot) (β r : ℝ) : HasDerivAt (deficitAt f β)
    (3*r^2*(1-cos (f.θ (r^3)-β))) r := by
  have p : HasDerivAt (fun x : ℝ => x^3) (3*r^2) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id' r).pow 3
  apply (p.sub ((project_d f β _).comp r p)).congr_deriv
  ring

theorem back_cost (h : Strip f L R q) (k : 2*L≤R) :
    deficitAt f (f.bearing R) R≤deficitAt f (f.bearing R) (R/2)+(12+32*L^4)/R := by
  have p : 0<R := by linarith only [h.start,k]
  have i := falls (f:=fun r => deficitAt f (f.bearing R) r-reserve L R r)
    (by linarith : R/2≤R) (by
      intro r j
      refine ⟨_,(deficit_d f _ r).sub (reserve_d L R r),sub_nonpos.mpr ?_⟩
      have b := h.tangent k (r:=r) ⟨by linarith only [k,j.1],j.2⟩
      exact (mul_le_mul_of_nonneg_left ((one_minus f _ _).trans b)
        (by positivity : 0≤3*r^2)).trans (charge_bound p j.1))
  linarith only [i,reserve_in h.start k,reserve_out h.start k]

end Pure

end

/-! ## From the two projection estimates to the radial length bound -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable {R S U B K β C s t x y r u d : ℝ} {f : Shot}

namespace Branch
variable (p : Branch L q c)

theorem deficit :
    p.z.R^3-‖p.z.x.X (p.z.R^3)‖≤5* |p.z.β|+(16+32*L^4)/p.z.R := by
  have e := back_cost p.z.passage.mark.toStrip p.z.passage.large.twice
  change p.z.R^3-project p.z.β (p.z.x.X (p.z.R^3))≤
    (p.z.R/2)^3-project p.z.β (p.z.x.X ((p.z.R/2)^3))+(12+32*L^4)/p.z.R at e
  rw [show (16+32*L^4)/p.z.R=4/p.z.R+(12+32*L^4)/p.z.R by ring]
  linarith only [e,p.front,project_le p.z.β (p.z.x.X (p.z.R^3))]

end Branch

theorem BranchFamily.critical (g : BranchFamily L q c) :
    Excess.Critical (fun n => (g.p n).profile) :=
  ⟨g.large_A,by rw [←Excess.Departure.length_identity];exact g.length_limit⟩

end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.flux_cost
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.front
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.reserve_out
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.charge_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.back_cost
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.deficit
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.critical
