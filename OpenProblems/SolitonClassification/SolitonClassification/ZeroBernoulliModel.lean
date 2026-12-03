import SolitonClassification.BernoulliArcMatch
import SolitonClassification.AxisReturnCertificate

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open Real Set SolitonClassification.Rotating
open BernoulliGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def d : ℝ := sqrt (sqrt (15/2))
theorem d_pos : 0<d := by unfold d;positivity
theorem d_pow : d^4=15/2 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  unfold d
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
theorem d_interval : 1.654875459823435<d ∧ d<1.654875459823438 := by
  constructor
  · by_contra! h
    have t:=pow_le_pow_left₀ d_pos.le h 4
    rw [d_pow] at t;norm_num at t
  · by_contra! h
    have t:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.654875459823438) h 4
    rw [d_pow] at t;norm_num at t

def clock (s : ℝ) := arc (π/2)+s/d
def phaseAngle (s : ℝ) := angle (clock s)
def k (s : ℝ) := curvature (phaseAngle s)/d
def v (s : ℝ) := slope (phaseAngle s)/d^2
def turn (s : ℝ) := -3*arctan (cos (phaseAngle s))
def model (s : ℝ) : State := ![k s,v s/8,-5/18*(k s)^3,5/6*k s*v s,0,turn s]
def parameters (L : ℝ) : Triple := ![d,3/d,L]

theorem clock_deriv (s : ℝ) : HasDerivAt clock (1/d) s := by
  change HasDerivAt (fun t => arc (π/2)+t/d) (1/d) s
  exact ((hasDerivAt_id s).div_const d).const_add _

theorem dk (s : ℝ) : HasDerivAt k (v s) s := by
  convert! ((canonical_dk (clock s)).comp s (clock_deriv s)).div_const d using 1
  dsimp [v,phaseAngle];ring

theorem dv (s : ℝ) : HasDerivAt v (-2/9*k s^3) s := by
  convert! ((canonical_dv (clock s)).comp s (clock_deriv s)).div_const (d^2) using 1
  dsimp [k,phaseAngle];ring

theorem dturn (s : ℝ) : HasDerivAt turn (k s) s := by
  have t := (angle_deriv (clock s)).comp s (clock_deriv s)
  convert! ((Real.hasDerivAt_arctan (cos (phaseAngle s))).comp s
    ((Real.hasDerivAt_cos (phaseAngle s)).comp s t)).const_mul (-3) using 1
  dsimp only [k,curvature,height,phaseAngle]
  rw [←root_sq]
  field_simp [(root_pos _).ne',d_pos.ne']

theorem energy (s : ℝ) : v s^2+k s^4/9=6/5 := by
  let u := phaseAngle s
  have rt := root_pos u
  have rs := root_sq u
  have sc := Real.sin_sq_add_cos_sq u
  have fourth : sin u^4=(1-cos u^2)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,show sin u^2=1-cos u^2 by linarith]
  change (slope u/d^2)^2+(curvature u/d)^4/9=6/5
  dsimp only [BernoulliGeometry.slope,curvature,height]
  rw [←rs]
  field_simp [d_pos.ne',rt.ne']
  nlinarith only [fourth,rs,d_pow,
    show (root u)^4=(1+cos u^2)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,rs],
    show (d^4)*(root u)^4=(15/2)*(1+cos u^2)^2 by rw [d_pow,show (4:ℕ)=2*2 by decide,pow_mul,rs]]

theorem dmodel (s : ℝ) : HasDerivAt model (field (model s)) s := by
  apply hasDerivAt_pi.mpr;intro i
  fin_cases i
  · convert! dk s using 1
    change 8*(v s/8)=_
    ring
  · convert! (dv s).div_const 8 using 1
    change -(k s)^3/16-(-5/18*k s^3)/8-0*(5/6*k s*v s)/8=(-2/9*k s^3)/8
    ring
  · convert! ((dk s).pow 3).const_mul (-5/18) using 1
    change -(k s)*(5/6*k s*v s)=_
    ring
  · convert! ((dk s).const_mul (5/6) |>.mul (dv s)) using 1
    change 1+k s*(-5/18*k s^3)=_
    nlinarith [energy s]
  · exact hasDerivAt_const s 0
  · exact dturn s

theorem model_mem (s : ℝ) : model s∈outerTube := by
  have e:=energy s
  have hw : 0≤k s^4 := by positivity
  have v1 : |v s|≤2 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg (v s)]
  have k1 : |k s|≤2 := by
    by_contra! h
    have q : (2:ℝ)^4 < (abs (k s))^4 := by gcongr
    rw [←abs_pow,abs_of_nonneg hw] at q
    nlinarith [sq_nonneg (v s)]
  have p : |k s^3|≤8 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) k1 3).trans (by norm_num)
  have q : |k s| * |v s|≤4 := (mul_le_mul k1 v1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change |k s|≤_ ∧ |v s/8|≤_ ∧ |-5/18*k s^3|≤_ ∧ |5/6*k s*v s|≤_ ∧ |(0:ℝ)|≤_
  rw [abs_div,abs_mul,abs_mul,abs_mul]
  norm_num at p ⊢
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  nlinarith

theorem initial (L : ℝ) : model 0=seed (parameters L) := by
  have e : phaseAngle 0=π/2 := by simp [phaseAngle,clock]
  have a : k 0=3/d := by simp [k,e,curvature,height,root]
  have b : v 0=0 := by simp [v,e,BernoulliGeometry.slope]
  have c : turn 0=0 := by simp [turn,e]
  have p : (-5/18:ℝ)*(3/d)^3= -d := by field_simp [d_pos.ne'];nlinarith only [d_pow]
  ext i;fin_cases i <;> simp [model,seed,parameters,start,a,b,c,p]

theorem trajectory (L s : ℝ) : rotatingTrajectory (seed (parameters L)) s=model s := by
  have h:=supportFlow_unique 1 (by norm_num) (x:=model) (a:=seed (parameters L)) (initial L)
    (fun t=>by rw [signedClippedField,one_smul,clippedField_eq (model_mem t)];exact dmodel t)
  exact (congrFun h s).symm

theorem residual_zero_of_stationary (L : ℝ) (stat : rotatingV (seed (parameters L)) L=0) :
    residual 0 (parameters L)=0 := by
  have E := trajectory L L
  change 8*rotatingTrajectory (seed (parameters L)) L 1=0 at stat
  rw [E] at stat
  change 8*(v L/8)=0 at stat
  have vz : v L=0 := by linarith
  have cs : cos (phaseAngle L)=0 := by
    unfold v BernoulliGeometry.slope at vz
    have den : 1+cos (phaseAngle L)^2≠0 := by positivity
    field_simp [d_pos.ne',den] at vz;linarith
  ext i;fin_cases i
  · change 8*rotatingTrajectory (seed (parameters L)) L 1=0;rw [E];exact stat
  · change rotatingTrajectory (seed (parameters L)) L 3=0;rw [E];simp [model,vz]
  · change rotatingTrajectory (seed (parameters L)) L 5-0=0;rw [E];simp [model,turn,cs]

#print axioms trajectory
#print axioms residual_zero_of_stationary
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
