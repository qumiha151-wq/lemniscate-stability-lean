import SolitonClassification.OneTurn.Excursion

/-! # An elementary lower integral for the angular weight -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


def weight (x : ℝ) := √(1+0.9*cos x)
theorem weight_c : Continuous weight := by unfold weight;fun_prop
theorem weight_p : Function.Periodic weight tau := by
  intro x;rw [weight,weight,tau,cos_add_two_pi]
theorem weight_sq (x : ℝ) : weight x^2=1+0.9*cos x :=
  sq_sqrt (by linarith only [neg_one_le_cos x])
theorem weight_min (x : ℝ) : 0.316 ≤ weight x := by
  have i : 0 ≤ weight x := sqrt_nonneg _
  nlinarith only [weight_sq x,i,neg_one_le_cos x]

/-- A degree-six minorant. Its nonconstant harmonics have the explicit
periodic primitive displayed below. The interpolation nodes in y are
5/16 (simple) and 5/8, 9/8, 11/8 (double). -/
def minor (x : ℝ) :=
  107135077924620001265625 + 49067636138040671100000*x
    - 11001783391451055360000*x^2 + 714754005511495680000*x^3
    - 590325341078657433600*x^4 + 7207980900536360632320*x^5
    - 4664230410621686906880*x^6

def coeff (x : ℝ) :=
  53388395288667727223904 - 7179835701949301376000*x
    + 2160379575313528061952*x^2 - 1119296004149182464000*x^3
    + 1441596180107272126464*x^4 - 777371735103614484480*x^5

theorem minor_weight (x : ℝ) :
    minor (cos x) ≤ 107275972091904000000000*weight x := by
  let y := weight x
  have hy : 0.316 ≤ y := weight_min x
  have h : 0 ≤ 16*y-5 := by linarith only [hy]
  have hp : 0 ≤ y := by linarith only [hy]
  have c : cos x = (10/9)*(y^2-1) := by unfold y;linarith only [weight_sq x]
  have q : 0 ≤ (16*y-5)*((8*y-5)*(8*y-9)*(8*y-11))^2*
      (13198224701953125+4945784916937500*(8*y)+819132583437500*(8*y)^2+
      72493893843750*(8*y)^3+3352543359375*(8*y)^4+63857968750*(8*y)^5) := by positivity
  rw [c,minor]
  change _ ≤ 107275972091904000000000*y
  linarith only [q]

def fluct (x : ℝ) := sin x*coeff (cos x)

theorem coeff_d (x : ℝ) :
    HasDerivAt coeff (-7179835701949301376000
     +2160379575313528061952*2*x -1119296004149182464000*3*x^2
     +1441596180107272126464*4*x^3 -777371735103614484480*5*x^4) x := by
  have d := ((((hasDerivAt_const x (53388395288667727223904:ℝ)).sub
    ((hasDerivAt_id' x).const_mul 7179835701949301376000)).add
    ((hasDerivAt_pow 2 x).const_mul 2160379575313528061952)).sub
    ((hasDerivAt_pow 3 x).const_mul 1119296004149182464000)).add
    ((hasDerivAt_pow 4 x).const_mul 1441596180107272126464)
  apply (d.sub ((hasDerivAt_pow 5 x).const_mul 777371735103614484480)).congr_deriv
  norm_num
  ring

theorem fluct_d (x : ℝ) :
    HasDerivAt fluct (minor (cos x)-99955242222670699889625) x := by
  apply ((hasDerivAt_sin x).mul ((coeff_d (cos x)).comp x (hasDerivAt_cos x))).congr_deriv
  simp only [Function.comp_apply,minor,coeff]
  linear_combination (7179835701949301376000-2160379575313528061952*2*cos x+
    1119296004149182464000*3*cos x^2-1441596180107272126464*4*cos x^3+
    777371735103614484480*5*cos x^4)*(sin_sq x)

/-- A period average with no binomial series or elliptic integral bounds. -/
theorem mean_weight : 0.9316 ≤ av weight := by
  have p : Function.Periodic fluct tau := by
    intro t;rw [fluct,fluct,tau,sin_add_two_pi,cos_add_two_pi]
  have c : Continuous (fun t => minor (cos t)) := by unfold minor;fun_prop
  have i := av_int p fluct_d (c.sub continuous_const)
  have z := av_le c (weight_c.const_mul (107275972091904000000000:ℝ)) minor_weight
  rw [av_sub c continuous_const,av_c] at i
  rw [av_sm] at z
  linarith only [i,z]

/-- Twice the half-angle cosine bound supplies the positive quartic
remainder needed to square a quadratic minorant. -/
theorem quadratic {x : ℝ} (h : |x| ≤ π/2) : 1.378-0.1635*x^2 ≤ weight x := by
  have a : π ≤ 3.1416 := by have := tu;unfold tau at this;linarith only [this]
  have p : x^2 ≤ 2.5 := by nlinarith only [sq_abs x,h,abs_nonneg x,a,pi_pos]
  have b : 1-x^2/8 ≤ cos (x/2) := by
    linarith only [one_sub_sq_div_two_le_cos (x:=x/2)]
  have m := pow_le_pow_left₀ (show 0 ≤ 1-x^2/8 by linarith only [p]) b 2
  have t : cos x=2*cos (x/2)^2-1 := by rw [←cos_two_mul];ring_nf
  have j := weight_sq x
  have r : (1.378-0.1635*x^2)^2 ≤ weight x^2 := by
    linarith only [m,t,j,sq_nonneg x,sq_nonneg (x^2)]
  nlinarith only [r,weight_min x,p]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.minor_weight
#print axioms ClosedSimilarity.OneTurn.mean_weight
#print axioms ClosedSimilarity.OneTurn.quadratic
