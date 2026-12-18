import SolitonClassification.Turning.Moments

/-! # Location of all possible zeros -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

def poly (x : ℝ) := 1.6515*x+0.70912*x^3+0.11008*x^5+0.21504*x^7

theorem wave_poly (t : ℝ) : wave t = poly (sin t) := by
  have d : co 2 t = 1-2*sin t^2 := by
    unfold co;push_cast;rw [cos_two_mul];linarith [sin_sq_add_cos_sq t]
  have a : si 3 t = 3*sin t-4*sin t^3 := by
    unfold si;push_cast;rw [sin_three_mul]
  have b : si 5 t = 5*sin t-20*sin t^3+16*sin t^5 := by
    have h := sc_prod 3 2 t
    norm_num [si_one,d,a] at h
    linarith only [h]
  have c : si 7 t = 7*sin t-56*sin t^3+112*sin t^5-64*sin t^7 := by
    have h := sc_prod 5 2 t
    norm_num [d,a,b] at h
    linarith only [h]
  unfold wave poly
  rw [si_one,a,b,c];ring

theorem wave_neg (t : ℝ) : wave (-t) = -wave t := by
  rw [wave_poly,wave_poly,sin_neg];unfold poly;ring

theorem wave_pi (t : ℝ) : wave (t+π) = -wave t := by
  rw [wave_poly,wave_poly,sin_add_pi];unfold poly;ring

theorem wave_mirror (t : ℝ) : wave (π-t) = wave t := by
  rw [wave_poly,wave_poly,sin_pi_sub]

theorem slope_poly (t : ℝ) :
    slope t = (1.6515+2.12736*sin t^2+0.5504*sin t^4+1.50528*sin t^6)*cos t := by
  have p := hasDerivAt_sin t
  have q := (p.const_mul 1.6515).add ((p.pow 3).const_mul 0.70912)
  have r := (q.add ((p.pow 5).const_mul 0.11008)).add ((p.pow 7).const_mul 0.21504)
  have e := wave_d t
  rw [show wave=(fun u => poly (sin u)) from funext wave_poly] at e
  rw [e.unique r]
  push_cast;ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem poly_mono : Monotone poly := by
  have p (t : ℝ) :
      HasDerivAt poly (1.6515+2.12736*t^2+0.5504*t^4+1.50528*t^6) t := by
    have i := hasDerivAt_id' t
    have q := (i.const_mul 1.6515).add ((i.pow 3).const_mul 0.70912)
    apply ((q.add ((i.pow 5).const_mul 0.11008)).add ((i.pow 7).const_mul 0.21504)).congr_deriv
    push_cast;ring
  intro a b hab
  exact rises (g:=fun t => 1.6515+2.12736*t^2+0.5504*t^4+1.50528*t^6) hab p
    (fun t _ => by positivity)

theorem wave_mono {x y : ℝ} (a : -(π/2) ≤ x) (b : y ≤ π/2) (i : x ≤ y) :
    wave x ≤ wave y := by
  rw [wave_poly,wave_poly]
  exact poly_mono (sin_le_sin_of_le_of_le_pi_div_two a b i)

theorem along {t : ℝ} (l : -0.89 ≤ t) (r : t ≤ 0.89) : 0.9 ≤ slope t := by
  have h : 0.6 ≤ cos t := by
    linarith only [one_sub_sq_div_two_le_cos (x:=t),
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  have i : 1.6515 ≤ 1.6515+2.12736*sin t^2+0.5504*sin t^4+1.50528*sin t^6 := by
    linarith only [sq_nonneg (sin t),sq_nonneg (sin t^2),sq_nonneg (sin t^3)]
  rw [slope_poly]
  exact le_trans (by norm_num) (mul_le_mul i h (by norm_num) (by positivity))

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem strong_mark : 0.95 ≤ wave 0.55 := by
  rw [wave_poly]
  refine le_trans ?_ (poly_mono (sin_floor (by norm_num)))
  unfold poly;norm_num

theorem weak_mark : -0.37 ≤ wave (-0.21) := by
  rw [wave_neg,wave_poly]
  have h : poly (sin 0.21) ≤ poly 0.21 := poly_mono (sin_le (by norm_num))
  have i : poly 0.21 ≤ 0.37 := by unfold poly;norm_num
  linarith only [h,i]

theorem plateau {t : ℝ} (l : 0.55 ≤ t) (r : t ≤ π-0.55) :
    0.95 ≤ wave t := by
  rcases le_total t (π/2) with h|h
  · exact strong_mark.trans (wave_mono (by linarith [pi_pos]) h l)
  · rw [←wave_mirror t]
    exact strong_mark.trans (wave_mono (by linarith [pi_pos]) (by linarith) (by linarith))

theorem floor_wave {t : ℝ} (l : -0.21 ≤ t) (r : t ≤ 1.65) : -0.37 ≤ wave t := by
  rcases le_total t (π/2) with h|h
  · exact weak_mark.trans (wave_mono (by linarith [pi_gt_three]) h l)
  · exact le_trans (by norm_num) (plateau (by linarith [pi_gt_three]) (by linarith [pi_gt_three]))

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem plateau_plus {t : ℝ} (l : 0.55 ≤ t) (r : t ≤ π-0.55) : 0 < k t := by
  linarith only [plateau l r,(abs_le.mp (z.point t)).1]

theorem plateau_minus {t : ℝ} (l : π+0.55 ≤ t) (r : t ≤ tau-0.55) : k t < 0 := by
  have i := plateau (t:=t-π) (by linarith) (by unfold tau at r;linarith)
  have j := wave_pi (t-π)
  rw [sub_add_cancel] at j
  linarith only [i,j,(abs_le.mp (z.point t)).2]

end Near

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem slope_local {t : ℝ} (l : -0.89 ≤ t) (r : t ≤ 0.89) : -3.85 ≤ v t := by
  linarith only [along l r,(abs_le.mp (z.velocity t)).1]

theorem rate {l r : ℝ} (a : -0.89 ≤ l) (b : r ≤ 0.89) (c : l ≤ r) :
    -3.85*(r-l) ≤ k r-k l := by
  have d (t : ℝ) : HasDerivAt (fun x => k x+3.85*x) (v t+3.85) t := by
    apply ((z.dk t).add ((hasDerivAt_id' t).const_mul 3.85)).congr_deriv
    ring
  have i := rises (g:=fun t => v t+3.85) c d
    (fun t ht => by linarith only [z.slope_local (a.trans ht.1) (ht.2.trans b)])
  linarith only [i]

theorem sides {s : ℝ} (p : |s| ≤ 0.55) (h : k s=0)
    {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1.1) :
    -1.38 ≤ k (s+t) ∧ -1.38 ≤ -k (s-t) := by
  rw [abs_le] at p
  rcases le_total t 0.34 with q|q
  · have i := z.rate (l:=s) (r:=s+t) (by linarith) (by linarith) (by linarith)
    have j := z.rate (l:=s-t) (r:=s) (by linarith) (by linarith) (by linarith)
    constructor <;> linarith
  · have i := floor_wave (t:=s+t) (by linarith) (by linarith)
    have j := floor_wave (t:=-(s-t)) (by linarith) (by linarith)
    rw [wave_neg] at j
    constructor
    · linarith only [i,(abs_le.mp (z.point (s+t))).1]
    · linarith only [j,(abs_le.mp (z.point (s-t))).2]

end Near

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.wave_poly
#print axioms ClosedSimilarity.Turning.wave_pi
#print axioms ClosedSimilarity.Turning.slope_poly
#print axioms ClosedSimilarity.Turning.poly_mono
#print axioms ClosedSimilarity.Turning.along
#print axioms ClosedSimilarity.Turning.plateau
#print axioms ClosedSimilarity.Turning.floor_wave
#print axioms ClosedSimilarity.Turning.Near.plateau_plus
#print axioms ClosedSimilarity.Turning.Near.plateau_minus
#print axioms ClosedSimilarity.Turning.Near.rate
#print axioms ClosedSimilarity.Turning.Near.sides
