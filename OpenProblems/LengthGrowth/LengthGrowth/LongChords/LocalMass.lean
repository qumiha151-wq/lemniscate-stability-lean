import LengthGrowth.LongChords.CoordinateLength

/-! # A bounded primitive for the local arclength estimate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Mass
variable {p σ : ℝ → ℝ}

def clip (x : ℝ) := (max x 0)^2

theorem clip_slope (x : ℝ) : HasDerivAt clip (2*max x 0) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y i
    simp [clip,max_eq_right i.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have k : Tendsto (fun y : ℝ => y) (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have l := k.max (tendsto_const_nhds (x:=(0:ℝ)))
    simp only [max_self] at l
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with y i
    have e : y≠0 := i
    rcases lt_or_gt_of_ne e with q|q
    · simp [clip,max_eq_right q.le]
    · simp [clip,max_eq_left q.le,smul_eq_mul]
      field_simp
  · rw [max_eq_left h.le]
    have q := (hasDerivAt_id' x).pow 2
    norm_num at q
    apply q.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y i
    simp [clip,max_eq_left i.le]

end Mass
end Recovery

end

/-! ## A signed bounded correction for the arclength measure -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Mass
variable {p σ : ℝ → ℝ}

def cut (c u : ℝ) := u*clip (c-u^2)
def tilt (c u : ℝ) := max (c-u^2) 0*(max (c-u^2) 0-4*u^2)
def corr (c : ℝ) (u p : ℝ → ℝ) (x : ℝ) :=
  if p x<0 then -cut c (u x) else cut c (u x)

theorem slope_cut (c u : ℝ) : HasDerivAt (cut c) (tilt c u) u := by
  have e := (hasDerivAt_id' u).mul ((clip_slope (c-u^2)).comp u
    (((hasDerivAt_id' u).pow 2).const_sub c))
  convert! e using 1
  unfold tilt clip
  norm_num
  ring

theorem correction (pc : 0<c) (i : Continuous p)
    (l : c≤(u x)^2/2+|p x|) (k : HasDerivAt u (g x*p x/ε) x) :
    HasDerivAt (corr c u p) (g x*|p x| *tilt c (u x)/ε) x := by
  have t := (slope_cut c (u x)).comp x k
  rcases lt_trichotomy (p x) 0 with n|n|n
  · rw [abs_of_neg n,show g x*(-p x)*tilt c (u x)/ε= -(tilt c (u x)*(g x*p x/ε)) by ring]
    apply t.neg.congr_of_eventuallyEq
    filter_upwards [i.continuousAt.eventually (gt_mem_nhds n)] with s j
    simp [corr,j]
  · rw [n,abs_zero] at l ⊢
    have e : c<(u x)^2 := by linarith
    rw [mul_zero,zero_mul,zero_div]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [(k.continuousAt.pow 2).eventually (lt_mem_nhds e)] with s j
    change c<(u s)^2 at j
    simp [corr,cut,clip,max_eq_right (sub_nonpos.mpr j.le)]
  · rw [abs_of_pos n,show g x*p x*tilt c (u x)/ε=tilt c (u x)*(g x*p x/ε) by ring]
    apply t.congr_of_eventuallyEq
    filter_upwards [i.continuousAt.eventually (lt_mem_nhds n)] with s j
    simp [corr,not_lt.mpr j.le]

end Mass
end Recovery

end

/-! ## A pointwise lower stress estimate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Mass
variable {p σ : ℝ → ℝ}

theorem tilt_lower (pc : 0<c) (sm : c≤1) (z : 1≤C)
    (lo : c≤x^2/2+|y|) (hi : |y|≤C) :
    c^3 ≤ 7*C*x^2+|y| *tilt c x := by
  let t := max (c-x^2) 0
  have t0 : 0≤t := le_max_right _ _
  have t1 : t≤1 := max_le (by linarith only [sm,sq_nonneg x]) zero_le_one
  have t2 : c-t≤x^2 := sub_le_comm.mp (le_max_left _ _ : c-x^2≤t)
  have f : c^2≤t^2+2*x^2 := by
    linarith only [sq_nonneg (c-t),mul_le_mul_of_nonneg_left t2 pc.le,
      mul_le_mul_of_nonneg_right sm (sq_nonneg x)]
  have h : c^2≤tilt c x+6*x^2 := by
    change _≤t*(t-4*x^2)+6*x^2
    linarith only [f,mul_le_mul_of_nonneg_right t1 (sq_nonneg x)]
  have q : c^2≤C := (pow_le_one₀ pc.le sm).trans z
  have u := mul_le_mul_of_nonneg_left lo (sq_nonneg c)
  linarith only [u,mul_le_mul_of_nonneg_left h (abs_nonneg y),
    mul_le_mul_of_nonneg_right hi (sq_nonneg x),mul_le_mul_of_nonneg_right q (sq_nonneg x),
    mul_nonneg (zero_le_one.trans z) (sq_nonneg x)]

theorem corr_bound (sm : c≤1) (l : |u x|≤C) :
    |corr c u p x|≤C := by
  have e : max (c-(u x)^2) 0≤1 := max_le (by linarith [sq_nonneg (u x)]) zero_le_one
  have k : |cut c (u x)|≤C := by
    rw [cut,abs_mul,clip,abs_pow,abs_of_nonneg (show 0≤max (c-(u x)^2) 0 from le_max_right _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (le_max_right _ _) e)).trans l
  unfold corr
  split <;> simpa only [abs_neg] using k

end Mass
end Recovery

end

/-! ## Local arclength estimate without choosing a partition -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Mass
variable {p σ : ℝ → ℝ}

structure Density (c C ε m : ℝ) (g u p : ℝ → ℝ) : Prop where
  ep : 0<ε
  pc : 0<c
  sm : c≤1
  large : 1≤C
  cg : Continuous g
  cp : Continuous p
  pos : ∀ x,0≤g x
  um : ∀ x,|u x|≤C
  pm : ∀ x,|p x|≤C
  stress : ∀ x,c≤u x^2/2+|p x|
  slope : ∀ x,HasDerivAt u (g x*p x/ε) x
  bend : ∀ x,g x*(u x^2/2+ε^2)=m

variable (den : Density c C ε m g u p)
include den

theorem Density.local_slope (x : ℝ) :
    c^3*g x≤14*C*m+ε*(g x*|p x| *tilt c (u x)/ε) := by
  have l := tilt_lower den.pc den.sm den.large (den.stress x) (den.pm x)
  rw [mul_div_cancel₀ _ den.ep.ne',←den.bend x]
  linarith only [mul_le_mul_of_nonneg_right l (den.pos x),
    mul_nonneg (mul_nonneg (zero_le_one.trans den.large) (den.pos x)) (sq_nonneg ε)]

theorem Density.interval (r : x≤y) :
    c^3*(∫ s in x..y,g s)≤14*C*m*(y-x)+2*ε*C := by
  let R t := 14*C*m*t+ε*corr c u p t-c^3*(∫ s in x..t,g s)
  let D t := 14*C*m+ε*(g t*|p t| *tilt c (u t)/ε)-c^3*g t
  have d (s) : HasDerivAt R (D s) s := by
    have i := intervalIntegral.integral_hasDerivAt_right (den.cg.intervalIntegrable x s)
      (den.cg.stronglyMeasurableAtFilter _ _) den.cg.continuousAt
    have k := correction den.pc den.cp (den.stress s) (den.slope s)
    have f : HasDerivAt (fun z => 14*C*m*z) (14*C*m) s :=
      by simpa using (hasDerivAt_id' s).const_mul (14*C*m)
    exact (f.add (k.const_mul ε)).sub (i.const_mul _)
  have l := monotone_of_hasDerivAt_nonneg d (fun t => sub_nonneg.mpr (den.local_slope t)) r
  simp only [R,intervalIntegral.integral_same,mul_zero,sub_zero] at l
  have k (s) := abs_le.mp (corr_bound (p:=p) den.sm (den.um s))
  linarith only [l,mul_le_mul_of_nonneg_left (k x).1 den.ep.le,
    mul_le_mul_of_nonneg_left (k y).2 den.ep.le]

end Mass
end Recovery

end

/-! ## The two consequences used for the bending coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Mass
variable {p σ : ℝ → ℝ}

variable (den : Density c C ε m g u p)
include den

theorem Density.avg_bound (k : m≤C) (l : ε≤h) (x : ℝ) :
    avg (2*h) g x≤15*C^2/c^3 := by
  have i := den.ep.trans_le l
  have z := den.pc
  have e := zero_le_one.trans den.large
  have r := den.interval (show x≤x+2*h by linarith)
  unfold avg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [r,mul_le_mul_of_nonneg_left k (mul_nonneg e i.le),
    mul_le_mul_of_nonneg_right l e,
    mul_le_mul_of_nonneg_left den.large (mul_nonneg e i.le)]

theorem Density.nondegenerate (i : c≤total g) (v : 4*ε*C≤c^4) : c^4/(28*C)≤m := by
  have z := zero_lt_one.trans_le den.large
  have r := den.interval zero_le_one
  rw [sub_zero,mul_one] at r
  rw [div_le_iff₀ (by positivity)]
  unfold total at i
  linarith only [r,v,mul_le_mul_of_nonneg_left i (pow_nonneg den.pc.le 3)]

omit den in
theorem stress_lower (i : c≤Phase.Time.radius (x^2/2) y) : c≤x^2/2+|y| := by
  apply i.trans
  unfold Phase.Time.radius
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  linarith only [sq_abs y,mul_nonneg (sq_nonneg x) (abs_nonneg y)]

end Mass
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Mass.clip_slope
#print axioms LengthGrowth.LongChords.Recovery.Mass.correction
#print axioms LengthGrowth.LongChords.Recovery.Mass.tilt_lower
#print axioms LengthGrowth.LongChords.Recovery.Mass.corr_bound
#print axioms LengthGrowth.LongChords.Recovery.Mass.Density.interval
#print axioms LengthGrowth.LongChords.Recovery.Mass.Density.avg_bound
#print axioms LengthGrowth.LongChords.Recovery.Mass.Density.nondegenerate
#print axioms LengthGrowth.LongChords.Recovery.Mass.stress_lower
