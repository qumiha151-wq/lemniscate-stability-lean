import SolitonClassification.Turning.Parseval

/-! # Removing the first two harmonics -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

def dBand (x a b : ℝ) (t : ℝ) := (-x)*si 1 t+(-2*a)*si 2 t+(2*b)*co 2 t
def ddBand (x a b : ℝ) (t : ℝ) := (-x)*co 1 t+(-4*a)*co 2 t+(-4*b)*si 2 t

@[fun_prop] theorem dBand_c (x a b : ℝ) : Continuous (dBand x a b) := by
  unfold dBand; fun_prop

@[fun_prop] theorem ddBand_c (x a b : ℝ) : Continuous (ddBand x a b) := by
  unfold ddBand; fun_prop

theorem band_p (x a b : ℝ) : Function.Periodic (band x a b) tau := by
  intro t;unfold band;rw [co_p 1 t,co_p 2 t,si_p 2 t]

theorem dBand_p (x a b : ℝ) : Function.Periodic (dBand x a b) tau := by
  intro t;unfold dBand;rw [si_p 1 t,si_p 2 t,co_p 2 t]

theorem band_d (x a b t : ℝ) :
    HasDerivAt (band x a b) (dBand x a b t) t := by
  apply ((((co_d 1 t).const_mul x).add ((co_d 2 t).const_mul a)).add
    ((si_d 2 t).const_mul b)).congr_deriv
  unfold dBand;push_cast;ring

theorem dBand_d (x a b t : ℝ) : HasDerivAt (dBand x a b) (ddBand x a b t) t := by
  apply ((((si_d 1 t).const_mul (-x)).add ((si_d 2 t).const_mul (-2*a))).add
    ((co_d 2 t).const_mul (2*b))).congr_deriv
  unfold ddBand;push_cast;ring

theorem dBand_r (x a b : ℝ) : rms (dBand x a b)^2 = (x^2+4*a^2+4*b^2)/2 := by
  rw [rsq];unfold dBand
  simp only [sq]
  av_ring
  norm_num
  ring

theorem dBand_cross {f g : ℝ → ℝ} (x a b : ℝ)
    (pf : Function.Periodic f tau) (df : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g)
    (o : av (fun t => f t*ddBand x a b t)=0) :
    av (fun t => g t * dBand x a b t) = 0 := by
  have h := av_parts pf (dBand_p x a b) df (dBand_d x a b) cg (ddBand_c x a b)
  rwa [o,add_zero] at h

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

def firstC (f : ℝ → ℝ) := 2*av (fun t => f t*co 1 t)
def secondC (f : ℝ → ℝ) := 2*av (fun t => f t*co 2 t)
def secondS (f : ℝ → ℝ) := 2*av (fun t => f t*si 2 t)
def low (f : ℝ → ℝ) := band (firstC f) (secondC f) (secondS f)
def high (f : ℝ → ℝ) (t : ℝ) := f t-low f t
def rest (f : ℝ → ℝ) (t : ℝ) := f t-firstC f*co 1 t

/-- Centered periodic primitive with real first Fourier coefficient. -/
structure Axial (f g : ℝ → ℝ) : Prop where
  pf : Function.Periodic f tau
  df : ∀ t, HasDerivAt f (g t) t
  cg : Continuous g
  mean : av f = 0
  phase : av (fun t => f t*si 1 t) = 0

@[fun_prop] theorem low_c (f : ℝ → ℝ) : Continuous (low f) := band_c _ _ _
@[fun_prop] theorem high_c {f : ℝ → ℝ} (cf : Continuous f) : Continuous (high f) :=
  cf.fun_sub (low_c _)
@[fun_prop] theorem rest_c {f : ℝ → ℝ} (cf : Continuous f) : Continuous (rest f) :=
  cf.fun_sub ((co_c 1).const_mul _)

namespace Axial
variable {f g : ℝ → ℝ} (z : Axial f g)
include z

theorem cf : Continuous f := cont z.df

theorem h_one : orth (high f) 1 := by
  have p := z.cf
  unfold orth high low band
  constructor <;> av_ring <;> norm_num [z.phase,firstC]
  ring

theorem h_two : orth (high f) 2 := by
  have p := z.cf
  unfold orth high low band
  constructor <;> av_ring <;> norm_num [secondC,secondS] <;> ring

theorem h_mean : av (high f) = 0 := by
  unfold high
  rw [av_sub z.cf (low_c _),z.mean,low,band_av,sub_zero]

theorem r_one : orth (rest f) 1 := by
  have p := z.cf
  unfold orth rest
  constructor <;> av_ring <;> norm_num [z.phase,firstC]
  ring

theorem r_mean : av (rest f) = 0 := by
  unfold rest
  rw [av_sub z.cf ((co_c 1).const_mul _),z.mean,av_sm,av_co]
  norm_num

theorem mass : rms f^2 = rms (low f)^2+rms (high f)^2 := by
  rw [add_comm]
  exact pyth_sub z.cf (low_c f) (band_cross _ _ _ (high_c z.cf) z.h_one z.h_two)

theorem mass_r : rms f^2 = rms (rest f)^2+firstC f^2/2 := by
  have l := z.r_one.1
  have q : av (fun t => rest f t*(firstC f*co 1 t)) = 0 := by rw [av_right,l,mul_zero]
  have h := pyth_sub z.cf ((co_c 1).const_mul (firstC f)) q
  have a : rms (fun t => firstC f*co 1 t)^2 = firstC f^2/2 := by
    rw [rsq];simp only [sq];av_ring;norm_num;ring
  rw [a] at h
  exact h

end Axial

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Axial
variable {f g : ℝ → ℝ} (z : Axial f g)
include z

theorem principal :
    4*rms f^2-1.5*firstC f^2+5*rms (high f)^2 ≤ rms g^2 := by
  let x := firstC f
  let a := secondC f
  let b := secondS f
  let v (t : ℝ) := g t - dBand x a b t
  have d (t : ℝ) : HasDerivAt (high f) (v t) t := (z.df t).sub (band_d x a b t)
  have p : Function.Periodic (high f) tau := z.pf.sub (band_p x a b)
  have c : Continuous v := z.cg.fun_sub (dBand_c _ _ _)
  have o : av (fun t => high f t*ddBand x a b t) = 0 :=
    band_cross (-x) (-4*a) (-4*b) (high_c z.cf) z.h_one z.h_two
  have j := dBand_cross x a b p d c o
  have i := pyth_sub z.cg (dBand_c x a b) j
  have k := gap_three p d c z.h_mean z.h_one z.h_two
  have m : rms f^2 = rms (band x a b)^2+rms (high f)^2 := z.mass
  change rms g^2 = rms v^2+_ at i
  rw [band_r] at m
  rw [dBand_r] at i
  change 4*rms f^2-1.5*x^2+_ ≤ _
  linarith only [k,i,m]

theorem secondary : 4*rms (rest f)^2 ≤ rms g^2-firstC f^2/2 := by
  let x := firstC f
  let v (t : ℝ) := g t - dBand x 0 0 t
  have r : rest f = fun t => f t - band x 0 0 t := by
    funext t; simp [rest,band,x]
  have d (t : ℝ) : HasDerivAt (rest f) (v t) t := by
    rw [r];exact (z.df t).sub (band_d x 0 0 t)
  have p : Function.Periodic (rest f) tau := by
    rw [r];exact z.pf.sub (band_p x 0 0)
  have c : Continuous v := z.cg.fun_sub (dBand_c _ _ _)
  have o : av (fun t => rest f t*ddBand x 0 0 t) = 0 := by
    simp only [ddBand,mul_zero,zero_mul,add_zero,av_right,z.r_one.1]
  have j := dBand_cross x 0 0 p d c o
  have i := pyth_sub z.cg (dBand_c x 0 0) j
  have k := gap_two p d c z.r_mean z.r_one
  change rms g^2 = rms v^2+_ at i
  rw [dBand_r] at i
  change _ ≤ rms g^2-x^2/2
  linarith only [k,i]

end Axial

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.band_d
#print axioms ClosedSimilarity.Turning.dBand_d
#print axioms ClosedSimilarity.Turning.dBand_cross
#print axioms ClosedSimilarity.Turning.Axial.h_one
#print axioms ClosedSimilarity.Turning.Axial.mass
#print axioms ClosedSimilarity.Turning.Axial.mass_r
#print axioms ClosedSimilarity.Turning.Axial.principal
#print axioms ClosedSimilarity.Turning.Axial.secondary
