import SolitonClassification.Remainders.TransverseEnvelope
import SolitonClassification.Limits.FreeScalePitch
import SolitonClassification.Limits.CircuitBounds

/-! # Uniform transverse stress for periodic supports of either orientation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Pitch Radius Exponential
variable {a b s t w : ℝ} {z : Pitch.Orbit a b} {p : Circuit}

/-- In the Frenet frame this equals det(X,S) for unit generators. -/
def transverse (z : Pitch.Orbit a b) (s : ℝ) :=
  b*(z.u s*z.G s-z.v s*z.F s)+a*(z.u s*z.F s+z.v s*z.G s)

theorem transverse_reverse (z : Pitch.Orbit a b) (s : ℝ) :
    transverse z.backward (-s)=transverse z s := by
  simp only [transverse,Orbit.u,Orbit.backward,neg_neg]
  ring

theorem transverse_scale (z : Pitch.Orbit a b) (h : 0<t) (s : ℝ) :
    transverse (z.rescale t h) s=t^9*transverse z (t*s) := by
  simp only [transverse,Orbit.u,Orbit.rescale]
  ring

theorem normalized_positive (n : z.Normalized) (i : 0<a) (j : 0<b) (k : 0<w)
    (e : w^2=a+b) (s : ℝ) :
    b*(transverse z s)^2≤driftCost*w^9*size z s := by
  let y := Decay.track n i j k e
  have l : 1≤Decay.N*(a/(a+b)) := by
    rw [←mul_div_assoc,le_div_iff₀ (add_pos i j),Decay.N]
    linarith only [z.pitch i.le,le_abs_self b]
  have r := track_bound y l s
  rw [y.h2] at r
  change b/(a+b)*(b/(a+b)*y.A s+a/(a+b)*y.E s)^2≤driftCost*w*size z s at r
  have q : b/(a+b)*y.A s+a/(a+b)*y.E s=transverse z s/w^3 := by
    change b/(a+b)*(z.u s*(z.G s/w)-z.v s*(z.F s/w))+
      a/(a+b)*(z.u s*(z.F s/w)+z.v s*(z.G s/w))=_
    rw [←e]
    unfold transverse
    field_simp
  rw [q,←e,div_pow,div_mul_div_comm,div_le_iff₀ (by positivity)] at r
  linarith only [r]

theorem normalized_absolute (n : z.Normalized) (i : 0<a) (k : 0<w)
    (e : w^2=a+|b|) (s : ℝ) :
    |b| *(transverse z s)^2≤driftCost*w^9*size z s := by
  rcases lt_trichotomy 0 b with j|j|j
  · rw [abs_of_pos j] at e ⊢
    exact normalized_positive n i j k e s
  · subst b
    rw [abs_zero,zero_mul]
    exact mul_nonneg (mul_pos driftCost_pos (pow_pos k 9)).le (size_nn z s)
  rw [abs_of_neg j] at e ⊢
  have u := normalized_positive n.backward i (neg_pos.mpr j) k e (-s)
  rw [transverse_reverse,size,Orbit.backward_S,neg_neg] at u
  exact u

end

/-! ## Transverse stress on arbitrary support periods -/

section
open Pitch Radius Exponential
variable {a b s t w : ℝ} {z : Pitch.Orbit a b} {p : Circuit}
theorem scale_top (p : Circuit) {t : ℝ} (j : 0<t) (k : t^2*p.H=1) :
    (p.z.rescale t j).Normalized := by
  have h (x : ℝ) : (p.z.rescale t j).S x=(t^2*size p.z (t*x))^2 := by
    rw [←size_sq,rescaled_size]
  constructor
  · intro x
    rw [h]
    have u := mul_le_mul_of_nonneg_left (p.peak (t*x)) (sq_nonneg t)
    change _≤t^2*p.H at u
    exact pow_le_one₀ (mul_nonneg (sq_nonneg _) (size_nn _ _)) (u.trans_eq k)
  refine ⟨p.o/t,?_⟩
  rw [h,mul_div_cancel₀ _ j.ne']
  change (t^2*p.H)^2=1
  rw [k,one_pow]

theorem scale_transport (p : Circuit) (j : 0<t) (k : t^2*p.H=1)
    (i : 0<w) (e : w^2=p.a+|p.b|) (s : ℝ) :
    |p.b| *(transverse p.z s)^2≤driftCost*w^9*p.H*size p.z s := by
  have h : (t^2*w)^2=t^4*p.a+|t^4*p.b| := by
    rw [abs_mul,abs_of_pos (pow_pos j 4),mul_pow,e]
    ring
  have m := normalized_absolute (scale_top p j k) (mul_pos (pow_pos j 4) p.ap)
    (by positivity : 0<t^2*w) h (s/t)
  rw [transverse_scale,rescaled_size,mul_div_cancel₀ _ j.ne',
    abs_mul,abs_of_pos (pow_pos j 4)] at m
  apply le_of_mul_le_mul_left _ (pow_pos j 22)
  calc
    _ = t^4*|p.b| *(t^9*transverse p.z s)^2 := by ring
    _ ≤ _ := m
    _ = _ := by linear_combination -driftCost*t^20*w^9*size p.z s*k

def transverseCost := driftCost*2^9

theorem transverseCost_pos : 0<transverseCost :=
  mul_pos driftCost_pos (by norm_num)

theorem circuit_transverse (p : Circuit) (u : p.a^2+p.b^2=1) (s : ℝ) :
    |p.b| *(transverse p.z s)^2≤transverseCost*p.H*size p.z s := by
  let w := √(p.a+|p.b|)
  have i := p.ap
  have j : 0<w := by unfold w;positivity
  have e : w^2=p.a+|p.b| := Real.sq_sqrt (by positivity)
  have b : |p.b|≤1 := by nlinarith only [u,sq_abs p.b,sq_nonneg p.a]
  have a : w≤2 := by nlinarith only [e,p.a_le,b]
  have k : p.A⁻¹^2*p.H=1 := by rw [inv_pow,p.A_sq,inv_mul_cancel₀ p.Hp.ne']
  apply (scale_transport p (inv_pos.mpr p.Ap) k j e s).trans
  have := driftCost_pos
  have := p.Hp
  have := size_nn p.z s
  unfold transverseCost
  gcongr

end

/-! ## The determinant in the physical and slow frames -/

section
open Pitch Radius Exponential
variable {a b s t w : ℝ} {z : Pitch.Orbit a b} {p : Circuit}
def wedge (Y V : ℂ) := (conj Y*V).im

theorem generator_unit (u : p.a^2+p.b^2=1) : ‖p.D‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Circuit.D]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
    add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
  linarith only [u]

theorem generator_inverse (u : p.a^2+p.b^2=1) : p.D⁻¹=conj p.D := by
  rw [Complex.inv_def,Complex.normSq_eq_norm_sq,generator_unit u]
  simp

theorem wedge_frame (p : Circuit) (u : p.a^2+p.b^2=1) (t : ℝ) :
    wedge (p.slow.Y t) (p.slow.W t) =
      transverse p.z (p.A*t)/(p.A*p.H) := by
  have h : conj (p.Y t)*p.slow.W t=
      ((p.tangential t:ℂ)+p.F t*Complex.I)*p.D*
        ((p.K t:ℂ)^2/2+p.J t*Complex.I) := by
    have a : p.tangent t*conj (p.tangent t)=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,p.unit,one_pow,Complex.ofReal_one]
    change conj (p.Y t)*(((p.K t:ℂ)^2/2+p.J t*Complex.I)*p.tangent t)=_
    rw [Circuit.Y,div_eq_mul_inv,generator_inverse u,map_mul,starRingEnd_self_apply,
      map_mul,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,
      mul_neg,sub_neg_eq_add]
    linear_combination ((p.tangential t:ℂ)+p.F t*Complex.I)*p.D*
      ((p.K t:ℂ)^2/2+p.J t*Complex.I)*a
  change (conj (p.Y t)*p.slow.W t).im=_
  rw [h,←Complex.ofReal_pow,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_div,Circuit.D]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    zero_add,add_zero,mul_one,sub_zero]
  rw [Circuit.tangential,Circuit.F,Circuit.K,Circuit.J,←p.A_sq,transverse,Orbit.u]
  have := p.Ap
  field_simp
  ring

theorem wedge_bound (p : Circuit) (u : p.a^2+p.b^2=1) (t : ℝ) :
    |p.b| *wedge (p.slow.Y t) (momentum p.slow.W t)^2≤transverseCost/p.H := by
  let r := radius p.slow.W t
  rw [momentum,wedge,←mul_div_assoc,Complex.div_ofReal_im]
  change |p.b| *(wedge (p.slow.Y t) (p.slow.W t)/r)^2≤_
  rcases eq_or_ne r 0 with h|h
  · simpa only [h,div_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      (div_pos transverseCost_pos p.Hp).le
  have q : r^2=size p.z (p.A*t)/p.H := (radius_sq p.slow.W t).trans (p.scaled_size t)
  rw [wedge_frame p u,div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_ne_zero h),q,div_pow,
    mul_pow,p.A_sq,←mul_div_assoc,div_le_iff₀ (mul_pos p.Hp (sq_pos_of_pos p.Hp))]
  apply (circuit_transverse p u _).trans_eq
  have := p.Hp
  field_simp

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.transverse_scale
#print axioms ClosedSimilarity.Limits.Remainders.normalized_absolute
#print axioms ClosedSimilarity.Limits.Remainders.scale_transport
#print axioms ClosedSimilarity.Limits.Remainders.circuit_transverse
#print axioms ClosedSimilarity.Limits.Remainders.wedge_frame
#print axioms ClosedSimilarity.Limits.Remainders.wedge_bound
