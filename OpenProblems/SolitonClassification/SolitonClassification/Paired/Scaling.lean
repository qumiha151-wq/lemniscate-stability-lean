import SolitonClassification.Paired.Band

/-! # Physical dilation and reversal of one arc -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

/-- Length and angular units for an expanding similarity with drift. -/
structure Units (α b : ℝ) where
  m : ℝ
  β : ℝ
  pos : 0 < m
  rate : m^4=α
  spin : β*α=b

def units {α b : ℝ} (hp : 0 < α) : Units α b where
  m := √(√α)
  β := b/α
  pos := by positivity
  rate := by
    rw [show (√(√α))^4=((√(√α))^2)^2 by ring,sq_sqrt (sqrt_nonneg _),sq_sqrt hp.le]
  spin := div_mul_cancel₀ _ hp.ne'

namespace Units
variable {α b L : ℝ} (u : Units α b) (z : PeriodicSupportProfile α b L)

def k (s : ℝ) := z.k (s/u.m)/u.m
def v (s : ℝ) := z.v (s/u.m)/u.m^2
def w (s : ℝ) := u.m*(-z.p (s/u.m)-u.β*z.q (s/u.m))
def G (s : ℝ) := u.m*(z.q (s/u.m)-u.β*z.p (s/u.m))
def θ (l s : ℝ) := angle z l (s/u.m)

theorem div (s : ℝ) : s*u.m/u.m=s := mul_div_cancel_right₀ _ u.pos.ne'

theorem interior {l r s : ℝ} (i : s ∈ Ioo (l*u.m) (r*u.m)) : s/u.m ∈ Ioo l r :=
  ⟨(lt_div_iff₀ u.pos).mpr i.1,(div_lt_iff₀ u.pos).mpr i.2⟩
end Units

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Units
variable {α b L : ℝ} (u : Units α b) (z : PeriodicSupportProfile α b L)

theorem dk (s : ℝ) : HasDerivAt (u.k z) (u.v z s) s := by
  apply (((z.dk (s/u.m)).comp s ((hasDerivAt_id' s).div_const u.m)).div_const u.m).congr_deriv
  have j := u.pos
  unfold v
  field_simp

theorem dv (s : ℝ) : HasDerivAt (u.v z) (u.w z s-(u.k z s)^3/2) s := by
  apply (((z.dv (s/u.m)).comp s ((hasDerivAt_id' s).div_const u.m)).div_const (u.m^2)).congr_deriv
  have j := u.pos
  unfold w k
  field_simp
  linarith only [congrArg (fun t => t*z.p (s/u.m)) u.rate,
    congrArg (fun t => t*z.q (s/u.m)) ((congrArg (u.β*·) u.rate).trans u.spin)]

theorem dθ (l s : ℝ) : HasDerivAt (u.θ z l) (u.k z s) s := by
  apply ((dangle z l (s/u.m)).comp s ((hasDerivAt_id' s).div_const u.m)).congr_deriv
  unfold k
  ring

end Units

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Units
variable {α b L : ℝ} (u : Units α b) (z : PeriodicSupportProfile α b L)

theorem dw (s : ℝ) : HasDerivAt (u.w z) (u.k z s*u.G z s-u.β) s := by
  have h := (hasDerivAt_id' s).div_const u.m
  apply ((((z.dp (s/u.m)).comp s h).neg.sub
    (((z.dq (s/u.m)).comp s h).const_mul u.β)).const_mul u.m).congr_deriv
  have j := u.pos
  unfold k G
  field_simp
  ring

theorem dG (s : ℝ) : HasDerivAt (u.G z) (1-u.k z s*u.w z s) s := by
  have h := (hasDerivAt_id' s).div_const u.m
  apply ((((z.dq (s/u.m)).comp s h).sub
    (((z.dp (s/u.m)).comp s h).const_mul u.β)).const_mul u.m).congr_deriv
  have j := u.pos
  unfold k w
  field_simp
  ring

theorem center {l : ℝ} (w : u.w z (l*u.m)=0) (g : u.G z (l*u.m)=0) :
    z.p l=0 ∧ z.q l=0 := by
  rw [Units.w,u.div] at w
  rw [G,u.div] at g
  have i := (mul_eq_zero.mp w).resolve_left u.pos.ne'
  have j := (mul_eq_zero.mp g).resolve_left u.pos.ne'
  have p : (1+u.β^2)*z.p l=0 := by linarith only [i,congrArg (fun x => u.β*x) j]
  have e := (mul_eq_zero.mp p).resolve_left (by positivity)
  exact ⟨e,by simpa [e] using j⟩

end Units

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

def rise (u : Units α b) : Leaf (3-4*(angle z l r/π)^2/3) (angle z l r/π) u.β where
  l := l*u.m
  r := r*u.m
  k := u.k z
  v := u.v z
  w := u.w z
  z := u.G z
  θ := u.θ z l
  band := h.band
  lr := mul_lt_mul_of_pos_right h.lr u.pos
  dk := u.dk z
  dv := u.dv z
  dw := u.dw z
  dz := u.dG z
  dθ := u.dθ z l
  kl := by rw [Units.k,u.div,h.kl,zero_div]
  kr := by rw [Units.k,u.div,h.kr,zero_div]
  left := by rw [Units.θ,u.div,start]
  right := by rw [Units.θ,u.div,div_mul_cancel₀ _ pi_pos.ne']
  kn _ hs := div_nonneg (h.up _ (u.interior hs)) u.pos.le
  θi := by
    intro s hs
    rw [div_mul_cancel₀ _ pi_pos.ne']
    exact h.first_inside (u.interior hs)

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem mirror {f : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt f d (-s)) :
    HasDerivAt (fun t => f (-t)) (-d) s := by
  apply (h.comp s (hasDerivAt_id' s).neg).congr_deriv
  ring

theorem reverse_sign {f : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt f d (-s)) :
    HasDerivAt (fun t => -f (-t)) d s :=
  (mirror h).neg.congr_deriv (by simp)

theorem reverse_inside {x y s : ℝ} (h : s ∈ Ioo (-y) (-x)) : -s ∈ Ioo x y := by
  constructor <;> linarith [h.1,h.2]

namespace Circuit
variable {α b L l r : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

def fall (u : Units α b) : Leaf (3-4*(angle z l r/π)^2/3) (angle z l r/π) u.β where
  l := -((l+L)*u.m)
  r := -(r*u.m)
  k s := -u.k z (-s)
  v s := u.v z (-s)
  w s := -u.w z (-s)
  z s := -u.G z (-s)
  θ s := u.θ z l (-s)
  band := h.band
  lr := neg_lt_neg (mul_lt_mul_of_pos_right h.rl u.pos)
  dk s := reverse_sign (u.dk z (-s))
  dv s := (mirror (u.dv z (-s))).congr_deriv (by ring)
  dw s := (reverse_sign (u.dw z (-s))).congr_deriv (by ring)
  dz s := (reverse_sign (u.dG z (-s))).congr_deriv (by ring)
  dθ s := mirror (u.dθ z l (-s))
  kl := by simp [Units.k,u.div,z.periodic_k l,h.kl]
  kr := by simp [Units.k,u.div,h.kr]
  left := by simp [Units.θ,u.div,h.finish]
  right := by simp [Units.θ,u.div,div_mul_cancel₀ _ pi_pos.ne']
  kn _ hs := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (h.down _ (u.interior (reverse_inside hs))) u.pos.le)
  θi := by
    intro s hs
    rw [div_mul_cancel₀ _ pi_pos.ne']
    exact h.second_inside (u.interior (reverse_inside hs))

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Units
variable {α b L : ℝ} (u : Units α b) (z : PeriodicSupportProfile α b L)

theorem energy (x y : ℝ) :
    (∫ s in (x*u.m)..(y*u.m),u.k z s^2)=(∫ s in x..y,z.k s^2)/u.m := by
  simp only [k,div_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_div
    (f:=fun s => z.k s^2) u.pos.ne',u.div,u.div,smul_eq_mul]
  have p := u.pos
  field_simp

theorem reverse_energy (x y : ℝ) :
    (∫ s in (-(y*u.m))..(-(x*u.m)),(-u.k z (-s))^2)=(∫ s in x..y,z.k s^2)/u.m := by
  simp only [neg_sq]
  rw [intervalIntegral.integral_comp_neg (f:=fun s => u.k z s^2),
    neg_neg,neg_neg,u.energy]

end Units

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Units.interior
#print axioms ClosedSimilarity.Paired.Units.dk
#print axioms ClosedSimilarity.Paired.Units.dv
#print axioms ClosedSimilarity.Paired.Units.dθ
#print axioms ClosedSimilarity.Paired.Units.dw
#print axioms ClosedSimilarity.Paired.Units.dG
#print axioms ClosedSimilarity.Paired.Units.center
#print axioms ClosedSimilarity.Paired.mirror
#print axioms ClosedSimilarity.Paired.reverse_sign
#print axioms ClosedSimilarity.Paired.reverse_inside
#print axioms ClosedSimilarity.Paired.Units.energy
#print axioms ClosedSimilarity.Paired.Units.reverse_energy
