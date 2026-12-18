import SolitonClassification.Radius.Theorem

/-! # Unit stress coordinates and slow force variables. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

/-- Use stress one as the unit. The force variables contain a factor w.
The angular estimate takes place on this rescaled orbit. -/
structure Track (w α θ : ℝ) where
  k : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  dk : ∀ s, HasDerivAt k (v s) s
  dv : ∀ s, HasDerivAt v (w*F s-k s^3/2) s
  dF : ∀ s, HasDerivAt F (k s*G s-θ*w) s
  dG : ∀ s, HasDerivAt G (α*w-k s*F s) s
  period : ℝ
  pos : 0 < period
  pk : Function.Periodic k period
  pv : Function.Periodic v period
  pF : Function.Periodic F period
  pG : Function.Periodic G period
  wp : 0 < w
  ap : 0 < α
  tp : 0 < θ
  sum : α+θ=1
  cap : ∀ s,(k s^2/2)^2 + v s^2 ≤ 1
  top : ∃ s,(k s^2/2)^2 + v s^2 = 1
  bound : ∀ s,F s^2+G s^2 ≤ Radius.B

namespace Track
variable {w α θ : ℝ} (z : Track w α θ)

def u (s : ℝ) := z.k s^2/2
def S (s : ℝ) := z.u s^2+z.v s^2
def R (s : ℝ) := z.F s^2+z.G s^2
def h (s : ℝ) := √(√(z.S s))
def Y (s : ℝ) := √(z.R s+z.h s^2)
def A (s : ℝ) := z.u s*z.G s-z.v s*z.F s
def E (s : ℝ) := z.u s*z.F s+z.v s*z.G s
def D (s : ℝ) := z.A s-θ*w*z.k s
def C (s : ℝ) := z.E s-α*w*z.k s
def V (s : ℝ) := z.k s*z.v s
def U (s : ℝ) := z.k s^3/6

def As (s : ℝ) := α*z.u s-z.F s^2+θ*z.v s
def Es (s : ℝ) := -θ*z.u s+z.F s*z.G s+α*z.v s
def hs (s : ℝ) := z.v s*z.F s/(2*z.h s^3)
def Ys (s : ℝ) := ((α*z.G s-θ*z.F s)+z.h s*z.hs s)/z.Y s

theorem dA (s) : HasDerivAt z.A (w*z.As s) s := by
  have q : HasDerivAt z.u (z.k s*z.v s) s := by
    apply (((z.dk s).pow 2).div_const 2).congr_deriv
    ring
  apply ((q.mul (z.dG s)).sub ((z.dv s).mul (z.dF s))).congr_deriv
  unfold As u
  ring

theorem dE (s) : HasDerivAt z.E (w*z.Es s) s := by
  have q : HasDerivAt z.u (z.k s*z.v s) s := by
    apply (((z.dk s).pow 2).div_const 2).congr_deriv
    ring
  apply ((q.mul (z.dF s)).add ((z.dv s).mul (z.dG s))).congr_deriv
  unfold Es u
  ring

theorem dD (s) : HasDerivAt z.D (w*(α*z.u s-z.F s^2)) s := by
  apply ((z.dA s).sub ((z.dk s).const_mul (θ*w))).congr_deriv
  unfold As
  ring

theorem dC (s) : HasDerivAt z.C (w*(-θ*z.u s+z.F s*z.G s)) s := by
  apply ((z.dE s).sub ((z.dk s).const_mul (α*w))).congr_deriv
  unfold Es
  ring

theorem dV (s) : HasDerivAt z.V (z.S s-3*z.u s^2+w*z.k s*z.F s) s := by
  apply ((z.dk s).mul (z.dv s)).congr_deriv
  unfold S u
  ring

theorem dU (s) : HasDerivAt z.U (z.u s*z.v s) s := by
  apply (((z.dk s).pow 3).div_const 6).congr_deriv
  unfold u
  ring

theorem dS (s) : HasDerivAt z.S (w*(2*z.v s*z.F s)) s := by
  have q : HasDerivAt z.u (z.k s*z.v s) s := by
    apply (((z.dk s).pow 2).div_const 2).congr_deriv
    ring
  apply ((q.pow 2).add ((z.dv s).pow 2)).congr_deriv
  unfold u
  ring

theorem dR (s) : HasDerivAt z.R (w*(2*(α*z.G s-θ*z.F s))) s := by
  apply (((z.dF s).pow 2).add ((z.dG s).pow 2)).congr_deriv
  ring

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

include z in
theorem ap1 : α ≤ 1 := by linarith [z.tp,z.sum]
include z in
theorem tp1 : θ ≤ 1 := by linarith [z.ap,z.sum]

theorem Rnn (s) : 0 ≤ z.R s := by unfold R;positivity
theorem Snn (s) : 0 ≤ z.S s := by unfold S;positivity
theorem hnn (s) : 0 ≤ z.h s := Real.sqrt_nonneg _
theorem Ynn (s) : 0 ≤ z.Y s := Real.sqrt_nonneg _
theorem h2 (s) : z.h s^2 = √(z.S s) := Real.sq_sqrt (Real.sqrt_nonneg _)
theorem h4 (s) : z.h s^4 = z.S s := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,z.h2,Real.sq_sqrt (z.Snn s)]
theorem h1 (s) : z.h s ≤ 1 := by
  have j : z.S s ≤ 1 := z.cap s
  rw [←z.h4] at j
  nlinarith [z.hnn s,sq_nonneg (z.h s^2-1)]
theorem Y2 (s) : z.Y s^2=z.R s+z.h s^2 :=
  Real.sq_sqrt (add_nonneg (z.Rnn s) (sq_nonneg _))
theorem hY (s) : z.h s ≤ z.Y s := by nlinarith [z.Y2 s,z.Rnn s,z.Ynn s]
theorem YB (s) : z.Y s ≤ Radius.B := by
  have j : z.R s ≤ Radius.B := z.bound s
  nlinarith [z.Y2 s,z.h1 s,z.hnn s,Radius.B_large,sq_nonneg (Radius.B-1)]
theorem Yp (p : 0 < z.h s) : 0 < z.Y s := p.trans_le (z.hY s)
theorem hcont : Continuous z.h := (cont z.dS).sqrt.sqrt
theorem Ycont : Continuous z.Y := ((cont z.dR).add (z.hcont.pow 2)).sqrt

theorem pS : Function.Periodic z.S z.period := fun s => by simp only [S,u,z.pk s,z.pv s]
theorem ph : Function.Periodic z.h z.period := fun s => by simp only [h,z.pS s]
theorem pY : Function.Periodic z.Y z.period := fun s => by
  simp only [Y,R,z.ph s,z.pF s,z.pG s]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem dh (p : 0 < z.h s) : HasDerivAt z.h (w*z.hs s) s := by
  have a : 0 < z.S s := by rw [←z.h4];positivity
  apply (((z.dS s).sqrt a.ne').sqrt (Real.sqrt_pos.mpr a).ne').congr_deriv
  change w*(2*z.v s*z.F s)/(2*√(z.S s))/(2*z.h s) = _
  rw [←z.h2]
  unfold hs
  field_simp

theorem dY (p : 0 < z.h s) : HasDerivAt z.Y (w*z.Ys s) s := by
  have q := z.Yp p
  have a : 0 < z.R s+z.h s^2 := by rw [←z.Y2];positivity
  apply (((z.dR s).add ((z.dh p).pow 2)).sqrt a.ne').congr_deriv
  change (w*(2*(α*z.G s-θ*z.F s))+_)/(2*z.Y s) = _
  unfold Ys
  field_simp
  ring

theorem u_le (s) : |z.u s| ≤ z.h s^2 := by
  have q := z.h4 s
  unfold S at q
  nlinarith [sq_nonneg (z.v s),sq_abs (z.u s),sq_nonneg (z.h s)]
theorem v_le (s) : |z.v s| ≤ z.h s^2 := by
  have q := z.h4 s
  unfold S at q
  nlinarith [sq_nonneg (z.u s),sq_abs (z.v s),sq_nonneg (z.h s)]
theorem k_le (s) : |z.k s| ≤ 2*z.h s := by
  have i := (abs_le.mp (z.u_le s)).2
  unfold u at i
  nlinarith [z.hnn s,sq_abs (z.k s)]
theorem F_le (s) : |z.F s| ≤ z.Y s := by
  have j := z.Y2 s
  unfold R at j
  nlinarith [sq_nonneg (z.G s),sq_nonneg (z.h s),z.Ynn s,sq_abs (z.F s)]
theorem G_le (s) : |z.G s| ≤ z.Y s := by
  have j := z.Y2 s
  unfold R at j
  nlinarith [sq_nonneg (z.F s),sq_nonneg (z.h s),z.Ynn s,sq_abs (z.G s)]

theorem hs_le (p : 0 < z.h s) : |z.hs s| *z.h s ≤ z.Y s := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  have e : z.hs s*z.h s^3=z.v s*z.F s/2 := by unfold hs;field_simp
  have l := congrArg abs e
  rw [abs_mul,abs_of_pos (pow_pos p 3),abs_div,abs_of_pos (two_pos : (0:ℝ)<2)] at l
  linarith [product_bound (z.v_le s) (z.F_le s),abs_nonneg (z.v s*z.F s)]
theorem Ys_le (p : 0 < z.h s) : |z.Ys s| ≤ 2 := by
  apply le_of_mul_le_mul_right _ (z.Yp p)
  have d : |z.Ys s| *z.Y s=|(α*z.G s-θ*z.F s)+z.h s*z.hs s| := by
    rw [←abs_of_pos (z.Yp p),←abs_mul]
    congr 1
    unfold Ys
    rw [div_mul_cancel₀ _ (z.Yp p).ne']
  rw [d]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) (le_refl _)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos z.ap,abs_of_pos z.tp,abs_of_pos p]
  linarith [mul_le_mul_of_nonneg_left (z.G_le s) z.ap.le,
    mul_le_mul_of_nonneg_left (z.F_le s) z.tp.le,congrArg (· * z.Y s) z.sum,z.hs_le p]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem A_le (s) : |z.A s| ≤ 2*z.h s^2*z.Y s := by
  apply (abs_sub _ _).trans
  linarith [product_bound (z.u_le s) (z.G_le s),product_bound (z.v_le s) (z.F_le s)]
theorem E_le (s) : |z.E s| ≤ 2*z.h s^2*z.Y s := by
  apply (abs_add_le _ _).trans
  linarith [product_bound (z.u_le s) (z.F_le s),product_bound (z.v_le s) (z.G_le s)]

include z in
theorem a_le : |α| ≤ 1 := by rw [abs_of_pos z.ap];exact z.ap1
include z in
theorem t_le : |θ| ≤ 1 := by rw [abs_of_pos z.tp];exact z.tp1

theorem As_le (s) : |z.As s| ≤ 3*z.Y s^2 := by
  have i := abs_le.mp (product_bound z.a_le (z.u_le s))
  have j := abs_le.mp (product_bound z.t_le (z.v_le s))
  have k := pow_le_pow_left₀ (abs_nonneg _) (z.F_le s) 2
  rw [sq_abs] at k
  rw [As,abs_le]
  constructor <;> nlinarith [z.Y2 s,z.Rnn s,sq_nonneg (z.F s)]
theorem Es_le (s) : |z.Es s| ≤ 3*z.Y s^2 := by
  have i := abs_le.mp (product_bound z.t_le (z.u_le s))
  have j := abs_le.mp (product_bound z.a_le (z.v_le s))
  have k := abs_le.mp (product_bound (z.F_le s) (z.G_le s))
  rw [Es,abs_le]
  constructor <;> nlinarith [z.Y2 s,z.Rnn s]

theorem V_le (s) : |z.V s| ≤ 2*z.h s^3 := by
  unfold V
  linarith [product_bound (z.k_le s) (z.v_le s)]

theorem U_le (s) : |z.U s| ≤ 2*z.h s^3 := by
  have i := pow_le_pow_left₀ (abs_nonneg _) (z.k_le s) 3
  rw [U,abs_div,←Real.norm_eq_abs,norm_pow,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith [pow_nonneg (z.hnn s) 3]

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.Track.dA
#print axioms ClosedSimilarity.Decay.Track.dE
#print axioms ClosedSimilarity.Decay.Track.dS
#print axioms ClosedSimilarity.Decay.Track.h4
#print axioms ClosedSimilarity.Decay.Track.Y2
#print axioms ClosedSimilarity.Decay.Track.dh
#print axioms ClosedSimilarity.Decay.Track.dY
#print axioms ClosedSimilarity.Decay.Track.hs_le
#print axioms ClosedSimilarity.Decay.Track.Ys_le
#print axioms ClosedSimilarity.Decay.Track.A_le
#print axioms ClosedSimilarity.Decay.Track.Es_le
