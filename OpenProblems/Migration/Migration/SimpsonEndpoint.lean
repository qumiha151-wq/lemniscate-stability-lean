import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Set MeasureTheory intervalIntegral

namespace MigrationGeometry.SimpsonEndpoint

private def kernel (a s x : ℝ) : ℝ := (x-a)^4/24 + s*(x-a)^3/36
private def kernel₁ (a s x : ℝ) : ℝ := (x-a)^3/6 + s*(x-a)^2/12
private def kernel₂ (a s x : ℝ) : ℝ := (x-a)^2/2 + s*(x-a)/6
private def kernel₃ (a s x : ℝ) : ℝ := x-a+s/6
private def kernelIntegral (a s x : ℝ) : ℝ := (x-a)^5/120+s*(x-a)^4/144

private theorem kernelDerivatives (a s x : ℝ) :
    HasDerivAt (kernel a s) (kernel₁ a s x) x ∧
    HasDerivAt (kernel₁ a s) (kernel₂ a s x) x ∧
    HasDerivAt (kernel₂ a s) (kernel₃ a s x) x ∧
    HasDerivAt (kernel₃ a s) 1 x ∧
    HasDerivAt (kernelIntegral a s) (kernel a s x) x := by
  have z : HasDerivAt (fun t : ℝ => t-a) 1 x := (hasDerivAt_id x).sub_const a
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert ((z.pow 4).div_const 24).add (((z.pow 3).const_mul s).div_const 36) using 1 <;>
      first | rfl | (norm_num [kernel,kernel₁]; ring)
  · convert ((z.pow 3).div_const 6).add (((z.pow 2).const_mul s).div_const 12) using 1 <;>
      first | rfl | (norm_num [kernel₁,kernel₂]; ring)
  · convert ((z.pow 2).div_const 2).add ((z.const_mul s).div_const 6) using 1 <;>
      first | rfl | norm_num [kernel₂,kernel₃]
  · exact z.add_const (s/6)
  · convert ((z.pow 5).div_const 120).add (((z.pow 4).const_mul s).div_const 144) using 1 <;>
      first | rfl | (norm_num [kernelIntegral,kernel]; ring)

private def concomitant (a s : ℝ) (f d₁ d₂ d₃ : ℝ → ℝ) (x : ℝ) :=
  kernel a s x*d₃ x-kernel₁ a s x*d₂ x+kernel₂ a s x*d₁ x-kernel₃ a s x*f x

private theorem halfIdentity (a s l r : ℝ) (f d₁ d₂ d₃ d₄ : ℝ → ℝ)
    (h₀ : ∀ x, HasDerivAt f (d₁ x) x) (h₁ : ∀ x, HasDerivAt d₁ (d₂ x) x)
    (h₂ : ∀ x, HasDerivAt d₂ (d₃ x) x) (h₃ : ∀ x, HasDerivAt d₃ (d₄ x) x)
    (h₄ : Continuous d₄) :
    (∫ x in l..r, kernel a s x*d₄ x) - (∫ x in l..r, f x) =
    concomitant a s f d₁ d₂ d₃ r - concomitant a s f d₁ d₂ d₃ l := by
  have ck : Continuous (kernel a s) := by unfold kernel; fun_prop
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h₀ x).continuousAt
  rw [← intervalIntegral.integral_sub (f:=fun x => kernel a s x*d₄ x)
    ((ck.mul h₄).intervalIntegrable l r) (cf.intervalIntegrable l r)]
  apply integral_eq_sub_of_hasDerivAt _ (((ck.mul h₄).sub cf).intervalIntegrable ..)
  intro x _
  obtain ⟨k,k₁,k₂,k₃,_⟩ := kernelDerivatives a s x
  change HasDerivAt (concomitant a s f d₁ d₂ d₃) (kernel a s x*d₄ x - f x) x
  rw [show kernel a s x*d₄ x - f x =
    (kernel₁ a s x*d₃ x+kernel a s x*d₄ x)-(kernel₂ a s x*d₂ x+kernel₁ a s x*d₃ x)+
    (kernel₃ a s x*d₁ x+kernel₂ a s x*d₂ x)-(1*f x+kernel₃ a s x*d₁ x) by ring]
  exact (((k.mul (h₃ x)).sub (k₁.mul (h₂ x))).add (k₂.mul (h₁ x))).sub (k₃.mul (h₀ x))

private theorem halfBound (a s l r M : ℝ) (hlr : l ≤ r) (d₄ : ℝ → ℝ)
    (bound : ∀ x ∈ Icc l r, |d₄ x| ≤ M) (sign : ∀ x ∈ Icc l r, kernel a s x ≤ 0) :
    |∫ x in l..r, kernel a s x*d₄ x| ≤
        -(kernelIntegral a s r - kernelIntegral a s l)*M := by
  have ck : Continuous (kernel a s) := by unfold kernel; fun_prop
  have p : (∫ x in l..r, kernel a s x)=kernelIntegral a s r - kernelIntegral a s l :=
    integral_eq_sub_of_hasDerivAt (fun x _ => (kernelDerivatives a s x).2.2.2.2) (ck.intervalIntegrable ..)
  have major : (∫ x in l..r, -(kernel a s x)*M)=-(kernelIntegral a s r-kernelIntegral a s l)*M := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,p]
  rw [← major, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hlr _ ((ck.neg.mul continuous_const).intervalIntegrable ..)
  apply Filter.Eventually.of_forall
  intro x hx
  have hmem : x ∈ Icc l r := ⟨hx.1.le,hx.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sign x hmem)]
  exact mul_le_mul_of_nonneg_left (bound x hmem) (neg_nonneg.mpr (sign x hmem))

/-- The sharp Simpson error constant for an interval of unit length.
    The integrations and the two Peano kernel signs are part of the proof. -/
theorem simpson_unit_error (f d₁ d₂ d₃ d₄ : ℝ → ℝ) (M : ℝ)
    (h₀ : ∀ x, HasDerivAt f (d₁ x) x) (h₁ : ∀ x, HasDerivAt d₁ (d₂ x) x)
    (h₂ : ∀ x, HasDerivAt d₂ (d₃ x) x) (h₃ : ∀ x, HasDerivAt d₃ (d₄ x) x)
    (h₄ : Continuous d₄) (hb : ∀ x ∈ Icc (0:ℝ) 1, |d₄ x| ≤ M) :
    |(∫ x in (0:ℝ)..1, f x) - (f 0 + 4*f (1/2) + f 1)/6| ≤ M/2880 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h₀ x).continuousAt
  have hL := halfIdentity 0 (-1) 0 (1/2) f d₁ d₂ d₃ d₄ h₀ h₁ h₂ h₃ h₄
  have hR := halfIdentity 1 1 (1/2) 1 f d₁ d₂ d₃ d₄ h₀ h₁ h₂ h₃ h₄
  have leftBound := halfBound 0 (-1) 0 (1/2) M (by norm_num) d₄
    (fun x hx => hb x ⟨hx.1, le_trans hx.2 (by norm_num)⟩) (by
      intro x hx
      have e : kernel 0 (-1) x=x^3*(3*x-2)/72 := by unfold kernel; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1 _) (by linarith [hx.2])) (by norm_num))
  have rightBound := halfBound 1 1 (1/2) 1 M (by norm_num) d₄
    (fun x hx => hb x ⟨le_trans (by norm_num) hx.1,hx.2⟩) (by
      intro x hx
      have e : kernel 1 1 x=(1-x)^3*(1-3*x)/72 := by unfold kernel; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr hx.2) _) (by linarith [hx.1])) (by norm_num))
  norm_num [concomitant,kernel,kernel₁,kernel₂,kernel₃] at hL hR
  norm_num [kernelIntegral] at leftBound rightBound
  have join := integral_add_adjacent_intervals (cf.intervalIntegrable (μ:=volume) 0 (1/2)) (cf.intervalIntegrable (μ:=volume) (1/2) 1)
  have eqn : (∫ x in (0:ℝ)..1, f x) - (f 0 + 4*f (1/2) + f 1)/6 =
      (∫ x in (0:ℝ)..1/2, kernel 0 (-1) x*d₄ x) + (∫ x in (1/2:ℝ)..1, kernel 1 1 x*d₄ x) := by
    norm_num [kernel]
    linarith only [hL,hR,join]
  rw [eqn]
  exact (abs_add_le ..).trans (by linarith)

private theorem scaledDerivative {g dg : ℝ → ℝ} (a h : ℝ) (j : ℕ)
    (hg : ∀ x, HasDerivAt g (dg x) x) (x : ℝ) :
    HasDerivAt (fun y => h^j*g (a+h*y)) (h^(j+1)*dg (a+h*x)) x := by
  have linear : HasDerivAt (fun y : ℝ => a+h*y) h x := by
    simpa using (((hasDerivAt_id x).const_mul h).const_add a)
  rw [show h^(j+1)*dg (a+h*x)=h^j*(dg (a+h*x)*h) by ring]
  exact ((hg _).comp x linear).const_mul (h^j)

/-- Simpson's rule on a physical cell of width `h`, with its exact fifth power. -/
theorem simpson_cell_error (f d₁ d₂ d₃ d₄ : ℝ → ℝ) (a h M : ℝ) (hh : 0 ≤ h)
    (h₀ : ∀ x, HasDerivAt f (d₁ x) x) (h₁ : ∀ x, HasDerivAt d₁ (d₂ x) x)
    (h₂ : ∀ x, HasDerivAt d₂ (d₃ x) x) (h₃ : ∀ x, HasDerivAt d₃ (d₄ x) x)
    (h₄ : Continuous d₄) (hb : ∀ x ∈ Icc a (a+h), |d₄ x| ≤ M) :
    |(∫ x in a..a+h, f x) - h*(f a + 4*f (a+h/2) + f (a+h))/6| ≤ h^5*M/2880 := by
  have scaled := simpson_unit_error (fun x => f (a+h*x))
    (fun x => h^1*d₁ (a+h*x)) (fun x => h^2*d₂ (a+h*x))
    (fun x => h^3*d₃ (a+h*x)) (fun x => h^4*d₄ (a+h*x)) (h^4*M)
    (by intro x; simpa using scaledDerivative a h 0 h₀ x)
    (scaledDerivative a h 1 h₁) (scaledDerivative a h 2 h₂) (scaledDerivative a h 3 h₃)
    (by fun_prop) (by
      intro x hx
      rw [abs_mul,abs_of_nonneg (pow_nonneg hh _)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh 4)
      apply hb
      exact ⟨le_add_of_nonneg_right (mul_nonneg hh hx.1),
        add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hx.2 hh) a⟩)
  have changeVar : h*(∫ x in (0:ℝ)..1, f (a+h*x)) = ∫ x in a..a+h, f x := by
    simpa using (smul_integral_comp_add_mul (a:=0) (b:=1) f h a)
  have mid : h*(1/2)=h/2 := by ring
  simp only [mul_zero,add_zero,mul_one,mid] at scaled
  rw [← changeVar, show h*(∫ x in (0:ℝ)..1, f (a+h*x))-h*(f a+4*f (a+h/2)+f (a+h))/6 =
      h*((∫ x in (0:ℝ)..1, f (a+h*x))-(f a+4*f (a+h/2)+f (a+h))/6) by ring,
      abs_mul,abs_of_nonneg hh]
  exact (mul_le_mul_of_nonneg_left scaled hh).trans_eq (by ring)

/-- Every prefix of the computed uniform grid inherits the composite Simpson bound. -/
theorem simpson_prefix_error (f d₁ d₂ d₃ d₄ : ℝ → ℝ) (a h M : ℝ) (hh : 0 ≤ h)
    (h₀ : ∀ x, HasDerivAt f (d₁ x) x) (h₁ : ∀ x, HasDerivAt d₁ (d₂ x) x)
    (h₂ : ∀ x, HasDerivAt d₂ (d₃ x) x) (h₃ : ∀ x, HasDerivAt d₃ (d₄ x) x)
    (h₄ : Continuous d₄) (hb : ∀ x, |d₄ x| ≤ M) (n : ℕ) :
    |(∫ x in a..a+n*h, f x) - ∑ j ∈ Finset.range n,
      h*(f (a+j*h)+4*f (a+j*h+h/2)+f (a+j*h+h))/6| ≤ n*(h^5*M/2880) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h₀ x).continuousAt
  induction n with
  | zero => simp
  | succ n ih =>
    have cell := simpson_cell_error f d₁ d₂ d₃ d₄ (a+n*h) h M hh h₀ h₁ h₂ h₃ h₄ (fun x _ => hb x)
    have join := integral_add_adjacent_intervals (cf.intervalIntegrable (μ:=volume) a (a+n*h))
      (cf.intervalIntegrable (μ:=volume) (a+n*h) (a+n*h+h))
    rw [Finset.sum_range_succ,Nat.cast_succ,show a+(n+1)*h=a+n*h+h by ring,← join,add_sub_add_comm]
    exact (abs_add_le ..).trans (by linarith [ih,cell])

private def sine₁ (θ v : ℝ → ℝ) (x : ℝ) := Real.cos (θ x)*v x
private def sine₂ (θ v w : ℝ → ℝ) (x : ℝ) :=
    -(Real.sin (θ x)*v x^2) + Real.cos (θ x)*w x
private def sine₃ (θ v w j : ℝ → ℝ) (x : ℝ) :=
    -(Real.cos (θ x)*v x^3) - 3*(Real.sin (θ x)*v x*w x) + Real.cos (θ x)*j x
private def sine₄ (θ v w j q : ℝ → ℝ) (x : ℝ) :=
    Real.sin (θ x)*v x^4 - 6*(Real.cos (θ x)*v x^2*w x) - 3*(Real.sin (θ x)*w x^2) -
    4*(Real.sin (θ x)*v x*j x) + Real.cos (θ x)*q x

private theorem sineDerivatives {θ v w j q : ℝ → ℝ}
    (hθ : ∀ x, HasDerivAt θ (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (hw : ∀ x, HasDerivAt w (j x) x) (hj : ∀ x, HasDerivAt j (q x) x) (x : ℝ) :
    HasDerivAt (fun t => Real.sin (θ t)) (sine₁ θ v x) x ∧
    HasDerivAt (sine₁ θ v) (sine₂ θ v w x) x ∧
    HasDerivAt (sine₂ θ v w) (sine₃ θ v w j x) x ∧
    HasDerivAt (sine₃ θ v w j) (sine₄ θ v w j q x) x := by
  have s := (hθ x).sin
  have c := (hθ x).cos
  refine ⟨s,?_,?_,?_⟩
  · convert c.mul (hv x) using 1 <;> first | rfl | (simp [sine₂]; ring)
  · convert (s.mul ((hv x).pow 2)).neg.add (c.mul (hw x)) using 1 <;>
      first | rfl | (simp [sine₃]; ring)
  · convert (((c.mul ((hv x).pow 3)).neg.sub (((s.mul (hv x)).mul (hw x)).const_mul 3)).add
      (c.mul (hj x))) using 1 <;> first | rfl | (simp [sine₄]; ring)

private theorem sineFourthBound (u v w j q V W J Q : ℝ)
    (hv : |v| ≤ V) (hw : |w| ≤ W) (hj : |j| ≤ J) (hq : |q| ≤ Q) :
    |Real.sin u*v^4 - 6*(Real.cos u*v^2*w) - 3*(Real.sin u*w^2) -
       4*(Real.sin u*v*j) + Real.cos u*q| ≤ Q+4*V*J+3*W^2+6*V^2*W+V^4 := by
  have sv := Real.abs_sin_le_one u
  have cv := Real.abs_cos_le_one u
  have hv0 := (abs_nonneg v).trans hv
  have hw0 := (abs_nonneg w).trans hw
  have hj0 := (abs_nonneg j).trans hj
  have hq0 := (abs_nonneg q).trans hq
  calc
    _ ≤ |Real.sin u*v^4|+|6*(Real.cos u*v^2*w)|+|3*(Real.sin u*w^2)|+
            |4*(Real.sin u*v*j)|+|Real.cos u*q| := by
      refine (abs_add_le ..).trans (add_le_add_left ?_ _)
      refine (abs_sub ..).trans (add_le_add_left ?_ _)
      refine (abs_sub ..).trans (add_le_add_left ?_ _)
      exact abs_sub ..
    _ ≤ 1*V^4+6*(1*V^2*W)+3*(1*W^2)+4*(1*V*J)+1*Q := by
      simp only [abs_mul,abs_pow]
      gcongr <;> norm_num
    _ = _ := by ring

/-- Apply the composite bound directly to the vertical component of
the unit tangent, with the four derivative bounds carried by the Fourier data. -/
theorem simpson_sine_angle_prefix (θ v w j q : ℝ → ℝ) (a h V W J Q : ℝ) (hh : 0 ≤ h)
    (hθ : ∀ x, HasDerivAt θ (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (hw : ∀ x, HasDerivAt w (j x) x) (hj : ∀ x, HasDerivAt j (q x) x) (hq : Continuous q)
    (bv : ∀ x, |v x| ≤ V) (bw : ∀ x, |w x| ≤ W) (bj : ∀ x, |j x| ≤ J)
    (bq : ∀ x, |q x| ≤ Q) (n : ℕ) :
    |(∫ x in a..a+n*h, Real.sin (θ x)) - ∑ m ∈ Finset.range n,
      h*(Real.sin (θ (a+m*h))+4*Real.sin (θ (a+m*h+h/2))+Real.sin (θ (a+m*h+h)))/6|
        ≤ n*(h^5*(Q+4*V*J+3*W^2+6*V^2*W+V^4)/2880) := by
  have jet := sineDerivatives hθ hv hw hj
  apply simpson_prefix_error _ (sine₁ θ v) (sine₂ θ v w) (sine₃ θ v w j) (sine₄ θ v w j q)
    a h _ hh (fun x => (jet x).1) (fun x => (jet x).2.1) (fun x => (jet x).2.2.1)
    (fun x => (jet x).2.2.2) _ _ n
  · have cθ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
    have cv := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
    have cw := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
    have cj := continuous_iff_continuousAt.mpr fun x => (hj x).continuousAt
    unfold sine₄
    fun_prop
  · intro x
    exact sineFourthBound _ _ _ _ _ _ _ _ _ (bv x) (bw x) (bj x) (bq x)

private theorem upperChord (f d e : ℝ → ℝ) (M a b t : ℝ) (ht : t ∈ Icc 0 1)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hb : ∀ x, -M ≤ e x) :
    f ((1-t)*a+t*b) - ((1-t)*f a+t*f b) ≤ M*(b-a)^2*t*(1-t)/2 := by
  have p₀ x : HasDerivAt (fun y => f y + M*y^2/2) (d x+M*x) x := by
    convert (hf x).add ((((hasDerivAt_id x).pow 2).const_mul M).div_const 2) using 1 <;>
      first | rfl | (simp; ring)
  have p₁ x : HasDerivAt (fun y => d y+M*y) (e x+M) x := by
    convert (hd x).add ((hasDerivAt_id x).const_mul M) using 1 <;> first | rfl | simp
  have convex := convexOn_of_hasDerivWithinAt2_nonneg (D:=univ) convex_univ
    ((continuous_iff_continuousAt.mpr fun x => (p₀ x).continuousAt).continuousOn)
    (fun x _ => (p₀ x).hasDerivWithinAt) (fun x _ => (p₁ x).hasDerivWithinAt)
    (fun x _ => by linarith [hb x])
  have H := convex.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at H
  nlinarith only [H]

/-- Continuous height lies within the interpolation chord error on each mesh cell. -/
theorem chord_height_error (f d e : ℝ → ℝ) (M a b t : ℝ) (ht : t ∈ Icc 0 1)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hb : ∀ x, |e x| ≤ M) :
    |f ((1-t)*a+t*b) - ((1-t)*f a+t*f b)| ≤ M*(b-a)^2*t*(1-t)/2 := by
  have A := upperChord f d e M a b t ht hf hd (fun x => (abs_le.mp (hb x)).1)
  have B := upperChord (fun x => -f x) (fun x => -d x) (fun x => -e x) M a b t ht
    (fun x => (hf x).neg) (fun x => (hd x).neg) (fun x => neg_le_neg (abs_le.mp (hb x)).2)
  exact abs_le.mpr ⟨by linarith, A⟩

theorem chord_height_uniform (f d e : ℝ → ℝ) (M a b t : ℝ) (ht : t ∈ Icc 0 1)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hb : ∀ x, |e x| ≤ M) :
    |f ((1-t)*a+t*b) - ((1-t)*f a+t*f b)| ≤ M*(b-a)^2/8 := by
  refine (chord_height_error f d e M a b t ht hf hd hb).trans ?_
  have hM := (abs_nonneg (e 0)).trans (hb 0)
  nlinarith only [mul_nonneg (mul_nonneg hM (sq_nonneg (b-a))) (sq_nonneg (t-1/2))]

private theorem chordIntegral (A B : ℝ) : (∫ t in (0:ℝ)..1, (1-t)*A+t*B)=(A+B)/2 := by
  have d (x : ℝ) : HasDerivAt (fun y => A*y+(B-A)*y^2/2) ((1-x)*A+x*B) x := by
    convert ((hasDerivAt_id x).const_mul A).add ((((hasDerivAt_id x).pow 2).const_mul (B-A)).div_const 2) using 1 <;>
      first | rfl | (simp; ring)
  have c : Continuous (fun x : ℝ => (1-x)*A+x*B) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable 0 1)]
  ring

private theorem errorKernelIntegral (C : ℝ) : (∫ t in (0:ℝ)..1, C*t*(1-t)/2)=C/12 := by
  have d (x : ℝ) : HasDerivAt (fun y => C*(y^2/4-y^3/6)) (C*x*(1-x)/2) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 4).sub (((hasDerivAt_id x).pow 3).div_const 6)).const_mul C using 1 <;>
      first | rfl | (simp; ring)
  have c : Continuous (fun x : ℝ => C*x*(1-x)/2) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable 0 1)]
  ring

/-- Averaging the pointwise chord error gives the spatial-mean constant `1/12`. -/
theorem chord_mean_error (f d e : ℝ → ℝ) (M a b : ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hb : ∀ x, |e x| ≤ M) :
    |(∫ t in (0:ℝ)..1, f ((1-t)*a+t*b)) - (f a+f b)/2| ≤ M*(b-a)^2/12 := by
  have cf := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cF : Continuous (fun t : ℝ => f ((1-t)*a+t*b)) := by fun_prop
  have cL : Continuous (fun t : ℝ => (1-t)*f a+t*f b) := by fun_prop
  rw [← chordIntegral (f a) (f b), ← intervalIntegral.integral_sub
    (cF.intervalIntegrable (μ:=volume) 0 1) (cL.intervalIntegrable (μ:=volume) 0 1),
    ← errorKernelIntegral (M*(b-a)^2),← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
  · apply Filter.Eventually.of_forall
    intro x hx
    simpa only [Real.norm_eq_abs] using chord_height_error f d e M a b x ⟨hx.1.le,hx.2⟩ hf hd hb
  · have : Continuous (fun t : ℝ => M*(b-a)^2*t*(1-t)/2) := by fun_prop
    exact this.intervalIntegrable 0 1

/-- Closing the quadrature primitive by a linear subtraction costs at most
twice the common bound on its prefix and full-period errors. -/
theorem close_primitive_node {P A : ℕ → ℝ} {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    {E : ℝ} (error : ∀ j ≤ N, |P j-A j| ≤ E) :
    |(P i-(i:ℝ)/N*P N)-(A i-(i:ℝ)/N*A N)| ≤ 2*E := by
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have rat : |(i:ℝ)/N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) npos.le)]
    exact (div_le_one npos).mpr (by exact_mod_cast hi)
  have eN := error N le_rfl
  have ei := error i hi
  rw [show (P i-(i:ℝ)/N*P N)-(A i-(i:ℝ)/N*A N)=(P i-A i)-((i:ℝ)/N)*(P N-A N) by ring]
  calc
    _ ≤ |P i-A i| + |(i:ℝ)/N| * |P N-A N| := by simpa [abs_mul] using abs_sub (P i-A i) (((i:ℝ)/N)*(P N-A N))
    _ ≤ E + 1*E := add_le_add ei (mul_le_mul rat eN (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private def nodeMean (A : ℕ → ℝ) (N : ℕ) : ℝ := (∑ j ∈ Finset.range N,A j)/N

private theorem nodeMean_error {F A : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {B : ℝ}
    (h : ∀ j < N, |F j-A j| ≤ B) : |nodeMean F N-nodeMean A N| ≤ B := by
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  unfold nodeMean
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos npos]
  apply (div_le_iff₀ npos).mpr
  calc
    _ ≤ ∑ j ∈ Finset.range N,|F j-A j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Finset.range N,B := Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
    _ = _ := by simp [mul_comm]

/-- Mean subtraction adds the second pair of prefix errors and the error
for the spatial mean of the true closed primitive. -/
theorem centered_primitive_node {P A : ℕ → ℝ} {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    {E δ mean : ℝ} (error : ∀ j ≤ N, |P j-A j| ≤ E)
    (meanError : |mean-(∑ j ∈ Finset.range N,(P j-(j:ℝ)/N*P N))/(N:ℝ)| ≤ δ) :
    |((P i-(i:ℝ)/N*P N)-mean)-((A i-(i:ℝ)/N*A N)-(∑ j ∈ Finset.range N,(A j-(j:ℝ)/N*A N))/(N:ℝ))|
      ≤ 4*E+δ := by
  let F (j : ℕ) : ℝ := P j-(j:ℝ)/N*P N
  let G (j : ℕ) : ℝ := A j-(j:ℝ)/N*A N
  change |mean-nodeMean F N| ≤ δ at meanError
  change |(F i-mean)-(G i-nodeMean G N)| ≤ _
  have fm : |nodeMean F N-nodeMean G N| ≤ 2*E := nodeMean_error hN
    (fun j hj => close_primitive_node hN hj.le error)
  have cm : |mean-nodeMean G N| ≤ δ+2*E := (abs_sub_le ..).trans (add_le_add meanError fm)
  have point : |F i-G i| ≤ 2*E := close_primitive_node hN hi error
  rw [show (F i-mean)-(G i-nodeMean G N)=(F i-G i)-(mean-nodeMean G N) by ring]
  exact (abs_sub ..).trans (by linarith [point,cm])

end MigrationGeometry.SimpsonEndpoint

#print axioms MigrationGeometry.SimpsonEndpoint.simpson_unit_error
#print axioms MigrationGeometry.SimpsonEndpoint.simpson_cell_error
#print axioms MigrationGeometry.SimpsonEndpoint.simpson_prefix_error
#print axioms MigrationGeometry.SimpsonEndpoint.simpson_sine_angle_prefix
#print axioms MigrationGeometry.SimpsonEndpoint.chord_height_uniform
#print axioms MigrationGeometry.SimpsonEndpoint.chord_mean_error
#print axioms MigrationGeometry.SimpsonEndpoint.centered_primitive_node
