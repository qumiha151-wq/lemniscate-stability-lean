import LengthGrowth.ActualFlow.RadiusPacking

/-! The higher-order terms in the Bernoulli stability estimate.
The Fourier convolution and the two uniform bounds are explicit inputs.
The algebraic completion and the periodic integration by parts are proved here. -/

noncomputable section
open MeasureTheory
set_option maxHeartbeats 650000

namespace LengthGrowth.BernoulliQuartic

def mean (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..2*Real.pi, f x) / (2*Real.pi)

def H (R h : ℝ) : ℝ := (h^2 - R^2)/2

def term4 (R h hdd K P : ℝ) : ℝ :=
  hdd*(h^3 - R^2*h/2) + 2*K*P*h^3 + 3*K^2*h^2*H R h

def term5 (R h K P : ℝ) : ℝ := 1/2*h^4*P + 2*K*h^3*H R h

def term6 (R h : ℝ) : ℝ := h^4*H R h/2

def Q4 (R : ℝ) (h hdd K P : ℝ → ℝ) : ℝ :=
  mean (fun x => term4 R (h x) (hdd x) (K x) (P x))

def Q5 (R : ℝ) (h K P : ℝ → ℝ) : ℝ :=
  mean (fun x => term5 R (h x) (K x) (P x))

def Q6 (R : ℝ) (h : ℝ → ℝ) : ℝ :=
  mean (fun x => term6 R (h x))

theorem completion (R h hdd K P : ℝ) :
    term4 R h hdd K P + term5 R h K P + term6 R h =
      hdd*(h^3 - R^2*h/2) + h^2*(
        7/2*(K*h - (2*(K*h-P)+R^2 - 3*h^2/2)/7)^2 +
        5/56*(h^2 - (2*(K*h-P)+R^2)/5)^2 -
        3/40*(2*(K*h-P)+R^2)^2 - 3/2*R^2*K^2) := by
  unfold term4 term5 term6 H
  ring

private theorem loss_bound {R K B : ℝ} (hr : 0 ≤ R) (hr3 : R ≤ 0.325)
    (kb : |K| ≤ 2.51) (pb : |B| ≤ 3.80*R) :
    3/40*(2*B+R^2)^2 + 3/2*R^2*K^2 ≤ 14.17*R^2 := by
  have e : |2*B+R^2| ≤ 7.925*R := by
    rw [abs_le] at pb ⊢
    constructor
    · linarith only [pb.1, hr, sq_nonneg R]
    · nlinarith only [pb.2, mul_le_mul_of_nonneg_left hr3 hr]
  have a := pow_le_pow_left₀ (abs_nonneg _) e 2
  have b := pow_le_pow_left₀ (abs_nonneg _) kb 2
  rw [sq_abs] at a b
  linarith only [a, mul_le_mul_of_nonneg_left b (sq_nonneg R), sq_nonneg R]

def fluxDeriv (R h hd hdd : ℝ) : ℝ :=
  hdd*(h^3 - R^2*h/2) + hd*(3*h^2*hd - R^2*hd/2)

theorem pointwise {R h hd hdd K P : ℝ}
    (hr : 0 ≤ R) (hr3 : R ≤ 0.325)
    (kb : |K| ≤ 2.51) (pb : |K*h-P| ≤ 3.80*R) :
    fluxDeriv R h hd hdd ≤
      term4 R h hdd K P + term5 R h K P + term6 R h +
        3/4*(2*h*hd)^2 + (14.17*R^2)*h^2 := by
  rw [completion]
  let A := K*h - (2*(K*h-P)+R^2 - 3*h^2/2)/7
  let C := h^2 - (2*(K*h-P)+R^2)/5
  have cap := mul_le_mul_of_nonneg_left (loss_bound hr hr3 kb pb) (sq_nonneg h)
  have pos : 0 ≤ h^2*(7/2*A^2+5/56*C^2) := by positivity
  dsimp [A, C] at pos
  unfold fluxDeriv
  linarith only [cap, pos, sq_nonneg (R*hd)]

theorem mean_add {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    mean (f + g) = mean f + mean g := by
  simp only [mean, Pi.add_apply]
  rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    add_div]

theorem mean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    mean (fun x => c*f x) = c*mean f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem mean_mono {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (fg : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on hp (cf.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _) (fun x _ => fg x)) hp

theorem mean_flux_zero {h hd hdd : ℝ → ℝ} (R : ℝ)
    (dh : ∀ x, HasDerivAt h (hd x) x) (ddh : ∀ x, HasDerivAt hd (hdd x) x)
    (cc : Continuous hdd) (ph : h (2*Real.pi) = h 0) (pd : hd (2*Real.pi) = hd 0) :
    mean (fun x => fluxDeriv R (h x) (hd x) (hdd x)) = 0 := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr (fun x => (dh x).continuousAt)
  have cd : Continuous hd := continuous_iff_continuousAt.mpr (fun x => (ddh x).continuousAt)
  have cf : Continuous (fun x => fluxDeriv R (h x) (hd x) (hdd x)) := by
    unfold fluxDeriv
    fun_prop
  have df (x : ℝ) : HasDerivAt (fun y => hd y*(h y^3 - R^2*h y/2))
      (fluxDeriv R (h x) (hd x) (hdd x)) x := by
    convert (ddh x).mul (((dh x).pow 3).sub (((dh x).const_mul (R^2)).div_const 2)) using 1 <;>
      rfl
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x)
    (cf.intervalIntegrable 0 (2*Real.pi)), ph, pd, sub_self, zero_div]

theorem quartic_bound {R W : ℝ} {h hd hdd K P : ℝ → ℝ}
    (hr : 0 ≤ R) (hr3 : R ≤ 0.325) (hw : 15*R^2 ≤ W)
    (dh : ∀ x, HasDerivAt h (hd x) x) (ddh : ∀ x, HasDerivAt hd (hdd x) x)
    (cc : Continuous hdd) (ck : Continuous K) (cp : Continuous P)
    (ph : h (2*Real.pi) = h 0) (pd : hd (2*Real.pi) = hd 0)
    (mass : mean (fun x => h x ^ 2) = R^2)
    (kb : ∀ x, |K x| ≤ 2.51) (pb : ∀ x, |K x * h x - P x| ≤ 3.80*R)
    (conv : 3/4 * mean (fun x => (2*h x*hd x)^2) ≤ 1.522 * W * R^2) :
    -(0.262:ℝ) * W ≤ Q4 R h hdd K P + Q5 R h K P + Q6 R h := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr (fun x => (dh x).continuousAt)
  have cd : Continuous hd := continuous_iff_continuousAt.mpr (fun x => (ddh x).continuousAt)
  let f := fun x => term4 R (h x) (hdd x) (K x) (P x)
  let g := fun x => term5 R (h x) (K x) (P x)
  let j := fun x => term6 R (h x)
  let u := fun x => 3/4*(2*h x*hd x)^2
  let v := fun x => (14.17*R^2)*h x^2
  have cf : Continuous f := by unfold f term4 H; fun_prop
  have cg : Continuous g := by unfold g term5 H; fun_prop
  have cj : Continuous j := by unfold j term6 H; fun_prop
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have cz : Continuous (fun x => fluxDeriv R (h x) (hd x) (hdd x)) := by
    unfold fluxDeriv
    fun_prop
  have m := mean_mono cz ((((cf.add cg).add cj).add cu).add cv)
    (fun x => pointwise hr hr3 (kb x) (pb x))
  rw [mean_flux_zero R dh ddh cc ph pd, mean_add (((cf.add cg).add cj).add cu) cv,
    mean_add ((cf.add cg).add cj) cu, mean_add (cf.add cg) cj, mean_add cf cg] at m
  dsimp only [u, v] at m
  rw [mean_const_mul (3/4) (fun x => (2*h x*hd x)^2),
    mean_const_mul (14.17*R^2) (fun x => h x^2), mass] at m
  have r2 : R^2 ≤ (0.325:ℝ)^2 := pow_le_pow_left₀ hr hr3 _
  have w0 : 0 ≤ W := (by positivity : 0 ≤ 15*R^2).trans hw
  change -(0.262:ℝ)*W ≤ mean f + mean g + mean j
  linarith only [m, conv, mul_le_mul_of_nonneg_right hw (sq_nonneg R),
    mul_le_mul_of_nonneg_left r2 w0, w0]

end LengthGrowth.BernoulliQuartic

#print axioms LengthGrowth.BernoulliQuartic.quartic_bound
