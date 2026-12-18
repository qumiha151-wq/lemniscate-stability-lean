import SolitonClassification.Endpoint.Arc

/-! # The skew pairing and the completed square -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- Completion of the square in the *scaled* difference of curvatures.
The mixed residual is what must be small. -/
theorem skew_square (f k K Q ρ e₁ e₂ : ℝ) (kn : k=f*K) :
    2*(1+f)*(Q*(Q+k*e₁+(k-K)*ρ)-(k^2-K^2)/2*(1-f*(1+e₂))) =
      2*(1+f)*(Q^2+k*(e₁-ρ*e₂/2)*Q-k^2*(1+f)*e₂^2/8) -
        ρ^2*Q^2 + ((1+f)*(k-K+k*e₂/2)+ρ*Q)^2 := by
  rw [kn]
  ring

theorem skew_min {f k K Q ρ e₁ e₂ : ℝ} (kn : k=f*K)
    (fp : 0 ≤ f) (hs : |ρ| ≤ 1) :
    Q^2/2+k*(e₁-ρ*e₂/2)*Q-k^2*(1+f)*e₂^2/8 ≤
      Q*(Q+k*e₁+(k-K)*ρ)-(k^2-K^2)/2*(1-f*(1+e₂)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+f) by positivity)
  rw [skew_square _ _ _ _ _ _ _ kn]
  have r : ρ^2 ≤ 1+f := by
    rw [←sq_abs]
    nlinarith [abs_nonneg ρ]
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg Q),
    sq_nonneg ((1+f)*(k-K+k*e₂/2)+ρ*Q)]

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

def budget (M : ℝ) := 1/10000+M/100000

theorem penalty {M a f e z : ℝ} (k Q : ℝ) (m : 0 ≤ M) (fu : f ≤ 1+M/2)
    (p : |e| ≤ 0.008* |a|) (q : |z| ≤ 0.011* |a|) :
    Q^2/4-budget M*a^2*k^2 ≤ Q^2/2+k*e*Q-k^2*(1+f)*z^2/8 := by
  have i : e^2 ≤ 0.008^2*a^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) p 2
  have j : z^2 ≤ 0.011^2*a^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) q 2
  have b : e^2+(1+f)*z^2/8 ≤ budget M*a^2 := by
    unfold budget
    have y := mul_le_mul (show 1+f ≤ 2+M/2 by linarith) j (sq_nonneg _) (by positivity)
    linarith [mul_nonneg m (sq_nonneg a),sq_nonneg a]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg k),sq_nonneg (Q/2+k*e)]

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem fpos (hs : s ∈ Ioo l r) : 0 ≤ C.f s :=
  div_nonneg (C.kn s hs) (C.Kp hs).le
theorem rescale (hs : s ∈ Ioo l r) : C.k s=C.f s*K a (C.t s) :=
  (div_mul_cancel₀ _ (C.Kp hs).ne').symm
theorem displacement (hs : s ∈ Ioo l r) : C.u s=(C.k s^2-K a (C.t s)^2)/2 := by
  rw [u,C.band.Eeq (C.rect hs)]
  ring
theorem residual (hs : s ∈ Ioo l r) : C.ν s=C.Q s+C.k s*r₁ a (C.t s)+
    (C.k s-K a (C.t s))*rho a (C.t s) := by
  rw [ν,C.band.Feq (C.rect hs),Q,r₁]
  ring
theorem determinant_bound {M : ℝ} (hs : s ∈ Ioo l r) (m : 0 ≤ M) (fu : C.f s ≤ 1+M/2) :
    C.Q s^2/4-budget M*a^2*C.k s^2 ≤ C.Q s*C.ν s-C.u s*C.error s := by
  rw [C.displacement hs,C.residual hs,error]
  have b := C.rect hs
  exact (penalty _ _ m fu b.r_bound b.r₂_bound).trans
    (skew_min (C.rescale hs) (C.fpos hs) b.rho_bound)

end Arc

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Arc
variable {a ω₀ l r s : ℝ} (C : Arc a ω₀ l r)

theorem cQ : Continuous C.Q := by
  have ck := C.ck
  have cw := C.cw
  have ct := C.ct
  unfold Q source b₁
  fun_prop

theorem cu : Continuous C.u := by
  have ck := C.ck
  have ct := C.ct
  unfold u E
  fun_prop

theorem cξ : Continuous C.ξ := by
  have cv := C.cv
  have ct := C.ct
  have cx := C.cx
  unfold ξ V J₁
  fun_prop

theorem cν : Continuous C.ν := by
  have cw := C.cw
  have ct := C.ct
  unfold ν F P L
  fun_prop

theorem cη : Continuous C.η := by
  have cz := C.cz
  have ct := C.ct
  have cx := C.cx
  unfold η G J₂
  fun_prop

theorem cdet : Continuous C.det := (C.cν.mul C.cξ).sub (C.cu.mul C.cη)

theorem tl : C.t l = 0 := by simp [t,hgt,C.xl]
theorem tr : C.t r = 0 := by simp [t,hgt,C.xr]
theorem ul : C.u l = 0 := by simp [u,C.kl,C.tl,E]
theorem ur : C.u r = 0 := by simp [u,C.kr,C.tr,E]
theorem νl : C.ν l = 0 := by simp [ν,C.wl,C.tl,F]
theorem νr : C.ν r = 0 := by simp [ν,C.wr,C.tr,F]
theorem detl : C.det l = 0 := by simp [det,C.ul,C.νl]
theorem detr : C.det r = 0 := by simp [det,C.ur,C.νr]

end Arc

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.skew_min
#print axioms ClosedSimilarity.Endpoint.penalty
#print axioms ClosedSimilarity.Endpoint.Arc.determinant_bound
#print axioms ClosedSimilarity.Endpoint.Arc.cdet
#print axioms ClosedSimilarity.Endpoint.Arc.detl
#print axioms ClosedSimilarity.Endpoint.Arc.detr
