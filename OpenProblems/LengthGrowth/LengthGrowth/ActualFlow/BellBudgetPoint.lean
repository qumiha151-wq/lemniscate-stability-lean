import LengthGrowth.ActualFlow.BellLinear
import LengthGrowth.ActualFlow.BellRateBall

/-! The two exponentially small terms of the source, with one uniform
pointwise size and the same size times the relative change of load. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter
set_option maxHeartbeats 850000

theorem bell_linear_cont (a : Profile) {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) :
    Continuous (linearized a.k v) := by
  have ck := a.smooth.1.continuous
  have cp : Continuous (deriv a.k) := by rw [a.k_first]; exact a.smooth.2.1.continuous
  have cq : Continuous (deriv (deriv a.k)) := by
    rw [a.k_second]
    exact a.smooth.2.2.1.continuous.sub ((ck.pow 3).div_const 2)
  have d₁ : ContDiff ℝ 3 (deriv v) := hv.deriv'
  have d₂ : ContDiff ℝ 2 (deriv (deriv v)) := d₁.deriv'
  have d₃ : ContDiff ℝ 1 (deriv (deriv (deriv v))) := d₂.deriv'
  have c₄ := (contDiff_one_iff_deriv.mp d₃).2
  have hi : Continuous (fun s => ∫ r in (0:ℝ)..s, (deriv (deriv a.k) r + a.k r ^ 3) * v r) :=
    intervalIntegral.continuous_primitive (((cq.add (ck.pow 3)).mul hv.continuous).intervalIntegrable) 0
  have hc : Continuous (fun r => (deriv a.k r)^2 + (1 - (a.k r)^4) / 2) :=
    (cp.pow 2).add ((continuous_const.sub (ck.pow 4)).div_const 2)
  have hG : Continuous (G a.k) :=
    (ck.neg.mul cp).add (intervalIntegral.continuous_primitive hc.intervalIntegrable 0)
  have hV : Continuous (Quarter.variation a.k v) :=
    ((ck.neg.mul d₁.continuous).add (cp.mul hv.continuous)).sub (hi.const_mul 2)
  have c₀ : Continuous (fun s =>
      1/2 - 5 * a.k s * deriv (deriv a.k) s - 3 * deriv a.k s ^ 2 - 5/2 * a.k s ^ 4) :=
    ((continuous_const.sub ((ck.const_mul 5).mul cq)).sub
      ((cp.pow 2).const_mul 3)).sub ((ck.pow 4).const_mul (5/2))
  exact (((c₄.neg.sub (((ck.pow 2).const_mul (5/2)).mul d₂.continuous)).add
    ((hG.sub ((ck.const_mul 6).mul cp)).mul d₁.continuous)).add
    (c₀.mul hv.continuous)).add (hV.mul cp)

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T)

def tailPart (g : Forcing) (t x : ℝ) :=
  let L := lengthAt R a.w t
  let b := S.offset g t
  linearized a.k (truncated a (L+b)-a.k) (stretch L b*x) + S.ratePart g t x

theorem tailPart_cont (g : Forcing) (t : ℝ) : Continuous (S.tailPart g t) := by
  let L := lengthAt R a.w t
  let b := S.offset g t
  have ht := contDiff_infty.mp (truncated_smooth a (L+b)) 4
  have hk := contDiff_infty.mp a.smooth.1 4
  exact ((bell_linear_cont a (ht.sub hk)).comp
    (continuous_id'.const_mul (stretch L b))).add (S.ratePart_cont g t)

private theorem linear_pair {A E p δ x y b c : ℝ} (hA : 0 ≤ A) (he : 0 ≤ E)
    (hp : 0 ≤ p) (hd : 0 ≤ δ)
    (hx : |x| ≤ A*E) (hy : |y| ≤ A*E) (h : |x-y| ≤ A*E * |b-c|)
    (hb : |b-c| ≤ p*δ) :
    BellPair δ (A*(1+p)*E) x y := by
  have hm : A*E ≤ A*(1+p)*E := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hA (le_add_of_nonneg_right hp)) he
  refine ⟨hx.trans hm,hy.trans hm,(h.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hA he))).trans ?_⟩
  linarith only [show 0 ≤ A*E*δ by positivity]

theorem tail_point (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hη : 0 < η)
    (K M N J ρ F T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        ∀ x ∈ Icc 0 (lengthAt R a.w t),
          BellPair (R*‖g-j‖) (C * Real.exp (-(1/64)*lengthAt R a.w t))
            (S.tailPart g t x) (S.tailPart j t x) := by
  obtain ⟨A,hA,hlin⟩ := bell_linear_sharp ha
  obtain ⟨B,hB,hr⟩ := rate_ball ha hw hD hη K M N J ρ F T
  let p := |sensitivity D a.w η K M N J|
  have hp : 0 ≤ p := abs_nonneg _
  refine ⟨A*(1+p)+B,by positivity,?_⟩
  filter_upwards [small_ball ha hw hD η K M N J ρ F T zero_lt_one,hr]
    with R hs hh S g j hg hj
  have ball {f : Forcing} (hf : ‖f‖ ≤ 1/R) : readBall a R D η K M N J ρ f :=
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans (hs S).1
  have hd : Real.sqrt R * ‖g-j‖ ≤ R * ‖g-j‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr S.domain.long)) (norm_nonneg _)
  have hδ : 0 ≤ R * ‖g-j‖ := (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg _)).trans hd
  filter_upwards [hh S g j hg hj,hh S j g hj hg] with t hgj hjg
  intro x hx
  have hb : |S.offset g t - S.offset j t| ≤ p * (R*‖g-j‖) :=
    ((S.lip (ball hg) (ball hj)).2 t).trans
      (mul_le_mul (le_abs_self _) hd (by positivity) hp)
  have hg' := (S.law (ball hg)).small t
  have hj' := (S.law (ball hj)).small t
  have h₁ := hlin (S.domain.ready.long t) hg' hj' x hx
  have h₂ := hlin (S.domain.ready.long t) hj' hg' x hx
  have hL := linear_pair hA.le (Real.exp_pos _).le hp hδ h₁.1 h₂.1 h₁.2 hb
  have hR : BellPair (R*‖g-j‖) (B * Real.exp (-(1/64)*lengthAt R a.w t))
      (S.ratePart g t x) (S.ratePart j t x) :=
    ⟨(hgj x hx).1,(hjg x hx).1,(hgj x hx).2.trans
      (mul_le_mul_of_nonneg_left hd (by positivity))⟩
  rw [add_mul]
  exact hL.add hR

#print axioms tailPart_cont
#print axioms tail_point
end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join
