module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! A lower bound on the cost of a deep excursion, the nonnegative adjusted
density, and exclusion of a rotating match from two ordered readings. -/
public noncomputable section
open Set MeasureTheory
namespace FiveQuestions.RotationBound

theorem small_scale {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4/43) :
    x^4 ≤ 1/1000 ∧
    20*(1-3*x/4)*(1+x)*x^4 ≤ 1/625 := by
  have hv : x^4 ≤ (4/43 : ℝ)^4 := by gcongr
  have hh : (1-3*x/4)*(1+x) ≤ 44/43 := by
    linarith only [hu,sq_nonneg x]
  constructor
  · linarith
  · linarith only [hv,mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity)]

/-- x = 1/K, m = max |v| / K² on the negative excursion.
z is the scaled Cauchy--Schwarz error in its mechanical energy. -/
theorem speed_bound {x m z : ℝ} (hl : 0 ≤ x) (hu : x ≤ 4/43)
    (hm : 0 ≤ m) (hz : z^2 ≤ 20*(1-3*x/4)*(1+x)*x^4*m)
    (he : m^2 ≤ 1/4+x^4+z) :
    1/4 + x^4 + z ≤ (27/50 : ℝ)^2 := by
  obtain ⟨ha,hb⟩ := small_scale hl hu
  have hc : z^2 ≤ m/625 := by linarith only [hz,mul_le_mul_of_nonneg_right hb hm]
  have hd : z ≤ m/25 + 1/100 := by
    linarith only [hc,sq_nonneg (z-1/50)]
  have ht : m ≤ 27/50 := by
    linarith only [ha,hd,he,sq_nonneg (m-27/50)]
  linarith only [ht,ha,hd]

theorem slope {x a : ℝ} (h : a^2 + x^4/4 ≤ (27/50 : ℝ)^2) :
    a*(1+5*x^4/12) ≤ 27/50 := by
  have ha : a ≤ 27/50 := by nlinarith only [h,sq_nonneg (x^2)]
  have hw : 0 ≤ x^4 := by positivity
  linarith only [h,hw,sq_nonneg (a-27/50),mul_le_mul_of_nonneg_right ha hw]

def primitive (K x : ℝ) :=
  K^2*(x^3/3+5*x^7/84) + 2*K*(x^2/2+5*x^6/72) + x + x^5/12

theorem primitive_deriv {x : ℝ → ℝ} {s v : ℝ}
    (hx : HasDerivAt x v s) (K : ℝ) :
    HasDerivAt (fun t => primitive K (x t))
       ((1+K*x s)^2*(1+5*x s^4/12)*v) s := by
  have h₁ := (((hx.pow 3).div_const 3).add
    (((hx.pow 7).const_mul 5).div_const 84)).const_mul (K^2)
  have h₂ := (((hx.pow 2).div_const 2).add
    (((hx.pow 6).const_mul 5).div_const 72)).const_mul (2*K)
  unfold primitive
  convert (((h₁.add h₂).add hx).add ((hx.pow 5).div_const 12)) using 1
  <;> first | rfl | ring

theorem endpoint {K : ℝ} (hK : 43/4 ≤ K) :
    (27/50)*K*10 < primitive K 1 - primitive K 0 := by
  unfold primitive
  linarith only [hK,sq_nonneg (K-43/4)]

/-- A whole passage from k=0 to k=-K. Parametrization x=-k/K need
not be monotone. No estimate on its duration or multiplicity is assumed. -/
theorem cost_gt_ten {K a b : ℝ} {x v : ℝ → ℝ}
    (hK : 43/4 ≤ K) (hab : a ≤ b)
    (hx : Continuous x) (hv : Continuous v)
    (ha : x a = 0) (hb : x b = 1)
    (h : ∀ t ∈ Icc a b, HasDerivAt x (K*v t) t ∧
        v t ^ 2 + x t ^ 4/4 ≤ (27/50 : ℝ)^2) :
    10 < ∫ t in a..b, (1+K*x t)^2 := by
  let f : ℝ → ℝ := fun t => (1+K*x t)^2
  let g : ℝ → ℝ := fun t => f t*(1+5*x t^4/12)*(K*v t)
  have hpos : 0 < K := by linarith only [hK]
  have hf : Continuous f := (continuous_const.add (continuous_const.mul hx)).pow 2
  have hg : Continuous g :=
    (hf.mul (continuous_const.add
      ((continuous_const.mul (hx.pow 4)).div_const 12))).mul (continuous_const.mul hv)
  have he (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t => primitive K (x t)) (g t) t := by
    rw [uIcc_of_le hab] at ht
    exact primitive_deriv (h t ht).1 K
  have hi := intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun t => (27/50*K)*f t-g t) (by
    intro t ht
    have hq : 0 ≤ K*f t := mul_nonneg hpos.le (sq_nonneg _)
    unfold g
    linarith only [mul_le_mul_of_nonneg_left (slope (h t ht).2) hq])
  have hcf : Continuous (fun t => (27/50*K)*f t) := continuous_const.mul hf
  rw [intervalIntegral.integral_sub
        (hcf.intervalIntegrable a b) (hg.intervalIntegrable a b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt he (hg.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, ha,hb] at hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 27/50*K by positivity)
  change 27/50*K*10 < 27/50*K*(∫ t in a..b, f t)
  linarith only [hi,endpoint hK]

theorem adjusted {k : ℝ} (h : -(43/4) ≤ k) (f : ℝ) :
    0 ≤ (k-1)^2 + ((f-(k+1)/2)^2+(k-1)^2*(k+3/4))/10 := by
  linarith only [mul_nonneg (sq_nonneg (k-1)) (show 0 ≤ k+43/4 by linarith),
    sq_nonneg (f-(k+1)/2)]

theorem charge {k v F G : ℝ → ℝ} {b s : ℝ}
    (hk : HasDerivAt k (v s) s)
    (hv : HasDerivAt v (F s-k s^3/2) s)
    (hf : HasDerivAt F (k s*G s-b) s)
    (hg : HasDerivAt G (1/2-k s*F s) s) :
    HasDerivAt (fun t => v t*(2*F t-1)+(1-k t^2)*G t+2*b*(k t-1))
      (((2*F s-(k s+1)/2)^2+(k s-1)^2*(k s+3/4))/2) s := by
  convert ((hv.mul ((hf.const_mul 2).sub_const 1)).add
    (((hk.pow 2).const_sub 1).mul hg)).add ((hk.sub_const 1).const_mul (2*b)) using 1
  <;> first | rfl | (simp only [Pi.pow_apply]; ring)

/-- Cut prior to the first negative sample. -/
theorem cut {p L Z K T W : ℝ}
    (hi : 2*L-T>6) (inc : 2*L-T+W ≤ 2*Z) (lo : 4*p-3 ≤ W)
    (hd : Z-K = 2*p) : 3/2 < K := by
  linarith only [hi,inc,lo,hd]

theorem wall_stop {J H k v : ℝ}
    (hi : 3 < 2*J + k - v) (h : k-v ≤ 2*(H-J)) : 3/2 < H := by
  linarith only [hi,h]

/-- A stationary point of the profile cannot lie on both sides of the
same separating graph, including when the negative-rate test discards it
by the depth threshold. -/
theorem separate {b k f : ℝ} (P : ℝ → ℝ)
    (pos : k < -(13/8)-b ∧ k < P f)
    (neg : -b-13/8 < k ∨ P f < k) : False := by
  rcases neg with h|h <;> linarith only [pos.1,pos.2,h]

/-- On the small rectangle P increases in the phase, Q decreases,
and both decrease in the signed rate. -/
theorem ordered {I J : Set ℝ} {P Q : ℝ → ℝ → ℝ}
    (pt : ∀ b ∈ J, StrictMonoOn (P b) I)
    (qt : ∀ b ∈ J, StrictAntiOn (Q b) I)
    (pb : ∀ t ∈ I, StrictAntiOn (fun b => P b t) J)
    (qb : ∀ t ∈ I, StrictAntiOn (fun b => Q b t) J)
    {b c t u : ℝ} (hb : b ∈ J) (hc : c ∈ J) (ht : t ∈ I) (hu : u ∈ I)
    (hp : P b t = P c u) (hq : Q b t = Q c u) :
    b = c ∧ t = u := by
  have aux (x y i j : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hi : i ∈ I) (hj : j ∈ I)
      (ep : P x i = P y j) (eq : Q x i = Q y j) : ¬ x < y := by
    intro h
    have hp' : P y i < P y j := (pb i hi hx hy h).trans_eq ep
    have hij := (pt y hy).lt_iff_lt hi hj |>.mp hp'
    have hq' : Q y i < Q x i := qb i hi hx hy h
    exact (lt_irrefl _) (((qt y hy hi hj hij).trans hq').trans_eq eq)
  have e := le_antisymm (le_of_not_gt (aux c b u t hc hb hu ht hp.symm hq.symm))
    (le_of_not_gt (aux b c t u hb hc ht hu hp hq))
  subst c
  exact ⟨rfl,(pt b hb).injOn ht hu hp⟩

/-- Real recentering in a chosen direction. For each assignment of
the old noise symbols there is a single sign and a single parameter
representing every component of the original vector in a child. -/
theorem split_real {ι κ : Type} [Fintype ι] (x v : κ → ℝ) (Z : ι → κ → ℝ)
    (a e : ι → ℝ) (he : ∀ i, |e i| ≤ 1)
    (w : ℝ) (hw : |w| ≤ 1) {R : ℝ} (hr : 1 + ∑ i, |a i| ≤ R) :
    ∃ s t : ℝ, (s = -1 ∨ s = 1) ∧ |t| ≤ 1 ∧ ∀ j : κ,
      x j + v j*w + ∑ i, Z i j*e i =
        x j + s*(R/2)*v j + (R/2)*v j*t + ∑ i, (Z i j-a i*v j)*e i := by
  let z := w + ∑ i, a i*e i
  have hp : 0 < R := by
    have h : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith only [h,hr]
  have hz : |z| ≤ R := by
    apply (abs_add_le _ _).trans
    refine le_trans (add_le_add hw ?_) hr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he i)
  obtain ⟨s,hs,ht⟩ : ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ |2*z/R-s| ≤ 1 := by
    have e' : |2*z/R| ≤ 2 := by
      rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (div_le_iff₀ hp).mpr (by linarith only [hz])
    obtain ⟨l,r⟩ := abs_le.mp e'
    rcases le_total (2*z/R) 0 with h|h
    · exact ⟨-1,Or.inl rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨1,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨s,2*z/R-s,hs,ht,?_⟩
  intro j
  have hy : (∑ i, (Z i j-a i*v j)*e i) = (∑ i, Z i j*e i) - (∑ i, a i*e i)*v j := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hy]
  have hc : 2*z/R*R = 2*z := div_mul_cancel₀ _ hp.ne'
  unfold z at *
  linarith only [congrArg (fun x : ℝ => x*v j) hc]

#print axioms small_scale
#print axioms speed_bound
#print axioms slope
#print axioms primitive_deriv
#print axioms endpoint
#print axioms cost_gt_ten
#print axioms adjusted
#print axioms charge
#print axioms cut
#print axioms wall_stop
#print axioms separate
#print axioms ordered
#print axioms split_real
end FiveQuestions.RotationBound
