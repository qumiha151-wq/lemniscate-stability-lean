import SolitonClassification.ShootingLogNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set
namespace ClosedSimilarity.ShootingEstimate

private theorem envelope {g dg:ℝ→ℝ} {μ R:ℝ} (nonneg:∀s,0≤g s) (hm:0≤μ) (hR:0≤R)
    (d:∀s,HasDerivAt g (dg s) s) (bd:∀s∈Icc (0:ℝ) 1,dg s≤μ*g s+R)
    {x:ℝ} (hx:x∈Icc (0:ℝ) 1) (small:μ<1) : (1-μ)*g x≤g 0+R := by
  have c:Continuous g:=continuous_iff_continuousAt.mpr (fun s=>(d s).continuousAt)
  obtain ⟨t,ht,maximal⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num:(0:ℝ)≤1)) c.continuousOn
  have main:(1-μ)*g t≤g 0+R := by
    rcases eq_or_lt_of_le ht.1 with zero|lt
    · subst t;nlinarith only [mul_nonneg hm (nonneg 0),hR]
    obtain ⟨s,hs,eq⟩:=exists_hasDerivAt_eq_slope g dg lt c.continuousOn (fun u _=>d u)
    have inside:s∈Icc (0:ℝ) 1:=⟨hs.1.le,hs.2.le.trans ht.2⟩
    have bound:dg s≤μ*g t+R:=(bd s inside).trans (by gcongr;exact maximal inside)
    rw [sub_zero] at eq
    have change:g t-g 0=dg s*t:=((eq_div_iff lt.ne').mp eq).symm
    have b1:=mul_le_mul_of_nonneg_right bound lt.le
    have b2:=mul_le_mul_of_nonneg_left ht.2 (add_nonneg (mul_nonneg hm (nonneg t)) hR)
    linarith only [change,b1,b2]
  exact (mul_le_mul_of_nonneg_left (maximal hx) (sub_nonneg.mpr small.le)).trans main

/-- Full normalized time step error bound from the squared weighted norm.
It applies even at a zero of the state error. -/
theorem squared_step_envelope {E dE:ℝ→ℝ} {μ R A:ℝ}
    (nn:∀s,0≤E s) (de:∀s,HasDerivAt E (dE s) s) (ha:0≤A) (start:E 0≤A^2)
    (hm:0≤μ) (small:μ<1) (hR:0≤R)
    (res:∀s∈Icc (0:ℝ) 1,dE s≤2*μ*E s+2*R*Real.sqrt (E s)) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    Real.sqrt (E t)≤(A+R)/(1-μ) := by
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  by_contra! fail
  let δ:ℝ:=(Real.sqrt (E t)*(1-μ)-(A+R))/2
  have pos:0<δ:=by dsimp only [δ];linarith
  let g:=fun s=>Real.sqrt (E s+δ^2)
  let dg:=fun s=>dE s/(2*g s)
  have gp (s:ℝ):0<g s:=Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (nn s) (sq_pos_of_pos pos))
  have sq (s:ℝ):(g s)^2=E s+δ^2:=Real.sq_sqrt (add_nonneg (nn s) (sq_nonneg δ))
  have ge (s:ℝ):Real.sqrt (E s)≤g s:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have der (s:ℝ):HasDerivAt g (dg s) s:=((de s).add_const (δ^2)).sqrt
    (add_pos_of_nonneg_of_pos (nn s) (sq_pos_of_pos pos)).ne'
  have bd (s:ℝ) (hs:s∈Icc (0:ℝ) 1):dg s≤μ*g s+R:=by
    apply (div_le_iff₀ (mul_pos (by norm_num) (gp s))).mpr
    nlinarith only [res s hs,mul_le_mul_of_nonneg_left (ge s) hR,
      mul_nonneg hm (sq_nonneg δ),congrArg (fun u:ℝ=>μ*u) (sq s)]
  have bound:=envelope (fun s=>(gp s).le) hm hR der bd ht small
  have g0:g 0≤A+δ:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨add_nonneg ha pos.le,by nlinarith only [start,mul_nonneg ha pos.le]⟩
  have ge0:=mul_le_mul_of_nonneg_left (ge t) (sub_nonneg.mpr small.le)
  dsimp only [δ] at pos
  dsimp only [δ] at g0
  nlinarith only [ge0,g0,bound,fail]

end ClosedSimilarity.ShootingEstimate
#print axioms ClosedSimilarity.ShootingEstimate.squared_step_envelope
