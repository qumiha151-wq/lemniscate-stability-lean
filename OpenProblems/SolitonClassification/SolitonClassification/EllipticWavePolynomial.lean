import SolitonClassification.EllipticContinuation
import SolitonClassification.MeromorphicRealAccumulation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
open Complex Filter Set Function Polynomial
open scoped Topology Polynomial
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.MeromorphicCurvature

/-- Specialize the inner polynomial variable to the value of the curvature. -/
def waveSpecialize (P : Polynomial (Polynomial ℂ)) (y : ℂ) : Polynomial ℂ :=
  P.map (evalRingHom y)

def waveValue (ω : ℝ) (z : ℂ) : ℂ := exp ((ω:ℂ)*I*z)

private theorem analytic_wave (ω : ℝ) (z : ℂ) : AnalyticAt ℂ (waveValue ω) z := by
  unfold waveValue
  fun_prop

private theorem meromorphic_eval {f : ℂ→ℂ} {x : ℂ} (m : MeromorphicAt f x) (P : Polynomial ℂ) :
    MeromorphicAt (fun z=>P.eval (f z)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [eval_add,Pi.add_def] using hP.add hQ
  | monomial n c => simpa only [eval_monomial,Pi.mul_def,Pi.pow_def] using
      (show MeromorphicAt (fun _:ℂ=>c) x from analyticAt_const.meromorphicAt).mul (m.pow n)

private theorem meromorphic_relation {f : ℂ→ℂ} {x : ℂ} (m : MeromorphicAt f x)
    (ω : ℝ) (P : Polynomial (Polynomial ℂ)) :
    MeromorphicAt (fun z=>(waveSpecialize P (f z)).eval (waveValue ω z)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [waveSpecialize,Polynomial.map_add,eval_add,Pi.add_def] using hP.add hQ
  | monomial n c => simpa only [waveSpecialize,Polynomial.map_monomial,eval_monomial,coe_evalRingHom,Pi.mul_def,Pi.pow_def]
      using (meromorphic_eval m c).mul ((analytic_wave ω x).meromorphicAt.pow n)

private theorem continuous_relation {f : ℂ→ℂ} {x : ℂ} (m : ContinuousAt f x)
    (ω : ℝ) (P : Polynomial (Polynomial ℂ)) :
    ContinuousAt (fun z=>(waveSpecialize P (f z)).eval (waveValue ω z)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [waveSpecialize,Polynomial.map_add,eval_add,Pi.add_def] using hP.add hQ
  | monomial n c => simpa only [waveSpecialize,Polynomial.map_monomial,eval_monomial,coe_evalRingHom,Pi.mul_def,Pi.pow_def,Function.comp_def]
      using (ContinuousAt.comp (f:=f) c.continuous.continuousAt m).mul ((analytic_wave ω x).continuousAt.pow n)

private theorem wave_injective {ω : ℝ} (nw : ω≠0) {v : ℂ} (nv : v.im≠0) (s : ℝ) :
    Injective (fun n : ℕ=>waveValue ω ((s:ℂ)+n • v)) := by
  intro n m h
  have normEq:=congrArg norm h
  simp only [waveValue,norm_exp,Real.exp_eq_exp,mul_re,Complex.ofReal_re,Complex.ofReal_im,
    I_re,I_im,zero_mul,mul_zero,sub_zero,mul_one,mul_im,add_zero,add_re,add_im,
    nsmul_eq_mul,natCast_re,natCast_im,zero_add] at normEq
  have cast : (n:ℝ)=(m:ℝ) := by
    apply (mul_left_cancel₀ nw)
    apply (mul_right_cancel₀ nv)
    linear_combination -normEq
  exact_mod_cast cast

/-- A transverse period gives infinitely many distinct exponential coordinates
at the same value of the curvature. This annihilates the specialized polynomial. -/
theorem elliptic_wave_specialize_zero {k : ℝ→ℝ} (e : EllipticExtension k)
    {ω : ℝ} (nw : ω≠0) (P : Polynomial (Polynomial ℂ))
    (law : ∃r : ℝ,∃ᶠ t in 𝓝[≠] r,(waveSpecialize P (k t:ℂ)).eval (waveValue ω t)=0) (s : ℝ) :
    waveSpecialize P (k s:ℂ)=0 := by
  obtain ⟨v,nv,per⟩:=e.transverse
  let H:=fun z=>(waveSpecialize P (e.extension z)).eval (waveValue ω z)
  have vanish (x : ℂ) : ∀ᶠ z in 𝓝[≠] x,H z=0 := by
    apply meromorphic_identity_of_real_accumulation
      (fun t=>meromorphic_relation (e.normal t).meromorphicAt ω P) _ x
    simpa only [H,e.restrict_real] using law
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (wave_injective nw nv s)).mono
  rintro _ ⟨n,rfl⟩
  let d:=n • v
  have pd : Periodic e.extension d := per.nsmul n
  have shifted : ContinuousAt e.extension ((s:ℂ)+d) := by
    have gen : e.extension=(fun z=>e.extension (z-d)) := funext (fun z=>(pd.sub_eq z).symm)
    have cm : ContinuousAt e.extension (((s:ℂ)+d)-d) := by simpa using (e.analytic_real s).continuousAt
    have trans : ContinuousAt (fun z:ℂ=>z-d) ((s:ℂ)+d) := by fun_prop
    have composed : ContinuousAt (fun z=>e.extension (z-d)) ((s:ℂ)+d) := ContinuousAt.comp (f:=fun z:ℂ=>z-d) cm trans
    rw [←gen] at composed
    exact composed
  have ch : ContinuousAt H ((s:ℂ)+d) := continuous_relation shifted ω P
  have zf : ContinuousAt (fun _:ℂ=>(0:ℂ)) ((s:ℂ)+d) := continuousAt_const
  have hit:=((ch.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE zf).mp (vanish ((s:ℂ)+d))).eq_of_nhds
  change (waveSpecialize P (e.extension ((s:ℂ)+d))).eval (waveValue ω ((s:ℂ)+d))=0 at hit
  rw [pd,e.restrict_real] at hit
  exact hit

end ClosedSimilarity.MeromorphicCurvature

