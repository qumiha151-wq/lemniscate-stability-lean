import LengthGrowth.LongChords.EllipseTime

/-! # Every regular ellipse gives solutions for all prescribed multiplicities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open FreeElasticScalar
namespace Axes
variable (Z : Axes)
def scale (γ l w t : ℝ) := fourthRoot (l^4+12*γ*w^2*t)
def orbit (γ l r : ℝ) (c : Clock (Z.pace r) (2*π)) (x : ℝ×ℝ) :=
  (scale γ l r x.1:ℂ)*Z.path (c.e x.2)

theorem scale_formula {γ l : ℝ} (p : 0 < l^4+12*γ*r^2*t) :
    0<scale γ l r t ∧ HasDerivAt (scale γ l r) (3*γ*r^2/scale γ l r t^3) t := by
  refine ⟨fourthRoot_pos p,?_⟩
  apply ((fourthRoot_hasDerivAt p).comp t
    (((hasDerivAt_id' t).const_mul (12*γ*r^2)).const_add (l^4))).congr_deriv
  unfold scale
  ring

variable {γ l : ℝ} (c : Clock (Z.pace r) (2*π))

theorem du (t a : ℝ) :
    HasDerivAt (fun x => Z.orbit γ l r c (t,x))
      ((scale γ l r t:ℂ)*(Z.pace r (c.e a):ℂ)*Z.vel (c.e a)) a := by
  apply (((Z.dz (c.e a)).scomp a (c.d a)).const_mul (scale γ l r t:ℂ)).congr_deriv
  rw [Complex.real_smul,mul_assoc]

theorem size_deriv (h : 0<r) (p : 0<scale γ l r t) (a : ℝ) :
    ‖velocity (Z.orbit γ l r c) t a‖^2=scale γ l r t^2/(r^2*Z.metric (c.e a)) := by
  have m := Z.mp (c.e a)
  have u : 0<Z.pace r (c.e a) := inv_pos.mpr (mul_pos h m)
  rw [velocity,(Z.du c t a).deriv,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,abs_of_pos u,mul_pow,mul_pow]
  change (scale γ l r t)^2*((r*Z.metric (c.e a))⁻¹)^2*Z.metric (c.e a)=_
  field_simp

theorem dual_deriv (h : 0<r) (p : 0<scale γ l r t) (a : ℝ) :
    dual (velocity (Z.orbit γ l r c) t a) =
      (r:ℂ)/(scale γ l r t:ℂ)*Z.vel (c.e a) := by
  have n : (Z.metric (c.e a):ℂ) ≠ 0 := by exact_mod_cast (Z.mp _).ne'
  have w : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have j : (scale γ l r t:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [dual,←Complex.ofReal_pow,Z.size_deriv c h p a,velocity,(Z.du c t a).deriv,pace]
  push_cast; field_simp
end Axes
end Similarity

end

/-! ## Ellipses with the correct phase clock solve the effective equation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Axes
variable (Z : Axes)
variable {γ l : ℝ} (c : Clock (Z.pace r) (2*π))

theorem effective (h : 0<r) (u : 0 < l^4+12*γ*r^2*t) (a : ℝ) :
    Effective γ (Z.orbit γ l r c) t a := by
  obtain ⟨p,d⟩ := scale_formula u
  have n : (Z.metric (c.e a):ℂ) ≠ 0 := by exact_mod_cast (Z.mp _).ne'
  have w : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have j : (scale γ l r t:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have m := Z.size_deriv c h p a
  have v := Z.mp (c.e a)
  refine ⟨(Z.du c t a).differentiableAt,?_,(r:ℂ)/(scale γ l r t:ℂ) *
      (Z.pace r (c.e a) • (-Z.path (c.e a))),?_,?_⟩
  · intro z
    rw [z,norm_zero,zero_pow (by decide : 2≠0)] at m
    exact (show 0<scale γ l r t^2/(r^2*Z.metric (c.e a)) by positivity).ne m
  · apply ((((Z.dv (c.e a)).scomp a (c.d a)).const_mul
      ((r:ℂ)/(scale γ l r t:ℂ)))).congr_of_eventuallyEq
    exact Eventually.of_forall (Z.dual_deriv c h p)
  apply (d.ofReal_comp.mul_const (Z.path (c.e a))).congr_deriv
  rw [Complex.real_smul,←Complex.ofReal_pow,m,pace]
  push_cast;field_simp

theorem smooth_orbit (h : 0<r) (u : 0 < l^4+12*γ*r^2*t) (a : ℝ) :
    ContDiffAt ℝ ∞ (Z.orbit γ l r c) (t,a) := by
  have i : ContDiffAt ℝ ∞ (fun t => l^4+12*γ*r^2*t) t := by fun_prop
  have j : ContDiffAt ℝ ∞ (scale γ l r) t :=
    (i.sqrt u.ne').sqrt (sqrt_pos.mpr u).ne'
  have v : ContDiff ℝ ∞ Z.path := (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin))
  have m : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => scale γ l r z.1) (t,a) :=
    j.comp (t,a) (f:=Prod.fst) contDiff_fst.contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,a) m).mul
    (((v.comp (Z.smooth h c)).comp contDiff_snd).contDiffAt)
end Axes
end Similarity

end

/-! ## Matching any positive phase period with prescribed multiplicity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Axes
variable (Z : Axes)

theorem turns {n : ℕ} (r : ℝ) (c : Clock (Z.pace r) (2*π)) (a : ℝ) :
    c.e (a+n*c.T)=c.e a+n*(2*π) := by
  induction n with
  | zero => simp
  | succ n i =>
    push_cast
    rw [add_mul,one_mul,←add_assoc,c.period,i,add_mul,one_mul,add_assoc]

theorem converse {γ l P : ℝ} {n : ℕ} (g : 0<γ) (u : 0<l) (p : 0<P) (m : 0<n) :
    ∃ (r : ℝ) (c : Clock (Z.pace r) (2*π)),
      0<r ∧ c.T=r*π*Z.size ∧ n*c.T=P ∧
      (∀ a, c.e (a+P)=c.e a+n*(2*π)) ∧
      ∀ t,0≤t → Function.Periodic (fun a => Z.orbit γ l r c (t,a)) P ∧
        ∀ a,ContDiffAt ℝ ∞ (Z.orbit γ l r c) (t,a) ∧ Effective γ (Z.orbit γ l r c) t a := by
  let r := P/(n*π*Z.size)
  have z := Z.sp
  have h : 0<r := by unfold r; positivity
  obtain ⟨c,f⟩ := Z.choose_clock h
  have w : n*c.T=P := by rw [f];unfold r;field_simp
  refine ⟨r,c,h,f,w,fun a => ?_,fun t ht => ?_⟩
  · rw [←w];exact Z.turns r c a
  have k : 0<l^4+12*γ*r^2*t := by positivity
  refine ⟨?_,fun a => ⟨Z.smooth_orbit c h k a,Z.effective c h k a⟩⟩
  have per : Function.Periodic (fun a => Z.orbit γ l r c (t,a)) c.T :=
    fun a => by simp only [orbit,c.period,path,sin_add_two_pi,cos_add_two_pi]
  simpa only [nsmul_eq_mul,w] using per.nsmul n
end Axes
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Axes.scale_formula
#print axioms LengthGrowth.LongChords.Similarity.Axes.dual_deriv
#print axioms LengthGrowth.LongChords.Similarity.Axes.effective
#print axioms LengthGrowth.LongChords.Similarity.Axes.smooth_orbit
#print axioms LengthGrowth.LongChords.Similarity.Axes.converse
