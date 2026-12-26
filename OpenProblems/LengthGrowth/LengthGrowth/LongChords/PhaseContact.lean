import LengthGrowth.ActualFlow.PhaseEllipse
import LengthGrowth.ActualFlow.GrowthEquivalence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # A periodic contact principle for the phase density -/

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

variable {f g u₁ v₁ : ℝ → ℝ}

theorem peak (p : 0<r) (per : Function.Periodic f r) (h : Continuous f) :
    ∃ x, ∀ s, f s ≤ f x := by
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) r).Nonempty from ⟨0,le_rfl,p.le⟩) h.continuousOn
  refine ⟨x,fun s => ?_⟩
  obtain ⟨y,hy,z⟩ := per.exists_mem_Ico p s 0
  rw [zero_add] at hy
  exact z.le.trans (m (Ico_subset_Icc_self hy))

theorem vanishing_product (p : 0<r)
    (pf : Function.Periodic f r) (pg : Function.Periodic g r)
    (df : ∀ s,HasDerivAt f (u₁ s) s) (dg : ∀ s,HasDerivAt g (v₁ s) s)
    (u : ∀ s, 0≤f s) (hit : f a=0)
    (ode : ∀ s,u₁ s*g s+2*f s*v₁ s=k*f s) :
    ∀ s, f s * g s^2 = 0 := by
  let J (s : ℝ) := f s*g s^2
  have d (s : ℝ) : HasDerivAt J (k*f s*g s) s := by
    apply ((df s).mul ((dg s).pow 2)).congr_deriv
    norm_num
    linear_combination g s*ode s
  by_cases kz : k=0
  · intro s
    have z := is_const_of_deriv_eq_zero (f:=J) (fun x => (d x).differentiableAt)
      (fun x => by rw [(d x).deriv,kz,zero_mul,zero_mul]) s a
    simpa only [J,hit,zero_mul] using z
  have cJ : Continuous J := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  obtain ⟨x,m⟩ := peak p (show Function.Periodic J r from fun s => by
    simp only [J,pf s,pg s]) cJ
  have y : IsLocalMax J x := Eventually.of_forall m
  have z : f x*g x=0 := (mul_eq_zero.mp ((mul_assoc _ _ _).symm.trans
    (y.hasDerivAt_eq_zero (d x)))).resolve_left kz
  intro s
  apply le_antisymm _ (mul_nonneg (u s) (sq_nonneg _))
  exact (m s).trans_eq (by unfold J;rw [sq,←mul_assoc,z,zero_mul])

theorem contact (p : 0<r)
    (pf : Function.Periodic f r) (pg : Function.Periodic g r)
    (df : ∀ s,HasDerivAt f (u₁ s) s) (dg : ∀ s,HasDerivAt g (v₁ s) s)
    (u : ∀ s, 0≤f s) (hit : f a=0)
    (ode : ∀ s,u₁ s*g s+2*f s*v₁ s=k*f s)
    (cross : ∀ s,f s=0 → g s≠0) : ∀ s, f s=0 := by
  have prod := vanishing_product p pf pg df dg u hit ode
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (df s).continuousAt
  have ab : IsClopen {s | f s=0} := by
    refine ⟨isClosed_eq cf continuous_const, isOpen_iff_mem_nhds.mpr (fun s h => ?_)⟩
    have q := (dg s).continuousAt.eventually_ne (cross s h)
    filter_upwards [q] with y hy
    exact (mul_eq_zero.mp (prod y)).resolve_right (pow_ne_zero 2 hy)
  have eq := (isClopen_iff.mp ab).resolve_left (Set.Nonempty.ne_empty ⟨a,hit⟩)
  exact fun s => show s∈{s | f s=0} by rw [eq];exact mem_univ _

end Similarity

end

/-! ## A spatial linear system for the phase density and tangential speed -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

structure Frame where
  L : ℝ
  pos : 0<L
  h : ℝ → ℝ
  g : ℝ → ℝ
  κ : ℝ → ℝ
  curved : ∀ s, κ s ≠ 0

structure Slice (S : Frame) where
  A : ℝ
  B : ℝ
  F : ℝ → ℝ
  C : ℝ → ℝ
  pf : Function.Periodic F S.L
  pc : Function.Periodic C S.L
  df : Differentiable ℝ F
  dc : Differentiable ℝ C
  normal : ∀ s, S.κ s * F s + A*S.h s+B*S.g s=0
  tangent : ∀ s, deriv F s/2+A*S.g s-B*S.h s=C s

namespace Slice
variable {S : Frame} (U V : Slice S)

def weight (s : ℝ) := deriv U.F s*U.C s+2*U.F s*deriv U.C s

def Admissible : Prop := ∃ a b : ℝ, ∀ s, S.κ s * U.weight s=a*S.h s+b*S.g s
def Positive : Prop := ∀ s, 0<U.F s

def mix (a b : ℝ) : Slice S where
  A := a*U.A+b*V.A
  B := a*U.B+b*V.B
  F s := a*U.F s+b*V.F s
  C s := a*U.C s+b*V.C s
  pf s := by simp only [U.pf s,V.pf s]
  pc s := by simp only [U.pc s,V.pc s]
  df := (U.df.const_mul a).add (V.df.const_mul b)
  dc := (U.dc.const_mul a).add (V.dc.const_mul b)
  normal s := by linear_combination a*U.normal s+b*V.normal s
  tangent s := by
    rw [((((U.df s).hasDerivAt).const_mul a).fun_add (((V.df s).hasDerivAt).const_mul b)).deriv]
    linear_combination a*U.tangent s+b*V.tangent s

theorem mix_weight (a b s : ℝ) :
    (U.mix V a b).weight s=
      (a*deriv U.F s+b*deriv V.F s)*(a*U.C s+b*V.C s) +
      2*(a*U.F s+b*V.F s)*(a*deriv U.C s+b*deriv V.C s) := by
  simp only [weight,mix,
    ((((U.df s).hasDerivAt).const_mul a).fun_add (((V.df s).hasDerivAt).const_mul b)).deriv,
    ((((U.dc s).hasDerivAt).const_mul a).fun_add (((V.dc s).hasDerivAt).const_mul b)).deriv]

theorem determined (ha : U.A=V.A) (hb : U.B=V.B) : U=V := by
  have f : U.F=V.F := by
    funext s
    apply mul_left_cancel₀ (S.curved s)
    have n := U.normal s
    rw [ha,hb] at n
    linarith only [n,V.normal s]
  have g : U.C=V.C := by
    funext s
    rw [←U.tangent,←V.tangent,ha,hb,f]
  cases U;cases V
  congr
end Slice
end Similarity

end

/-! ## Three snapshots determine a quadratic identity on the pencil -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Slice
variable {S : Frame} {U V : Slice S}

theorem Admissible.interpolate (u : U.Admissible) (v : V.Admissible)
    (m : (U.mix V (1/2) (1/2)).Admissible) (a b : ℝ) :
    (U.mix V a b).Admissible := by
  obtain ⟨p,q,i⟩ := u
  obtain ⟨r,t,j⟩ := v
  obtain ⟨z,w,l⟩ := m
  refine ⟨(a^2-a*b)*p+(b^2-a*b)*r+4*a*b*z,(a^2-a*b)*q+(b^2-a*b)*t+4*a*b*w,fun s => ?_⟩
  have h : (U.mix V a b).weight s=
      (a^2-a*b)*U.weight s+(b^2-a*b)*V.weight s+
      4*a*b*(U.mix V (1/2) (1/2)).weight s := by
    rw [mix_weight,mix_weight]
    unfold weight
    ring
  rw [h]
  linear_combination (a^2-a*b)*i s+(b^2-a*b)*j s+4*a*b*l s

theorem Admissible.scale (u : U.Admissible) (a : ℝ) :
    (U.mix U a 0).Admissible := by
  obtain ⟨p,q,i⟩ := u
  refine ⟨a^2*p,a^2*q,fun s => ?_⟩
  rw [mix_weight]
  have j := i s
  unfold weight at j
  linear_combination a^2*j

theorem dependent {a b p q h g : ℝ} (v : h≠0 ∨ g≠0)
    (d : a*h+b*g=0) (z : p*h+q*g=0) : p*b-q*a=0 := by
  rcases v with u|u
  · apply mul_left_cancel₀ u
    linear_combination b*z-q*d
  apply mul_left_cancel₀ u
  linear_combination p*d-a*z

theorem spanning {a b p q : ℝ} (n : a≠0 ∨ b≠0) (d : p*b-q*a=0) :
    ∃ t : ℝ,p=t*a ∧ q=t*b := by
  rcases n with h|h
  · exact ⟨p/a,by field_simp,by field_simp;linarith only [d]⟩
  exact ⟨q/b,by field_simp;linarith only [d],by field_simp⟩

theorem Positive.regular (u : U.Positive) (s : ℝ) : S.h s≠0 ∨ S.g s≠0 := by
  by_contra! bad
  have n := mul_ne_zero (S.curved s) (u s).ne'
  exact n (by simpa only [bad.1,bad.2,mul_zero,add_zero] using U.normal s)
end Slice
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.contact
#print axioms LengthGrowth.LongChords.Similarity.Slice.determined
#print axioms LengthGrowth.LongChords.Similarity.Slice.Admissible.interpolate
