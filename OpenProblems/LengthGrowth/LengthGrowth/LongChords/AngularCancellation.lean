import LengthGrowth.LongChords.ForceObservables

/-! # Angular cancellation for continuous periodic tests -/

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
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable (u₁ : Batch ps c C) {A : Mark → ℝ} {φ : ℝ → ℝ}
def test (u₁ : Batch ps c C) (A : Mark → ℝ) (φ : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  value (ps n) s (fun x =>
    A (mark (ps n) ((ps n).phys s) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys s) x))

def Vanish (u₁ : Batch ps c C) (A : Mark → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ,Continuous φ → Periodic φ → WeakZero (test u₁ A φ)

theorem test_ct (h : Continuous A) (r : Continuous φ) (n) :
    ContinuousOn (test u₁ A φ n) (Icc 0 1) := by
  let a := u₁.smooth n
  let p := ps n
  let G (t x) := (dataAt p t).ρ x*(dataAt p t).f x*
    (A (mark p t x)*φ ((path a).forward t x))
  have e := Cubic.joint a first
  have j : Continuous (Function.uncurry G) :=
    (e.cr.mul e.cf).mul ((h.comp (mark_ct a)).mul (r.comp e.cy))
  have l : Continuous (fun t => prim (G t) p.shape.period) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' j _ _
  exact p.alpha_ct.mul (l.comp_continuousOn p.lipschitz.1.continuousOn)

theorem test_ing (h : Continuous A) (r : Continuous φ) (n) :
    Integrable (test u₁ A φ n) clockVol :=
  ((test_ct u₁ h r n).intervalIntegrable_of_Icc zero_le_one).1

end ForceTest
end Label
end Material
end Recovery

end

/-! ## Norm comparison for two marked tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem mark_bound (a : Continuous A) (c M : ℝ) :
    ∃ K : ℝ,1≤K ∧ ∀ z∈box c M,|A z|≤K := by
  obtain ⟨K,h⟩ := (compact c M).exists_bound_of_continuousOn a.continuousOn
  exact ⟨max K 1,le_max_right _ _,fun z l =>
    (Real.norm_eq_abs _).symm.trans_le ((h z l).trans (le_max_left _ _))⟩

theorem phi_bound (a : Continuous φ) (b : Periodic φ) : ∃ K : ℝ,1≤K ∧ ∀ x,|φ x|≤K := by
  obtain ⟨K,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn a.continuousOn
  refine ⟨max K 1,le_max_right _ _,?_⟩
  intro x
  obtain ⟨n,i,_⟩ := existsUnique_sub_zsmul_mem_Ico (show (0:ℝ)<1 by norm_num) x 0
  rw [zero_add] at i
  rw [←b.sub_zsmul_eq n,←Real.norm_eq_abs]
  exact (h _ (Ico_subset_Icc_self i)).trans (le_max_left _ _)

variable (u₁ : Batch ps c C)

theorem test_bound (a : Continuous A) (b : Continuous φ) (l : 0≤B)
    (e : ∀ z∈box c M,∀ y,|A z*φ y|≤B) (n) (i : s∈Icc 0 1) :
    |test u₁ A φ n s|≤√((ps n).alpha s)*amp T M*B := by
  let t := (ps n).phys s
  have h := u₁.smooth n
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path h).forward t) :=
    ((path h).atTime t).cc.add continuous_const
  unfold test
  refine value_cap (ps n) i l ?_ ?_
  · exact (a.comp p).mul (b.comp q)
  exact
    (fun x => e _ (mark_mem (u₁.annulus n) (u₁.small n) ((ps n).within i) x) ((path h).forward t x))

theorem diff_estimate (a : Continuous A) (d : Continuous D₀) (b : Continuous φ)
    (f : Continuous ψ) (l : 0≤B) (e : ∀ z∈box c M,∀ y,|A z*φ y-D₀ z*ψ y|≤B)
    (n) (i : s∈Icc 0 1) :
    |test u₁ A φ n s-test u₁ D₀ ψ n s|≤√((ps n).alpha s)*amp T M*B := by
  let t := (ps n).phys s
  have h := u₁.smooth n
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path h).forward t) :=
    ((path h).atTime t).cc.add continuous_const
  have j : Continuous (fun x => A (mark (ps n) t x)*φ ((path h).forward t x)) :=
    (a.comp p).mul (b.comp q)
  have k : Continuous (fun x => D₀ (mark (ps n) t x)*ψ ((path h).forward t x)) :=
    (d.comp p).mul (f.comp q)
  unfold test
  rw [value_sub (ps n) s (show Continuous (fun x => A (mark (ps n) ((ps n).phys s) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) from j) (show Continuous (fun x => D₀ (mark (ps n) ((ps n).phys s) x)*ψ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) from k)]
  exact value_cap (ps n) i l (j.sub k)
    (fun x => e _ (mark_mem (u₁.annulus n) (u₁.small n) ((ps n).within i) x) ((path h).forward t x))

end ForceTest
end Label
end Material
end Recovery

end

/-! ## All continuous spatial factors -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

variable (u₁ : Batch ps c C)

def normK (T M : ℝ) := √(T+M^2)*amp T M
theorem normK_pos (T M) : 0≤normK T M := by unfold normK amp;positivity
theorem norm_le (p₀ : Flow T K M) (s) : √(p₀.alpha s)*amp T M≤normK T M :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (p₀.speed_bounds s).2) (Real.sqrt_nonneg _)

theorem spatial_extension (a : Continuous A)
    (l : ∀ w : Cubic.Test,WeakZero (test u₁ A w.value)) : Vanish u₁ A := by
  obtain ⟨K,k,v⟩ := mark_bound a c M
  have m := normK_pos T M
  intro φ b p
  apply stable (test_ing u₁ a b)
  intro δ d
  let e := δ/(normK T M*K+1)
  have q : 0<e := by unfold e;positivity
  obtain ⟨w,r⟩ := approx_test b p q
  refine ⟨_,l w,fun n s i => ?_⟩
  have y (z) (j : z∈box c M) (t : ℝ) : |A z*φ t-A z*w.value t|≤K*e := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (v z j) (r t) (abs_nonneg _) (by linarith)
  apply (diff_estimate u₁ a a b w.cv (by positivity) y n i).trans
  apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans
  have z : (normK T M*K+1)*e=δ := mul_div_cancel₀ _ (by positivity)
  linarith only [z,q]

end ForceTest
end Label
end Material
end Recovery

end

/-! ## Angular tests as functions on the mark space -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

def angleAt (l : Projection) (z : Mark) := (l.L (axis z),l.L (side z))

def cubicSymbol (l : Projection) (v : Jet) (z : Mark) :=
  Cubic.A₀ z.1 z.2.1 (v.h (angleAt l z)) (v.d (angleAt l z)) (v.dd (angleAt l z))

theorem symbol_ct (l : Projection) (v : Jet) : Continuous (cubicSymbol l v) := by
  have a : Continuous (angleAt l) := by unfold angleAt axis side;fun_prop
  have b := v.ch.comp a
  have d := v.cd.comp a
  have e := v.cdd.comp a
  unfold cubicSymbol Cubic.A₀
  simp only [Function.comp_def] at b d e
  fun_prop

theorem angular (u₁ : Batch ps c C) (l : Projection) (v : Jet) :
    Vanish u₁ (cubicSymbol l v) := by
  have a := symbol_ct l v
  apply spatial_extension u₁ a
  intro w
  obtain ⟨K,p,b⟩ := mark_bound a c M
  obtain ⟨L,q,d⟩ := phi_bound w.cv w.pv
  have e (z) (r : z∈box c M) (t) : |cubicSymbol l v z*w.value t|≤K*L := by
    rw [abs_mul]
    exact mul_le_mul (b z r) (d _) (abs_nonneg _) (by linarith)
  apply of_primitive (test_ct u₁ a w.cv) (C:=normK T M*(K*L))
  · intro n t i
    exact (test_bound u₁ a w.cv (by positivity) e n i).trans
      (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity))
  intro x h
  have u := (Cubic.cancel l v w u₁).tendsto_at h
  have j (n) : test u₁ (cubicSymbol l v) w.value n=Cubic.signal l v w u₁ n := by
    funext s
    unfold test value Cubic.signal Cubic.integral
    dsimp only
    apply congrArg ((ps n).alpha s*·)
    apply congrArg (fun f => prim f (ps n).shape.period)
    funext y
    simp only [Cubic.Row.mainTerm,Cubic.main,cubicSymbol,angleAt,axis,side,mark,
      Cubic.Row.angle,Cubic.Row.labelY,Cubic.coord,Cubic.row,lane,component,normal,Path.forward,path]
    ring
  simp only [j]
  exact u

end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.test_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.test_ing
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.test_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.diff_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.spatial_extension
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.angular
