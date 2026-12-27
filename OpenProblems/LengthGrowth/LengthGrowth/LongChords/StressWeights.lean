import LengthGrowth.LongChords.UniformTests

/-! # Realization and admissibility of stress weights -/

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

def unwrap (Z₀ : PairField) (y : ℝ) : ℂ := ↑(loop Z₀.1 y)+↑(loop Z₀.2 y)*I
theorem unwrap_ct (Z₀) : Continuous (unwrap Z₀) :=
  (Complex.continuous_ofReal.comp (loop_ct _)).add
    ((Complex.continuous_ofReal.comp (loop_ct _)).mul continuous_const)
theorem unwrap_period (Z₀) : Function.Periodic (unwrap Z₀) 1 :=
  fun y => by simp only [unwrap,loop_period _ y]

theorem unwrap_dist (Z₀ Z₁ : PairField) (y) :
    dist (unwrap Z₀ y) (unwrap Z₁ y)≤6*dist Z₀ Z₁ := by
  have b := dist_add_add_le (loop Z₀.1 y : ℂ) (loop Z₀.2 y*I : ℂ)
    (loop Z₁.1 y : ℂ) (loop Z₁.2 y*I : ℂ)
  simp only [dist_eq_norm,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_I,mul_one,Complex.norm_real] at b
  simp only [←dist_eq_norm] at b
  apply b.trans
  rw [Prod.dist_eq]
  linarith only [loop_dist Z₀.1 Z₁.1 y,loop_dist Z₀.2 Z₁.2 y,
    le_max_left (dist Z₀.1 Z₁.1) (dist Z₀.2 Z₁.2),le_max_right (dist Z₀.1 Z₁.1) (dist Z₀.2 Z₁.2)]
end ForceTest
end Label
end Material
end Recovery

end

/-! ## The stress pair at a material label -/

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

variable (u₁ : Batch ps c C)

theorem scalar_read (l : Projection) (n) (i : s∈Icc 0 1) (x) :
    loop (finite (values ps (u₁.raw l)) n s)
      ((path (u₁.smooth n)).forward ((ps n).phys s) x) =
      l.L (forceVector (mark (ps n) ((ps n).phys s) x)) := by
  let t := (ps n).phys s
  let r := curveAt (ps n) t
  have b : ContinuousOn (values ps (u₁.raw l) n s) (Icc 0 1) :=
    (u₁.raw_ct l n).comp (f:=fun x : ℝ => (s,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨i,h⟩)
  have p : Periodic (values ps (u₁.raw l) n s) := by
    have a : Function.Periodic (fun x => l.L (stress r.position x)/(k₁ n)^2) r.period := by
      intro y
      dsimp only
      rw [stress_periodic r.smooth r.regular r.periodic y]
    exact (dataAt (ps n) t).density.periodic ((path (u₁.smooth n)).offset t) a
  rw [finite,trim_eq i,loop_exact b p,physical,map_smul]
  let a := path (u₁.smooth n)
  change l.L (stress (curveAt (ps n) t).position (a.index t (a.forward t x)))/(k₁ n)^2 =
    (1/(k₁ n)^2) • l.L (stress (curveAt (ps n) t).position x)
  rw [a.left,smul_eq_mul]
  ring

theorem recover (n) (i : s∈Icc 0 1) (x) :
    unwrap (stressField u₁ n s) ((path (u₁.smooth n)).forward ((ps n).phys s) x) =
      forceVector (mark (ps n) ((ps n).phys s) x) := by
  simp only [unwrap,stressField,scalar_read u₁ first n i,scalar_read u₁ second n i]
  exact Complex.re_add_im _
end ForceTest
end Label
end Material
end Recovery

end

/-! ## Estimating varying weights by their values on stress -/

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

variable {θ : ℂ → ℝ}

def weighted (θ : ℂ → ℝ) (φ : ℝ → ℝ) (Z₀ : PairField) (y : ℝ) := θ (unwrap Z₀ y)*φ y
theorem weighted_ct (a : Continuous θ) (b : Continuous φ) (Z₀) : Continuous (weighted θ φ Z₀) :=
  (a.comp (unwrap_ct _)).mul b
theorem weighted_per (θ) (b : Periodic φ) (Z₀) : Periodic (weighted θ φ Z₀) :=
  fun y => by simp only [weighted,unwrap_period _ y,b y]

variable (u₁ : Batch ps c C)
def pick (u₁ : Batch ps c C) (A : Mark → ℝ) (θ : ℂ → ℝ) (φ : ℝ → ℝ) (Z₀ : PairField) :=
  test u₁ A (weighted θ φ Z₀)

theorem pick_eq (A θ φ) (n) :
    test u₁ (fun z => A z*θ (forceVector z)) φ n =ᵐ[clockVol]
      fun t => pick u₁ A θ φ (stressField u₁ n t) n t := by
  apply (ae_restrict_mem measurableSet_Ioc).mono
  intro t j
  have i : t∈Icc (0:ℝ) 1 := Ioc_subset_Icc_self j
  simp only [pick,test,weighted,recover u₁ n i,mul_assoc]

theorem pick_dist {X Y : PairField} {L : ℝ} (a : Continuous A) (b : Continuous φ) (r : Continuous θ)
    (k : 1≤K) (v : ∀ z∈box c M,|A z|≤K)
    (l : 1≤L) (p : ∀ y,|φ y|≤L)
    (j : 0≤B) (w : ∀ y, |θ (unwrap X y)-θ (unwrap Y y)|≤B)
    (n) (i : t∈Icc 0 1) :
    |pick u₁ A θ φ X n t-pick u₁ A θ φ Y n t|≤√((ps n).alpha t)*amp T M*(K*(B*L)) := by
  apply diff_estimate u₁ a a (weighted_ct r b X) (weighted_ct r b Y) (by positivity) _ n i
  intro z h y
  rw [weighted,weighted,←mul_sub,←sub_mul,abs_mul,abs_mul]
  exact mul_le_mul (v z h) (mul_le_mul (w y) (p y) (abs_nonneg _) j)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
end ForceTest
end Label
end Material
end Recovery

end

/-! ## Transfer to weights in the actual stress -/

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

variable {θ : ℂ → ℝ}

theorem Vanish.weight (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (a : Continuous A)
    (h : Vanish u₁ A) (r : UniformContinuous θ) (d : ∀ z,|θ z|≤1) :
    Vanish u₁ (fun z => A z*θ (forceVector z)) := by
  intro φ b p
  obtain ⟨K,k,v⟩ := mark_bound a c M
  obtain ⟨L,l,w⟩ := phi_bound b p
  have f := test_ing u₁ (a.mul (r.continuous.comp force_ct)) b
  have m := normK_pos T M
  have o (n) := pick_eq u₁ A θ φ n
  have g (n) (t) (i : t∈Icc 0 1) (z) :=
    pick_dist u₁ (X:=stressField u₁ n t) (Y:=z) a b r.continuous k v l w
      (show (0:ℝ)≤2 by norm_num) (fun y => (abs_sub _ _).trans
        (by linarith only [d (unwrap (stressField u₁ n t) y),d (unwrap z y)])) n i
  have u : WeakZero (fun n t => pick u₁ A θ φ (stressField u₁ n t) n t) := by
    apply stress_test v₁ (L₀:=pick u₁ A θ φ) (D:=normK T M*(K*(2*L)))
      (E:=(amp T M*(K*(2*L)))^2)
      (fun n => (f n).congr (o n)) (fun z => h _ (weighted_ct r.continuous b z) (weighted_per θ p z))
    · intro n t i z
      exact (g _ _ i z).trans (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity))
    · intro n t i z
      have y := pow_le_pow_left₀ (abs_nonneg _) (g n t i z) 2
      simp only [sq_abs,mul_pow,Real.sq_sqrt ((ps n).speed_bounds t).1] at y
      exact y.trans (le_of_eq (by ring))
    · intro z ε j
      let η := ε/(normK T M*K*L+1)
      have a₀ : 0<η := by unfold η;positivity
      obtain ⟨δ,j₁,g₁⟩ := Metric.uniformContinuous_iff.mp r η a₀
      refine ⟨δ/12,by positivity,?_⟩
      intro n t i X Y hx hy
      have h₀ (y) : |θ (unwrap X y)-θ (unwrap Y y)|≤η := by
        rw [←Real.dist_eq]
        apply le_of_lt
        apply g₁
        apply (unwrap_dist X Y y).trans_lt
        linarith only [dist_triangle_right X Y z,hx,hy]
      apply (pick_dist u₁ a b r.continuous k v l w a₀.le h₀ n i).trans_lt
      apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans_lt
      have e : (normK T M*K*L+1)*η=ε := mul_div_cancel₀ _ (by positivity)
      linarith only [e,a₀]
  refine ⟨f,fun s i => (u.sets s i).congr' (Eventually.of_forall fun n => ?_)⟩
  exact integral_congr_ae (ae_restrict_of_ae (o n).symm)
end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.unwrap_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.unwrap_period
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.unwrap_dist
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.scalar_read
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.recover
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.weighted_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.weighted_per
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.pick_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.pick_dist
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.Vanish.weight
