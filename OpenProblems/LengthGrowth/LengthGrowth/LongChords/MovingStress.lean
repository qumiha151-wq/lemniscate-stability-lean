import LengthGrowth.LongChords.StressInversion

/-! # Recovery of both original stress components on moving time slices -/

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
namespace Frenet
variable {K : ℝ}
open Planar
def floorSq (K : ℝ) := (1/K)^2/(2*K^2)

namespace Axis
variable {w z₀ : Axis c K ε m}

def raw (w : Axis c K ε m) (x : ℝ) := w.energy x*w.T x+w.p x*w.N x

structure Aligned (w z₀ : Axis c K ε m) : Prop where
  same : z₀.u=w.u
  moment : z₀.p=w.p
  tangent : ∀ x,z₀.T x= -w.N x
  normal : ∀ x,z₀.N x=w.T x
  unit : ∀ x,w.T x^2+w.N x^2=1
variable (e₀ : Aligned w z₀)
include e₀

theorem Aligned.square (x) : Planar.N (w.raw x) (z₀.raw x)=w.square x := by
  unfold raw Planar.N energy Axis.square stress2
  rw [e₀.same,e₀.moment,e₀.tangent,e₀.normal]
  linear_combination ((bend w.u x)^2+w.p x^2)*(e₀.unit x)

theorem Aligned.dual (x) : Planar.N (w.stress x) (z₀.stress x)=m^2/w.square x := by
  have a : z₀.square=w.square := by rw [Axis.square,e₀.same,e₀.moment];rfl
  have p := w.ps x
  change Planar.N (m*(w.raw x/w.square x)) (m*(z₀.raw x/z₀.square x))=_
  rw [a]
  have b := e₀.square x
  unfold Planar.N at *
  field_simp
  linear_combination m^2*b

theorem Aligned.recover (x) :
    floorSq K≤Planar.N (w.stress x) (z₀.stress x) ∧
    w.raw x=m*invX (w.stress x) (z₀.stress x) ∧
    z₀.raw x=m*invY (w.stress x) (z₀.stress x) := by
  have k := zero_lt_one.trans_le w.large
  have p := w.ps x
  have r := w.mass
  have a : z₀.square=w.square := by rw [Axis.square,e₀.same,e₀.moment];rfl
  unfold invX invY
  rw [e₀.dual]
  constructor
  · have l : 1/K≤m := (div_le_iff₀ k).mpr (by
      rw [mul_comm];exact (div_le_iff₀ r).mp w.lower)
    have d : w.square x≤2*K^2 := by
      change w.energy x^2+w.p x^2≤_
      have i := pow_le_pow_left₀ (abs_nonneg _) (w.ebd x) 2
      have j := pow_le_pow_left₀ (abs_nonneg _) (w.boundP x) 2
      rw [sq_abs] at i j
      linarith only [i,j]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) l 2) p d
  change w.raw x=m*(m*(w.raw x/w.square x)/(m^2/w.square x)) ∧
    z₀.raw x=m*(m*(z₀.raw x/z₀.square x)/(m^2/w.square x))
  rw [a]
  constructor <;> field_simp

end Axis

end Frenet
end Recovery

end

/-! ## Finite-frequency Cartesian stress data -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (i₁ : ∀ n,r₁ n∈Icc 0 1) (loss : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)
  (i : s∈Icc 0 1) (v₁ : Tendsto r₁ atTop (𝓝 s))

def grad (Y : ℝ → ℝ → ℝ) (s : ℝ) := derivWithin (Y s) (Icc 0 1)

def Matched (p : Flow T K M) (c K₀ : ℝ) (J H P Q : ℝ → ℝ → ℝ) :=
  ∀ s∈Icc 0 1,∃ w z : Frenet.Axis c K₀ (scale K) (p.mass s),
    w.Aligned z ∧ J (p.phys s)=w.stress ∧ H (p.phys s)=z.stress ∧
    P (p.phys s)=w.raw ∧ Q (p.phys s)=z.raw

theorem Matched.law {J H P Q : ℝ → ℝ → ℝ} (a : Matched p c K₀ J H P Q)
    (l : s∈Icc 0 1) (x : ℝ) :
    Frenet.floorSq K₀≤N (curve p J s x) (curve p H s x) ∧
    curve p P s x=p.mass s*invX (curve p J s x) (curve p H s x) ∧
    curve p Q s x=p.mass s*invY (curve p J s x) (curve p H s x) := by
  obtain ⟨w,z,d,g,h,e,q⟩ := a s l
  simp only [curve,g,h,e,q]
  exact d.recover x

include hi co₁ enough i₁ loss conv₁ i v₁

theorem gradient_cont : ContinuousOn (grad Y₁ s) (Icc 0 1) := by
  have r := at_moving_times hi co₁ enough i₁ loss conv₁ i v₁
  have a := bounded_samples hi co₁ enough i₁ loss
  exact r.continuousOn (Eventually.of_forall (fun n => (a.cont n).1.continuousOn)).frequently

end Material
end Recovery

end

/-! ## Uniform convergence of the original stress on moving slices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (i₁ : ∀ n,r₁ n∈Icc 0 1) (loss : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)
  (i : s∈Icc 0 1) (v₁ : Tendsto r₁ atTop (𝓝 s))

variable (cl : Clocks ps τ m₁) (a₁ : ∀ n,Matched (ps n) c K₀ (J₁ n) (J₂ n) (P n) (Q n))
include hi co₁ co₂ enough i₁ loss conv₁ conv₂ i v₁ cl a₁

theorem stress_at_moving_times :
    (∀ x∈Icc 0 1,Frenet.floorSq K₀≤N (grad Y₁ s x) (grad Y₂ s x)) ∧
    TendstoUniformlyOn (fun n => curve (ps n) (P n) (r₁ n))
      (fun x => m₁ s*invX (grad Y₁ s x) (grad Y₂ s x)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n => curve (ps n) (Q n) (r₁ n))
      (fun x => m₁ s*invY (grad Y₁ s x) (grad Y₂ s x)) atTop (Icc 0 1) := by
  have l := at_moving_times hi co₁ enough i₁ loss conv₁ i v₁
  have r := at_moving_times hi co₂ enough i₁ loss conv₂ i v₁
  have x := gradient_cont hi co₁ enough i₁ loss conv₁ i v₁
  have y := gradient_cont hi co₂ enough i₁ loss conv₂ i v₁
  have e : 0<Frenet.floorSq K₀ := by
    obtain ⟨w,_⟩ := a₁ 0 _ (i₁ 0)
    have k := zero_lt_one.trans_le w.large
    unfold Frenet.floorSq
    positivity
  have z (n) := (a₁ n).law (i₁ n)
  have mh := cl.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at mh
  have h := (cl.masses hi).tendsto_comp (mh s i)
    (tendsto_nhdsWithin_iff.mpr ⟨v₁,Eventually.of_forall i₁⟩)
  have p := stress_limit l r x y e (fun n t _ => (z n t).1) h
  refine ⟨fun _ j => gradient_minimum l r (fun n t _ => (z n t).1) j,?_,?_⟩
  · exact (show (fun n => curve (ps n) (P n) (r₁ n))=_ from
      funext fun n => funext fun t => (z n t).2.1).symm ▸ p.1
  · exact (show (fun n => curve (ps n) (Q n) (r₁ n))=_ from
      funext fun n => funext fun t => (z n t).2.2).symm ▸ p.2

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.square
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.dual
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.recover
#print axioms LengthGrowth.LongChords.Recovery.Material.Matched.law
#print axioms LengthGrowth.LongChords.Recovery.Material.gradient_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.stress_at_moving_times
