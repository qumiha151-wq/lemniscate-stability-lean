import LengthGrowth.LongChords.TransportAction

/-! # Square estimates from the local dissipation inequality -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor
variable {R₀ W₁ W₂ : ℝ → ℝ}

structure Band (K m : ℝ) (R₀ : ℝ → ℝ) : Prop where
  large : 1≤K
  mass : m∈Icc (1/K) K
  range : ∀ x,R₀ x^2∈Icc (1/K) (2*K)

theorem finite_band (w : Axis c K ε m) : Band K m w.root := by
  have b := w.large
  have a := zero_lt_one.trans_le b
  refine ⟨b,⟨(div_le_iff₀ a).mpr ?_,w.upper⟩,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ w.mass).mp w.lower
  intro x
  have p := w.ps x
  have d : 1/w.square x≤K := w.margin x
  have j : w.square x≤2*K^2 := by
    have i := pow_le_pow_left₀ (abs_nonneg _) (w.ebd x) 2
    have h := pow_le_pow_left₀ (abs_nonneg _) (w.boundP x) 2
    rw [sq_abs] at i h
    change w.energy x^2+w.p x^2≤_
    linarith only [i,h]
  have l : (1/K)^2≤w.square x := by
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    have v := (div_le_iff₀ p).mp d
    nlinarith only [v,mul_le_mul_of_nonneg_left (show K≤K^2 from by nlinarith) p.le]
  have e : (w.root x^2)^2=w.square x := (pow_mul (w.root x) 2 2).symm.trans (w.root_four x)
  exact ⟨le_of_sq_le_sq (l.trans_eq e.symm) (by positivity),
    le_of_sq_le_sq (e.trans_le (j.trans (by nlinarith))) (by positivity)⟩

theorem limiting_band (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : t∈Icc 0 1) (h : t∈active ps) :
    Band (bound c M) (m₁ t) (limitRoot m₁ Y₁ Y₂ t) := by
  obtain ⟨j,v,D,p⟩ := active_pick i h
  have a := (v₁.subsequence v).paired (r₁:=fun _ => t) (D:=D) i
    (fun _ => i) tendsto_const_nhds p
  have b (n) := finite_band (frameAt u₁ first (j n) t i)
  refine ⟨(b 0).large,
    isClosed_Icc.mem_of_tendsto a.sample.mass (Eventually.of_forall fun n => (b n).mass),?_⟩
  intro x
  have u : limitRoot m₁ Y₁ Y₂ t x=limitRoot m₁ Y₁ Y₂ t (trim x) := by
    simp only [limitRoot,magnitude,limit1,limit2,clipped,trim_eq (trim_mem x)]
  rw [u]
  exact isClosed_Icc.mem_of_tendsto ((a.sample.root.uniform.tendsto_at (trim_mem x)).pow 2)
    (Eventually.of_forall fun n => (b n).range _)

theorem Band.pos (i : Band K m R₀) : 0<K := zero_lt_one.trans_le i.large
theorem Band.mpos (i : Band K m R₀) : 0<m := (one_div_pos.mpr i.pos).trans_le i.mass.1
theorem Band.recip (i : Band K m R₀) : 1/m≤K := by
  rw [div_le_iff₀ i.mpos,mul_comm]
  exact (div_le_iff₀ i.pos).mp i.mass.1

theorem Band.fact (i : Band K m R₀) (x) :
    1/density m R₀ x∈Icc (mean/K^2) (2*mean*K^2) := by
  have e : 1/density m R₀ x=mean*(R₀ x^2*(1/m)) := by
    rw [density,one_div,inv_div]
    ring
  have y : 1/K≤1/m := one_div_le_one_div_of_le i.mpos i.mass.2
  rw [e]
  have b := i.pos
  have g := cycle.mean_pos
  obtain ⟨l,r⟩ := i.range x
  constructor
  · refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (mul_le_mul l y (by positivity) (by positivity)) g.le)
    ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul r i.recip (one_div_pos.mpr i.mpos).le (by positivity)) g.le) (le_of_eq ?_)
  ring
end Balance
end Material
end Recovery

end

/-! ## The weighted square bounds of the stress derivative and force -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor
variable {R₀ W₁ W₂ : ℝ → ℝ}

def diffSq (W₁ W₂ : ℝ → ℝ) (x) := deriv W₁ x^2+deriv W₂ x^2
def response (m : ℝ) (R₀ W₁ : ℝ → ℝ) (x) := (-3*(1/density m R₀ x))*deriv W₁ x
def driftPrice (K B : ℝ) := K^2/mean*B
def forcePrice (K B : ℝ) := 18*mean*K^2*B

theorem projection (h : x^2+y^2=1) (u v : ℝ) :
    u^2+v^2≤(3/2)*(u*x+v*y)^2+3*(v*x-u*y)^2 := by
  have a : u^2+v^2=(u*x+v*y)^2+(v*x-u*y)^2 := by
    linear_combination -(u^2+v^2)*h
  rw [a]
  linarith only [sq_nonneg (u*x+v*y),sq_nonneg (v*x-u*y)]

theorem energy_lower (p : Sharp m α R₀ W₁ W₂ L₁) (x) :
    (1/density m R₀ x)*diffSq W₁ W₂ x ≤ squareCost m R₀ W₁ W₂ x :=
  mul_le_mul_of_nonneg_left (projection (unit p.data p.root_eq x) _ _)
    (one_div_pos.mpr (density_pos p.data x)).le

theorem response_sq (a : Data m R₀ W₁ W₂) (e : Phase.AC2 1 f) :
    Phase.Sq 1 (response m R₀ f) := by
  have i : Continuous (fun x => -3*(1/density m R₀ x)) :=
    continuous_const.mul (continuous_const.div (density_ct a) (fun x => (density_pos a x).ne'))
  refine ⟨e.sq.1.continuousOn_mul i.continuousOn,?_⟩
  simp only [response,mul_pow (-3*(1/_):ℝ) _]
  exact e.sq.2.continuousOn_mul (i.pow 2).continuousOn

theorem response_point (p : Sharp m α R₀ W₁ W₂ L₁) (k : Band K m R₀) (x) :
    response m R₀ W₁ x^2+response m R₀ W₂ x^2≤
      18*mean*K^2*squareCost m R₀ W₁ W₂ x := by
  have e : response m R₀ W₁ x^2+response m R₀ W₂ x^2=
      9*(1/density m R₀ x)*((1/density m R₀ x)*diffSq W₁ W₂ x) := by
    unfold response diffSq
    ring
  have d := density_pos p.data x
  have g := cycle.mean_pos
  rw [e]
  apply mul_le_mul _ (energy_lower p x) (by unfold diffSq;positivity) (by positivity)
  linarith only [(k.fact x).2]

theorem budget (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁) :
    α*total (squareCost m R₀ W₁ W₂)≤B := by
  have h := p.bound (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  have e : field (fun _ => 1)=1 := by ext;exact field_eq continuousOn_const _
  have k : L₁ 1≤B := (le_abs_self _).trans (by simpa using v.bound 1)
  simpa only [pair_const,one_mul,e] using h.trans (e.symm ▸ k : L₁ (field (fun _ => 1))≤B)

theorem paid {D : ℝ} (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁) (l : 0≤D)
    (a : IntervalIntegrable f volume 0 1)
    (h : ∀ x,f x≤D*squareCost m R₀ W₁ W₂ x) :
    α*total f≤D*B := by
  have e : total f≤D*total (squareCost m R₀ W₁ W₂) := by
    rw [total,total,←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one a (p.integrable.const_mul _) (fun x _ => h x)
  refine (mul_le_mul_of_nonneg_left e p.speed.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (budget p v) l

theorem gradient_price (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁)
    (k : Band K m R₀) : α*total (diffSq W₁ W₂)≤driftPrice K B := by
  have g := cycle.mean_pos
  have u := k.pos
  apply paid (D:=K^2/mean) p v (by positivity) (p.first.2.add p.second.2)
  intro x
  have y := (mul_le_mul_of_nonneg_right (k.fact x).1
    (show 0≤diffSq W₁ W₂ x by unfold diffSq;positivity)).trans (energy_lower p x)
  field_simp at y ⊢
  exact y

theorem response_price (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁)
    (k : Band K m R₀) :
    α*total (fun x => response m R₀ W₁ x^2+response m R₀ W₂ x^2)≤forcePrice K B := by
  have g := cycle.mean_pos
  exact paid p v (by positivity) ((response_sq p.data p.first).2.add (response_sq p.data p.second).2)
    (response_point p k)
end Balance
end Material
end Recovery

end

/-! ## A uniform square bound for the force, including zero clock speed -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor
variable {R₀ W₁ W₂ : ℝ → ℝ}

def forcePart (m α : ℝ) (R₀ W₁ : ℝ → ℝ) (x) := α*response m R₀ W₁ x
def forceAt (m₁ τ : ℝ → ℝ) (Y₁ Y₂ U : ℝ → ℝ → ℝ) (t) :=
  forcePart (m₁ t) (deriv τ t) (limitRoot m₁ Y₁ Y₂ t) (U t)

theorem force_identity (m₁ τ : ℝ → ℝ) (Y₁ Y₂ U : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t) :
    pair φ (forceAt m₁ τ Y₁ Y₂ U t)=residualWork m₁ τ Y₁ Y₂ U φ t := by
  rw [residualWork,workAt,pair,pair,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold forceAt forcePart response testWeight density
  dsimp only
  rw [one_div,inv_div]
  ring

theorem single_response (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁)
    (k : Band K m R₀) (j : AxisChoice J f W₁ W₂) :
    Phase.Sq 1 (response m R₀ f) ∧
    α*total (fun x => response m R₀ f x^2)≤forcePrice K B := by
  have a := response_sq p.data p.first
  have b := response_sq p.data p.second
  have e := response_price p v k
  unfold total at e
  rw [intervalIntegral.integral_add a.2 b.2,mul_add] at e
  have q (g : ℝ → ℝ) : 0≤α*(∫ x in (0:ℝ)..1,g x^2) :=
    mul_nonneg p.speed.le (intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _))
  rcases j with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨a,(le_add_of_nonneg_right (q _)).trans e⟩
  exact ⟨b,(le_add_of_nonneg_left (q _)).trans e⟩

def Affordable (K B : ℝ) (f : ℝ → ℝ) :=
  Phase.Sq 1 f ∧ total (fun x => f x^2)≤B*forcePrice K B

theorem force_budget (p : Sharp m α R₀ W₁ W₂ L₁) (v : Positive B L₁)
    (k : Band K m R₀) (j : AxisChoice J f W₁ W₂) (i : α≤B) :
    Affordable K B (forcePart m α R₀ f) := by
  obtain ⟨a,h⟩ := single_response p v k j
  have c := cycle.mean_pos
  have z := p.speed
  have b := z.le.trans i
  refine ⟨⟨a.1.const_mul _,?_⟩,?_⟩
  · simp only [forcePart,mul_pow α]
    exact a.2.const_mul _
  simp only [total,forcePart,mul_pow α,intervalIntegral.integral_const_mul,pow_two α,mul_assoc α α]
  exact (mul_le_mul_of_nonneg_left h z.le).trans
    (mul_le_mul_of_nonneg_right i (by unfold forcePrice;positivity))

theorem affordable (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) :
    ∀ᵐ t ∂clockVol,Affordable (bound c M) (T+M^2) (forceAt m₁ τ Y₁ Y₂ U t) := by
  filter_upwards [dissipation v₁ d,v₁.clock.speed_range,v₁.clock.supported,on_clock] with t h k l i
  rcases k.1.eq_or_lt with e|e
  · have g := cycle.mean_pos
    rw [show forceAt m₁ τ Y₁ Y₂ U t=fun _ => 0 from funext fun x => by rw [forceAt,forcePart,←e,zero_mul]]
    refine ⟨Phase.Sq.of_cont continuousOn_const,?_⟩
    have b := k.1.trans k.2
    simp only [total,zero_pow (by decide : 2≠0),intervalIntegral.integral_zero]
    unfold forcePrice
    positivity
  have a : AxisChoice J (U t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) := by
    rcases j with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨y,rfl⟩
    exact .inr ⟨y,rfl⟩
  exact force_budget (h e) (d.positive t) (limiting_band v₁ i (l e)) a k.2
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.finite_band
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.limiting_band
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Band.pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Band.mpos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Band.recip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Band.fact
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.projection
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.energy_lower
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.response_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.response_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.paid
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.gradient_price
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.response_price
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.force_identity
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.single_response
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.force_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.affordable
