import LengthGrowth.LongChords.SimultaneousMotion

/-! # Exact variation and the periodic adjoint of a chord -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def crossTest (A₁ : ℝ → ℝ → ℝ → ℝ) :=
  Continuous (fun z : (ℝ × ℝ) × ℝ => A₁ z.1.1 z.1.2 z.2) ∧ ∀ s t,Periodic (A₁ s t)

theorem crossTest.ct (a : crossTest A₁) (s t) : Continuous (A₁ s t) :=
  a.1.comp ((continuous_const (y:=(s,t))).prodMk continuous_id)

theorem crossTest.cap (a : crossTest A₁) :
    ∃ D : ℝ,0≤D ∧ ∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,∀ x∈Icc (0:ℝ) 1,|A₁ s t x|≤D := by
  obtain ⟨K,b⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn
    a.1.continuousOn (s:=((Icc (0:ℝ) 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1))
  exact ⟨|K|,abs_nonneg _,fun s i t j x l =>
    ((Real.norm_eq_abs _).symm.trans_le (b ((s,t),x) ⟨⟨i,j⟩,l⟩)).trans (le_abs_self _)⟩

theorem crossTest.uniform (a : crossTest A₁) (s) :
    TendstoUniformlyOn (A₁ s) (A₁ s s) (𝓝 s) (Icc 0 1) := by
  have k : Continuous (fun t => field (A₁ s t)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have v : Continuous (fun z : ℝ × Icc (0:ℝ) 1 => ((s,z.1),(z.2:ℝ))) :=
      (continuous_const.prodMk continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact (a.1.comp v).congr (fun z => (field_eq (a.ct s z.1).continuousOn z.2).symm)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendsto_nhds.mp (k.tendsto s) ε e] with t h
  intro x i
  let y : Icc (0:ℝ) 1 := ⟨x,i⟩
  have r : dist (field (A₁ s s) y) (field (A₁ s t) y)≤dist (field (A₁ s s)) (field (A₁ s t)) :=
    ContinuousMap.dist_apply_le_dist y
  rw [field_eq (a.ct _ _).continuousOn,field_eq (a.ct _ _).continuousOn] at r
  exact r.trans_lt ((dist_comm _ _).trans_lt h)

def pairDiff (A₁ : ℝ → ℝ → ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (s t) :=
  pair (A₁ s t) (Y t)-pair (A₁ s t) (Y s)

theorem crossTest.variation (a : crossTest A₁) (v : Trace C K B m₁ ν Y U) :
    ∃ D : ℝ,∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,|pairDiff A₁ Y s t|≤D*|t-s| := by
  obtain ⟨D,p,k⟩ := a.cap
  exact ⟨allowance C K B*D,fun s i t j => v.increment (a.ct s t) (a.2 s t) p (k s i t j) i j⟩
end Balance
end Material
end Recovery

end

/-! ## Exact increment identities give the clock derivative -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

structure Increment (Y₁ Y₂ : ℝ → ℝ → ℝ) (D₁ : ℝ → ℝ)
    (A₁ A₂ : ℝ → ℝ → ℝ → ℝ) : Prop where
  one : crossTest A₁
  two : crossTest A₂
  exact_step : ∀ s t,D₁ t-D₁ s=pairDiff A₁ Y₁ s t+pairDiff A₂ Y₂ s t

theorem Increment.ac (i : Increment Y₁ Y₂ D₁ A₁ A₂) (a : Trace C K B m₁ ν Y₁ U₁)
    (b : Trace C K B m₁ ν Y₂ U₂) : AbsolutelyContinuousOnInterval D₁ 0 1 := by
  obtain ⟨H,p⟩ := i.one.variation a
  obtain ⟨L,k⟩ := i.two.variation b
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=(H+L).toNNReal)
  rw [uIcc_of_le zero_le_one]
  apply LipschitzOnWith.of_dist_le_mul
  intro t j s e
  rw [Real.dist_eq,Real.dist_eq,i.exact_step]
  apply (abs_add_le _ _).trans
  apply (add_le_add (p s e t j) (k s e t j)).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)

theorem Increment.derivative (i : Increment Y₁ Y₂ D₁ A₁ A₂) (a : Trace C K B m₁ ν Y₁ U₁)
    (b : Trace C K B m₁ ν Y₂ U₂) (x : AtTime C K B m₁ ν Y₁ U₁ s)
    (y : AtTime C K B m₁ ν Y₂ U₂ s) :
    HasDerivAt D₁ (actingAt m₁ ν Y₁ U₁ (A₁ s s) s+actingAt m₁ ν Y₂ U₂ (A₂ s s) s) s := by
  have r := a.vary x (i.one.ct s) (i.one.2 s) (i.one.uniform s)
  have l := b.vary y (i.two.ct s) (i.two.2 s) (i.two.uniform s)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (r.add l).congr'
  exact Eventually.of_forall fun t => by rw [slope_def_field,i.exact_step,add_div];rfl
end Balance
end Material
end Recovery

end

/-! ## Two-point differentiation of regularized chord phase -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def shell (κ a b : ℝ) := √(√(a^2+b^2+κ^2))
def sensitivity (κ a b : ℝ) := a/(2*shell κ a b^3)
def coeff (κ a b x y : ℝ) :=
  (x+a)/((shell κ x y+shell κ a b)*(shell κ x y^2+shell κ a b^2))

theorem shell_pos (k : 0<κ) (a b) : 0<shell κ a b := by unfold shell; positivity

theorem shell_sq (κ a b) : shell κ a b^2=√(a^2+b^2+κ^2) := Real.sq_sqrt (by positivity)
theorem shell_pow (κ a b) : shell κ a b^4=a^2+b^2+κ^2 := by
  rw [show 4=2*2 by decide,pow_mul,shell_sq,Real.sq_sqrt (by positivity)]

theorem flip_shell (κ a b) : shell κ a b=shell κ b a := by
  unfold shell
  rw [add_comm (a^2)]

theorem coeff_diag (k : 0<κ) (a b) : coeff κ a b a b=sensitivity κ a b := by
  have := shell_pos k a b
  unfold coeff sensitivity
  field_simp
  ring

theorem shell_step (k : 0<κ) (a b x y) :
    shell κ x y-shell κ a b=coeff κ a b x y*(x-a)+coeff κ b a y x*(y-b) := by
  have := shell_pos k a b
  have i := shell_pos k x y
  unfold coeff
  rw [flip_shell κ y x,flip_shell κ b a]
  field_simp
  linear_combination shell_pow κ x y-shell_pow κ a b

theorem shell_cont {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (a : Continuous f) (b : Continuous g) (κ) : Continuous (fun z => shell κ (f z) (g z)) :=
  (((a.pow 2).add (b.pow 2)).add continuous_const).sqrt.sqrt

theorem coeff_cont {E : Type*} [TopologicalSpace E] {f g p q : E → ℝ} (k : 0<κ)
    (a : Continuous f) (b : Continuous g) (c : Continuous p) (d : Continuous q) :
    Continuous (fun z => coeff κ (f z) (g z) (p z) (q z)) := by
  have l := shell_cont a b κ
  have r := shell_cont c d κ
  apply (c.add a).div ((r.add l).mul ((r.pow 2).add (l.pow 2)))
  intro z
  have := shell_pos k (f z) (g z)
  have i := shell_pos k (p z) (q z)
  exact ne_of_gt (mul_pos (add_pos i this) (add_pos (sq_pos_of_pos i) (sq_pos_of_pos this)))

end Balance
end Material
end Recovery

end

/-! ## The periodic adjoint of a chord -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def adj (h : ℝ) (f : ℝ → ℝ) (x) := (f (x-h)-f x)/h

theorem adj_cont (a : Continuous f) (h) : Continuous (adj h f) :=
  ((a.comp (continuous_id.sub continuous_const)).sub a).div_const _

theorem adj_loop (a : Periodic f) (h) : Periodic (adj h f) := by
  intro x
  unfold adj
  rw [show x+1-h=x-h+1 by ring,a _,a _]

theorem shift_pair (u : Periodic f)
    (v : Periodic X) (h : ℝ) :
    (∫ x in (0:ℝ)..1,f (x-h)*X x)=(∫ x in (0:ℝ)..1,f x*X (x+h)) := by
  let g := fun x => f (x-h)*X x
  have p : Function.Periodic g 1 := by
    intro x
    simp only [g,show x+1-h=x-h+1 by ring,u _,v _]
  have r := p.intervalIntegral_add_eq h 0
  rw [zero_add,add_comm h 1] at r
  have l := intervalIntegral.integral_comp_add_right g h (a:=0) (b:=1)
  rw [zero_add,r] at l
  simp only [g,add_sub_cancel_right] at l
  exact l.symm

theorem adj_pair (a : Continuous f) (b : Continuous X) (u : Periodic f)
    (v : Periodic X) (h : ℝ) : pair (adj h f) X=pair f (secant h X) := by
  have e : Continuous (fun x => f (x-h)*X x) :=
    (a.comp (continuous_id.sub continuous_const)).mul b
  have k : Continuous (fun x => f x*X (x+h)) :=
    a.mul (b.comp (continuous_id.add continuous_const))
  have d : IntervalIntegrable (fun x => f x*X x) volume 0 1 := (a.mul b).intervalIntegrable (μ:=volume) 0 1
  simp only [pair,adj,secant,div_mul_eq_mul_div,←mul_div_assoc,sub_mul,mul_sub]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (e.intervalIntegrable _ _) d,
    intervalIntegral.integral_sub (k.intervalIntegrable _ _) d,shift_pair u v]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.crossTest.ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.crossTest.cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.crossTest.uniform
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.crossTest.variation
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Increment.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Increment.derivative
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_pow
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flip_shell
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.coeff_diag
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.coeff_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shift_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_pair
