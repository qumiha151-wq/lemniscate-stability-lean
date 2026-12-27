import LengthGrowth.LongChords.DualMinima

/-! # Clipping and local error estimates at arbitrary clock speeds -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

namespace Probe

variable (q : Probe)

def read (u₁ : Batch ps c C) (n : ℕ) (t : ℝ) :=
  normalTest (movingFrame u₁ first n t) (movingFrame u₁ second n t) q.left q.right

def valueAt (u₁ : Batch ps c C) (n : ℕ) (t : ℝ) :=
  workTest u₁ q.left q.right (fun _ => 1) n t

def error (u₁ : Batch ps c C) (n : ℕ) (t : ℝ) :=
  let a := movingFrame u₁ first n t
  (∫ x,a.g x*(a.f x-q.read u₁ n t x)^2 ∂clockVol)*weights ps n t

theorem read_ct (u₁ : Batch ps c C) (n t) : Continuous (q.read u₁ n t) :=
  normal_ct _ _ q.hl.continuous q.hr.continuous

theorem cap (u₁ : Batch ps c C) :
    ∃ B : ℝ,0≤B ∧ ∀ n t x,x∈Icc (0:ℝ) 1 → |q.read u₁ n t x|≤B := by
  obtain ⟨b,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (q.hl.continuous.abs.add q.hr.continuous.abs).continuousOn
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro n t x i
  have k {K ε m : ℝ} (a : Axis c K ε m) (r : ℝ) : |r*a.N x|≤|r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (a.boundN x)
  refine (abs_add_le _ _).trans ((add_le_add (k _ _) (k _ _)).trans ?_)
  exact le_max_of_le_right ((le_norm_self _).trans (h x i))

theorem loss_eq (u₁ : Batch ps c C) (n t) :
    lossTest u₁ (fun _ => 1) n t=
      ∫ x,(movingFrame u₁ first n t).g x*(movingFrame u₁ first n t).f x^2 ∂clockVol := by
  unfold lossTest
  dsimp only
  rw [pair_const,one_mul,integral_one]

theorem expand (u₁ : Batch ps c C) (n t) :
    q.error u₁ n t = expenditure u₁ (fun _ => 1) n t - q.valueAt u₁ n t*weights ps n t := by
  let a := movingFrame u₁ first n t
  let z := q.read u₁ n t
  have i := ((a.cg.mul a.df.continuous).mul (q.read_ct u₁ n t)).intervalIntegrable 0 1 (μ:=volume)
  have j := (a.cg.mul ((q.read_ct u₁ n t).pow 2)).intervalIntegrable 0 1 (μ:=volume)
  have k := (a.cg.mul (a.df.continuous.pow 2)).intervalIntegrable 0 1 (μ:=volume)
  unfold expenditure valueAt workTest dualTest error
  dsimp only
  simp only [←sub_mul,loss_eq,pair_const,one_mul,integral_one]
  congr 1
  erw [←integral_const_mul,←integral_sub ((i.1).const_mul (2:ℝ)) j.1,
    ←integral_sub k.1 (((i.1).const_mul (2:ℝ)).sub j.1)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change a.g x*(a.f x-z x)^2=a.g x*a.f x^2-(2*(a.g x*a.f x*z x)-a.g x*z x^2)
    ring

theorem error_ct (u₁ : Batch ps c C) (n) : Continuous (q.error u₁ n) := by
  simp_rw [show q.error u₁ n=fun t => expenditure u₁ (fun _ => 1) n t-
    q.valueAt u₁ n t*weights ps n t from funext (q.expand u₁ n)]
  exact (expenditure_ct u₁ continuous_const n).sub
    ((workTest_ct u₁ q.hl.continuous q.hr.continuous continuous_const n).mul (weights_ct ps n))

theorem square_estimate {r z : ℝ} (j : 0<δ) (b : |z|≤B) :
    (r-z)^2 ≤ (1+δ)*r^2+(1+1/δ)*B^2 := by
  have k : z^2≤B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  have e := mul_le_mul_of_nonneg_left k (show 0≤1+1/δ by positivity)
  apply le_trans _ (add_le_add_right e _)
  field_simp
  linarith only [sq_nonneg (δ*r+z)]

end Probe

end Balance
end Material
end Recovery

end

/-! ## Uniform truncation of the negative work without a loss bound -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

namespace Probe
variable (q : Probe)

theorem energy_bound (u₁ : Batch ps c C) (a : 0<δ)
    (b : ∀ n t x,x∈Icc (0:ℝ) 1 → |q.read u₁ n t x|≤B) (n t) :
    q.error u₁ n t ≤ (1+δ)*expenditure u₁ (fun _ => 1) n t+
      ((1+1/δ)*B^2*bound c M)*weights ps n t := by
  let w := movingFrame u₁ first n t
  let z := q.read u₁ n t
  let R := (1+1/δ)*B^2
  have r : 0≤R := by unfold R; positivity
  have i : Integrable (fun x => w.g x*(w.f x-z x)^2) clockVol :=
    (w.cg.mul ((w.df.continuous.sub (q.read_ct u₁ n t)).pow 2)).intervalIntegrable 0 1 |>.1
  have j : Integrable (fun x => w.g x*w.f x^2) clockVol :=
    (w.cg.mul (w.df.continuous.pow 2)).intervalIntegrable 0 1 |>.1
  have k : Integrable w.g clockVol := (w.cg.intervalIntegrable 0 1).1
  have l : (∫ x,w.g x ∂clockVol)≤bound c M := by rw [←integral_one]; exact w.length
  unfold error expenditure
  dsimp only
  rw [loss_eq,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ ((ps n).speed_bounds (trim t)).1
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left l r) _)
  rw [←integral_const_mul,←integral_const_mul,←integral_add (j.const_mul (1+δ)) (k.const_mul R)]
  apply integral_mono_ae i ((j.const_mul (1+δ)).add (k.const_mul R))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change w.g x*(w.f x-z x)^2 ≤ (1+δ)*(w.g x*w.f x^2)+R*w.g x
  have e : (w.f x-z x)^2 ≤ (1+δ)*(w.f x)^2+R := square_estimate a (b n t x (Ioc_subset_Icc_self hx))
  linarith only [mul_le_mul_of_nonneg_left e (w.pg' x).le]

def approx (u₁ : Batch ps c C) (K δ : ℝ) (n : ℕ) (t : ℝ) :=
  expenditure u₁ (fun _ => 1) n t - truncate K (q.valueAt u₁ n t)*weights ps n t + δ

theorem controlled (u₁ : Batch ps c C) (h : 0<δ) :
    ∃ A : ℝ,∀ K : ℝ,A≤K → ∀ n t,q.error u₁ n t ≤ q.approx u₁ K δ n t := by
  let η := δ/(T+M^2)
  have e : 0<T+M^2 := (ps 0).span_pos.trans_le (ps 0).span_up
  have p : 0<η := div_pos h e
  obtain ⟨B,_,b⟩ := q.cap u₁
  refine ⟨(1+1/η)*B^2*bound c M,?_⟩
  intro K k n t
  have l : 0≤weights ps n t := ((ps n).speed_bounds (trim t)).1
  have s : η*expenditure u₁ (fun _ => 1) n t≤δ := by
    rw [expenditure_one]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ l).trans (ps n).span_up) p.le)
    exact (div_mul_cancel₀ _ e.ne').le
  unfold approx truncate
  rw [max_mul_of_nonneg _ _ l]
  have u := q.energy_bound u₁ p b n t
  rcases le_total (-(K)*weights ps n t) (min K (q.valueAt u₁ n t)*weights ps n t) with v|v
  · rw [max_eq_right v,q.expand]
    linarith only [mul_le_mul_of_nonneg_right (min_le_right K (q.valueAt u₁ n t)) l,h]
  rw [max_eq_left v]
  linarith only [s,mul_le_mul_of_nonneg_right k l,u]

theorem passage (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (h : 0≤K) :
    Integrable (fun t => truncate K (workLimit m₁ Y₁ Y₂ q.left q.right (fun _ => 1) t)*deriv τ t) clockVol ∧
    ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ t in S,truncate K (workTest u₁ q.left q.right (fun _ => 1) n t)*weights ps n t ∂clockVol)
        atTop (𝓝 (∫ t in S,truncate K (workLimit m₁ Y₁ Y₂ q.left q.right (fun _ => 1) t)*deriv τ t ∂clockVol)) := by
  apply v₁.clock.pass (Z₀:=fun n t => truncate K (workTest u₁ q.left q.right (fun _ => 1) n t))
    (V₀:=fun t => truncate K (workLimit m₁ Y₁ Y₂ q.left q.right (fun _ => 1) t)) (C:=K) _
    (fun n => (truncate_ct _).comp (workTest_ct u₁ (q:=fun _ => 1) q.hl.continuous q.hr.continuous continuous_const n))
  refine ⟨fun n t => (ps n).speed_bounds (trim t),fun _ _ => truncate_size h _,?_⟩
  intro t r d k o l
  have u := (v₁.subsequence o).work (q:=fun _ => 1) q.hl q.hr contDiff_const (r₁:=fun _ => t)
    tendsto_const_nhds (fun n => (ps (k n)).loss_bound d (l n))
  exact ((truncate_ct K).tendsto _).comp u

end Probe

end Balance
end Material
end Recovery

end

/-! ## Local upper bounds on the weighted projection error -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

namespace Probe

variable (q : Probe)

theorem estimate (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (l : 0<D) (p : 0<δ) :
    ∃ A : ℝ,∀ K : ℝ,A≤K → 0≤K →
      Ceiling clockVol (fun n t => D*q.error u₁ n t) (q.margin T D K δ τ m₁ Y₁ Y₂) := by
  obtain ⟨A,r⟩ := q.controlled u₁ p
  refine ⟨A,?_⟩
  intro K j k
  let a (n : ℕ) (t : ℝ) := truncate K (q.valueAt u₁ n t)*weights ps n t
  let b (t : ℝ) := truncate K (q.atLimit m₁ Y₁ Y₂ t)*deriv τ t
  have i (n) : Integrable (a n) clockVol := by
    have c : Continuous (q.valueAt u₁ n) :=
      workTest_ct u₁ q.hl.continuous q.hr.continuous continuous_const n
    exact ((((truncate_ct K).comp c).mul (weights_ct ps n)).intervalIntegrable 0 1).1
  have u (n) : Integrable (expenditure u₁ (fun _ => 1) n) clockVol :=
    ((expenditure_ct u₁ continuous_const n).intervalIntegrable 0 1).1
  have w (n) : Integrable (fun t => D*q.error u₁ n t) clockVol :=
    (((q.error_ct u₁ n).intervalIntegrable 0 1 (μ:=volume)).1).const_mul D
  have g : Integrable b clockVol := (q.passage v₁ k).1
  have h := v₁.total_limit.1
  refine ⟨w,((h.sub g).add (integrable_const δ)).const_mul D,?_⟩
  intro S s ε e
  have y := (((v₁.total_limit.2 S s).sub ((q.passage v₁ k).2 S s)).add
    (tendsto_const_nhds (x:=∫ _t in S,δ ∂clockVol))).const_mul D
  have z : Tendsto (fun n => ∫ t in S,D*q.approx u₁ K δ n t ∂clockVol)
      atTop (𝓝 (∫ t in S,q.margin T D K δ τ m₁ Y₁ Y₂ t ∂clockVol)) := by
    unfold margin
    rw [integral_const_mul]
    change Tendsto _ _ (𝓝 (D*(∫ t in S,rateLoss T m₁ τ t-b t+δ ∂clockVol)))
    erw [integral_add (h.sub g).integrableOn (integrable_const _),
      integral_sub h.integrableOn g.integrableOn]
    apply y.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only [approx]
    rw [integral_const_mul]
    change _=D*(∫ t in S,expenditure u₁ (fun _ => 1) n t-a n t+δ ∂clockVol)
    erw [integral_add ((u n).sub (i n)).integrableOn (integrable_const _),
      integral_sub (u n).integrableOn (i n).integrableOn]
    rfl
  filter_upwards [z.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))] with n h₁
  apply le_trans _ h₁.le
  apply integral_mono (w n).integrableOn
    (((((u n).sub (i n)).add (integrable_const δ)).const_mul D).integrableOn)
  exact fun t => mul_le_mul_of_nonneg_left (r _ j n t) l.le

end Probe

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.expand
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.error_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.square_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.controlled
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.passage
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.estimate
