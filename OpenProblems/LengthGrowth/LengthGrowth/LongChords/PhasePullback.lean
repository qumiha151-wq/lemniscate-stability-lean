import LengthGrowth.LongChords.PhaseDescent

/-! # Substitution and the two-time pairing identity in phase coordinates -/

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

theorem circle_bounded (p : 0<P) (i : Continuous φ) (l : Function.Periodic φ P) :
    ∃ K : NNReal,∀ x,‖φ x‖₊≤K := by
  obtain ⟨x,_,k⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 P).Nonempty from ⟨0,le_rfl,p.le⟩) i.norm.continuousOn
  refine ⟨‖φ x‖₊,fun y => ?_⟩
  obtain ⟨s,e,q⟩ := l.exists_mem_Ico p y 0
  rw [zero_add] at e
  rw [q]
  exact NNReal.coe_le_coe.mp (k (Ico_subset_Icc_self e))

theorem periodic_lip (p : 0<P) (i : ContDiff ℝ 1 φ) (l : Function.Periodic φ P) :
    ∃ K : NNReal,LipschitzWith K φ := by
  have b : Function.Periodic (deriv φ) P := by
    intro x
    rw [←deriv_comp_add_const φ P x,show (fun y => φ (y+P))=φ from funext l]
  obtain ⟨K,e⟩ := circle_bounded p (i.continuous_deriv le_rfl) b
  exact ⟨K,lipschitzWith_of_nnnorm_deriv_le (i.differentiable (by decide)) e⟩

theorem primitive_lip (p : 0<P) (i : Continuous φ) (l : Function.Periodic φ P) :
    ∃ K : NNReal,LipschitzWith K (prim φ) := by
  obtain ⟨K,e⟩ := circle_bounded p i l
  refine ⟨K,lipschitzWith_of_nnnorm_deriv_le (fun x => (prime i x).differentiableAt) ?_⟩
  intro x
  rw [(prime i x).deriv]
  exact e _

def pulled (φ A₀ : ℝ → ℝ) (x) := prim φ (A₀ x)

theorem Gauge.pull (w : Gauge P D A₀ n₀) (i : Continuous φ) (l : Function.Periodic φ P) :
    AbsolutelyContinuousOnInterval (pulled φ A₀) 0 1 ∧
    deriv (pulled φ A₀)=ᵐ[clockVol] fun x => φ (A₀ x)*n₀ x := by
  obtain ⟨_,k⟩ := primitive_lip w.period i l
  refine ⟨(k.comp w.lip).lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  filter_upwards [w.ae,ae_restrict_of_ae (LocAC.lip w.lip).ae] with x e j
  exact ((prime i (A₀ x)).comp x (e ▸ j.hasDerivAt : HasDerivAt A₀ (n₀ x) x)).deriv

theorem Gauge.pull_total (w : Gauge P D A₀ n₀) (i : Continuous φ) (l : Function.Periodic φ P) :
    total (fun x => φ (A₀ x)*n₀ x)=∫ x in 0..P,φ x := by
  obtain ⟨a,e⟩ := w.pull i l
  rw [integral_one,←integral_congr_ae e,←integral_one,total,a.integral_deriv_eq_sub,
    pulled,pulled,show A₀ 1=A₀ 0+P by simpa using w.jump 0,prim,prim,
    intervalIntegral.integral_interval_sub_left (i.intervalIntegrable _ _) (i.intervalIntegrable _ _),
    l.intervalIntegral_add_eq _ 0,zero_add]

def loadTest (φ A₀ n₀ : ℝ → ℝ) (x) := φ (A₀ x)*n₀ x

theorem Follows.observe (h : Follows C K A₀ n₀ X) (w : Gauge P D A₀ n₀)
    (i : Continuous φ) (l : Function.Periodic φ P) :
    Phase.pair P φ (flatten A₀ X)=pair (loadTest φ A₀ n₀) X := by
  rw [Phase.pair,←w.pull_total (φ:=fun x => φ x*flatten A₀ X x)
    (i.mul (h.reparam w).continuous) (l.mul (h.period w)),total,pair]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [h.read w x,loadTest]
  ring

end Balance
end Material
end Recovery

end

/-! ## The exact two-time pairing after change of coordinates -/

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

theorem Gauge.square (w : Gauge P D A₀ n₀) : Phase.Sq 1 n₀ := by
  obtain ⟨a,rfl⟩ := w.value
  have e : Phase.Sq 1 (deriv (positionOf n₀ a)) := by
    have h := w.lip
    refine ⟨w.ac.intervalIntegrable_deriv,bounded_int ((measurable_deriv _).pow_const 2)
      (K:=(D.toNNReal:ℝ)^2) ?_⟩
    intro x
    rw [abs_pow,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz h) _
  refine ⟨w.loc 0 1,e.2.congr_ae ?_⟩
  rw [uIoc_of_le zero_le_one]
  exact w.ae.mono fun _ u => congrArg (·^2) u

theorem Gauge.pull_parts (w : Gauge P D A₀ n₀) (i : Continuous φ) (l : Function.Periodic φ P)
    (q : AbsolutelyContinuousOnInterval X 0 1) (r : Periodic X) :
    pair (loadTest φ A₀ n₀) X=X 0*(∫ t in 0..P,φ t)-pair (deriv X) (pulled φ A₀) := by
  obtain ⟨a,e⟩ := w.pull i l
  have b : pair (loadTest φ A₀ n₀) X=pair X (deriv (pulled φ A₀)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    exact e.mono fun x h => by simp only [h,loadTest];exact mul_comm _ _
  have k : pulled φ A₀ 1-pulled φ A₀ 0=∫ t in 0..P,φ t := by
    rw [←a.integral_deriv_eq_sub,←w.pull_total i l,total]
    apply intervalIntegral.integral_congr_ae_restrict
    rwa [uIoc_of_le zero_le_one]
  rw [b,pair,pair,q.integral_mul_deriv_eq_deriv_mul a,bdry r,←mul_sub,k]

theorem pull_difference (w : Gauge P D A₀ n₀) (v : Gauge P D A₄ n₄)
    (h : Follows C K A₀ n₀ X) (g : Follows C K A₄ n₄ X₄)
    (i : Continuous φ) (l : Function.Periodic φ P) :
    Phase.pair P φ (flatten A₄ X₄)-Phase.pair P φ (flatten A₀ X)=
      pair (loadTest φ A₀ n₀) X₄-pair (loadTest φ A₀ n₀) X-
      pair (deriv X₄) (fun x => pulled φ A₄ x-pulled φ A₀ x) := by
  have u := LocAC.lip g.lip 0 1
  have z (f : ℝ → ℝ) (j : Continuous f) :
      IntervalIntegrable (fun x => deriv X₄ x*pulled φ f x) volume 0 1 :=
    u.intervalIntegrable_deriv.mul_continuousOn ((prim_cont i).comp j).continuousOn
  have b : pair (deriv X₄) (fun x => pulled φ A₄ x-pulled φ A₀ x)=
      pair (deriv X₄) (pulled φ A₄)-pair (deriv X₄) (pulled φ A₀) := by
    simp only [pair,mul_sub,intervalIntegral.integral_sub (z _ v.cont) (z _ w.cont)]
  rw [h.observe w i l,g.observe v i l,v.pull_parts i l u g.loop,w.pull_parts i l u g.loop,b]
  ring

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.periodic_lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.primitive_lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.pull
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.pull_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Follows.observe
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.square
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.pull_parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pull_difference
