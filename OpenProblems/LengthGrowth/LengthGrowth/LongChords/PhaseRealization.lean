import LengthGrowth.LongChords.PhysicalObservations

/-! # Realization of the physical evolution and energy tests -/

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

def Probes (P : ℝ) (Y U : ℝ → ℝ → ℝ) (E₀ : ℝ → ℝ) (G₀ : Set ℝ) :=
  ∀ t∈G₀,Phase.Sq P (U t) ∧ Phase.normSq P (U t)≤E₀ t ∧
    Reads P Y t (fun f => Phase.pair P f (U t))

theorem probes_estimate (p : 0<P) (i : Phase.Time.Clock a b G₀ E₀ N₀)
    (h : Probes P Y U E₀ G₀) (k : Phase.Sq P φ)
    (e : s∈Icc a b) (j : t∈Icc a b) (l : s≤t)
    (q : AbsolutelyContinuousOnInterval (obs P φ Y) s t) :
    (Phase.pair P φ (Y t)-Phase.pair P φ (Y s))^2≤
      |t-s| * |N₀ t-N₀ s| * Phase.normSq P φ := by
  have u := (i.interval e j).const_mul (Phase.normSq P φ)
  have y : 0≤Phase.normSq P φ := by rw [←rms_sq p];exact sq_nonneg _
  have r : ∀ᵐ x ∂volume.restrict (Ioc s t),deriv (obs P φ Y) x^2≤Phase.normSq P φ*E₀ x := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_of_ae i.full,ae_restrict_mem measurableSet_Ioo] with x g v
    obtain ⟨b,d,c⟩ := h x (g ⟨e.1.trans_lt v.1,v.2.trans_le j.2⟩)
    have z : deriv (obs P φ Y) x=_ := (c _ k).deriv
    rw [z]
    exact (obs_sq p k b).trans (mul_le_mul_of_nonneg_left d y)
  apply (integral_square_barrier l q u r).trans
  rw [intervalIntegral.integral_const_mul,←i.inc _ e _ j,
    abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr (i.mon e j l))]
  exact le_of_eq (by ring)

theorem ClockPosition.path (path : ClockPosition T P H τ Y W)
    (w : Selection T τ ρ) (u : Icc a b⊆Ioo 0 T)
    (i : Phase.Time.Clock a b G₀ E₀ N₀)
    (h : Probes P (physical ρ Y) U E₀ G₀) :
    Phase.Time.Path P a b G₀ N₀ (physical ρ Y) U := by
  refine ⟨fun _ j => (path.space _ (w.within (u j))).2.2,?_,?_,fun _ j => (h _ j).1,
    fun _ j => (h _ j).2.2⟩
  · intro s k
    have a := (path.space _ (w.within (u (Ioo_subset_Icc_self (i.good k))))).2.1
    simpa only [physical,zero_add] using a 0
  intro s e t j
  obtain ⟨F,d⟩ := dense_period path.period
  apply rms_from_tests path.period d (path.physical_sq w (u e)) (path.physical_sq w (u j))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  intro n
  have v : Phase.Sq P (F n) := circle_sq (d.1 n).1.continuous
  rcases le_total s t with k|k
  · exact probes_estimate path.period i h v e j k (path.absolute w (u e) (u j) v)
  rw [sub_sq_comm,abs_sub_comm t,abs_sub_comm (N₀ t)]
  exact probes_estimate path.period i h v j e k (path.absolute w (u j) (u e) v)

end Balance
end Material
end Recovery

end

/-! ## All inputs to the energy identity on a physical subinterval -/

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

open Phase.Time (Motion Regular Annulus Admissible)
def days (a b K H : ℝ) (τ m₁ ρ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (Z₄ : ℝ → Phase.Slice P) : Set ℝ :=
  {t | t∈Ioo a b ∧ PhysicalRow K H τ m₁ ρ Y₁ Y₂ t (Z₄ t)}

structure Realization (a b K H : ℝ) (ρ : ℝ → ℝ) (X V : ℝ → ℝ → ℝ)
    (Z₄ : ℝ → Phase.Slice P) (G₀ : Set ℝ) : Prop where
  motion : Motion a b mean G₀ (costClock H ρ) (account a H ρ) Z₄ X V
  tests : Regular a b G₀ (costClock H ρ) Z₄ X V
  annulus : Annulus G₀ Z₄ (1/√(2*K)) (1/rootLower K)
  bending : Admissible G₀ (costClock H ρ) Z₄ 0 1
  length : Admissible G₀ (costClock H ρ) Z₄ 1 (2*K)

theorem ClockedPhase.realize (z : ClockedPhase T P K H τ m₁ Y₁ Y₂ W W₀)
    (w : Selection T τ ρ)
    (q : ∀ᵐ t,t∈Ioo 0 T → PhysicalRow K H τ m₁ ρ Y₁ Y₂ t (Z₄ t))
    (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    Realization a b K H ρ (physical ρ Y₁) (physical ρ Y₂) Z₄ (days a b K H τ m₁ ρ Y₁ Y₂ Z₄) := by
  let G := days a b K H τ m₁ ρ Y₁ Y₂ Z₄
  have sub : Icc a b⊆Ioo 0 T := Icc_subset_Ioo i.1 j.2
  have k : G⊆Ioo a b := fun _ h => h.1
  have l : ∀ᵐ t,t∈Ioo a b → t∈G := q.mono fun _ h u => ⟨u,h (sub (Ioo_subset_Icc_self u))⟩
  have r := w.clock z.one.cap e k l
  have m (t) (x : t∈G) : PhysicalRow K H τ m₁ ρ Y₁ Y₂ t (Z₄ t) := x.2
  have u (t) (x : t∈G) := (m t x).law.first.test _ (m t x).cost
  have v (t) (x : t∈G) := (m t x).law.second.test _ (m t x).cost
  have p := z.pos
  refine ⟨⟨r,cycle.mean_pos,z.one.path w sub r ?_,z.two.path w sub r ?_,?_,?_⟩,
    ⟨fun x _ => (z.one.continuous w x).mono sub,fun x _ => (z.two.continuous w x).mono sub,
      fun t x => (u t x).1,fun t x => (v t x).1⟩,
    ⟨by positivity,fun t x s _ => ((m t x).law.radius s).1⟩,
    ⟨le_rfl,fun _ _ _ _ => by simp,fun t x => (u t x).2.1,fun t x => (v t x).2.1⟩,
    ⟨zero_le_one,fun t x s _ => by rw [one_mul];exact ((m t x).law.radius s).2,
      fun t x => (u t x).2.2,fun t x => (v t x).2.2⟩⟩
  · intro t x
    have g := m t x
    exact ⟨g.law.first.sq,le_of_mul_le_mul_left (g.law.first.control.trans g.cost) g.pos,g.one⟩
  · intro t x
    have g := m t x
    exact ⟨g.law.second.sq,le_of_mul_le_mul_left (g.law.second.control.trans g.cost) g.pos,g.two⟩
  · exact fun t x => Eventually.of_forall fun y _ => congrFun (m t x).law.first.slope y
  exact fun t x => Eventually.of_forall fun y _ => congrFun (m t x).law.second.slope y

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.probes_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.path
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockedPhase.realize
