import LengthGrowth.LongChords.PhaseRealization

/-! # The energy at every interior time fixes the inverse clock -/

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

structure PhysicalPhase (ps : ∀ n,Flow T (k₁ n) M) (P K H : ℝ) (τ m₁ ρ : ℝ → ℝ)
    (Y₁ Y₂ : ℝ → ℝ → ℝ) (W W₀ : ℝ → (ℝ → ℝ) → ℝ) (Z₄ : ℝ → Phase.Slice P) : Prop where
  clocks : Clocks ps τ m₁
  phase : ClockedPhase T P K H τ m₁ Y₁ Y₂ W W₀
  select : Selection T τ ρ
  rows : ∀ᵐ t,t∈Ioo 0 T → PhysicalRow K H τ m₁ ρ Y₁ Y₂ t (Z₄ t)

theorem get_physical (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    let U := inPhase m₁ τ ν Y₁ Y₂
    let w := clockRate m₁ τ ν Y₁ Y₂
    ∃ ρ,∃ Z₄ : ℝ → Phase.Slice P,PhysicalPhase ps P (bound c M) (budgetAt (bound c M) (T+M^2))
      τ m₁ ρ (U Y₁) (U Y₂) (w Y₁ (loadOne m₁ τ Y₁ Y₂)) (w Y₂ (loadTwo m₁ τ Y₁ Y₂)) Z₄ := by
  have h := clocked_phase v₁ d
  obtain ⟨r,y⟩ := select_clock v₁.clock.scale
  obtain ⟨Z₄,q⟩ := h.choose_rows y
  exact ⟨r,Z₄,v₁.clock,h,y,q⟩

def effectiveMass (P : ℝ) (ρ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  actualMass P (physical ρ Y₁) (physical ρ Y₂)
def effectiveLength (P : ℝ) (ρ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  actualLength P mean (physical ρ Y₁) (physical ρ Y₂)

namespace PhysicalPhase
variable (run₁ : PhysicalPhase ps P K H τ m₁ ρ Y₁ Y₂ W W₀ Z₄)
include run₁

theorem on_interval (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    Realization a b K H ρ (physical ρ Y₁) (physical ρ Y₂) Z₄ (days a b K H τ m₁ ρ Y₁ Y₂ Z₄) :=
  run₁.phase.realize run₁.select run₁.rows i j e

theorem balances (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    let G := days a b K H τ m₁ ρ Y₁ Y₂ Z₄
    let F := effectiveMass P ρ Y₁ Y₂
    let L := effectiveLength P ρ Y₁ Y₂
    Phase.Time.Trace a b G (fun t => m₁ (ρ t)) (fun t => -3*mean*(Z₄ t).diss) F ∧
    Phase.Time.Trace a b G (fun t => (Z₄ t).size/mean) (fun t => 3*(Z₄ t).expansion) L ∧
    StrictAntiOn F (Icc a b) ∧ StrictMonoOn L (Icc a b) ∧ Energy P mean a b F := by
  have u := run₁.on_interval i j e
  obtain ⟨_,h,q⟩ := u.motion.physical u.tests u.annulus u.bending u.length
  exact ⟨⟨h.1,fun _ k => (h.2.1 k).trans k.2.law.mass,h.2.2⟩,q⟩

theorem mass_cont : ContinuousOn (effectiveMass P ρ Y₁ Y₂) (Ioo 0 T) := by
  intro t i
  obtain ⟨a,p,q⟩ := exists_between i.1
  obtain ⟨b,u,v⟩ := exists_between i.2
  have y := (run₁.balances ⟨p,q.trans i.2⟩ ⟨i.1.trans u,v⟩ (q.trans u)).1.1
  exact (y.continuousOn.continuousAt
    (mem_of_superset (Icc_mem_nhds q u) Icc_subset_uIcc)).continuousWithinAt

theorem drop : AntitoneOn m₁ (Icc 0 1) :=
  fun _ i _ j e => le_of_tendsto_of_tendsto' (run₁.clocks.energy.tendsto_at j)
    (run₁.clocks.energy.tendsto_at i) (fun n => (ps n).drop i j e)

theorem agreement (r : s∈inside T τ) : effectiveMass P ρ Y₁ Y₂ (τ s)=m₁ s := by
  have p := r.2.1
  have q := r.2.2
  have h (a b) (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) (k : τ s∈Icc a b) :
      let G := days a b K H τ m₁ ρ Y₁ Y₂ Z₄
      (𝓝[G] (τ s)).NeBot ∧
      Tendsto (fun t => m₁ (ρ t)) (𝓝[G] (τ s)) (𝓝 (effectiveMass P ρ Y₁ Y₂ (τ s))) := by
    have u := (run₁.on_interval i j e).motion.clock
    have l := (run₁.balances i j e).1
    refine ⟨mem_closure_iff_nhdsWithin_neBot.mp (u.dense k),?_⟩
    apply ((run₁.mass_cont _ r.2).tendsto.mono_left (nhdsWithin_mono _ (u.good.trans
      (Ioo_subset_Ioo i.1.le j.2.le)))).congr'
    filter_upwards [self_mem_nhdsWithin] with t m
    exact l.2.1 m
  apply le_antisymm
  · obtain ⟨b,a,j⟩ := exists_between q
    obtain ⟨n,y⟩ := h _ _ r.2 ⟨p.trans a,j⟩ a (left_mem_Icc.mpr a.le)
    apply le_of_tendsto y
    filter_upwards [self_mem_nhdsWithin] with t k
    have g : τ s<t := k.1.1
    apply run₁.drop r.1 (run₁.select.val _)
    by_contra! d
    have u := run₁.select.right _ (show t∈Icc 0 T from ⟨(p.trans g).le,(k.1.2.trans j).le⟩)
    exact g.not_ge (u.symm.trans_le (run₁.select.scale.ordered (run₁.select.val _) r.1 d.le))
  obtain ⟨a,i,k⟩ := exists_between p
  obtain ⟨n,y⟩ := h _ _ ⟨i,k.trans q⟩ r.2 k (right_mem_Icc.mpr k.le)
  apply ge_of_tendsto y
  filter_upwards [self_mem_nhdsWithin] with t l
  have u : t∈Icc 0 T := ⟨(i.trans l.1.1).le,(l.1.2.trans q).le⟩
  exact run₁.drop (run₁.select.val _) r.1 (run₁.select.lt u r.1 l.1.2).le

theorem link : Link T (T+m₁ 0-m₁ 1) τ m₁ (effectiveMass P ρ Y₁ Y₂) :=
  ⟨run₁.select.scale,run₁.select.scale.span.trans_le run₁.clocks.span_low,run₁.clocks.ac,run₁.clocks.law,
    run₁.mass_cont,Eventually.of_forall fun _ i _ j => run₁.agreement ⟨Ioo_subset_Icc_self i,j⟩⟩

end PhysicalPhase

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.get_physical
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.balances
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.agreement
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.link
