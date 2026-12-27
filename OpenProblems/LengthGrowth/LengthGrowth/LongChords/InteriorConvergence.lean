import LengthGrowth.LongChords.InteriorEnergy

/-! # Physical energy, length, fourth root bounds and loss convergence -/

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

theorem by_intervals {p : ℝ → Prop} (h : IsOpen I₀)
    (v : ∀ a∈I₀,∀ b∈I₀,a<b → ∀ᵐ t,t∈Ioo a b → p t) :
    ∀ᵐ t,t∈I₀ → p t := by
  have u (a b : ℚ) : ∀ᵐ t : ℝ,(a:ℝ)∈I₀ → (b:ℝ)∈I₀ → t∈Ioo (a:ℝ) b → p t := by
    by_cases k : (a:ℝ)∈I₀ ∧ (b:ℝ)∈I₀ ∧ (a:ℝ)<b
    · exact (v _ k.1 _ k.2.1 k.2.2).mono fun _ z _ _ => z
    exact Eventually.of_forall fun _ i j l => (k ⟨i,j,l.1.trans l.2⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (u a)] with t r i
  obtain ⟨a,b,k,g,l⟩ := rational_cover h i
  exact r a b k g l

namespace PhysicalPhase
variable (run₁ : PhysicalPhase ps P K H τ m₁ ρ Y₁ Y₂ W W₀ Z₄)
include run₁

theorem no_stop : ∀ᵐ s,s∈inside T τ → 0<deriv τ s := by
  apply by_intervals (inside_open run₁.select.scale)
  intro a i b j k
  have e := run₁.link.strict i j k
  have m := run₁.link.no_stop i.2 j.2 e.le (run₁.balances i.2 j.2 e).1.1
  rw [run₁.link.left i.1 i.2,run₁.link.left j.1 j.2] at m
  exact m.mono fun _ h t => h (Ioo_subset_Ioc_self t)

theorem strict : StrictMonoOn τ (inside T τ) := run₁.link.strict

theorem unique (r : s∈inside T τ) : ρ (τ s)=s := by
  apply run₁.strict.injOn (run₁.select.within r.2) r
  exact run₁.select.right _ (Ioo_subset_Icc_self r.2)

theorem inverse_eq (i : t∈Ioo 0 T) :
    Phase.Transport.inverse (m₁ 0) (T+m₁ 0-m₁ 1) (effectiveMass P ρ Y₁ Y₂) t=ρ t := by
  have h := run₁.link.left (run₁.select.val _) (run₁.select.within i).2
  rwa [run₁.select.right _ (Ioo_subset_Icc_self i)] at h

theorem energies : ∀ᵐ t,t∈Ioo 0 T →
    effectiveMass P ρ Y₁ Y₂ t=(Z₄ t).mass ∧ effectiveLength P ρ Y₁ Y₂ t=(Z₄ t).size/mean ∧
    HasDerivAt (effectiveMass P ρ Y₁ Y₂) (-3*mean*(Z₄ t).diss) t ∧
    HasDerivAt (effectiveLength P ρ Y₁ Y₂) (3*(Z₄ t).expansion) t := by
  apply by_intervals isOpen_Ioo
  intro a i b j k
  have u := run₁.on_interval i j k
  obtain ⟨_,o,l,_⟩ := u.motion.physical u.tests u.annulus u.bending u.length
  filter_upwards [o.2.2,l.2.2,u.motion.clock.full] with t r h v g
  exact ⟨o.2.1 (v g),l.2.1 (v g),r g,h g⟩

theorem differential_bound : ∀ᵐ t,t∈Ioo 0 T →
    24*mean/25*(effectiveMass P ρ Y₁ Y₂ t)^5/P^6≤ -deriv (effectiveMass P ρ Y₁ Y₂) t := by
  filter_upwards [run₁.energies] with t h i
  obtain ⟨a,_,b,_⟩ := h i
  have p := run₁.phase.one.period
  rw [a,b.deriv,div_le_iff₀ (by positivity : 0<P^6)]
  linarith only [mul_le_mul_of_nonneg_left (Z₄ t).coercive cycle.mean_pos.le]

theorem fourth (i : t∈Ioo 0 T) :
    effectiveMass P ρ Y₁ Y₂ t≤(25/(96*mean))^((1:ℝ)/4)*P^((3:ℝ)/2)*t^(-(1:ℝ)/4) :=
  Phase.Time.fourth_root cycle.mean_pos i.1 fun _ h =>
    (run₁.balances ⟨h.1,h.2.trans i.2⟩ i h.2).2.2.2.2

end PhysicalPhase

end Balance
end Material
end Recovery

end

/-! ## Physical convergence of energy, clock and dissipation measures -/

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

theorem parametrization (cl : Clocks ps τ m₁) :
    Phase.Transport.Parametrization T τ (fun n => (ps n).phys) (fun n => (ps n).time) :=
  ⟨cl.physical,fun n _ h => (ps n).range (Ioo_subset_Icc_self h),
    fun n _ h => (ps n).left (Ioo_subset_Icc_self h)⟩

theorem energy_read (ps : ∀ n,Flow T (k₁ n) M) (n) {t} (i : t∈Ioo 0 T) :
    (ps n).clockEnergy ((ps n).time t)=(ps n).energy t := by
  rw [Flow.clockEnergy,(ps n).left (Ioo_subset_Icc_self i)]

def PhysicalConvergence (ps : ∀ n,Flow T (k₁ n) M) (ρ F : ℝ → ℝ) (a b : ℝ) :=
  TendstoUniformlyOn (fun n => (ps n).time) ρ atTop (Icc a b) ∧
  TendstoUniformlyOn (fun n => (ps n).energy) F atTop (Icc a b) ∧
  ∀ f : ℝ → ℝ,ContinuousOn f (Icc a b) →
    Tendsto (fun n => ∫ t in a..b,f t*(ps n).loss t) atTop (𝓝 (Phase.Transport.loss a b F f))

namespace PhysicalPhase
variable (run₁ : PhysicalPhase ps P K H τ m₁ ρ Y₁ Y₂ W W₀ Z₄)
include run₁

theorem convergence (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    PhysicalConvergence ps ρ (effectiveMass P ρ Y₁ Y₂) a b := by
  have h := run₁.link.physical_convergence (parametrization run₁.clocks) i j e.le run₁.clocks.energy
    (E:=fun n => (ps n).energy) (fun n _ g => energy_read ps n g) cycle.mean_pos
    (run₁.balances i j e).2.2.2.2 (fun n => Material.falling (ps n).flow i.1 e.le (ps n).zoom)
  obtain ⟨_,_,c,u,l⟩ := h
  refine ⟨?_,u,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at c ⊢
    intro ε r
    filter_upwards [c ε r] with n b'
    intro x k
    rw [←run₁.inverse_eq (show x∈Ioo 0 T from Icc_subset_Ioo i.1 j.2 k)]
    exact b' x k
  intro f g
  apply (l f g).congr'
  exact Eventually.of_forall fun n => Material.physical_loss (ps n).flow i.1 e.le _ _

theorem space_time (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    let G := days a b K H τ m₁ ρ Y₁ Y₂ Z₄
    let X := physical ρ Y₁
    let V := physical ρ Y₂
    Phase.Time.DerivativeTrace P a b G X (Phase.Time.TX Z₄) ∧
    Phase.Time.DerivativeTrace P a b G V (Phase.Time.TY Z₄) ∧
    ∀ t∈Icc a b,∀ᵐ x ∂volume.restrict (Ioc 0 P),
      Phase.Time.speedAt X V t x∈Icc (1/√(2*K)) (1/rootLower K) := by
  have q := run₁.on_interval i j e
  obtain ⟨u,v⟩ := q.motion.strong q.tests
  exact ⟨u,v,(q.motion.physical q.tests q.annulus q.bending q.length).1⟩

end PhysicalPhase

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.no_stop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.energies
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.differential_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.fourth
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.PhysicalPhase.space_time
