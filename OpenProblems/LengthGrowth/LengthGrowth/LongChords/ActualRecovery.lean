import LengthGrowth.LongChords.StressFloor

/-! # Recover the actual length and both full stress components -/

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

open Frenet Oscillation.Rotor Planar
variable {R₀ W₁ W₂ A₀ n₀ : ℝ → ℝ} {ρ : ℝ → ℝ}
  {U₁ U₂ F₁ F₂ : ℝ → ℝ → ℝ} {W W₀ : ℝ → (ℝ → ℝ) → ℝ}
  {H : ℝ} {Z₄ : ℝ → Phase.Slice P} {G₀ : Set ℝ}

namespace LengthLimit

def StressLimit (u₁ : Batch ps c C) (X V : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (G : Set ℝ) :=
  TendstoUniformlyOn (fun n t => err (u₁.raw first n t) (u₁.raw second n t)
    (fun x => m t*invX (deriv (X t) x) (deriv (V t) x))
    (fun x => m t*invY (deriv (X t) x) (deriv (V t) x))) (fun _ => 0) atTop G

namespace Run
variable (run₁ : Run u₁ P H τ m₁ ρ ν Y₁ Y₂ U₁ U₂ W W₀ Z₄)
include run₁

theorem full_stress (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) (v : IsCompact G₀)
    (s : G₀⊆Ioo a b) :
    StressLimit u₁ (restore m₁ τ ρ ν Y₁ Y₂ U₁) (restore m₁ τ ρ ν Y₁ Y₂ U₂)
      (effectiveMass P ρ U₁ U₂) G₀ := by
  obtain ⟨w,_⟩ := run₁.profiles i j e
  have p : 0<floorSq (bound c M) := by
    have l := run₁.phase.phase.pos
    unfold floorSq
    positivity
  have a n t (k : t∈G₀) :=
    actual_inverse u₁ n (Ioo_subset_Icc_self (Icc_subset_Ioo i.1 j.2 (Ioo_subset_Icc_self (s k))))
  refine w.full_stress v s p ((live_convergence u₁ i j e run₁.phase).mono
    (s.trans Ioo_subset_Icc_self)) (Eventually.of_forall fun n t k => (a n t k).1)
    (Eventually.of_forall fun n t k => (a n t k).2) ?_
  intro t k
  have h := w.x.spatial t (s k)
  have l := w.y.spatial t (s k)
  refine inverse_sq p ⟨h,l⟩ (measurable_deriv _) (measurable_deriv _) ?_ _
  apply keep_floor ⟨h,l⟩ (fun n => (a n t k).2.v) _ ((w.vector v s).tendsto_at k)
  intro n
  filter_upwards [(a n t k).2.law] with x d
  exact d.1

end Run
end LengthLimit
end Balance
end Material
end Recovery

end

/-! ## Integrated and instantaneous dissipation on interior intervals -/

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

open Frenet Oscillation.Rotor Planar
variable {R₀ W₁ W₂ A₀ n₀ : ℝ → ℝ} {ρ : ℝ → ℝ}
  {U₁ U₂ F₁ F₂ : ℝ → ℝ → ℝ} {W W₀ : ℝ → (ℝ → ℝ) → ℝ}
  {H : ℝ} {Z₄ : ℝ → Phase.Slice P} {G₀ : Set ℝ}

namespace LengthLimit

theorem drop_eq (p : Flow T K M) (i : 0<s) (j : s≤t) :
    (∫ x in s..t,p.loss x)=p.energy s-p.energy t := by
  have k := Material.physical_loss p.flow i j K (fun _ => 1)
  simp only [Phase.Transport.loss,one_mul,intervalIntegral.integral_neg,
    (Material.falling p.flow i j p.zoom).1.integral_deriv_eq_sub,neg_sub] at k
  exact k.symm

theorem short_intervals (z : PhysicalPhase ps P K H τ m₁ ρ U₁ U₂ W W₀ Z₄)
    (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) {δ : ℝ} (d : 0<δ) :
    ∃ η : ℝ,0<η ∧ ∀ᶠ n in atTop,∀ s∈Icc a b,∀ t∈Icc a b,s≤t → t-s≤η →
      (∫ x in s..t,(ps n).loss x)<δ := by
  have u := isCompact_Icc.uniformContinuousOn_of_continuous
    (z.mass_cont.mono (Icc_subset_Ioo i.1 j.2))
  have r : 0<δ/3 := by positivity
  obtain ⟨η,w,m⟩ := Metric.uniformContinuousOn_iff.mp u _ r
  refine ⟨η/2,half_pos w,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (z.convergence i j e).2.1 _ r] with n h
  intro s p t q l k
  have g := m t q s p (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)];exact k.trans_lt (half_lt_self w))
  have v := h s p
  have y := h t q
  rw [Real.dist_eq] at g v y
  rw [drop_eq _ (i.1.trans_le p.1) l]
  linarith only [(abs_lt.mp v).1,(abs_lt.mp y).2,(abs_lt.mp g).1]

theorem small_force (u₁ : Batch ps c C) (z : PhysicalPhase ps P K H τ m₁ ρ U₁ U₂ W W₀ Z₄)
    (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) (v : IsCompact G₀) (s : G₀⊆Ioo a b) :
    TendstoUniformlyOn (fun n t => scale (k₁ n)^2*(ps n).loss t) (fun _ => 0) atTop G₀ := by
  have w := slab u₁ first i j e z
  exact compact_uniform v fun _ h _ l _ k => (w.reindex k).toRegime.last (s h) l

end LengthLimit
end Balance
end Material
end Recovery

end

/-! ## Original length, expansion and the full stress on one subsequence -/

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

open Frenet Oscillation.Rotor Planar
variable {R₀ W₁ W₂ A₀ n₀ : ℝ → ℝ} {ρ : ℝ → ℝ}
  {U₁ U₂ F₁ F₂ : ℝ → ℝ → ℝ} {W W₀ : ℝ → (ℝ → ℝ) → ℝ}
  {H : ℝ} {Z₄ : ℝ → Phase.Slice P} {G₀ : Set ℝ}

namespace LengthLimit

/-- LengthRecovery.md (1), and recovery of both unmodified stress components. -/
theorem actual_recovery (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    let U := inPhase m₁ τ ν Y₁ Y₂
    let w := clockRate m₁ τ ν Y₁ Y₂
    ∃ ρ,∃ Z₄ : ℝ → Phase.Slice P,
    PhysicalPhase ps P (bound c M) (budgetAt (bound c M) (T+M^2))
      τ m₁ ρ (U Y₁) (U Y₂) (w Y₁ (loadOne m₁ τ Y₁ Y₂)) (w Y₂ (loadTwo m₁ τ Y₁ Y₂)) Z₄ ∧
    let L := effectiveLength P ρ (U Y₁) (U Y₂)
    (∀ᵐ t,t∈Ioo 0 T → HasDerivAt L (3*(Z₄ t).expansion) t) ∧
    ∀ a∈Ioo 0 T,∀ b∈Ioo 0 T,a<b →
      AbsolutelyContinuousOnInterval L a b ∧ StrictMonoOn L (Icc a b) ∧
      TendstoUniformlyOn (fun n => (ps n).size) L atTop (Icc a b) ∧
      StressLimit u₁ (restore m₁ τ ρ ν Y₁ Y₂ (U Y₁)) (restore m₁ τ ρ ν Y₁ Y₂ (U Y₂))
        (effectiveMass P ρ (U Y₁) (U Y₂)) (Icc a b) := by
  obtain ⟨ρ,Z,z⟩ := get_physical v₁ d
  have r := Run.mk v₁ d z rfl rfl
  refine ⟨ρ,Z,z,?_,?_⟩
  · filter_upwards [z.energies] with t h k
    exact (h k).2.2.2
  intro a i b j e
  obtain ⟨a₀,ha,ha'⟩ := exists_between i.1
  obtain ⟨b₀,hb,hb'⟩ := exists_between j.2
  have g := z.balances i j e
  have x : a₀∈Ioo 0 T := ⟨ha,ha'.trans i.2⟩
  have y : b₀∈Ioo 0 T := ⟨j.1.trans hb,hb'⟩
  have l := ha'.trans (e.trans hb)
  have k := Icc_subset_Ioo ha' hb
  exact ⟨g.2.1.1,g.2.2.2.1,r.length x y l isCompact_Icc k,r.full_stress x y l isCompact_Icc k⟩

end LengthLimit
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.full_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.short_intervals
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.small_force
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.actual_recovery
