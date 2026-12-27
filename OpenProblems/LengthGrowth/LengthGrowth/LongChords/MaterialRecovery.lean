import LengthGrowth.LongChords.LengthInputs

/-! # Uniform recovery of the original lengths from the phase realization -/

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

/-- The original profile and its physical realization, with the change of label fixed. -/
structure Run (u₁ : Batch ps c C) (P H : ℝ) (τ m₁ ρ : ℝ → ℝ)
    (ν : ℝ → Field → ℝ) (Y₁ Y₂ U₁ U₂ : ℝ → ℝ → ℝ)
    (W W₀ : ℝ → (ℝ → ℝ) → ℝ) (Z₄ : ℝ → Phase.Slice P) : Prop where
  prof : Profile u₁ P τ m₁ Y₁ Y₂
  dist : Distribution u₁ τ m₁ ν
  phase : PhysicalPhase ps P (bound c M) H τ m₁ ρ U₁ U₂ W W₀ Z₄
  first : U₁=inPhase m₁ τ ν Y₁ Y₂ Y₁
  second : U₂=inPhase m₁ τ ν Y₁ Y₂ Y₂

def location (m₁ τ ρ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  physical ρ (potential m₁ τ ν Y₁ Y₂)
def speed (m₁ ρ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  physical ρ (densityAt m₁ Y₁ Y₂)
def restore (m₁ τ ρ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ U : ℝ → ℝ → ℝ) :=
  Phase.Pullback.pull (location m₁ τ ρ ν Y₁ Y₂) (physical ρ U)

theorem joint_of_lip {A : ℝ → ℝ → ℝ}
    (c : ∀ x,ContinuousOn (fun t => A t x) (Icc a b))
    (u : ∀ t∈Icc a b,LipschitzWith D.toNNReal (A t)) :
    Phase.Pullback.Joint a b A := by
  rintro ⟨t,x⟩ k
  have d := (continuous_snd.continuousWithinAt (s:=Icc a b ×ˢ Icc (0:ℝ) 1) (x:=(t,x)))
  have s := (c x).comp continuousOn_fst (s:=Icc a b ×ˢ Icc (0:ℝ) 1) (fun _ i => i.1)
  have l : Tendsto (fun z : ℝ × ℝ => (D.toNNReal:ℝ)*dist z.2 x+dist (A z.1 x) (A t x))
      (𝓝[Icc a b ×ˢ Icc (0:ℝ) 1] (t,x)) (𝓝 0) := by
    have e := (d.dist (tendsto_const_nhds (x:=x))).const_mul (D.toNNReal:ℝ)
    simpa only [Function.comp_apply,dist_self,mul_zero,add_zero] using!
      e.add ((s (t,x) k).dist (tendsto_const_nhds (x:=A t x)))
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ l
  filter_upwards [self_mem_nhdsWithin] with z i
  exact (dist_triangle _ (A z.1 x) _).trans (add_le_add ((u z.1 i.1).dist_le_mul _ _) le_rfl)


namespace Run
variable (run₁ : Run u₁ P H τ m₁ ρ ν Y₁ Y₂ U₁ U₂ W W₀ Z₄)
include run₁


theorem inverse_cont : ContinuousOn ρ (Ioo 0 T) := by
  have u : ContinuousOn (Phase.Transport.inverse (m₁ 0) (T+m₁ 0-m₁ 1)
      (effectiveMass P ρ U₁ U₂)) (Ioo 0 T) :=
    ((continuousOn_const.add continuousOn_id).sub run₁.phase.mass_cont).div_const _
  exact u.congr (fun _ k => (run₁.phase.inverse_eq k).symm)

theorem joint (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) :
    Phase.Pullback.Joint a b (location m₁ τ ρ ν Y₁ Y₂) := by
  have sub : Icc a b ⊆ Ioo 0 T := Icc_subset_Ioo i.1 j.2
  have f := run₁.phase.select
  apply joint_of_lip (D:=densityBound M C)
  · exact fun x => (time_potential run₁.prof run₁.dist x).comp (run₁.inverse_cont.mono sub)
      (fun _ k => f.within (sub k))
  exact fun _ k => (scale_gauge run₁.prof run₁.dist (f.within (sub k))).lip

theorem maps :
    ∀ᵐ t,t∈Ioo 0 T → CoordinateMap P (bound c M) (effectiveMass P ρ U₁ U₂ t)
      (location m₁ τ ρ ν Y₁ Y₂ t) (speed m₁ ρ Y₁ Y₂ t)
      (physical ρ U₁ t) (physical ρ U₂ t) := by
  have w := run₁.phase.select
  filter_upwards [w.pull (interior_exact run₁.prof run₁.dist)] with t l h
  have v := w.within h
  have a := run₁.phase.agreement v
  rw [w.right _ (Ioo_subset_Icc_self h)] at a
  rw [a,run₁.first,run₁.second]
  exact build_map (l h v).2.2

end Run
end LengthLimit

end Balance
end Material
end Recovery

end

/-! ## The same lift, motions and realized material positions -/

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

namespace Run
variable (run₁ : Run u₁ P H τ m₁ ρ ν Y₁ Y₂ U₁ U₂ W W₀ Z₄)
include run₁


theorem common (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    let X := physical ρ U₁
    let V := physical ρ U₂
    let K := bound c M
    ∃ G₀ : Set ℝ,Realization a b K H ρ X V Z₄ G₀ ∧
      Phase.Pullback.Change P (jacLower K) (1/rootLower K) a b G₀ (location m₁ τ ρ ν Y₁ Y₂)
        (speed m₁ ρ Y₁ Y₂) (Phase.Pullback.gradient X) (Phase.Pullback.gradient V)
        (effectiveMass P ρ U₁ U₂) ∧
      (∀ t∈G₀,Differentiable ℝ (X t)) ∧ (∀ t∈G₀,Differentiable ℝ (V t)) := by
  intro X V K
  let A := location m₁ τ ρ ν Y₁ Y₂
  let J := speed m₁ ρ Y₁ Y₂
  let G := days a b K H τ m₁ ρ U₁ U₂ Z₄
  let R (t) := CoordinateMap P K (effectiveMass P ρ U₁ U₂ t) (A t) (J t) (X t) (V t)
  have z := run₁.phase.on_interval i j e
  have v : ∀ᵐ t,t∈Ioo a b → t∈G ∩ {t | R t} := by
    filter_upwards [z.motion.clock.full,run₁.maps] with t h l y
    exact ⟨h y,l (Icc_subset_Ioo i.1 j.2 (Ioo_subset_Icc_self y))⟩
  have p := run₁.phase.phase.pos
  refine ⟨_,trim_realization z inter_subset_left v,
    ⟨⟨jac_pos p,run₁.joint i j,?_⟩,run₁.prof.positive,one_div_pos.mpr (root_pos p),
      ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  · exact fun _ l => (show R _ from l.2).change
  · exact fun _ l => (show R _ from l.2).cx
  · exact fun _ l => (show R _ from l.2).px
  · exact fun _ l => (show R _ from l.2).cy
  · exact fun _ l => (show R _ from l.2).py
  · exact fun _ l => (show R _ from l.2).size
  · exact fun _ l => (show R _ from l.2).jac
  · exact fun _ l => (show R _ from l.2).dx
  exact fun _ l => (show R _ from l.2).dy

theorem material_data (i : a∈Ioo 0 T) (j : b∈Ioo 0 T)
    {J : Projection} {Y U : ℝ → ℝ → ℝ} (v : Converge ps (u₁.pos J) C Y)
    (q : ∀ s∈inside T τ,∀ x,U s (potential m₁ τ ν Y₁ Y₂ s x)=lift Y s x)
    (l : G₀ ⊆ Ioo a b) :
    Phase.Pullback.regular a b (restore m₁ τ ρ ν Y₁ Y₂ U) ∧
      Phase.Pullback.Uniform a b G₀ (u₁.pos J) (restore m₁ τ ρ ν Y₁ Y₂ U) := by
  let F := effectiveMass P ρ U₁ U₂
  let X := restore m₁ τ ρ ν Y₁ Y₂ U
  have m : ∀ᵐ s,s∈Ioo 0 1 → 0<deriv τ s → τ s∈Ioo 0 T → F (τ s)=m₁ s :=
    Eventually.of_forall fun _ s _ y => run₁.phase.agreement ⟨Ioo_subset_Icc_self s,y⟩
  have u : ∀ t∈Ioo 0 T,∀ x∈Icc (0:ℝ) 3,
      X t x=Y (Phase.Transport.inverse (m₁ 0) (T+m₁ 0-m₁ 1) F t) x := by
    intro t h x k
    rw [show Phase.Transport.inverse _ _ F t=ρ t from run₁.phase.inverse_eq h]
    have s := run₁.phase.select.within h
    exact (q _ s x).trans (lift_eq v s.1 k)
  have d := run₁.phase.mass_cont
  have z := run₁.phase.clocks.positions d m (F:=u₁.pos J) i.1 j.2 v.1 u v.2.1
  refine ⟨run₁.phase.clocks.regular d m i.1 j.2 v.1 u,?_,?_⟩
  · intro x h
    have k : x∈Icc (0:ℝ) 3 := Icc_subset_Icc le_rfl (by norm_num) h
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε o
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp z ε o] with n g t y
    exact g (t,x) ⟨y,k⟩
  intro t h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε o
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp z ε o] with n g x y
  exact g (t,x) ⟨Ioo_subset_Icc_self (l h),y⟩

end Run
end LengthLimit

end Balance
end Material
end Recovery

end

/-! ## Recovery of material profiles from the same phase realization -/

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

namespace Run
variable (run₁ : Run u₁ P H τ m₁ ρ ν Y₁ Y₂ U₁ U₂ W W₀ Z₄)
include run₁


theorem profiles (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) :
    let X := restore m₁ τ ρ ν Y₁ Y₂ U₁
    let V := restore m₁ τ ρ ν Y₁ Y₂ U₂
    RecoveryLimit.Pair a b (allowance c C M) (fun n => scale (k₁ n)) (fun n => (ps n).energy)
      (fun n => (ps n).loss) (effectiveMass P ρ U₁ U₂)
      (u₁.pos Geometry.first) (u₁.rate Geometry.first) (u₁.dual Geometry.first)
      (u₁.pos Geometry.second) (u₁.rate Geometry.second) (u₁.dual Geometry.second)
      X V (Phase.Pullback.gradient X) (Phase.Pullback.gradient V) ∧
    EqOn (fun t => Phase.Pullback.measured X V t/mean) (effectiveLength P ρ U₁ U₂) (Icc a b) := by
  obtain ⟨G,z,chg,dx,dy⟩ := run₁.common i j e
  obtain ⟨cx,ux⟩ := run₁.material_data (U:=U₁) i j run₁.prof.one
    (fun s h x => by rw [run₁.first]; exact ((reparametrize run₁.prof run₁.dist h).1 x).1)
    z.motion.clock.good
  obtain ⟨cy,uy⟩ := run₁.material_data (U:=U₂) i j run₁.prof.two
    (fun s h x => by rw [run₁.second]; exact ((reparametrize run₁.prof run₁.dist h).1 x).2)
    z.motion.clock.good
  obtain ⟨f,g,l⟩ := Phase.Pullback.profiles z.motion z.tests chg dx dy z.annulus z.bending
    z.length cx cy ux uy
  exact ⟨⟨slab u₁ Geometry.first i j e run₁.phase,slab u₁ Geometry.second i j e run₁.phase,f,g⟩,l⟩

theorem length (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (e : a<b) (v : IsCompact G₀)
    (s : G₀⊆Ioo a b) :
    TendstoUniformlyOn (fun n => (ps n).size) (effectiveLength P ρ U₁ U₂) atTop G₀ := by
  obtain ⟨w,l⟩ := run₁.profiles i j e
  exact (w.original_length v s cycle.mean_pos (fun n t h =>
    wave u₁ n ((Icc_subset_Icc i.1.le j.2.le) (Ioo_subset_Icc_self (s h))))).congr_right
      (l.mono (s.trans Ioo_subset_Icc_self))

end Run
end LengthLimit
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.inverse_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.maps
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.common
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.material_data
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.profiles
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.Run.length
