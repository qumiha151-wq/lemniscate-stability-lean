import LengthGrowth.LongChords.MaterialRecovery

/-! # Pass the annular bound to every limiting slice and invert -/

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

def floorDefect (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := (max (√c-rad f g x) 0)^2

theorem keep_floor {Z H : ℕ → ℝ → ℝ} (u : Vec f g)
    (v : ∀ n,Vec (Z n) (H n)) (r : ∀ n,∀ᵐ x ∂volume.restrict (Ioc 0 1),c≤N (Z n x) (H n x))
    (l : Tendsto (fun n => err (Z n) (H n) f g) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1),c≤N (f x) (g x) := by
  let F := floorDefect c f g
  have a : ∀ x,0≤F x := fun _ => sq_nonneg _
  have b (n) : ∀ᵐ x ∂volume.restrict (Ioc 0 1),F x≤diff (Z n x) (H n x) (f x) (g x) := by
    filter_upwards [r n] with x h
    apply le_trans _ (radial _ _ _ _)
    change max (√c-rad f g x) 0 ^ 2≤(rad (Z n) (H n) x-rad f g x)^2
    rcases le_total (√c-rad f g x) 0 with y|y
    · rw [max_eq_right y,zero_pow (by decide : (2:ℕ)≠0)]
      exact sq_nonneg _
    rw [max_eq_left y]
    exact pow_le_pow_left₀ y (sub_le_sub (Real.sqrt_le_sqrt h) le_rfl) 2
  have d : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)) := by
    have j := u.radial_sq.1.1.aestronglyMeasurable
    exact ((aestronglyMeasurable_const.sub j).sup aestronglyMeasurable_const).pow 2
  have t : Integrable F (volume.restrict (Ioc 0 1)) := by
    apply (diff_int (v 0) u).1.mono' d
    filter_upwards [b 0] with x h
    rwa [Real.norm_eq_abs,abs_of_nonneg (a x)]
  have z : (∫ x in Ioc (0:ℝ) 1,F x)=0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds l ?_) (integral_nonneg a)
    intro n
    rw [←diff_total (v n) u,total,intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono_ae t (diff_int (v n) u).1 (b n)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall a) t).mp z] with x h
  have d₁ := le_of_max_le_left (le_of_eq (sq_eq_zero_iff.mp (show (max (√c-rad f g x) 0)^2=0 from h)))
  exact (Real.sqrt_le_sqrt_iff (pos (f x) (g x))).mp (sub_nonpos.mp d₁)

end LengthLimit
end Balance
end Material
end Recovery

end

/-! ## Inversion on the limiting annulus -/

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

theorem inverse_sq (p : 0<c) (y : Vec f g) (u : Measurable f) (v : Measurable g)
    (a : ∀ᵐ x ∂volume.restrict (Ioc 0 1),c≤N (f x) (g x)) (m : ℝ) :
    Inverts c m f g (fun x => m*invX (f x) (g x)) (fun x => m*invY (f x) (g x)) := by
  let F x := m*invX (f x) (g x)
  let G x := m*invY (f x) (g x)
  have h : ∀ᵐ x ∂volume.restrict (Ioc 0 1),N (F x) (G x)≤m^2*(1/c) := by
    filter_upwards [a] with x i
    have z : N (F x) (G x)=m^2*N (invX (f x) (g x)) (invY (f x) (g x)) := by
      unfold N F G
      ring
    rw [z,inv_radius (p.trans_le i)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le p i) (sq_nonneg _)
  have b {q : ℝ → ℝ} (mq : Measurable q) (l : ∀ x,q x^2≤N (F x) (G x)) :
      Phase.Sq 1 q := by
    apply square_to_sq zero_lt_one mq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply (intervalIntegrable_const (c:=m^2*(1/c)) (a:=(0:ℝ)) (b:=1) (μ:=volume)).1.mono'
      ((mq.pow_const 2).aestronglyMeasurable)
    filter_upwards [h] with x i
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (l x).trans i
  have mn := (u.pow_const 2).add (v.pow_const 2)
  refine ⟨y,⟨b (measurable_const.mul (u.div mn)) (fun x => le_add_of_nonneg_right (sq_nonneg _)),
    b (measurable_const.mul (v.div mn)) (fun x => le_add_of_nonneg_left (sq_nonneg _))⟩,?_⟩
  filter_upwards [a] with x i
  exact ⟨i,rfl,rfl⟩

end LengthLimit
end Balance
end Material
end Recovery

end

/-! ## Uniform mass and finite-frequency inversion in physical time -/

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

def liveMass (ps : ∀ n,Flow T (k₁ n) M) (n) t := (ps n).mass ((ps n).time t)

theorem actual_inverse (u₁ : Batch ps c C) (n : ℕ) (i : t∈Icc 0 T) :
    |liveMass ps n t|≤allowance c C M ∧
    Inverts (floorSq (bound c M)) (liveMass ps n t)
      (u₁.dual first n t) (u₁.dual second n t) (u₁.raw first n t) (u₁.raw second n t) := by
  obtain ⟨w,z,d,h,k,l,r⟩ := u₁.pair n _ ((ps n).range i)
  rw [(ps n).left i] at h k l r
  unfold liveMass
  rw [h,k,l,r,abs_of_pos w.mass]
  exact ⟨w.upper.trans axis_le,⟨.of_cont w.stress_ct.continuousOn,.of_cont z.stress_ct.continuousOn⟩,
    ⟨.of_cont w.raw_cont.continuousOn,.of_cont z.raw_cont.continuousOn⟩,Eventually.of_forall d.recover⟩

theorem live_convergence (u₁ : Batch ps c C) (i : a∈Ioo 0 T) (j : b∈Ioo 0 T)
    (e : a<b) (z : PhysicalPhase ps P K H τ m₁ ρ U₁ U₂ W W₀ Z₄) :
    TendstoUniformlyOn (liveMass ps) (effectiveMass P ρ U₁ U₂) atTop (Icc a b) := by
  have l : Tendsto (fun n => (scale (k₁ n))^2*M) atTop (𝓝 0) := by
    simpa using (u₁.little.pow 2).mul_const M
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ o
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (z.convergence i j e).2.1 _ (half_pos o),
    l.eventually (gt_mem_nhds (half_pos o))] with n k p
  intro t r
  have q : t∈Ioo 0 T := Icc_subset_Ioo i.1 j.2 r
  have y := (ps n).mass_close ((ps n).range (Ioo_subset_Icc_self q))
  rw [energy_read ps n q] at y
  exact (dist_triangle_right _ _ ((ps n).energy t)).trans_lt
    ((add_lt_add (k t r) (y.trans_lt p)).trans_eq (add_halves _))

end LengthLimit
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.keep_floor
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.inverse_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.actual_inverse
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LengthLimit.live_convergence
