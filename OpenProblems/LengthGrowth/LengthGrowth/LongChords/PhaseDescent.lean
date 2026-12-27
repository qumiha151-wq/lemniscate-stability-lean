import LengthGrowth.LongChords.PhaseFibres

/-! # Continuity through spatial collapse -/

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

theorem circle_estimate {L : NNReal} (h : LipschitzWith L f) (l : Periodic f)
    {r : ℝ} (p : r∈Ioc (0:ℝ) 1) (x) :
    |f x|≤L*r+rms 1 f/r := by
  have i := h.continuous
  have a := avg_close (x:=x) (m:=f x) (c:=L*r) p.1 i (by
    intro y j
    rw [←Real.dist_eq]
    apply (h.dist_le_mul _ _).trans
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr j.1)]
    exact mul_le_mul_of_nonneg_left (by linarith only [j.2]) (by positivity))
  have e := intervalIntegral.integral_mono_interval (le_refl x) (le_add_of_nonneg_right p.1.le)
    (add_le_add_right p.2 x) (Eventually.of_forall fun _ => abs_nonneg _)
      (i.abs.intervalIntegrable x (x+1) (μ:=volume))
  have y := (show Periodic (fun y => |f y|) from fun y => congrArg abs (l y)).intervalIntegral_add_eq x 0
  rw [zero_add] at y
  have g : (∫ t in (0:ℝ)..1,|f t|)≤rms 1 f := by
    have q := rms_product zero_lt_one (ct_sq i) (ct_sq (f:=fun _ => 1) continuous_const)
    simpa [rms,Phase.normSq] using q
  have b := (avg_abs p.1 f x).trans (div_le_div_of_nonneg_right (e.trans (y.trans_le g)) p.1.le)
  linarith only [a,b,abs_sub_abs_le_abs_sub (f x) (avg r f x),abs_sub_comm (avg r f x) (f x)]

theorem Channel.fixed (d : Channel T D τ Y W) {L : NNReal} (x)
    (h : ∀ t∈inside T τ,LipschitzWith L (Y t))
    (r : ∀ t∈inside T τ,∀ x,Y t (x+1)=Y t x+P) :
    ContinuousOn (fun t => Y t x) (inside T τ) := by
  apply Metric.continuousOn_iff.mpr
  intro s i ε p
  let c : ℝ := ↑(L+L)
  have b : 0≤c := by unfold c;positivity
  obtain ⟨v,hv,z⟩ := (small_pos.and
    (show ∀ᶠ v in 𝓝[>] (0:ℝ),c*v<ε/2 from
      (show Tendsto (fun v => c*v) (𝓝[>] (0:ℝ)) (𝓝 0) by
        simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).const_mul c).eventually
          (gt_mem_nhds (half_pos p)))).exists
  have a := d.pos
  have w := hv.1
  refine ⟨ε/2*v/(D+1),by positivity,?_⟩
  intro t j u
  rw [Real.dist_eq] at u ⊢
  have e : Periodic (fun y => Y t y-Y s y) := by
    intro y
    simp only [r t j,r s i,add_sub_add_right_eq_sub]
  have g := circle_estimate ((h t j).sub (h s i)) e hv x
  have m : rms 1 (fun y => Y t y-Y s y)/v<ε/2 := by
    rw [div_lt_iff₀ w]
    have o := (lt_div_iff₀ (by positivity : 0<D+1)).mp u
    apply (d.lip i j).trans_lt
    linarith only [o,abs_nonneg (t-s)]
  exact g.trans_lt ((add_lt_add z m).trans_eq (add_halves _))

end Balance
end Material
end Recovery

end

/-! ## Continuity after descent without any inverse regularity -/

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

theorem time_potential (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (x) :
    ContinuousOn (fun s => potential m₁ τ ν Y₁ Y₂ s x) (inside T τ) :=
  (potential_channel v₁ d).fixed x (fun _ i => (scale_gauge v₁ d i).lip)
    (P:=P) (fun _ i => potential_jump v₁ d i)

theorem new_cont (l : ∀ x,ContinuousOn (fun t => A₃ t x) I₀)
    (i : ∀ x,ContinuousOn (fun t => Y t x) I₀)
    (q : ∀ t∈I₀,Gauge P D (A₃ t) (N₁ t))
    (u : ∀ t∈I₀,Follows C K (A₃ t) (N₁ t) (Y t)) (x) :
    ContinuousOn (fun t => newCurve A₃ Y t x) I₀ := by
  intro s h
  obtain ⟨z,e⟩ := (q s h).onto x
  have b : Tendsto (fun t => K.toNNReal*dist x (A₃ t z)+dist (Y t z) (Y s z))
      (𝓝[I₀] s) (𝓝 0) := by
    have a := ((tendsto_const_nhds (x:=x)).dist (l z s h)).const_mul (K.toNNReal:ℝ)
    simpa only [e,dist_self,mul_zero,add_zero] using!
      a.add ((i z s h).dist (tendsto_const_nhds (x:=Y s z)))
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ b
  filter_upwards [self_mem_nhdsWithin] with t k
  change dist (flatten (A₃ t) (Y t) x) (flatten (A₃ s) (Y s) x)≤_
  rw [show flatten (A₃ s) (Y s) x=Y s z by rw [←e,(u s h).read (q s h)]]
  apply (dist_triangle _ (Y t z) _).trans
  apply add_le_add _ le_rfl
  have m := ((u t k).reparam (q t k)).dist_le_mul x (A₃ t z)
  rwa [(u t k).read (q t k)] at m

theorem phase_time (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (x) :
    let A := potential m₁ τ ν Y₁ Y₂
    ContinuousOn (fun t => newCurve A (lift Y₁) t x) (inside T τ) ∧
    ContinuousOn (fun t => newCurve A (lift Y₂) t x) (inside T τ) := by
  have e {J : Projection} {Y} (j : Converge ps (u₁.pos J) C Y) (y) :
      ContinuousOn (fun t => lift Y t y) (inside T τ) :=
    ((joint j).comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn
  exact ⟨new_cont (time_potential v₁ d) (e v₁.one) (fun _ => scale_gauge v₁ d)
    (fun _ i => (follows_both v₁ ν i.1).1) x,
    new_cont (time_potential v₁ d) (e v₁.two) (fun _ => scale_gauge v₁ d)
    (fun _ i => (follows_both v₁ ν i.1).2) x⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.circle_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Channel.fixed
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.time_potential
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.new_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phase_time
