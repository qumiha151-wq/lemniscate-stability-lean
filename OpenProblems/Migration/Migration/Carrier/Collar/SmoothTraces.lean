import Migration.Carrier.Collar.TraceCalculus

/-! # Differentiating spatial operators and extending through the initial slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : ℝ → ℝ → F} {u v : ℝ → ℝ → ℝ}

theorem Spatial.partial (s : Spatial X) : Spatial (fun t => deriv (X t)) :=
  fun a b j => (s a b (j+1)).partial

theorem Spatial.at_point (s : Spatial X) (x : ℝ) : Spatial (fun t _ => X t x) :=
  fun _ _ _ => slab_fixed ((s.time x).comp continuous_subtype_val)

theorem Spatial.integral [CompleteSpace E] (s : Spatial X) :
    Spatial (fun t x => ∫ y in (0:ℝ)..x, X t y) := by
  have c := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ:=volume) (a₀:=0) s.joint
  intro a b j
  exact (slab_succ (f:=fun t x => ∫ y in (0:ℝ)..x, X t y)
    (c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun t _ x => (((s.smooth t).continuous).integral_hasStrictDerivAt 0 x).hasDerivAt)
    (s a b j)).lower (Nat.le_succ _)

theorem Rate.partial [CompleteSpace E] (d : Rate h X Y) (s : Spatial X) (c : Spatial Y) :
    Rate h (fun t => deriv (X t)) (fun t => deriv (Y t)) := by
  have a := exchange (a:=0) (b:=h) (P:=rowsOf X) (Q:=rowsOf (fun t => deriv (X t)))
    (U:=rowsOf Y) (W:=rowsOf (fun t => deriv (Y t)))
    (fun z i => d z.2 i.2 z.1)
    (fun z _ => ((s.smooth z.2).differentiable (by simp) z.1).hasDerivAt)
    (fun z _ => ((c.smooth z.2).differentiable (by simp) z.1).hasDerivAt)
    (c.joint.comp continuous_swap).continuousOn (c.partial.joint.comp continuous_swap).continuousOn
  exact fun t i x => a (x,t) ⟨mem_univ _,i⟩

namespace RightJets

theorem space_deriv [CompleteSpace E] (p : RightJets h j X) :
    RightJets h j (fun t => deriv (X t)) := by
  induction j generalizing X with
  | zero => exact p.spatial.partial
  | succ j ih =>
    obtain ⟨s,U,d,q⟩ := p
    exact gain s.partial (d.partial s q.spatial) (ih q)

theorem jet [CompleteSpace E] (p : RightJets h j X) (k : ℕ) :
    RightJets h j (fun t => iteratedDeriv k (X t)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using p
  | succ k ih => simp only [iteratedDeriv_succ]; exact ih.space_deriv

theorem at_point (p : RightJets h j X) (x : ℝ) : RightJets h j (fun t _ => X t x) := by
  induction j generalizing X with
  | zero => exact p.spatial.at_point x
  | succ j ih =>
    obtain ⟨s,U,d,q⟩ := p
    exact gain (s.at_point x) (fun t i _ => d t i x) (ih q)

theorem integral (p : RightJets h j u) :
    RightJets h j (fun t x => ∫ y in (0:ℝ)..x, u t y) := by
  induction j generalizing u with
  | zero => exact p.spatial.integral
  | succ j ih =>
    obtain ⟨s,U,d,q⟩ := p
    apply gain s.integral _ (ih q)
    exact fun _ i x => Flow.hasDerivAt_intervalIntegral_of_continuousOn
      (F:=u) (D:=U) (a:=0) (b:=x) isOpen_Ioo s.joint.continuousOn
      q.spatial.joint.continuousOn (fun t v y _ => d t v y) i

end RightJets

end

/-! ## Smooth interpolation preserving the prescribed first time derivative -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
open ArcGauge Smoothing
variable {W : ℕ → ℝ → ℝ → E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : ℝ → ℝ → F} {u v : ℝ → ℝ → ℝ}

theorem RightJets.extend [CompleteSpace E] (hp : 0 < h) (pp : 0 < P)
    (p : ∀ t ∈ Ico 0 h, Function.Periodic (X t) P)
    (s : Spatial X) (d : Rate h X Y) (c : ∀ j, RightJets h j Y) :
    ∃ F : ℝ → ℝ → E, (∀ t, Function.Periodic (F t) P) ∧
      (∀ t ∈ Ico 0 h, F t = X t) ∧
      (∀ t < h, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) ∧
      ∀ t ∈ Ico 0 h, ∀ x, HasDerivAt (fun u => F u x) (Y t x) t := by
  obtain ⟨Q,e,q⟩ := RightJets.sequence c
  let U : ℕ → ℝ → ℝ → E := fun n => Nat.casesOn n X Q
  have w : Tower h U := by
    constructor
    · rintro (_|n)
      · exact s
      · exact q.spatial n
    · rintro (_|n)
      · change Rate h X (Q 0)
        rw [e]
        exact d
      · exact q.next n
  have v := w.extension hp pp p
  change ∃ F : ℝ → ℝ → E, (∀ t, Function.Periodic (F t) P) ∧
      (∀ t ∈ Ico 0 h, F t = X t) ∧
      (∀ t < h, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) ∧
      ∀ t ∈ Ico 0 h, ∀ x, HasDerivAt (fun u => F u x) (Q 0 t x) t at v
  rwa [e] at v

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.RightJets.jet
#print axioms MigrationGeometry.Carrier.Collar.RightJets.integral
#print axioms MigrationGeometry.Carrier.Collar.RightJets.extend
