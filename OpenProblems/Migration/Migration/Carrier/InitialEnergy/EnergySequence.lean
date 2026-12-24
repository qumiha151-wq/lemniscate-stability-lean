import Migration.Carrier.InitialEnergy.MatchedEnergy

/-! # Initial length and bending energy along the embedded migration sequence -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace InitialEnergy

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}

theorem density_eq (d : DifferentiableAt ℝ (deriv γ) x) (p : deriv γ x≠0) :
    Repeat.density (Repeat.data γ x)=Flow.curvature γ x^2*Flow.speed γ x := by
  have i := norm_pos_iff.mpr p
  rw [Repeat.density,Repeat.data,Modulation.curvature d p,logSlope,Complex.div_im,
    Flow.speed,←Complex.sq_norm]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem work_gap (d : Immersion a b X) (h : t∈Icc a b) :
    2*Repeat.energy (X t)=workTo 1 (X t) (2*π)-workTo 0 (X t) (2*π) := by
  have m : ContDiff ℝ 2 (X t) := (d.space h).of_le (by decide)
  have k : ContDiff ℝ 1 (deriv (X t)) := m.deriv'
  rw [Repeat.energy,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),workTo,workTo,
    ←intervalIntegral.integral_sub ((work_integrand d h 1).intervalIntegrable ..)
      ((work_integrand d h 0).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro y _
  change Repeat.density (Repeat.data (X t) y) = _
  rw [density_eq (k.differentiable (by decide) y) (d.speed _ h y)]
  unfold ArcGauge.density normalSpeed
  ring

theorem select_energy (d : Immersion a b X) (h : t∈Icc a b) (r : ℝ) :
    Repeat.energy (select (X t) r) = Repeat.energy (X t) := by
  have v := transport_immersion d (continuous_const (y:=r))
  have e (u : ℝ) : workTo u (select (X t) r) (2*π)=workTo u (X t) (2*π) := by
    have f := select_dilation d h r u
    unfold dilationRate at f
    exact neg_injective ((div_left_inj' (by positivity : 2*π≠0)).mp f)
  have p := work_gap v h
  change 2*Repeat.energy (select (X t) r) = workTo 1 (select (X t) r) (2*π)-
    workTo 0 (select (X t) r) (2*π) at p
  rw [e,e,←work_gap d h] at p
  linarith only [p]

end

/-! ## Preserving the initial energy when passing to pure normal velocity -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}

/-- In addition to the window and initial length, keep the energy through
the constant speed change and the two short interior time restrictions. -/
theorem passage (d : Passage ν B a c b X) (m : 0<ε) :
    ∃ T F l δ, 0<δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window ν l B δ (F 0) (F T) ∧
      |Repeat.length (F 0)-Repeat.length (X a)| < ε ∧
      |Repeat.energy (F 0)-Repeat.energy (X a)| < ε := by
  obtain ⟨Y,v,w,_,k⟩ := free_transfer d
  obtain ⟨T,F,l,δ,i,r,z,p,h,_⟩ := smooth_transfer k m
  rw [free_normal] at r
  rw [w] at p
  rw [v,select_energy d.pieces.immersion (left_mem_Icc.mpr k.order.le)] at h
  exact ⟨_,_,_,_,i,r,z,p,h⟩

theorem comparison (d : Switch ν ζ Y X S) (h : NormalFlow.History Y α)
    (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S)) :
    ∃ I : ℕ → ℝ → ℂ,
      (∀ᶠ n : ℕ in atTop, ∃ a b H, H a=I n ∧ Passage ν B a b (b+S) H) ∧
      Tendsto (fun n => Repeat.length (I n)) atTop (𝓝 (Repeat.length (Y α)/drift)) ∧
      Tendsto (fun n => Repeat.energy (I n)/(n:ℝ)^2) atTop
        (𝓝 (Repeat.coefficient (deriv (Y α)))) ∧
      0<Repeat.coefficient (deriv (Y α)) := by
  obtain ⟨A,ρ,k,j,y,m,q,i⟩ := h
  obtain ⟨D,o⟩ := d.cell
  obtain ⟨W⟩ := prepare k (i.1.trans i.2) j y m
  obtain ⟨_,_,_,_,_,_,v⟩ := traced_projection D W 9 q
  obtain ⟨_,r,_,X₀,P,U,z,l,_⟩ := (o.and_eventually v).exists
  obtain ⟨Z,b₀,b₁,b₂⟩ := r
  obtain ⟨_,_,_,f,e,u⟩ := regular_outcomes z l b₀ b₁ b₂ d.duration d.ordinary
    d.start i (q α (Ioo_subset_Icc_self i)) d.unit g
  obtain ⟨a,b,c,_⟩ := limits (j:=8) z i
  exact ⟨initialCurve P α,u.mono fun _ h => (h.event d.duration).passage f e.le,a,b,c⟩

end

/-! ## A diagonal choice of interior slabs with the same leading coefficient -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}

theorem positive_length (h : NormalFlow.History Y α) : 0 < Repeat.length (Y α)/drift := by
  obtain ⟨A,ε,d,r,p,_,q,i⟩ := h
  have v : α ∈ Icc (A-ε) (0+ε) := ⟨(sub_lt_self _ d).le.trans i.1.le,
    i.2.le.trans (le_add_of_nonneg_right d.le)⟩
  have e := Gap.embedded_iff (p α) ((smooth_slice (r.smooth _ v)).of_le (by decide))
  exact div_pos (e.mpr ⟨r.regular _ v,q α (Ioo_subset_Icc_self i)⟩).length_pos drift_pos

theorem squares : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem restart {I : ℕ → ℝ → ℂ}
    (v : ∀ᶠ n : ℕ in atTop, ∃ a b H, H a=I n ∧ Passage ν B a b (b+S) H)
    (l : Tendsto (fun n => Repeat.length (I n)) atTop (𝓝 L))
    (e : Tendsto (fun n => Repeat.energy (I n)/(n:ℝ)^2) atTop (𝓝 c)) :
    ∃ (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
      (∀ᶠ n : ℕ in atTop, ∃ u δ, 0<δ ∧ Gap.Evolution Gap.freeSpeed (T n) (F n) ∧
        Gap.Window ν u B δ (F n 0) (F n (T n))) ∧
      Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 L) ∧
      Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop (𝓝 c) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp v
  have r (n : ℕ) (i : N≤n) : ∃ T F u δ, 0<δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window ν u B δ (F 0) (F T) ∧
      |Repeat.length (F 0)-Repeat.length (I n)| < Gap.tolerance n ∧
      |Repeat.energy (F 0)-Repeat.energy (I n)| < Gap.tolerance n := by
    obtain ⟨_,_,_,z,p⟩ := h n i
    rw [←z]
    exact passage p (by unfold Gap.tolerance; positivity)
  choose! T F u δ a using r
  have b := eventually_atTop.mpr ⟨N,a⟩
  have y := Gap.small (f:=fun n => Repeat.length (F n 0)-Repeat.length (I n))
    (b.mono fun _ t => t.2.2.2.1)
  have z := Gap.small (f:=fun n => Repeat.energy (F n 0)-Repeat.energy (I n))
    (b.mono fun _ t => t.2.2.2.2)
  refine ⟨T,F,b.mono (fun n t => ⟨u n,δ n,t.1,t.2.1,t.2.2.1⟩),?_,?_⟩
  · simpa only [zero_add,sub_add_cancel] using y.add l
  · simpa only [zero_add,sub_div,sub_add_cancel] using (z.div_atTop squares).add e

end

/-! ## Embedded migration with prescribed separation ratio and quadratic energy growth -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}

/-- The same flows have the required separation, an asymptotically fixed
initial length and the full quadratic bending energy asymptotic. -/
theorem sequences (d : Switch ν ζ Y X S) (B : ℝ) :
    ∃ (α : ℝ) (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ),
      NormalFlow.History Y α ∧ B*(Repeat.length (Y α)/drift)<Gap.gap ν (Y α) (X S) ∧
      (∀ᶠ n : ℕ in atTop, ∃ u δ, 0<δ ∧ Gap.Evolution Gap.freeSpeed (T n) (F n) ∧
        Gap.Window ν u B δ (F n 0) (F n (T n))) ∧
      Tendsto (fun n => Repeat.length (F n 0)) atTop (𝓝 (Repeat.length (Y α)/drift)) ∧
      Tendsto (fun n => Repeat.energy (F n 0)/(n:ℝ)^2) atTop
        (𝓝 (drift/2 * Repeat.mean (fun s => k s^2) *
          ∫ s in (0:ℝ)..2*π, ‖deriv (Y α) s‖⁻¹)) ∧
      0 < Repeat.coefficient (deriv (Y α)) ∧ 0 < Repeat.length (Y α)/drift ∧
      Tendsto (fun n => Repeat.energy (F n 0)) atTop atTop ∧
      Tendsto (fun n => Repeat.energy (F n 0)*Repeat.length (F n 0)) atTop atTop := by
  obtain ⟨α,h,p⟩ := d.shrink.choose d.unit d.above B
  obtain ⟨I,v,l,e,j⟩ := comparison d h p
  obtain ⟨T,F,r,u,w⟩ := restart v l e
  have z : Tendsto (fun n => Repeat.energy (F n 0)) atTop atTop := by
    apply (w.pos_mul_atTop j squares).congr'
    filter_upwards [eventually_gt_atTop 0] with n a
    exact div_mul_cancel₀ _ (by positivity)
  have m := positive_length h
  refine ⟨α,T,F,h,p,r,u,?_,j,m,z,z.atTop_mul_pos m u⟩
  rw [Repeat.square_mean,show drift/2 * (2*stress*drift) = stress*drift^2 by ring]
  exact w

theorem large (B M : ℝ) :
    ∃ T F u δ, 0 < δ ∧ Gap.Evolution Gap.freeSpeed T F ∧
      Gap.Window Complex.I u B δ (F 0) (F T) ∧
      M < Repeat.energy (F 0)*Repeat.length (F 0) := by
  obtain ⟨_,_,_,d⟩ := WeightedOval.exists_switch
  obtain ⟨_,T,F,_,_,r,_,_,_,_,_,e⟩ := sequences d B
  obtain ⟨n,⟨u,δ,p,v,w⟩,i⟩ := (r.and (e.eventually (eventually_gt_atTop M))).exists
  exact ⟨T n,F n,u,δ,p,v,w,i⟩

end

/-! ## A scale independent lower bound for the limiting energy times length -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}

/-- Integrate the square of the deviation from the mean speed, divided by
the speed. This bound does not require a uniform lower speed over all phases. -/
theorem reciprocal (f : ℝ → ℝ) (d : Continuous f) (p : ∀ x, 0 < f x) :
    (2*π)^2 ≤ prim (fun x => (f x)⁻¹) (2*π) * prim f (2*π) := by
  let v := 2*π
  let l := prim f v
  have k : 0 < v := by unfold v; positivity
  have b : 0 < l := intervalIntegral.integral_pos k d.continuousOn
    (fun x _ => (p x).le) ⟨0,left_mem_Icc.mpr k.le,p _⟩
  have g : Continuous (fun x => (f x)⁻¹) := d.inv₀ fun x => (p x).ne'
  have i := (d.const_mul (v^2)).intervalIntegrable (μ:=volume) 0 v
  have j := (g.const_mul (l^2)).intervalIntegrable (μ:=volume) 0 v
  have e := intervalIntegral.integral_mono_on k.le
    (continuous_const (y:=2*v*l) |>.intervalIntegrable 0 v) (i.add j) (by
      intro x _
      have a := p x
      field_simp
      nlinarith only [sq_nonneg (v*f x-l)])
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  apply (mul_le_mul_iff_left₀ b).mp
  change v^2*l ≤ (prim (fun x => (f x)⁻¹) v*l)*l
  change v*(2*v*l) ≤ v^2*l+l^2*prim (fun x => (f x)⁻¹) v at e
  linarith only [e]

theorem coefficient_floor (h : NormalFlow.History Y α) :
    stress*drift*(2*π)^2 ≤ Repeat.coefficient (deriv (Y α)) *
      (Repeat.length (Y α)/drift) := by
  obtain ⟨A,ε,d,r,_,_,_,i⟩ := h
  have v : α ∈ Icc (A-ε) (0+ε) := ⟨(sub_lt_self _ d).le.trans i.1.le,
    i.2.le.trans (le_add_of_nonneg_right d.le)⟩
  have e := ((smooth_slice (r.smooth _ v)).continuous_deriv (by decide)).norm
  have b := reciprocal _ e (fun x => norm_pos_iff.mpr (r.regular _ v x))
  refine (mul_le_mul_of_nonneg_left b (mul_pos stress_pos drift_pos).le).trans_eq ?_
  unfold Repeat.coefficient Repeat.length prim
  have j := drift_pos
  field_simp

end

/-! ## A quadratic cost bound uniform in the macroscopic profile -/

section
open Modulation
variable {f g : ℝ → ℂ} {x y s u t a b c K M : ℝ} {n j : ℕ}
open Junction ArcGauge NormalFlow
variable {X Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {ν : ℂ} {B S L ε r : ℝ}
open Orbit Release Departure Reconstruction Macroscopic Comparison
variable {α : ℝ} {ζ : ℂ}

/-- One fixed background suffices for every prescribed separation ratio.
The lower bound for the limiting scale invariant cost is independent of that ratio. -/
theorem quadratic (B : ℝ) :
    ∃ (T : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℂ) (K : ℝ),
      (∀ᶠ n : ℕ in atTop, Gap.Evolution Gap.freeSpeed (T n) (F n) ∧
        Gap.Embedded (F n 0) ∧
        B*Repeat.length (F n 0) < Gap.gap Complex.I (F n 0) (F n (T n))) ∧
      Tendsto (fun n => Repeat.energy (F n 0)*Repeat.length (F n 0)/(n:ℝ)^2)
        atTop (𝓝 K) ∧ 0 < stress*drift*(2*π)^2 ∧ stress*drift*(2*π)^2 ≤ K := by
  obtain ⟨_,_,_,d⟩ := WeightedOval.exists_switch
  obtain ⟨_,T,F,h,_,r,l,e,_⟩ := sequences d B
  rw [Repeat.square_mean,show drift/2 * (2*stress*drift) = stress*drift^2 by ring] at e
  refine ⟨T,F,_,?_,?_,mul_pos (mul_pos stress_pos drift_pos) (by positivity),
    coefficient_floor h⟩
  · filter_upwards [r] with n i
    obtain ⟨_,_,p,q,w⟩ := i
    exact ⟨q,w.init,(lt_add_of_pos_right _ p).trans w.strict⟩
  · apply (e.mul l).congr'
    exact Eventually.of_forall fun n => by ring

end

end InitialEnergy

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.InitialEnergy.density_eq
#print axioms MigrationGeometry.Carrier.InitialEnergy.work_gap
#print axioms MigrationGeometry.Carrier.InitialEnergy.select_energy
#print axioms MigrationGeometry.Carrier.InitialEnergy.passage
#print axioms MigrationGeometry.Carrier.InitialEnergy.comparison
#print axioms MigrationGeometry.Carrier.InitialEnergy.positive_length
#print axioms MigrationGeometry.Carrier.InitialEnergy.restart
#print axioms MigrationGeometry.Carrier.InitialEnergy.sequences
#print axioms MigrationGeometry.Carrier.InitialEnergy.large
#print axioms MigrationGeometry.Carrier.InitialEnergy.reciprocal
#print axioms MigrationGeometry.Carrier.InitialEnergy.coefficient_floor
#print axioms MigrationGeometry.Carrier.InitialEnergy.quadratic
