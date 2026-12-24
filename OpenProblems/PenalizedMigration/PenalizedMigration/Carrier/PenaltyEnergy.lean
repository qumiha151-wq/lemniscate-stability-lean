import PenalizedMigration.Carrier.EmbeddedPenalty
import Migration.Carrier.InitialEnergy.PrescribedEnergy

/-! # Simultaneous separation and scaled bending energy for bounded penalties -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AnalyticPenalty

section
open Gap Gap.Penalty NormalFlow Repeat Degree RestartDuhamel.Charge
variable {F : ℝ → ℝ → ℂ} {U : ℝ → ℂ} {n : ℤ} {L B Γ T γ a R : ℝ}
variable {u δ ε : ℝ} {v : ℂ}

/-- Choose the restart tolerance after fixing the free solution.
This avoids multiplying a preassigned length error by a growing energy. -/
theorem retune (p : Evolution freeSpeed T F) (d : n≠0) (k : 0≤B)
    (w : Window v u (B*|(n:ℝ)|) δ (F 0) (F T)) (z : 0<δ) (e : 0<ε) :
    ∃ K D τ σ : ℝ, |K-(n:ℝ)^2*(energy (F 0)*length (F 0))| < ε ∧
      0<D ∧ 0<τ ∧ 0<σ ∧
      ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K ∧
        Signed.Target n (L^4*τ) (D/L^2) B (L*σ) U := by
  let f : ℝ × ℝ → ℝ := fun x => (n:ℝ)^2*(x.1*x.2)
  have m : ContinuousAt f (energy (F 0),length (F 0)) := by unfold f; fun_prop
  obtain ⟨η,b,h⟩ := Metric.continuousAt_iff.mp m ε e
  obtain ⟨a,D,τ,σ,r,i,j,t,y⟩ := Signed.budget p d k w z b
  refine ⟨_,D,τ,σ,?_,i,j,t,y⟩
  have q := h (x:=(energy (F a),length (F a))) (by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨r.energy,r.length⟩)
  rw [Real.dist_eq] at q
  exact q

end

/-! ## Quadratic energy scaling for a common interval of length penalties -/

section
open Gap Gap.Penalty NormalFlow Repeat Degree RestartDuhamel.Charge
variable {F : ℝ → ℝ → ℂ} {U : ℝ → ℂ} {n : ℤ} {L B Γ T γ a R : ℝ}
variable {u δ ε : ℝ} {v : ℂ}

/-- First choose the oscillation count, then the length, then the penalty.
The same parametrization works for the full allowed coefficient interval. -/
theorem quadratic (d : n≠0) (k : 0≤B) :
    ∃ (K : ℕ → ℝ) (C : ℝ),
      0<C ∧ (n:ℝ)^2*(stress*drift*(2*π)^2) ≤ C ∧
      Tendsto (fun i => K i/(i:ℝ)^2) atTop (𝓝 C) ∧ Tendsto K atTop atTop ∧
      ∀ᶠ i in atTop, ∃ D τ σ : ℝ, 0<D ∧ 0<τ ∧ 0<σ ∧
        ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K i ∧
          Signed.Target n (L^4*τ) (D/L^2) B (L*σ) U := by
  obtain ⟨T,F,K,C,a,b,e,r,g,w⟩ := InitialEnergy.windows d B
  obtain ⟨N,m⟩ := eventually_atTop.mp w
  have q (i : ℕ) (h : N ≤ i) :
      ∃ J D τ σ : ℝ, |J-K i|<tolerance i ∧ 0<D ∧ 0<τ ∧ 0<σ ∧
        ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=J ∧
          Signed.Target n (L^4*τ) (D/L^2) B (L*σ) U := by
    obtain ⟨_,_,p,v,j⟩ := m i h
    rw [g]
    exact retune v d k j p (by unfold tolerance; positivity)
  choose! J D τ σ u using q
  have s := eventually_atTop.mpr ⟨N,u⟩
  have v := Gap.small (f:=fun i => J i-K i) (s.mono fun _ x => x.1)
  refine ⟨J,C,a,b,?_,?_,s.mono fun i x => ⟨D i,τ i,σ i,x.2⟩⟩
  · simpa only [zero_add,sub_div,sub_add_cancel] using
      (v.div_atTop InitialEnergy.squares).add e
  · simpa only [sub_add_cancel] using v.add_atTop r

end

/-! ## Arbitrary dimensionless bending energy threshold on one coefficient interval -/

section
open Gap Gap.Penalty NormalFlow Repeat Degree RestartDuhamel.Charge
variable {F : ℝ → ℝ → ℂ} {U : ℝ → ℂ} {n : ℤ} {L B Γ T γ a R : ℝ}
variable {u δ ε : ℝ} {v : ℂ}

theorem high_family (d : |n|=1) (k : 0≤B) (H : ℝ) :
    ∃ D τ σ K : ℝ, 0<D ∧ 0<τ ∧ 0<σ ∧ H<K ∧
      ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K ∧
        ∀ Γ : ℝ, 0≤Γ → Γ*L^2≤D → Oriented n (L^4*τ) Γ B (L*σ) U := by
  have i : n≠0 := fun e => by simp [e] at d
  obtain ⟨K,_,_,_,_,g,f⟩ := quadratic i k
  obtain ⟨m,⟨D,τ,σ,r,s,p,w⟩,v⟩ := (f.and (g.eventually (eventually_gt_atTop H))).exists
  refine ⟨D,τ,σ,K m,r,s,p,v,fun L l => ?_⟩
  obtain ⟨U,u,q,t⟩ := w L l
  exact ⟨U,u,q,fun _ j b => simple_target d j
    (t.restrict ((le_div_iff₀ (sq_pos_of_pos l)).mpr b))⟩

/-- For each bounded penalty interval and every sufficiently small length,
one can simultaneously exceed two independent dimensionless thresholds. -/
theorem short_high (d : |n|=1) (k : 0≤B) (g : 0≤Γ) (H : ℝ) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ L∈Ioc 0 ρ, ∃ T a U, length U=L ∧ H < energy U*length U ∧
      Oriented n T Γ B a U := by
  obtain ⟨D,τ,σ,K,r,_,_,v,w⟩ := high_family d k H
  have p : 0 < Γ+1 := by positivity
  refine ⟨√(D/(Γ+1)),sqrt_pos.mpr (div_pos r p),?_⟩
  rintro L ⟨l,u⟩
  obtain ⟨U,b,e,q⟩ := w L l
  have f := (le_div_iff₀' p).mp ((Real.le_sqrt l.le (div_pos r p).le).mp u)
  refine ⟨_,_,U,b,by rwa [b,e],q Γ g ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg L)).trans f

end

end AnalyticPenalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AnalyticPenalty.retune
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.quadratic
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.high_family
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.short_high
