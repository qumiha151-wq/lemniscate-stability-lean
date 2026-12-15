import Migration.HalfRhs
import Migration.HalfModes

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

open Flow Evolution
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ} {s c H : ℝ} {θ : ℝ → ℝ → ℝ}

variable {a b M : ℝ}

theorem mass_energy {u R : ℝ} (un : ∀ x, speed ((B s).position u) x = R) :
    mass B c s u = PhysicalModes.period * R * Laurent.circleEnergy (liftAngle (response B c s u)) := by
  simp only [mass,Laurent.circleEnergy,liftAngle,un,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..PhysicalModes.period, response B c s u x ^ 2) * R =
    PhysicalModes.period * R * (PhysicalModes.period⁻¹ *
      (∫ x in (0:ℝ)..PhysicalModes.period, response B c s u x ^ 2))
  field_simp [PhysicalModes.period_pos.ne']

theorem on_slice {G : ℝ → ℝ → ℝ}
    (cg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo a b) : Continuous (G t) :=
  cg.comp_continuous (show Continuous (fun x : ℝ => (t,x)) from continuous_const.prodMk continuous_id')
    (fun x => ⟨Ioo_subset_Icc_self ht,mem_univ x⟩)

theorem path_of_jets {Z G : ℝ → ℝ → ℝ} (mp : 0 ≤ M)
    (reg : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (Z t) ∧ Function.Periodic (Z t) PhysicalModes.period)
    (jet : ∀ m : ℕ, ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (Z w.1) w.2)
      (Icc a b ×ˢ univ))
    (cg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (gp : ∀ t ∈ Ioo a b, Function.Periodic (G t) PhysicalModes.period)
    (rate : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => Z u x)
      (G t x - iteratedDeriv 4 (Z t) x) t)
    (en : ∀ t ∈ Icc a b, Laurent.circleEnergy (liftAngle (Z t)) ≤ M^2) :
    EnergyPath a b Z G M := by
  have cz : ContinuousOn (Function.uncurry Z) (Icc a b ×ˢ univ) := by
    have z := jet 0
    simp only [iteratedDeriv_zero] at z
    exact z
  have sub : Icc a b ×ˢ Icc 0 PhysicalModes.period ⊆ Icc a b ×ˢ (univ : Set ℝ) :=
    Set.prod_mono (Subset.refl _) (subset_univ _)
  have sm (t : ℝ) (ht : t ∈ Icc a b) := (reg t ht).1
  have per (t : ℝ) (ht : t ∈ Icc a b) := (reg t ht).2
  have mode := strong_modes (z:=Z) (g:=G) (cz.mono sub)
    (cg.mono sub) ((jet 4).mono sub) sm per (on_slice cg) rate
  exact ⟨mp,mode,sm,per,on_slice cg,gp,en,cz.mono sub,(jet 2).mono sub⟩

theorem from_jets (q : PhasePath H θ) {Z : ℝ → ℝ → ℝ} (mp : 0 ≤ M)
    (reg : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (Z t) ∧ Function.Periodic (Z t) PhysicalModes.period)
    (jet : ∀ m : ℕ, ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (Z w.1) w.2)
      (Icc a b ×ˢ univ))
    (rate : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => Z u x)
      (lower (θ t) (Z t) x - iteratedDeriv 4 (Z t) x) t)
    (en : ∀ t ∈ Icc a b, Laurent.circleEnergy (liftAngle (Z t)) ≤ M^2) :
    EnergyPath a b Z (fun t => lower (θ t) (Z t)) M := by
  apply path_of_jets mp reg jet _ _ rate en
  · exact lower_cont (z:=Z) (S:=Icc a b ×ˢ univ) q jet
  · exact fun t ht => lower_per (q.smooth t) (q.periodic t) (reg t (Ioo_subset_Icc_self ht)).2

theorem jet_clock {d : ℝ} {W : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} (m : ℕ)
    (cont : ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (W w.1) w.2) (Ioi d ×ˢ univ))
    (co : Continuous τ) (into : ∀ t ∈ Icc a b, d < τ t) :
    ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (W (τ w.1)) w.2) (Icc a b ×ˢ univ) := by
  have c : Continuous (fun w : ℝ × ℝ => (τ w.1,w.2)) := (co.comp continuous_fst).prodMk continuous_snd
  have h := cont.comp (c.continuousOn (s:=Icc a b ×ˢ (univ:Set ℝ)))
    (fun w hw => ⟨into w.1 hw.1,mem_univ w.2⟩)
  simpa only [Function.comp_def] using h

theorem response_path (p : Evolution γ ρ f B A) (pos : 0 < ρ s) (h : 0 < H)
    (q : PhasePath H θ) (init : θ 0 = f s) (c : ℝ)
    (ha : 0 < a) (hb : b ≤ H) (mp : 0 ≤ M)
    (en : ∀ t ∈ Icc a b, mass B c s (runTime (ρ s) θ t) ≤
      PhysicalModes.period * radiusFromPhase (ρ s) θ t * M^2) :
    let Z := responsePath B c s (ρ s) θ
    EnergyPath a b Z (fun t => lower (θ t) (Z t)) M := by
  let Z := responsePath B c s (ρ s) θ
  let τ := runTime (ρ s) θ
  have tp : 0 < τ a := (runTime_zero _ _).symm.trans_lt (q.clock_strict pos ha)
  have reg (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiff ℝ ∞ (Z t) ∧ Function.Periodic (Z t) PhysicalModes.period :=
    response_regular p s c (tp.trans_le (q.clock_mono _ ht.1))
  apply from_jets (a:=a) (b:=b) (Z:=Z) q mp reg
  · intro m
    exact jet_clock (W:=response B c s) (τ:=τ) (a:=a) (b:=b) m
      (response_jets p s c (half_pos tp) m) (q.clock_cont (ρ s))
      (fun _ ht => (half_lt_self tp).trans_le (q.clock_mono (ρ s) ht.1))
  · exact fun t ht => response_rate p pos h q init c (τ:=t) ⟨ha.trans ht.1,ht.2.trans_le hb⟩
  intro t ht
  have un : ∀ x, speed ((B s).position (τ t)) x = radiusFromPhase (ρ s) θ t := by
    unfold τ
    rw [(p.orbits s).realize h q init t ⟨ha.le.trans ht.1,ht.2.trans hb⟩]
    exact uniform_native q pos _ t
  have e := en t ht
  rw [mass_energy (B:=B) (s:=s) (c:=c) un] at e
  exact le_of_mul_le_mul_left e (mul_pos PhysicalModes.period_pos (metric_positive pos θ t))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.mass_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.response_path
