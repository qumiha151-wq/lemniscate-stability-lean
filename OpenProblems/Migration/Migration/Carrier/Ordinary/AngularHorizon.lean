import Migration.Carrier.Ordinary.WoundRestart

/-! # Reaching every finite physical time for any integer turning number -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


private theorem at_spot {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : ℝ×ℝ => F z.1 z.2)) (x : ℝ) :
    Continuous (fun t => F t x) := hc.comp (continuous_id'.prodMk continuous_const)

private theorem at_shift {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : ℝ×ℝ => F z.1 z.2)) (x c : ℝ) :
    Continuous (fun t => F (t-c) x) := (at_spot hc x).comp (continuous_id'.sub continuous_const)

private theorem rate_integral (p : Pathway h m θ) (x t : ℝ) (ht : t ∈ Icc 0 h) :
    (∫ r in (0:ℝ)..t, AngleRecovery.phaseRate (angle m (θ r)) x) = θ t x - θ 0 x := by
  have c : Continuous (fun r => θ r x) := p.cont.comp (continuous_id'.prodMk continuous_const)
  have d : Continuous (fun r => AngleRecovery.phaseRate (angle m (θ r)) x) :=
    at_spot (F:=fun t => AngleRecovery.phaseRate (angle m (θ t))) p.rhs_cont x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c.continuousOn
    (fun r hr => p.rate r ⟨hr.1, hr.2.trans_le ht.2⟩ x) (d.intervalIntegrable ..)

/-- The matching phase has all spatial jets in common at the join.
The primitive identity on both sides supplies the two-sided time derivative. -/
theorem Pathway.splice (p : Pathway h m θ) (q : Pathway k m ψ) (hh : 0 < h) (_hk : 0 < k)
    (seam : θ h = ψ 0) :
    ∃ χ : ℝ → ℝ → ℝ, Pathway (h+k) m χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ (∀ t ∈ Icc 0 k, χ (h+t) = ψ t) := by
  let χ := fun t => if t ≤ h then θ t else ψ (t-h)
  have left (t : ℝ) (ht : t ≤ h) : χ t = θ t := if_pos ht
  have right (t : ℝ) (ht : h ≤ t) : χ t = ψ (t-h) := by
    rcases ht.eq_or_lt with he|he
    · subst t
      rw [left _ le_rfl, sub_self, seam]
    · exact if_neg (not_le.mpr he)
  refine ⟨χ, ⟨?_, ?_, ?_, ?_⟩, fun t ht => left t ht.2, ?_⟩
  · intro t
    rcases le_total t h with ht|ht
    · rw [left _ ht]; exact p.smooth t
    · rw [right _ ht]; exact q.smooth _
  · intro t
    rcases le_total t h with ht|ht
    · rw [left _ ht]; exact p.periodic t
    · rw [right _ ht]; exact q.periodic _
  · intro j
    have c : Continuous (fun z : ℝ×ℝ => iteratedDeriv j (ψ (z.1-h)) z.2) :=
      (q.joint j).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    apply ((p.joint j).if_le c continuous_fst (continuous_const (y:=h)) ?_).congr
    · intro z
      by_cases u : z.1 ≤ h
      · rw [if_pos u, left _ u]
      · rw [if_neg u, right _ (not_le.mp u).le]
    · intro z hz
      rw [hz, sub_self, seam]
  · intro t ht x
    let d := fun r => AngleRecovery.phaseRate (angle m (χ r)) x
    have cp : Continuous (fun r => AngleRecovery.phaseRate (angle m (θ r)) x) :=
      at_spot (F:=fun t => AngleRecovery.phaseRate (angle m (θ t))) p.rhs_cont x
    have cq : Continuous (fun r => AngleRecovery.phaseRate (angle m (ψ (r-h))) x) :=
      at_shift (F:=fun t => AngleRecovery.phaseRate (angle m (ψ t))) q.rhs_cont x h
    have cd : Continuous d := by
      apply (cp.if_le cq continuous_id' (continuous_const (y:=h)) ?_).congr
      · intro r
        unfold d
        by_cases u : r ≤ h
        · rw [if_pos u, left _ u]
        · rw [if_neg u, right _ (not_le.mp u).le]
      · intro r hr
        rw [hr, sub_self, seam]
    have integral_left (r : ℝ) (hr : r ∈ Icc 0 h) :
        (∫ u in (0:ℝ)..r, d u) = θ r x - θ 0 x := by
      rw [← rate_integral p x r hr]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hr.1] at hu
      unfold d
      rw [left u (hu.2.trans hr.2)]
    have eq : (fun r => χ r x) =ᶠ[𝓝 t] fun r => (∫ u in (0:ℝ)..r, d u) + θ 0 x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rcases le_total r h with u|u
      · rw [integral_left _ ⟨hr.1.le, u⟩, sub_add_cancel, left _ u]
      · have er : (∫ s in h..r, d s) = ψ (r-h) x - ψ 0 x := by
          have hrk : r-h ∈ Icc 0 k := ⟨sub_nonneg.mpr u, by linarith only [hr.2]⟩
          calc
            _ = ∫ s in h..r, AngleRecovery.phaseRate (angle m (ψ (s-h))) x := by
              refine intervalIntegral.integral_congr (fun s hs => ?_)
              rw [uIcc_of_le u] at hs
              unfold d
              rw [right _ hs.1]
            _ = _ := by
              rw [intervalIntegral.integral_comp_sub_right (fun s => AngleRecovery.phaseRate (angle m (ψ s)) x),
                sub_self, rate_integral q x _ hrk]
        rw [← intervalIntegral.integral_add_adjacent_intervals (cd.intervalIntegrable 0 h)
          (cd.intervalIntegrable h r), integral_left _ ⟨hh.le,le_rfl⟩, er, seam, right _ u]
        ring
    exact ((cd.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (θ 0 x)).congr_of_eventuallyEq eq
  · intro t ht
    rw [right _ (le_add_of_nonneg_right ht.1), add_sub_cancel_left]

end

/-! ## Continuation through any given physical time in every integer degree -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


/-- Reach any specified physical time while retaining the entire given path.
The induction keeps the path unchanged once the target is reached. -/
theorem Pathway.extend_nonzero (p : Pathway h m θ) (hh : 0<h) {r : ℝ} (hr : 0<r)
    (wind : 1 ≤ |m|) {T : ℝ} (ht : 0<T) :
    ∃ (k : ℝ) (χ : ℝ → ℝ → ℝ), h ≤ k ∧ Pathway k m χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ T ≤ runTime r (raised m χ) k := by
  obtain ⟨H,δ,_,hp,restart⟩ := uniform_restart (p.periodic 0) (p.smooth 0) hr wind ht
  have iter (n : ℕ) : ∃ (k : ℝ) (χ : ℝ → ℝ → ℝ), h ≤ k ∧ Pathway k m χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ (T ≤ runTime r (raised m χ) k ∨ h + n*δ ≤ k) := by
    induction n with
    | zero => exact ⟨h,θ,le_rfl,p,fun _ _ => rfl,Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨k,χ,hk,q,eq,hq⟩ := ih
      rcases le_or_gt T (runTime r (raised m χ) k) with done|before
      · exact ⟨k,χ,hk,q,eq,Or.inl done⟩
      obtain ⟨_,ψ,u,seam⟩ := restart k χ (hh.trans_le hk) q (eq 0 ⟨le_rfl,hh.le⟩) before
      obtain ⟨path,w,left,_⟩ := q.splice u (hh.trans_le hk) hp seam.symm
      refine ⟨k+δ,path,hk.trans (le_add_of_nonneg_right hp.le),w,?_,Or.inr ?_⟩
      · exact fun t a => (left t ⟨a.1,a.2.trans hk⟩).trans (eq t a)
      · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact add_le_add (hq.resolve_left before.not_ge) le_rfl
  obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
  obtain ⟨k,χ,hk,q,eq,hq⟩ := iter n
  refine ⟨k,χ,hk,q,eq,?_⟩
  by_contra! before
  have a := (restart k χ (hh.trans_le hk) q (eq 0 ⟨le_rfl,hh.le⟩) before).1
  linarith only [a, (div_lt_iff₀ hp).mp hn, hq.resolve_left before.not_ge, hh]

@[simp] theorem angle_zero (f : ℝ → ℝ) : angle 0 f = f := by
  ext x
  simp [angle]

@[simp] theorem raised_zero (θ : ℝ → ℝ → ℝ) : raised 0 θ = θ :=
  funext fun _ => angle_zero _

theorem zero_path : Pathway h 0 θ ↔ PhasePath h θ := by
  constructor
  · intro p
    refine ⟨p.smooth,p.periodic,p.joint,?_⟩
    simpa only [angle_zero] using p.rate
  · intro p
    refine ⟨p.smooth,p.periodic,p.joint,?_⟩
    simpa only [angle_zero] using p.rate

/-- Closed data suffice for every integer degree, including zero. -/
theorem Pathway.extend {n : ℤ} (p : Pathway h n θ) (hh : 0 < h)
    (hr : 0 < r) (cl : ClosedAngle r (raised n θ 0)) (ht : 0 < T) :
    ∃ (k : ℝ) (χ : ℝ → ℝ → ℝ), h ≤ k ∧ Pathway k n χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ T ≤ runTime r (raised n χ) k := by
  by_cases e : n = 0
  · subst n
    simp only [Int.cast_zero,zero_path,raised_zero] at p cl ⊢
    exact p.extend hh hr cl ht
  exact p.extend_nonzero hh hr (by exact_mod_cast Int.one_le_abs e) ht

theorem reach (n : ℤ) (per : Function.Periodic f period) (c : ContDiff ℝ ∞ f)
    (hr : 0 < r) (cl : ClosedAngle r (angle n f)) (ht : 0 < T) :
    ∃ (h : ℝ) (θ : ℝ → ℝ → ℝ), 0 < h ∧ Pathway h n θ ∧
      θ 0 = f ∧ T < runTime r (raised n θ) h := by
  obtain ⟨a,ha,next⟩ := launch n (norm_nonneg (realData f per c))
  obtain ⟨ψ,p,start⟩ := next f per c le_rfl
  obtain ⟨h,θ,le,q,eq,finish⟩ := p.extend ha hr (by rw [raised,start]; exact cl)
    (show 0 < T+1 by linarith)
  exact ⟨h,θ,ha.trans_le le,q,(eq 0 ⟨le_rfl,ha.le⟩).trans start,
    (lt_add_one _).trans_le finish⟩

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.splice
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.extend
#print axioms MigrationGeometry.Carrier.Ordinary.reach
