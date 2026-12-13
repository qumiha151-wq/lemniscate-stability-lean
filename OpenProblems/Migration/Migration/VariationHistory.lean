import Migration.VariationJoin
import Migration.VariationObserve

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

variable {H : ℝ} {θ : ℝ → ℝ → ℝ}

private def Matches (H v : ℝ) (F : Data → History H) (d : Data) :=
  ∀ (ψ : ℝ → ℝ → ℝ) (q : PhasePath H ψ) (a : ℝ),
    shiftData a (q.datum 0) = d → q.records a v (F d)

private theorem smooth_prefix (p : PhasePath H θ) (hH : 0≤H)
    (a : ℝ) {D : ℝ} (S : LaunchStep D) (bound : ∀ t∈Icc 0 H, ‖p.datum t‖ ≤ D)
    (n : ℕ) :
    let d := shiftData a (p.datum 0)
    ∃ F : Data → History H, ContDiffAt ℝ ∞ F d ∧
      ∀ᶠ y in 𝓝 d, Matches H (min H (n*S.h)) F y := by
  let d := shiftData a (p.datum 0)
  induction n with
  | zero =>
    refine ⟨flatData H,(flatData_smooth H).contDiffAt,Eventually.of_forall ?_⟩
    intro y ψ q z eq t
    simp only [flatData_apply,Nat.cast_zero,zero_mul,min_eq_right hH,min_eq_right t.property.1]
    exact eq.symm
  | succ n ih =>
    obtain ⟨F,sm,matchF⟩ := ih
    let v : Icc (0:ℝ) H := ⟨min H (n*S.h),le_min hH (by have := S.pos; positivity),min_le_left ..⟩
    have exactF : p.records a v (F d) := matchF.self_of_nhds θ p a rfl
    have b : ‖F d v‖ < D+1 := by
      rw [exactF v,min_self,shiftData_norm]
      exact (bound _ v.property).trans_lt (lt_add_one D)
    have ev : ∀ᶠ y in 𝓝 d, ‖F y v‖ < D+1 :=
      (((atTime_smooth v).contDiffAt.comp d sm).continuousAt.norm).eventually (gt_mem_nhds b)
    refine ⟨advance S v ∘ F,(advance_smooth S v b).comp d sm,?_⟩
    have tm : min H ((v:ℝ)+S.h) = min H ((↑(n+1):ℝ)*S.h) := by
      simp only [v,Nat.cast_succ,add_mul,one_mul]
      rcases le_total H (n*S.h) with l|l
      · rw [min_eq_left l,min_eq_left (le_add_of_nonneg_right S.pos.le),
          min_eq_left (l.trans (le_add_of_nonneg_right S.pos.le))]
      · rw [min_eq_right l]
    rw [←tm]
    filter_upwards [matchF,ev] with y hm hy
    intro ψ q z eq
    exact (hm ψ q z eq).advance (v:=v) S hy

/-- For any finite native path the *whole* time history is obtained
locally from one smooth Banach map. This explicitly preserves arbitrary
translations, and needs bounds only on the chosen base trajectory. -/
theorem PhasePath.smooth_history (p : PhasePath H θ) (hH : 0≤H) (a : ℝ) :
    let d := shiftData a (p.datum 0)
    ∃ F : Data → History H, ContDiffAt ℝ ∞ F d ∧
      ∀ᶠ y in 𝓝 d, ∀ (ψ : ℝ → ℝ → ℝ) (q : PhasePath H ψ) (b : ℝ),
        shiftData b (q.datum 0) = y → ∀ t : Icc (0:ℝ) H, F y t = shiftData b (q.datum t) := by
  obtain ⟨D,hd,bd⟩ := p.datum_bounded
  obtain ⟨S⟩ := launch_available hd
  obtain ⟨n,hn⟩ := exists_nat_gt (H/S.h)
  have h : H≤n*S.h := ((div_lt_iff₀ S.pos).mp hn).le
  obtain ⟨F,sm,agree⟩ := smooth_prefix p hH a S bd n
  refine ⟨F,sm,?_⟩
  filter_upwards [agree] with y hy
  intro ψ q b eq t
  simpa only [min_eq_left h,min_eq_left t.property.2] using hy ψ q b eq t

/-- A local smooth map of the Fourier initial data reads the angle at one
label for the entire finite native interval, including all restart points. -/
theorem PhasePath.smooth_read (p : PhasePath H θ) (hH : 0≤H) (a : ℝ) :
    let d := shiftData a (p.datum 0)
    ∃ F : Data → C(Icc (0:ℝ) H, ℝ), ContDiffAt ℝ ∞ F d ∧
      ∀ᶠ y in 𝓝 d, ∀ (ψ : ℝ → ℝ → ℝ) (q : PhasePath H ψ) (b : ℝ),
        shiftData b (q.datum 0) = y → ∀ t : Icc (0:ℝ) H, F y t = ψ t b := by
  obtain ⟨F,sm,agree⟩ := p.smooth_history hH a
  refine ⟨observe H ∘ F,(observe H).contDiff.contDiffAt.comp _ sm,?_⟩
  filter_upwards [agree] with y hy
  intro ψ q b eq t
  rw [Function.comp_apply,observe_apply,hy ψ q b eq t]
  exact readData_phase _ _ _ _

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.smooth_history
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.smooth_read
