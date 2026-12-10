import Migration.ReferenceLocalExistence
import Migration.SupportCertified

noncomputable section
open Set
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery

/-- Uniform separation of an entire periodic physical curve persists for some
positive physical time when the launch height is strictly above a bound. -/
theorem ElasticSlab.initial_height_window {γ : ℝ → ℂ} {H : ℝ} {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}
    (S : ElasticSlab γ H X A) {a : ℝ} (height : ∀ s,a<(γ s).im) :
    ∃ d : ℝ,0<d ∧ d≤H ∧ ∀ t ∈ Icc 0 d, ∀ s,a<(X t s).im := by
  obtain ⟨h,start,cont,spatial,_⟩ := S
  let z : Icc 0 H := ⟨0,le_rfl,h.le⟩
  let U := {p : Icc 0 H × ℝ | a<(X p.1.val p.2).im}
  have op : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp cont)
  have inc : ({z}:Set (Icc 0 H)) ×ˢ Icc 0 PhysicalModes.period ⊆ U := by
    rintro ⟨t,s⟩ ⟨(rfl : t=z),_⟩
    change a<(X 0 s).im
    rw [start]
    exact height s
  obtain ⟨V,W,o,_,mem,cover,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op inc
  obtain ⟨ε,ep,subset⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (singleton_subset_iff.mp mem))
  refine ⟨min H (ε/2),lt_min h (half_pos ep),min_le_left ..,?_⟩
  intro t ht s
  have htH : t∈Icc 0 H := ⟨ht.1,ht.2.trans (min_le_left ..)⟩
  let b : Icc 0 H := ⟨t,htH⟩
  have near : b∈Metric.ball z ε := by
    change dist t (0:ℝ)<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_right ..)).trans_lt (half_lt_self ep)
  obtain ⟨y,hy,eq⟩ := (spatial t htH).1.exists_mem_Ioc PhysicalModes.period_pos s 0
  rw [eq]
  have hy' : y∈Icc 0 PhysicalModes.period := ⟨hy.1.le,by simpa using hy.2⟩
  exact sub (mk_mem_prod (subset near) (cover hy'))

end MigrationGeometry.RestartDuhamel.AngleRecovery

namespace MigrationGeometry.RestartDuhamel.ExactInitial
open AngleRecovery

theorem local_elastic_above :
    ∃ (L : ℝ → ℝ) (H d : ℝ) (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ),
      Function.Surjective L ∧ ContDiff ℝ ∞ L ∧ (∀ s,0<deriv L s) ∧
      ElasticSlab (curve ∘ L) H X A ∧ 0<d ∧ d≤H ∧
      ∀ t ∈ Icc 0 d, ∀ s,1/2000<(X t s).im := by
  obtain ⟨L,onto,sm,pos,_,H,X,A,S⟩ := local_elastic_launch
  have height (s : ℝ) : 1/2000<((curve ∘ L) s).im :=
    lt_of_lt_of_le (by norm_num) (certified_initial_height (L s))
  obtain ⟨d,hd,dh,upper⟩ := S.initial_height_window height
  exact ⟨L,H,d,X,A,onto,sm,pos,S,hd,dh,upper⟩

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.local_elastic_above
