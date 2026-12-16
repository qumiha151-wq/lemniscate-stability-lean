import Migration.WaveStrict

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Bump
theorem pos {b : Bump} (ha : 0 < b.A) {t x : ℝ} (h : 0 < b.value t x) :
    0 < b.q t x := by
  by_contra! le
  have m : 0 < b.m t := mul_pos ha (Real.exp_pos _)
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos m.le (by
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) le))

end Bump
namespace Sheet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Set ℝ} {p : Sheet I E} {e : ℝ → ℝ → ℝ}

theorem strict {a c C x y : ℝ} (hab : a < c) (hi : Icc a c ⊆ I) (g : p.Regular e)
    (bd : ∀ t ∈ Icc a c, ∀ z, p.R t z ≤ C) (lo : p.R a x < C) :
    p.R c y < C := by
  have hx := left_mem_Icc.mpr hab.le
  obtain ⟨B,h1,h2⟩ := exists_between lo
  obtain ⟨r,hr,ev⟩ := Metric.eventually_nhds_iff.mp
    (((p.space (hi hx) x).continuousAt).eventually (gt_mem_nhds h1))
  let v := (y-x)/(c-a)
  let move : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,x+v*(z.1-a)+z.2)
  let S := move '' (Icc a c ×ˢ Icc (-r) r)
  have comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous move by unfold move; fun_prop)
  have proj : ∀ z ∈ S, z.1 ∈ Icc a c := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1
  have sub : S ⊆ I ×ˢ univ := fun z hz => ⟨hi (proj z hz),mem_univ _⟩
  let D := Function.uncurry p.D
  let cost : ℝ × ℝ → ℝ := fun z =>
    (v/D z + e z.1 z.2)^2 + 6*(D z)^2/r^2 + 1
  have costc : ContinuousOn cost S := by
    have d : ContinuousOn D S := g.rate.mono sub
    have non : ∀ z ∈ S, D z ≠ 0 := fun z hz =>
      (p.positive (hi (proj z hz)) z.2).ne'
    exact (((((continuousOn_const.div d non).add (g.next.mono sub)).pow 2).add
      ((continuousOn_const.mul (d.pow 2)).div_const _))).add continuousOn_const
  obtain ⟨k,hk⟩ := comp.bddAbove_image costc
  let b : Bump := ⟨a,x,v,r^2,(C-B)/(r^2)^3,k⟩
  have r2 := sq_pos_of_pos hr
  have ha : 0 < b.A := div_pos (sub_pos.mpr h2) (pow_pos r2 3)
  have ins (s z : ℝ) (u : 0 < b.value s z) : dist z (x+v*(s-a)) < r := by
    have h := Bump.pos ha u
    change 0 < r^2 - (z-(x+v*(s-a)))^2 at h
    rw [Real.dist_eq]
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    rw [sq_abs]
    exact sub_pos.mp h
  have supp (s : ℝ) (hs : s ∈ Icc a c) (z : ℝ) (u : 0 < b.value s z) : (s,z) ∈ S := by
    have d := ins s z u
    rw [Real.dist_eq,abs_lt] at d
    refine ⟨(s,z-(x+v*(s-a))),⟨hs,d.1.le,d.2.le⟩,?_⟩
    simp [move]
  have diff (s : ℝ) (hs : s ∈ Icc a c) (z : ℝ) (u : 0 < b.value s z) :
      b.dt s z < p.D s z * (e s z * b.dx s z + p.D s z * b.dxx s z) :=
    b.strict s z r2 ha (Bump.pos ha u) _ _ (p.positive (hi hs) z)
      (hk (mem_image_of_mem cost (supp s hs z u)))
  have start (z : ℝ) : p.R a z + b.value a z ≤ C := by
    rcases le_or_gt (b.value a z) 0 with l|u
    · linarith [bd a hx z]
    have h : p.R a z < B := ev (by simpa using ins a z u)
    have q := Bump.pos ha u
    have v1 : b.q a z ≤ r^2 := sub_le_self _ (sq_nonneg _)
    have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le v1 3) ha.le
    have m : b.m a = b.A := by simp [Bump.m,b]
    rw [show b.A * (r^2)^3 = C-B from div_mul_cancel₀ _ (pow_ne_zero 3 r2.ne')] at w
    rw [Bump.value,m]
    linarith
  have endpt := barrier hab.le hi g bd b start comp proj supp diff y
  have pos : 0 < b.value c y := by
    have endq : b.q c y = r^2 := by
      simp only [Bump.q,Bump.u,b,v,div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      ring
    rw [Bump.value,endq]
    exact mul_pos (mul_pos ha (Real.exp_pos _)) (pow_pos r2 3)
  linarith

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.strict
