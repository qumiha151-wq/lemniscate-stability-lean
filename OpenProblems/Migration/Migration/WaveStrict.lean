import Migration.WaveTransport

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Sheet
variable {I : Set ℝ} {p : Sheet I E} {e : ℝ → ℝ → ℝ}

structure Regular (p : Sheet I E) (e : ℝ → ℝ → ℝ) : Prop where
  joint : ContinuousOn (Function.uncurry p.R) (I ×ˢ univ)
  rate : ContinuousOn (Function.uncurry p.D) (I ×ˢ univ)
  next : ContinuousOn (Function.uncurry e) (I ×ˢ univ)
  grad : ∀ t ∈ I, ∀ x, HasDerivAt (p.D t) (e t x) x

variable {t x : ℝ} (ht : t ∈ I)
theorem upper_contact (ht : t ∈ I) (g : HasDerivAt (p.D t) (e t x) x) (b : Bump)
    (top : ∀ z, p.R t z + b.value t z ≤ p.R t x + b.value t x) :
    p.source t x + p.D t x * (e t x * b.dx t x + p.D t x * b.dxx t x) ≤ 0 := by
  have h := peak (f := fun z => p.R t z + b.value t z)
    (j := fun z => p.flux t z + p.D t z * b.dx t z)
    (p.positive ht) (fun z => by
      rw [add_div,mul_div_cancel_left₀ _ (p.positive ht z).ne']
      exact (p.space ht z).add (b.spatial t z))
    ((p.flux_law ht x).add (g.mul (b.spatial2 t x))) top
  have d := p.positive ht x
  have u := mul_nonpos_of_nonneg_of_nonpos d.le h
  rw [mul_add,mul_div_cancel₀ _ d.ne'] at u
  exact le_trans (add_le_add_left (le_add_of_nonneg_right (show 0 ≤ p.loss t x from sq_nonneg _)) _) u

/-- A strict subsolution with a bounded positive set.
    Boundedness and the differential inequality are needed only where it is positive. -/
theorem barrier {a c C : ℝ} (hab : a ≤ c) (hi : Icc a c ⊆ I) (g : p.Regular e)
    (bd : ∀ t ∈ Icc a c, ∀ z, p.R t z ≤ C)
    (b : Bump) (start : ∀ z, p.R a z + b.value a z ≤ C)
    {S : Set (ℝ × ℝ)} (comp : IsCompact S) (proj : ∀ z ∈ S, z.1 ∈ Icc a c)
    (supp : ∀ t ∈ Icc a c, ∀ z, 0 < b.value t z → (t,z) ∈ S)
    (cond : ∀ t ∈ Icc a c, ∀ z, 0 < b.value t z →
      b.dt t z < p.D t z * (e t z * b.dx t z + p.D t z * b.dxx t z))
    (x : ℝ) : p.R c x + b.value c x ≤ C := by
  by_contra! h
  have hx := right_mem_Icc.mpr hab
  have hh := supp c hx x (by linarith [bd c hx x])
  have cont : ContinuousOn (fun z : ℝ × ℝ => p.R z.1 z.2 + b.value z.1 z.2) S :=
    (g.joint.mono (fun z hz => ⟨hi (proj z hz),mem_univ _⟩)).add b.joint.continuousOn
  obtain ⟨⟨r,y⟩,hy,mx⟩ := comp.exists_isMaxOn ⟨_,hh⟩ cont
  have hr : r ∈ Icc a c := proj _ hy
  have big : C < p.R r y + b.value r y := h.trans_le (mx hh)
  have pos : 0 < b.value r y := by linarith [bd r hr y]
  have le (s : ℝ) (hs : s ∈ Icc a c) (z : ℝ) :
      p.R s z + b.value s z ≤ p.R r y + b.value r y := by
    rcases le_or_gt (b.value s z) 0 with k|k
    · linarith [bd s hs z]
    · exact mx (supp s hs z k)
  rcases hr.1.eq_or_lt with he|hl
  · exact big.not_ge (he ▸ start y)
  have dt := past hl ((p.time (hi hr) y).add (b.temporal r y))
    (fun s hs => le s ⟨hs.1,hs.2.trans hr.2⟩ y)
  have space := upper_contact (hi hr) (g.grad r (hi hr) y) b (le r hr)
  linarith only [space,dt,cond r hr y pos]

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.barrier
